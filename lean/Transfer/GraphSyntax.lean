/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.GraphTable
namespace Transfer.Graph
open FirstOrder Normal Relational
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
universe u v w
variable {L : Language.{u,v}}

/-- A relation on assignments is definable in every finite context
containing its variables. The map j may identify variables. -/
def Express {R : ℕ → Type w} {D : Type*} (a : D → Table R ℕ)
    {α : Type} (P : D → (α → ℕ) → Prop) : Prop :=
  ∀ (n : ℕ) (j : α → Fin n), ∃ p : Formula R n, ∀ d x, p.eval (a d) x ↔ P d (x ∘ j)

namespace Express

variable {R : ℕ → Type w} {D : Type*} {a : D → Table R ℕ}
  {α β : Type} {P Q : D → (α → ℕ) → Prop}

theorem congr (h : Express a P) (eq : ∀ d x, P d x ↔ Q d x) : Express a Q := by
  intro n j
  obtain ⟨p,hp⟩ := h n j
  exact ⟨p,fun d x => (hp d x).trans (eq _ _)⟩

theorem pull (h : Express a P) (f : α → β) :
    Express a (fun d (x : β → ℕ) => P d (x ∘ f)) :=
  fun _ j => h _ (j ∘ f)

theorem eq (a : D → Table R ℕ) (i j : α) :
    Express a (fun _ x => x i = x j) :=
  fun _ k => ⟨.eq (k i) (k j),fun _ _ => Iff.rfl⟩

theorem atom (a : D → Table R ℕ) {k} (r : R k) (f : Fin k → α) :
    Express a (fun d x => a d k r (x ∘ f)) :=
  fun _ j => ⟨.rel r (j ∘ f),fun _ _ => Iff.rfl⟩

theorem neg (h : Express a P) : Express a (fun d x => ¬ P d x) := by
  intro n j
  obtain ⟨p,hp⟩ := h n j
  exact ⟨p.neg,fun d x => not_congr (hp d x)⟩

theorem and (h : Express a P) (g : Express a Q) :
    Express a (fun d x => P d x ∧ Q d x) := by
  intro n j
  obtain ⟨p,hp⟩ := h n j
  obtain ⟨q,hq⟩ := g n j
  exact ⟨Translate.and₂ p q,fun d x => (Translate.eval_and₂ _ _ _ _).trans
    (and_congr (hp d x) (hq d x))⟩

theorem imp (h : Express a P) (g : Express a Q) :
    Express a (fun d x => P d x → Q d x) := by
  apply (h.and g.neg).neg.congr
  intro d x
  simp

theorem family {ι : Type*} [Countable ι] {B : D → (α → ℕ) → ι → Prop}
    (h : ∀ i, Express a (fun d x => B d x i)) :
    Express a (fun d x => ∀ i, B d x i) := by
  intro n j
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    refine ⟨.neg (.ex (.neg (.eq 0 0))),fun d x => ?_⟩
    simp [Formula.eval]
  | inr hi =>
    obtain ⟨f,hf⟩ := exists_surjective_nat ι
    choose p hp using fun k => h (f k) n j
    refine ⟨.conj p,fun d x => ?_⟩
    exact (forall_congr' fun k => hp k d x).trans hf.forall.symm

theorem ex {B : D → (α → ℕ) → ℕ → Prop}
    (h : Express a (fun d (x : Option α → ℕ) => B d (x ∘ some) (x none))) :
    Express a (fun d x => ∃ z, B d x z) := by
  intro n j
  let k : Option α → Fin (n+1) := fun i => i.elim 0 (Fin.succ ∘ j)
  obtain ⟨p,hp⟩ := h (n+1) k
  refine ⟨.ex p,fun d x => exists_congr fun z => ?_⟩
  have e : (Fin.cons z x ∘ k) ∘ some = x ∘ j := by
    funext i
    simp [k]
  apply (hp d (Fin.cons z x)).trans
  change B d ((Fin.cons z x ∘ k) ∘ some) z ↔ _
  rw [e]

theorem all {B : D → (α → ℕ) → ℕ → Prop}
    (h : Express a (fun d (x : Option α → ℕ) => B d (x ∘ some) (x none))) :
    Express a (fun d x => ∀ z, B d x z) := by
  apply (ex (B := fun d x z => ¬ B d x z) h.neg).neg.congr
  simp

theorem tuple {k} {B : D → (α → ℕ) → (Fin k → ℕ) → Prop}
    (h : Express a (fun d (x : α ⊕ Fin k → ℕ) => B d (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Express a (fun d x => ∃ z, B d x z) := by
  induction k generalizing α with
  | zero =>
    apply (h.pull (Sum.elim id Fin.elim0)).congr
    intro d x
    let y : Fin 0 → ℕ := x ∘ Sum.elim id Fin.elim0 ∘ Sum.inr
    change B d x y ↔ ∃ z, B d x z
    exact ⟨fun v => ⟨y,v⟩,fun ⟨z,v⟩ => (Subsingleton.elim z y) ▸ v⟩
  | succ k ih =>
    let P' (d : D) (x : α → ℕ) (z : ℕ) := ∃ y : Fin k → ℕ, B d x (Fin.cons z y)
    suffices g : Express a (fun d x => ∃ z, P' d x z) by
      apply g.congr
      intro d x
      exact ⟨fun ⟨z,y,v⟩ => ⟨_,v⟩,fun ⟨y,v⟩ =>
        ⟨y 0,Fin.tail y,by simpa using v⟩⟩
    apply ex
    apply ih (B := fun d (x : Option α → ℕ) y => B d (x ∘ some) (Fin.cons (x none) y))
    let j : α ⊕ Fin (k+1) → Option α ⊕ Fin k :=
      Sum.elim (Sum.inl ∘ some) (Fin.cons (Sum.inl none) Sum.inr)
    apply (h.pull j).congr
    intro d x
    have he : (x ∘ j) ∘ Sum.inr = Fin.cons (x (.inl none)) (x ∘ Sum.inr) := by
      funext i
      cases i using Fin.cases <;> simp [j]
    rw [he] <;> rfl

theorem every {k} {B : D → (α → ℕ) → (Fin k → ℕ) → Prop}
    (h : Express a (fun d (x : α ⊕ Fin k → ℕ) => B d (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Express a (fun d x => ∀ z, B d x z) := by
  apply (tuple (B := fun d x z => ¬ B d x z) h.neg).neg.congr
  simp

end Express

open Express
variable {α : Type} {n k : ℕ}

theorem fn (f : L.Functions k) (i : α) (y : Fin k → α) :
    Express (graphs L) (fun M x => x i = @Language.Structure.funMap L ℕ M k f (x ∘ y)) := by
  apply (atom (graphs L) (.graph f) (Fin.cons i y)).congr
  intro M x
  change (x i = @Language.Structure.funMap L ℕ M k f
    (Fin.tail (x ∘ (Fin.cons i y : Fin (k+1) → α)))) ↔ _
  have e : Fin.tail (x ∘ (Fin.cons i y : Fin (k+1) → α)) = x ∘ y := by
    funext j
    simp [Fin.tail]
  rw [e] <;> rfl

def eval (M : L.Structure ℕ) (x : Fin n → ℕ) (t : L.Term (Empty ⊕ Fin n)) :=
  letI := M
  t.realize (Sum.elim Empty.elim x)

theorem term (t : L.Term (Empty ⊕ Fin n)) (j : Fin n → α) (i : α) :
    Express (graphs L) (fun M x => x i = eval M (x ∘ j) t) := by
  induction t generalizing α with
  | var z =>
    cases z with
    | inl z => exact z.elim
    | inr z => exact Express.eq (graphs L) i (j z)
  | @func k f ts ih =>
    let B (M : L.Structure ℕ) (x : α → ℕ) (z : Fin k → ℕ) :=
      (∀ b, z b = eval M (x ∘ j) (ts b)) ∧ x i = @Language.Structure.funMap L ℕ M k f z
    suffices h : Express (graphs L) (fun M x => ∃ z, B M x z) by
      apply h.congr
      intro M x
      constructor
      · rintro ⟨z,hz,he⟩
        rw [funext hz] at he
        exact he
      · exact fun e => ⟨_,fun _ => rfl,e⟩
    apply tuple
    unfold B
    apply Express.and
    · apply family
      intro b
      exact ih b (Sum.inl ∘ j) (.inr b)
    exact fn f (.inl i) Sum.inr

def holds (M : L.Structure ℕ) (x : Fin n → ℕ) (p : L.BoundedFormulaInf ℕ Empty n) :=
  letI := M
  p.Realize (M := ℕ) Empty.elim x

theorem express (p : L.BoundedFormulaInf ℕ Empty n) (j : Fin n → α) :
    Express (graphs L) (fun M x => holds M (x ∘ j) p) := by
  induction p generalizing α with
  | falsum =>
    intro m l
    exact ⟨.ex (.neg (.eq 0 0)),fun M x => by simp [holds,Formula.eval,Language.BoundedFormulaInf.Realize]⟩
  | equal t s =>
    let B (M : L.Structure ℕ) (x : α → ℕ) (z : ℕ) :=
      z = eval M (x ∘ j) t ∧ z = eval M (x ∘ j) s
    suffices h : Express (graphs L) (fun M x => ∃ z, B M x z) by
      apply h.congr
      intro M x
      exact ⟨fun ⟨_,ht,hs⟩ => ht.symm.trans hs,fun he => ⟨_,rfl,he⟩⟩
    exact Express.ex (B := B) ((term t (some ∘ j) none).and (term s (some ∘ j) none))
  | @rel n k r ts =>
    let B (M : L.Structure ℕ) (x : α → ℕ) (z : Fin k → ℕ) :=
      (∀ b, z b = eval M (x ∘ j) (ts b)) ∧ @Language.Structure.RelMap L ℕ M k r z
    suffices h : Express (graphs L) (fun M x => ∃ z, B M x z) by
      apply h.congr
      intro M x
      constructor
      · rintro ⟨z,hz,he⟩
        rw [funext hz] at he
        exact he
      · exact fun e => ⟨_,fun _ => rfl,e⟩
    apply tuple
    unfold B
    apply Express.and
    · apply family
      intro b
      exact term (ts b) (Sum.inl ∘ j) (.inr b)
    exact atom (graphs L) (.rel r) Sum.inr
  | imp p q hp hq => exact (hp j).imp (hq j)
  | @all n p ih =>
    let l : Fin (n+1) → Option α := Fin.snoc (some ∘ j) none
    apply Express.all (B := fun M x y => holds M (Fin.snoc (x ∘ j) y) p)
    apply (ih l).congr
    intro M x
    have e : x ∘ l = Fin.snoc ((x ∘ some) ∘ j) (x none) := by
      funext i
      cases i using Fin.lastCases <;> simp [l]
    rw [e]
  | iSup ps ih =>
    apply (family (a := graphs L)
      (B := fun M x i => ¬holds M (x ∘ j) (ps i)) (fun i => (ih i j).neg)).neg.congr
    intro M x
    simp [holds,Language.BoundedFormulaInf.Realize]
  | iInf ps ih =>
    exact family (B := fun M x i => holds M (x ∘ j) (ps i)) (fun i => ih i j)

theorem sentence (p : L.Sentenceω) :
    ∃ σ : Formula (Symbol L) 0, ∀ M : L.Structure ℕ,
      σ.eval (graphs L M) Fin.elim0 ↔ holds M Fin.elim0 p := by
  obtain ⟨σ,h⟩ := express p id 0 id
  exact ⟨σ,fun M => h M Fin.elim0⟩

theorem graph_atom (f : L.Functions k) (z : α) (j : Fin k → α) :
    Express (read (R := Symbol L)) (fun c x => read c (k+1) (.graph f) (Fin.cons (x z) (x ∘ j))) := by
  apply (atom (read (R := Symbol L)) (.graph f) (Fin.cons z j)).congr
  intro c x
  have e : x ∘ Fin.cons z j = Fin.cons (x z) (x ∘ j) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [e]

theorem functional (f : L.Functions k) (j : Fin k → α) :
    Express (read (R := Symbol L)) (fun c x =>
      ∃! z, read c (k+1) (.graph f) (Fin.cons z (x ∘ j))) := by
  unfold ExistsUnique
  apply Express.ex
  apply Express.and
  · exact graph_atom f none (some ∘ j)
  · apply Express.all
    exact (graph_atom f none (some ∘ some ∘ j)).imp (Express.eq _ none (some none))

theorem graph_axioms [hL : Countable L.Symbols] :
    ∃ σ : Formula (Symbol L) 0, ∀ c, σ.eval (read c) Fin.elim0 ↔ Good c := by
  have : Countable (Σ n, L.Functions n) :=
    @Function.Injective.countable _ _ hL _ Sum.inl_injective
  suffices h : Express (read (R := Symbol L)) (fun c (_ : Fin 0 → ℕ) => Good c) by
    obtain ⟨p,hp⟩ := h 0 id
    exact ⟨p,fun c => hp c Fin.elim0⟩
  let B (c : Code (Symbol L)) (_ : Fin 0 → ℕ) (s : Σ n, L.Functions n) :=
    ∀ x : Fin s.1 → ℕ, ∃! b, read c (s.1+1) (.graph s.2) (Fin.cons b x)
  have h (s) : Express (read (R := Symbol L)) (fun c x => B c x s) := by
    unfold B
    apply Express.every
    exact functional s.2 Sum.inr
  apply (family (B := B) h).congr
  intro c x
  exact ⟨fun g k f => g ⟨k,f⟩,fun g s => g _ s.2⟩

end
end Transfer.Graph
#print axioms Transfer.Graph.sentence
#print axioms Transfer.Graph.graph_axioms

