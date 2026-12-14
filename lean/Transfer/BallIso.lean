/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Balls
import Mathlib.Basic.Countable.Defs

/-!
# Isomorphisms of countable labelled ultrametric spaces over a fixed base

The downstairs spaces, the order of similarities and the label sorts are
identified by the previously chosen isomorphisms.  A finite partial map is
a list, possibly with repetitions.  Preservation of similarities already
forces single-valuedness and injectivity.  A predicate on pairs expresses
the other matching conditions.
-/

namespace Audit.Balls

variable {V A B D L : Type} [LE V] [LT V]
  {inf : V} {U : Ultra A inf} {W : Ultra B inf} {R : Ultra D inf}
  {P : A → B → Prop}

def Valid (U : Ultra A inf) (W : Ultra B inf) (P : A → B → Prop)
    (M : List (A × B)) : Prop :=
  Match U W M ∧ ∀ z ∈ M, P z.1 z.2

def Move (U : Ultra A inf) (W : Ultra B inf) (P : A → B → Prop) : Prop :=
  ∀ ⦃M : List (A × B)⦄, Valid U W P M → ∀ x, (∀ z ∈ M, x ≠ z.1) →
    ∃ y, P x y ∧ ∀ z ∈ M, U.v x z.1 = W.v y z.2

theorem Valid.swap {M : List (A × B)} (h : Valid U W P M) :
    Valid W U (fun y x => P x y) (M.map Prod.swap) := by
  constructor
  · intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    exact (h.1 a' ha' b' hb').symm
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact h.2 a' ha'

theorem Move.cover (move : Move U W P) {M : List (A × B)} (h : Valid U W P M)
    (x : A) : ∃ N, Valid U W P N ∧ M ⊆ N ∧ ∃ y, (x,y) ∈ N := by
  by_cases old : ∃ y, (x,y) ∈ M
  · exact ⟨M, h, fun _ hx => hx, old⟩
  have fresh : ∀ z ∈ M, x ≠ z.1 := by
    rintro ⟨a,b⟩ hz rfl
    exact old ⟨b, hz⟩
  obtain ⟨y, hxy, hv⟩ := move h x fresh
  refine ⟨(x,y) :: M, ⟨?_, List.forall_mem_cons.mpr ⟨hxy, h.2⟩⟩,
    fun _ hz => List.mem_cons_of_mem _ hz, y, List.mem_cons_self⟩
  intro a ha b hb
  rcases List.mem_cons.mp ha with rfl | ha <;>
    rcases List.mem_cons.mp hb with rfl | hb
  · exact (U.diag _).trans (W.diag _).symm
  · exact hv b hb
  · rw [U.sym, W.sym]
    exact hv a ha
  · exact h.1 a ha b hb

theorem Move.coverBoth (forth : Move U W P) (back : Move W U (fun y x => P x y))
    {M : List (A × B)} (h : Valid U W P M) (x : A) (y : B) :
    ∃ N, Valid U W P N ∧ M ⊆ N ∧ (∃ b, (x,b) ∈ N) ∧ ∃ a, (a,y) ∈ N := by
  obtain ⟨N, hN, hMN, b, hb⟩ := forth.cover h x
  obtain ⟨K, hK, hNK, a, ha⟩ := back.cover hN.swap y
  have inc : N ⊆ K.map Prod.swap := by
    intro z hz
    exact List.mem_map.mpr ⟨z.swap, hNK (List.mem_map.mpr ⟨z, hz, rfl⟩), rfl⟩
  exact ⟨K.map Prod.swap, hK.swap, fun _ hz => inc (hMN hz), ⟨b, inc hb⟩,
    a, List.mem_map.mpr ⟨(y,a), ha, rfl⟩⟩

variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V]

theorem Ultra.eq_of_diag {a b : A} (h : U.v a b = inf) : a = b := by
  by_contra ne
  have low := U.off ne
  rw [h] at low
  exact Std.not_lt_of_ge (Std.le_refl _) low

section
variable [Countable A] [Countable B] [Nonempty A] [Nonempty B]

/-- The union of a chain of finite matches obtained by alternating moves
is a bijective isometry extending the starting match. -/
theorem backAndForth (forth : Move U W P) (back : Move W U (fun y x => P x y))
    {M : List (A × B)} (h : Valid U W P M) :
    ∃ e : A ≃ B, (∀ x, P x (e x)) ∧ (∀ x y, U.v x y = W.v (e x) (e y)) ∧
      ∀ z ∈ M, e z.1 = z.2 := by
  obtain ⟨a, ha⟩ := exists_surjective_nat A
  obtain ⟨b, hb⟩ := exists_surjective_nat B
  let State := { N : List (A × B) // Valid U W P N }
  have extend (n : Nat) (s : State) :
      ∃ s' : State, s.val ⊆ s'.val ∧ (∃ y, (a n, y) ∈ s'.val) ∧
        ∃ x, (x, b n) ∈ s'.val := by
    obtain ⟨N, hN, inc, l, r⟩ := forth.coverBoth back s.property (a n) (b n)
    exact ⟨⟨N, hN⟩, inc, l, r⟩
  let stage : Nat → State := Nat.rec ⟨M,h⟩ (fun n s => (extend n s).choose)
  have step (n : Nat) : (stage n).val ⊆ (stage (n+1)).val ∧
      (∃ y, (a n, y) ∈ (stage (n+1)).val) ∧ ∃ x, (x, b n) ∈ (stage (n+1)).val :=
    (extend n (stage n)).choose_spec
  have inc {i j : Nat} (ij : i ≤ j) : (stage i).val ⊆ (stage j).val := by
    induction ij with
    | refl => exact fun _ hz => hz
    | @step k _ ih => exact fun _ hz => (step k).1 (ih hz)
  let G (x : A) (y : B) := ∃ n, (x,y) ∈ (stage n).val
  have total (x : A) : ∃ y, G x y := by
    obtain ⟨n, rfl⟩ := ha x
    obtain ⟨y, hy⟩ := (step n).2.1
    exact ⟨y, n+1, hy⟩
  have onto (y : B) : ∃ x, G x y := by
    obtain ⟨n, rfl⟩ := hb y
    obtain ⟨x, hx⟩ := (step n).2.2
    exact ⟨x, n+1, hx⟩
  have iso {x x' y y'} (g : G x y) (g' : G x' y') : U.v x x' = W.v y y' := by
    obtain ⟨i, hi⟩ := g
    obtain ⟨j, hj⟩ := g'
    exact (stage (max i j)).property.1 (x,y) (inc (Nat.le_max_left i j) hi)
      (x',y') (inc (Nat.le_max_right i j) hj)
  let f (x : A) := (total x).choose
  have graph (x : A) : G x (f x) := (total x).choose_spec
  have unique {x y} (g : G x y) : f x = y :=
    Ultra.eq_of_diag (U := W) ((iso (graph x) g).symm.trans (U.diag _))
  have bij : Function.Bijective f := by
    constructor
    · intro x x' eq
      apply Ultra.eq_of_diag (U := U)
      rw [iso (graph x) (graph x'), eq, W.diag]
    · intro y
      obtain ⟨x,hx⟩ := onto y
      exact ⟨x, unique hx⟩
  refine ⟨Equiv.ofBijective f bij, ?_, fun x y => iso (graph x) (graph y),
    fun z hz => unique (x := z.1) (y := z.2) ⟨0,hz⟩⟩
  intro x
  obtain ⟨i,hi⟩ := graph x
  exact (stage i).property.2 (x,f x) hi

end

/-- The first two axioms in Section 6, with admissible labels specified
by a common relation on the downstairs point and the label. -/
structure Level (U : Ultra A inf) (R : Ultra D inf) (p : A → D)
    (l : A → L) (allowed : D → L → Prop) : Prop where
  onto : Function.Surjective p
  nondecrease : ∀ x y, U.v x y ≤ R.v (p x) (p y)
  fibers : Fibers U R p
  admissible : ∀ x, allowed (p x) (l x)
  dense : ∀ d z, allowed d z → Dense U p d (fun x => l x = z)

def Over (p : A → D) (q : B → D) (l : A → L) (k : B → L) (x : A) (y : B) :=
  p x = q y ∧ l x = k y

structure IsoOver (U : Ultra A inf) (W : Ultra B inf) (p : A → D) (q : B → D)
    (l : A → L) (k : B → L) (e : A ≃ B) : Prop where
  over : ∀ x, Over p q l k x (e x)
  isometry : ∀ x y, U.v x y = W.v (e x) (e y)

variable {p : A → D} {q : B → D} {l : A → L} {k : B → L} {allowed : D → L → Prop}

omit [Std.IsLinearOrder V] [Std.LawfulOrderLT V] in
theorem Move.congr {P' : A → B → Prop} (m : Move U W P)
    (eq : ∀ x y, P x y ↔ P' x y) : Move U W P' := by
  intro M h x fresh
  obtain ⟨y, hy, hv⟩ := m (M := M)
    ⟨h.1, fun z hz => (eq _ _).mpr (h.2 z hz)⟩ x fresh
  exact ⟨y, (eq _ _).mp hy, hv⟩

omit [Std.IsLinearOrder V] [Std.LawfulOrderLT V] in
theorem over_symm {x : A} {y : B} :
    Over p q l k x y ↔ Over q p k l y x :=
  ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem Level.move (F : Level U R p l allowed) (G : Level W R q k allowed)
    (proper : ∃ s, s < inf) : Move U W (Over p q l k) := by
  intro M h x fresh
  have dense : Dense W q (p x) (fun y => k y = l x) := G.dense _ _ (F.admissible x)
  by_cases empty : M = []
  · obtain ⟨s, hs⟩ := proper
    obtain ⟨c, hc⟩ := G.onto (p x)
    obtain ⟨y, hy, _, lab⟩ := dense hs c hc
    exact ⟨y, ⟨hy.symm, lab.symm⟩, by simp [empty]⟩
  have proj : ∀ z ∈ M, U.v x z.1 ≤ R.v (p x) (q z.2) := by
    intro z hz
    rw [← (h.2 z hz).1]
    exact F.nondecrease _ _
  obtain ⟨y, hy, lab, hv⟩ := onePoint U W R G.fibers dense empty h.1 fresh proj
  exact ⟨y, ⟨hy.symm, lab.symm⟩, hv⟩

/-- Matching an additional value for each point handles sequences
whose intersection is empty. -/
theorem Level.missedMove (F : Level U R p l allowed) (G : Level W R q k allowed)
    {t : Nat → V} (C : Nest U t) (E : Nest W t)
    (projected : ∀ n, t n ≤ R.v (p (C.c n)) (q (E.c n))) :
    Move U W (fun x y => Over p q l k x y ∧ C.r x = E.r y) := by
  intro M h x fresh
  obtain ⟨y, hy, lab, hv, same, _⟩ := unrepresentedMove R C E G.fibers F.nondecrease
    projected (G.dense _ _ (F.admissible x)) h.1 fresh
    (fun z hz => (h.2 z hz).1.1) (fun z hz => (h.2 z hz).2)
  exact ⟨y, ⟨⟨hy.symm, lab.symm⟩, same⟩, hv⟩

section
variable [Countable A] [Countable B] [Nonempty A] [Nonempty B]

/-- Lemma 6.1. The value order contains at least one finite similarity. -/
theorem square (F : Level U R p l allowed) (G : Level W R q k allowed)
    (proper : ∃ s, s < inf) {M : List (A × B)} (h : Valid U W (Over p q l k) M) :
    ∃ e : A ≃ B, IsoOver U W p q l k e ∧ ∀ z ∈ M, e z.1 = z.2 := by
  have back := (G.move F proper).congr
    (P' := fun y x => Over p q l k x y) (fun _ _ => over_symm)
  obtain ⟨e, he, hv, ext⟩ := backAndForth (F.move G proper) back h
  exact ⟨e, ⟨he,hv⟩, ext⟩

/-- Lemma 6.2. A nest includes a certificate of nonrepresentation,
namely a choice of a missed ball for each possible representative. -/
theorem unrepresented (F : Level U R p l allowed) (G : Level W R q k allowed)
    {t : Nat → V} (C : Nest U t) (E : Nest W t)
    (projected : ∀ n, t n ≤ R.v (p (C.c n)) (q (E.c n))) :
    ∃ e : A ≃ B, IsoOver U W p q l k e ∧
      ∀ x n, t n ≤ U.v x (C.c n) ↔ t n ≤ W.v (e x) (E.c n) := by
  have rev : ∀ n, t n ≤ R.v (q (E.c n)) (p (C.c n)) :=
    fun n => by rw [R.sym]; exact projected n
  have back := (G.missedMove F E C rev).congr
    (P' := fun y x => Over p q l k x y ∧ C.r x = E.r y)
    (fun _ _ => and_congr over_symm eq_comm)
  obtain ⟨e, he, hv, _⟩ := backAndForth (F.missedMove G C E projected) back (M := [])
    ⟨by simp [Match], by simp⟩
  refine ⟨e, ⟨fun x => (he x).1, hv⟩, ?_⟩
  intro x n
  rw [C.member, E.member, (he x).2]

/-- A prescribed representative determines the image of every ball
it belongs to at every given similarity. -/
theorem represented (F : Level U R p l allowed) (G : Level W R q k allowed)
    (proper : ∃ s, s < inf) {x : A} {y : B} (h : Over p q l k x y) :
    ∃ e : A ≃ B, IsoOver U W p q l k e ∧ e x = y := by
  have initial : Valid U W (Over p q l k) [(x,y)] := by
    constructor
    · intro a ha b hb
      obtain rfl := List.mem_singleton.mp ha
      obtain rfl := List.mem_singleton.mp hb
      exact (U.diag _).trans (W.diag _).symm
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact h
  obtain ⟨e, he, hxy⟩ := square F G proper initial
  exact ⟨e, he, hxy (x,y) List.mem_cons_self⟩

end

omit [Std.IsLinearOrder V] [Std.LawfulOrderLT V] in
/-- Transport identifies the two downstairs spaces and label sets.
No identification of the upstairs spaces is needed. -/
theorem Level.transport {D' L' : Type} {R' : Ultra D' inf} {allowed' : D' → L' → Prop}
    (F : Level U R p l allowed) (d : D ≃ D') (a : L ≃ L')
    (hd : ∀ x y, R.v x y = R'.v (d x) (d y))
    (ha : ∀ x z, allowed x z ↔ allowed' (d x) (a z)) :
    Level U R' (d ∘ p) (a ∘ l) allowed' := by
  refine ⟨d.surjective.comp F.onto, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    change U.v x y ≤ R'.v (d (p x)) (d (p y))
    rw [← hd]
    exact F.nondecrease x y
  · intro s c y hs hy
    obtain ⟨z,rfl⟩ := d.surjective y
    change s ≤ R'.v (d z) (d (p c)) at hy
    rw [← hd] at hy
    obtain ⟨x, hx, hv⟩ := F.fibers.lift hs hy
    exact ⟨x, congrArg d hx, hv⟩
  · intro s hs c xs h
    obtain ⟨x, hx, hv, far⟩ := F.fibers.split hs c xs
      (fun z hz => ⟨d.injective (h z hz).1, (h z hz).2⟩)
    exact ⟨x, congrArg d hx, hv, far⟩
  · intro x
    exact (ha _ _).mp (F.admissible _)
  · intro y z hz s hs x hx
    obtain ⟨y',rfl⟩ := d.surjective y
    obtain ⟨z',rfl⟩ := a.surjective z
    obtain ⟨w, hw, hv, hl⟩ := F.dense _ _ ((ha _ _).mpr hz) hs x (d.injective hx)
    exact ⟨w, congrArg d hw, hv, congrArg a hl⟩

end Audit.Balls

