/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PrincipalIso
import Transfer.DiagramMenu

/-!
# Comparison by principal symbols on the quotient

Here labels are still positions modulo the directed-system equivalence.
Agreement of the numbered symbols on corresponding principal ideals
induces an actual equivalence of the label domains. In particular,
agreement of the symbols of a branch with an input representation
recovers the model on that branch without an enumeration hypothesis
on the new label domain.
-/

namespace Transfer.DiagramTypes.Principal

open Normal Normal.Lift Relational Function
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ}
  {V W A : Type} [SemilatticeSup V] [SemilatticeSup W]
  (P : Principal c V) (Q : Principal c W)

/-- An identification with a chart, not assumed compatible between
different ideals. Compatibility is forced by the ordered lists. -/
structure Reading (X : Chart W A) (M : Table R A) (E : Table (Name σ) A) (j : V ≃ W) where
  pos : ∀ v, Fin (P.d v).val.m ↪ A
  names : ∀ v i, ((P.d v).val.l i).map (pos v) = X.labels (j (P.vertex v i))
  atoms : ∀ v, (P.d v).val.atoms = (pull M (pos v),pull E (pos v))

variable {P Q} {X : Chart W A} {M : Table R A} {E : Table (Name σ) A} {j : V ≃ W}

namespace Reading
variable (r : P.Reading X M E j)

private theorem map_unique {B : Type} {l : List B} {f g : B → A} (h : l.map f = l.map g) :
    ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨e,h⟩ := List.cons.inj h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact e
    · exact ih h _ ht

theorem compat {v w : V} (h : v ≤ w) (z) :
    r.pos w (P.system.send h z) = r.pos v z := by
  have eq : ((P.d v).val.l (P.d v).val.root).map (r.pos w ∘ (P.part h).label) =
      ((P.d v).val.l (P.d v).val.root).map (r.pos v) := by
    rw [← List.map_map,(P.part h).lists,r.names,r.names,P.part_vertex]
  exact map_unique eq z ((P.d v).val.full z)

/-- Descend the local label positions to the quotient. -/
def toLabels : P.Y → A :=
  Quotient.lift (s := P.system.identify) (fun a => r.pos a.1 a.2) (by
    rintro ⟨v,x⟩ ⟨w,y⟩ ⟨u,h,k,e⟩
    exact (r.compat h x).symm.trans ((congrArg (r.pos u) e).trans (r.compat k y)))

theorem put (v : V) (i) : r.toLabels (P.put v i) = r.pos v i := rfl

theorem bijective : Bijective r.toLabels := by
  constructor
  · intro a b h
    obtain ⟨v,i,rfl⟩ := P.system.covered a
    obtain ⟨w,l,rfl⟩ := P.system.covered b
    let f : v ≤ v ⊔ w := le_sup_left
    let g : w ≤ v ⊔ w := le_sup_right
    exact (P.system.incl_eq_iff f g _ _).mpr ((r.pos _).injective
      ((r.compat f i).trans (h.trans (r.compat g l).symm)))
  · intro a
    obtain ⟨w,hw⟩ := X.cover a
    obtain ⟨v,rfl⟩ := j.surjective w
    have eq := r.names v (P.d v).val.root
    rw [P.root] at eq
    rw [← eq] at hw
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hw
    exact ⟨P.put v i,hi⟩

def equiv : P.Y ≃ A := Equiv.ofBijective r.toLabels r.bijective

theorem lists (v : V) : (P.names v).map r.equiv = X.labels (j v) := by
  rw [Principal.names,List.map_map]
  have eq := r.names v (P.d v).val.root
  rw [P.root] at eq
  exact eq

private theorem tuple [Nonempty V] {n : ℕ} (P : Principal c V) (t : Fin n → P.Y) :
    ∃ (v : V) (z : Fin n → Fin (P.d v).val.m), t = P.put v ∘ z := by
  choose f hf using fun i => P.system.covered (t i)
  obtain ⟨v,hv⟩ := (Set.finite_range f).bddAbove
  choose z hz using fun i => P.system.labels_mono (hv (Set.mem_range_self i)) (hf i)
  exact ⟨v,z,funext fun i => (hz i).symm⟩

theorem base [Nonempty V] : Preserves P.M M r.equiv := by
  intro n s t
  obtain ⟨v,z,rfl⟩ := tuple P t
  have eq : pull P.M (P.put v) = pull M (r.pos v) :=
    congrArg Prod.fst ((P.atoms v).symm.trans (r.atoms v))
  exact iff_of_eq (congrArg (fun U => U n s z) eq)

theorem extra [Nonempty V] : Preserves P.E E r.equiv := by
  intro n s t
  obtain ⟨v,z,rfl⟩ := tuple P t
  have eq : pull P.E (P.put v) = pull E (r.pos v) :=
    congrArg Prod.snd ((P.atoms v).symm.trans (r.atoms v))
  exact iff_of_eq (congrArg (fun U => U n s z) eq)

end Reading

/-- Every principal symbol of P occurs on the corresponding tuple
of vertices of the original representation. -/
theorem of_placed [Nonempty V] {x : models σ} {Z : Chart W ℕ}
    (h : ∀ v, Placed Z x (P.d v).val (j ∘ P.vertex v)) :
    ∃ e : P.Y ≃ ℕ, Preserves P.M (read x.val) e ∧
      Preserves P.E (expand σ (read x.val)) e ∧
      ∀ v, (P.names v).map e = Z.labels (j v) := by
  choose w p hp using fun v => (show ∃ w, ∃ q : Presents (P.d v).val x (Admission.view Z w),
    ∀ i, q.vertex i = j (P.vertex v i) from h v)
  let r : P.Reading Z (read x.val) (expand σ (read x.val)) j := {
    pos := fun v => (p v).label
    names := fun v i => ((p v).lists i).trans (congrArg Z.labels (hp v i))
    atoms := fun v => (p v).atoms }
  exact ⟨r.equiv,r.base,r.extra,r.lists⟩

theorem of_numbered [Nonempty V] {x : models σ} {Z : Chart W ℕ}
    (C : Coding c)
    (h : ∀ v, C.Holds Z x (C.code (P.d v)) (j ∘ P.vertex v)) :
    ∃ e : P.Y ≃ ℕ, Preserves P.M (read x.val) e := by
  obtain ⟨e,he,_⟩ := of_placed (P := P) (Z := Z) (x := x) (j := j)
    (fun v => (C.holds_code _ _).mp (h v))
  exact ⟨e,he⟩

/-- Every principal diagram is carried into the corresponding ideal via
the prescribed map of vertices. -/
def Carries (P : Principal c V) (Q : Principal c W) (j : V ≃ W) : Prop :=
  ∀ v, ∃ f : Restriction (P.d v).val (Q.d (j v)).val,
    ∀ i, Q.vertex (j v) (f.vertex i) = j (P.vertex v i)

theorem Carries.order (h : P.Carries Q j) (u v) : u ≤ v ↔ j u ≤ j v := by
  obtain ⟨f,hf⟩ := h v
  constructor
  · intro hu
    obtain ⟨i,rfl⟩ := (P.vertices v u).mp hu
    exact (Q.vertices _ _).mpr ⟨_,hf i⟩
  · intro hu
    obtain ⟨i,hi⟩ := (Q.vertices _ _).mp hu
    have htop : (Q.d (j v)).val.r i (f.vertex (P.d v).val.root) := by
      apply (Q.order _ _ _).mpr
      rw [hi,hf,P.root]
      exact hu
    obtain ⟨l,rfl⟩ := (f.down _).mp htop
    exact (P.vertices _ _).mpr ⟨l,j.injective ((hf _).symm.trans hi)⟩

theorem Carries.iso [Nonempty V] (h : P.Carries Q j) : ∃ e : P.Iso Q, e.vertex = j := by
  have hj := h.order
  choose f hf using h
  let r : P.Reading Q.original Q.M Q.E j := {
    pos := fun v => (f v).label.trans (Q.put (j v))
    names := by
      intro v i
      change ((P.d v).val.l i).map (Q.put (j v) ∘ (f v).label) = Q.names (j (P.vertex v i))
      rw [← List.map_map,(f v).lists,Q.lists,hf]
    atoms := by
      intro v
      rw [(f v).atoms,Q.atoms]
      rfl }
  exact ⟨⟨j,r.equiv,hj,r.lists,r.base,r.extra⟩,rfl⟩

theorem Iso.carries (e : P.Iso Q) : P.Carries Q e.vertex := by
  intro v
  have ev (i) : ∃ k, Q.vertex (e.vertex v) k = e.vertex (P.vertex v i) :=
    (Q.vertices _ _).mp ((e.order _ _).mp ((P.vertices _ _).mpr ⟨i,rfl⟩))
  have el (i) : ∃ k, Q.put (e.vertex v) k = e.label (P.put v i) := by
    apply (Q.in_names _ _).mp
    rw [← e.names]
    exact List.mem_map.mpr ⟨_,(P.in_names _ _).mpr ⟨i,rfl⟩,rfl⟩
  choose f hf using ev
  choose g hg using el
  let F : Fin (P.d v).val.n ↪ Fin (Q.d (e.vertex v)).val.n :=
    ⟨f,fun i j eq => (P.vertex v).injective (e.vertex.injective
      ((hf i).symm.trans ((congrArg (Q.vertex _) eq).trans (hf j))))⟩
  let G : Fin (P.d v).val.m ↪ Fin (Q.d (e.vertex v)).val.m :=
    ⟨g,fun i j eq => (P.put v).injective (e.label.injective
      ((hg i).symm.trans ((congrArg (Q.put _) eq).trans (hg j))))⟩
  have geq : Q.put (e.vertex v) ∘ G = e.label ∘ P.put v := funext hg
  refine ⟨⟨F,G,?_,?_,?_,?_⟩,hf⟩
  · intro k
    have top : F (P.d v).val.root = (Q.d (e.vertex v)).val.root :=
      (Q.vertex _).injective ((hf _).trans
        ((congrArg e.vertex (P.root _)).trans (Q.root _).symm))
    rw [top]
    refine ⟨fun _ => ?_,fun _ => (Q.d _).property.laws.1 k⟩
    obtain ⟨u,hu⟩ := e.vertex.surjective (Q.vertex (e.vertex v) k)
    have huv : u ≤ v := (e.order _ _).mpr ((Q.vertices _ _).mpr ⟨k,hu.symm⟩)
    obtain ⟨i,rfl⟩ := (P.vertices _ _).mp huv
    exact ⟨i,(Q.vertex _).injective ((hf _).trans hu)⟩
  · intro i l
    exact (P.order _ _ _).trans ((e.order _ _).trans
      (((iff_of_eq (congrArg₂ (fun a b : W => a ≤ b) (hf i) (hf l))).symm).trans
        (Q.order _ _ _).symm))
  · intro i
    apply List.map_injective_iff.mpr (Q.put (e.vertex v)).injective
    rw [List.map_map,geq,← List.map_map,P.lists,e.names,Q.lists]
    exact congrArg Q.names (hf i).symm
  · rw [P.atoms,Q.atoms]
    change (pull P.M (P.put v),pull P.E (P.put v)) =
      (pull Q.M (Q.put (e.vertex v) ∘ G),pull Q.E (Q.put (e.vertex v) ∘ G))
    rw [geq]
    apply Prod.ext
    · funext n s t
      exact propext (e.base n s (P.put v ∘ t))
    · funext n s t
      exact propext (e.extra n s (P.put v ∘ t))

theorem carries_iff [Nonempty V] :
    P.Carries Q j ↔ ∃ e : P.Iso Q, e.vertex = j := by
  refine ⟨Carries.iso,?_⟩
  rintro ⟨e,rfl⟩
  exact e.carries

end
end Transfer.DiagramTypes.Principal

#print axioms Transfer.DiagramTypes.Principal.of_numbered
#print axioms Transfer.DiagramTypes.Principal.carries_iff
