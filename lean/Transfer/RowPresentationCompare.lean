/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowPresentationIso

/-!
# Comparison in the other direction

A sorted equivalence also gives a base equivalence with exactly the
additional structure required in the finite and infinite row proofs.
Together with lifting this identifies the exceptional types of actual
presentations, even when the underlying point sorts differ.
-/

namespace Transfer.Rows
open Concrete

variable {B D G : Base}

namespace Representatives
variable {R : Representatives B} {S : Representatives D} {T : Representatives G}
  {e : B.Iso D} {d : D.Iso G}

theorem identity (R : Representatives B) : R.Lifts R (Base.Iso.refl B) := by
  refine ⟨fun _ => Equiv.refl _,fun _ => ?_⟩
  exact ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩

theorem Lifts.symm (h : R.Lifts S e) : S.Lifts R e.symm := by
  obtain ⟨f,hf⟩ := h
  have back {X : Type} (n) (v : X → S.R n) : f n ∘ ((f n).symm ∘ v) = v :=
    funext fun _ => Equiv.apply_symm_apply _ _
  refine ⟨fun n => (f n).symm,fun m => ?_⟩
  constructor
  · intro n hn a
    apply (e.labels (n+1)).injective
    change e.labels (n+1) ((e.labels (n+1)).symm _) =
      e.labels (n+1) (R.owner n ((f n).symm a))
    rw [Equiv.apply_symm_apply]
    have z : e.labels (n+1) (R.owner n ((f n).symm a)) =
        S.owner n (f n ((f n).symm a)) := (hf m).owner n hn _
    rw [Equiv.apply_symm_apply] at z
    exact z.symm
  · intro n hn k r v
    have z : R.count n k r ((f n).symm ∘ v) ↔ S.count n k r (f n ∘ ((f n).symm ∘ v)) :=
      (hf m).count n hn _ _ _
    rw [back] at z
    exact z.symm
  · intro n hn k r v
    have z : R.block n k r ((f n).symm ∘ v) ↔ S.block n k r (f n ∘ ((f n).symm ∘ v)) :=
      (hf m).block n hn _ _ _
    rw [back] at z
    exact z.symm
  · intro n hn k v t
    have z : R.deadline n k ((f n).symm ∘ v) (e.order.symm t) ↔
        S.deadline n k (f n ∘ ((f n).symm ∘ v)) (e.order (e.order.symm t)) :=
      (hf m).deadline n hn _ _ _
    rw [back,OrderIso.apply_symm_apply] at z
    exact z.symm
  · intro n hn u a b
    have z : R.edge n ((e.labels _).symm u) ((f _).symm a) ((f _).symm b) ↔
        S.edge n (e.labels _ ((e.labels _).symm u)) (f _ ((f _).symm a)) (f _ ((f _).symm b)) :=
      (hf m).edge n hn _ _ _
    simp only [Equiv.apply_symm_apply] at z
    exact z.symm

theorem Lifts.trans (h : R.Lifts S e) (k : S.Lifts T d) : R.Lifts T (e.trans d) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨fun n => (f n).trans (g n),fun m => ?_⟩
  exact ⟨fun n hn a => (congrArg (d.labels (n+1)) ((hf m).owner n hn a)).trans
    ((hg m).owner n hn _),fun n hn i j v =>
    ((hf m).count n hn i j v).trans ((hg m).count n hn i j _),
    fun n hn i j v => ((hf m).block n hn i j v).trans ((hg m).block n hn i j _),
    fun n hn i v t => ((hf m).deadline n hn i v t).trans ((hg m).deadline n hn i _ _),
    fun n hn u a b => ((hf m).edge n hn u a b).trans ((hg m).edge n hn _ _ _)⟩

end Representatives

namespace Presentation

variable {P : Presentation B} {Q : Presentation D} {M N : Model}

def Corresponds (P : Presentation B) (Q : Presentation D) :=
  ∃ e : B.Iso D, P.reps.Lifts Q.reps e ∧ P.row.Lifts Q.row e

theorem compare (F : ∀ s, P.carrier s ≃ Q.carrier s)
    (maps : ∀ (s : Symbol) (z : P.Tuple s),
      P.table s z ↔ Q.table s (fun j => F _ (z j))) : P.Corresponds Q := by
  let o : B.I ≃ D.I := F .value
  have lt (a b : B.I) : a < b ↔ o a < o b :=
    maps .lt (P.pair Symbol.lt.sorts a b)
  let order : B.I ≃o D.I := ⟨o,fun {a b} => by
    rw [← not_lt,← not_lt,lt]⟩
  let labels : ∀ n, B.X n ≃ D.X n := fun n => F (.node n)
  have cuts (n) : order (B.t n) = D.t n :=
    (maps (.threshold n) (fun _ => B.t n)).mp rfl
  have par (n) (x : B.X (n+1)) :
      labels n (B.parent n x) = D.parent n (labels (n+1) x) :=
    ((maps (.parent n) (P.pair (Symbol.parent n).sorts x (B.parent n x))).mp rfl).symm
  let e : B.Iso D := ⟨order,cuts,labels,par⟩
  let f : ∀ n, P.reps.R n ≃ Q.reps.R n := fun n => F (.rep n)
  let g : ∀ n, P.row.A n ≃ Q.row.A n := fun n =>
    (P.point n).trans ((F (ball n)).trans (Q.point n).symm)
  have retype {a b : SortId} (h : a = b) (x : P.carrier a) :
      Q.retype h (F a x) = F b (P.retype h x) := by cases h; rfl
  refine ⟨e,⟨f,fun m => ?_⟩,g,?_⟩
  · constructor
    · intro n _ a
      exact ((maps (.owner n) (P.pair (Symbol.owner n).sorts a (P.reps.owner n a))).mp rfl).symm
    · exact fun n _ i d v => maps (.count n i d) v
    · exact fun n _ i b v => maps (.block n i b) v
    · intro n _ k v t
      let x := P.inputs n k v t
      let y : Q.Tuple (.deadline n k) := fun j => F _ (x j)
      have ax : P.args x = v := by
        funext j
        unfold args x inputs
        rw [Fin.lastCases_castSucc]
        exact P.retype_back (arg_rep n k j) (v j)
      have tx : P.time x = t := by
        unfold time x inputs
        rw [Fin.lastCases_last]
        exact P.retype_back (arg_last n k) t
      have ay : Q.args y = f n ∘ P.args x :=
        funext fun j => retype (arg_rep n k j) (x j.castSucc)
      have ty : Q.time y = order (P.time x) :=
        retype (arg_last n k) (x (Fin.last (k+1)))
      have d : P.reps.deadline n k (P.args x) (P.time x) ↔
          Q.reps.deadline n k (Q.args y) (Q.time y) := maps _ x
      rw [ay,ty,ax,tx] at d
      exact d
    · exact fun n _ u a b => maps (.edge n) (P.triple (Symbol.edge n).sorts u a b)
  · constructor
    · rintro (_|n) a b
      · rw [P.row.tower.trivial a,P.row.tower.trivial b,
          (P.row.tower.U 0).diag,(Q.row.tower.U 0).diag]
        rfl
      by_cases h : a = b
      · rw [h,(P.row.tower.U _).diag,(Q.row.tower.U _).diag]
        rfl
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp ((P.row.tower.U _).off h).ne
      rw [← ht]
      exact ((maps (.sim n) (P.triple (Symbol.sim n).sorts a b t)).mp ht.symm).symm
    · rintro (_|n) a
      · exact (D.single _).symm.trans (D.single _)
      exact ((maps (.lab n) (P.pair (Symbol.lab n).sorts a
        (P.row.tower.lab (n+1) a))).mp rfl).symm
    · rintro (_|n) a
      · exact iff_of_true (root_marked _ B.finite _) (root_marked _ D.finite _)
      exact maps (.mark n) (fun _ => a)
    · intro n a
      apply (Q.point n).injective
      have h (x) : Q.point n (g n x) = F (ball n) (P.point n x) :=
        (Q.point n).apply_symm_apply _
      rw [h]
      exact ((maps (.proj n) (P.pair (Symbol.proj n).sorts a
        (P.point n (P.row.tower.p n a)))).mp rfl).symm

theorem Encoding.equivalent_iff (p : P.Encoding M) (q : Q.Encoding N) :
    signature.Equivalent M N ↔ P.Corresponds Q := by
  constructor
  · rintro ⟨g,rel⟩
    let F (s : SortId) := (p.atSort s).trans ((g s trivial).trans (q.atSort s).symm)
    apply compare F
    intro s z
    let x := fun j => p.atSort (s.sorts j) (z j)
    have eq : (fun j => (g _ trivial (x j)).val) =
        fun j => (q.atSort _ (F (s.sorts j) (z j))).val := by
      funext j
      exact congrArg Subtype.val ((q.atSort _).apply_symm_apply (g _ trivial (x j))).symm
    have h := rel ⟨s,rfl⟩ x
    exact (p.graph s z).symm.trans (h.trans
      ((Iff.of_eq (congrArg (atom N s) eq)).trans (q.graph s _)))
  · rintro ⟨e,h,k⟩
    exact p.equivalent q h k


universe u
variable {ι : Type u} {C : ι → Base}

/-- This is the precise global extension hypothesis needed from the
back-and-forth on the base. Each prescribed identification of the
orders carrying the constants can be extended. -/
def Extends (p : ∀ i, Presentation (C i)) : Prop :=
  ∀ i j (o : (C i).I ≃o (C j).I), (∀ n, o ((C i).t n) = (C j).t n) →
    ∃ e, (p i).reps.Lifts (p j).reps e ∧ e.order = o

def family (p : ∀ i, Presentation (C i)) (h : Extends p) : Family ι where
  B := C
  M i := (p i).row
  allowed i j := (p i).reps.Lifts (p j).reps
  identity i := (p i).reps.identity
  inverse := Representatives.Lifts.symm
  compose := Representatives.Lifts.trans
  extend := h

theorem family_iso {models : ι → Model} {p : ∀ i, Presentation (C i)}
    (h : Extends p) (enc : ∀ i, (p i).Encoding (models i)) (i j) :
    (family p h).iso.r i j ↔ signature.Equivalent (models i) (models j) :=
  ((enc i).equivalent_iff (enc j)).symm

/-- Realization over a prescribed semantic base. The order, tree,
and representative structure are unchanged, the recovered path is the
one given, and the numbering has no unused points. -/
theorem realize (R : Representatives B) (co : Recovery.Cofinal ⊤ B.prec)
    {u} (hu : Recovery.Path B.parent u) :
    ∃ (P : Presentation B) (e : P.Numbering Empty) (h : P.row.Good), P.reps = R ∧
      P.row.path h = u ∧ signature.Typed (P.model e) ∧ Skeleton (P.model e) ∧
      RowTheory (P.model e) ∧ (∀ z, ∃ s, mem (P.model e) s z) ∧
      (P.coordinates e).Interprets P.row.tower P.row.marking := by
  obtain ⟨Q,hQ,hp⟩ := Expansion.encode_good co hu
  let P : Presentation B := ⟨R,Q⟩
  obtain ⟨e,ty,sk,valid,cl,read⟩ := P.exists_clean
  exact ⟨P,e,hQ,rfl,Q.row.path_unique co (Q.reads hQ) hp,ty,sk,valid,cl,read⟩

end Presentation
end Transfer.Rows

#print axioms Transfer.Rows.Presentation.Encoding.equivalent_iff
#print axioms Transfer.Rows.Presentation.family_iso
#print axioms Transfer.Rows.Presentation.realize


