/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Readout
import Transfer.Sorted
import Transfer.Conclusion

/-!
# Assembling the sorted and measurable arguments (§7)

The sorts are named by unary predicates. Membership of the unused set is
read directly from the challenge's relation table. One countable index for
exceptional sorted isomorphism types suffices, regardless of how many
presentations each of these types has.
-/

open FirstOrder VaughtChallenge Set
open scoped Classical

namespace Transfer.Sorted.Signature

open Readout

universe u v
variable {S : Signature} {T : S.lang.Theory}

def Equivalent (S : Signature) (M N : S.Str) : Prop :=
  ∃ f : S.Fibres M N (fun _ => True), ∀ {n} (r : S.symbol n),
    Respects f r (fun _ => trivial)

theorem typed (ht : S.axioms ⊆ T) (M : NatModel T) : S.Typed M.val := by
  let : S.lang.Structure ℕ := M.val
  exact (S.typed_iff M.val).mp ⟨fun φ h => M.property.realize_of_mem φ (ht h)⟩

def tags {S : Signature} (a : ℕ → S.Idx) (t : Tables S.lang) (i j : ℕ) : Prop :=
  t.2 ⟨1,.inl ⟨a i,rfl⟩,fun _ => j⟩ = true

theorem tags_measurable (a : ℕ → S.Idx) (i j : ℕ) :
    Measurable (fun t => tags a t i j) :=
  ((measurable_pi_apply (⟨1,.inl ⟨a i,rfl⟩,fun _ => j⟩ : Coordinates S.lang.Relations)).comp
    (measurable_snd : Measurable (fun t : Tables S.lang => t.2))).eq measurable_const

theorem at_model (a : ℕ → S.Idx) (M : NatModel T) (i j : ℕ) :
    tags a (tables M) i j ↔ S.member M.val (a i) j := by
  simp [tags,tables,member]

abbrev rest (M : NatModel T) : Set ℕ := {x | ¬ ∃ i, True ∧ S.member M.val i x}

theorem unused {a : ℕ → S.Idx} (ha : Function.Surjective a) (M : NatModel T) :
    Unused.remainder (tags a) (tables M) = rest M := by
  ext x
  change (∀ i, ¬tags a (tables M) i x) ↔ ¬ ∃ i, True ∧ S.member M.val i x
  simp only [at_model,true_and,not_exists]
  exact ⟨fun h i => by obtain ⟨j,rfl⟩ := ha i; exact h j, fun h j => h (a j)⟩

theorem iso {a : ℕ → S.Idx} (ha : Function.Surjective a) (ht : S.axioms ⊆ T)
    (M N : NatModel T) :
    Isomorphic M N ↔
      Nonempty (Unused.remainder (tags a) (tables M) ≃ Unused.remainder (tags a) (tables N)) ∧
      S.Equivalent M.val N.val := by
  rw [unused ha,unused ha]
  exact iso_iff (typed ht M) (typed ht N)

/-- The extra coordinate is just the size of the complement of all sorts. -/
theorem exceptional (ht : S.axioms ⊆ T) (E : Set (NatModel T)) (idx : E → ℕ)
    (same : ∀ x y : E, idx x = idx y → S.Equivalent x.val.val y.val.val) :
    (cls '' E).Countable := by
  let siz := fun x : E => (Unused.exists_size (rest x.val)).choose
  have spec (x : E) : Unused.size (rest x.val) (siz x) :=
    (Unused.exists_size (rest x.val)).choose_spec
  let index := fun x : E => (idx x,siz x)
  let f := fun i : Set.range index => cls i.property.choose.val
  apply (Set.countable_range f).mono
  rintro _ ⟨x,hx,rfl⟩
  let i : Set.range index := ⟨index ⟨x,hx⟩,mem_range_self _⟩
  let y := i.property.choose
  have eq : index y = index ⟨x,hx⟩ := i.property.choose_spec
  have u : Unused.size (rest y.val) (siz ⟨x,hx⟩) :=
    (show siz y = siz ⟨x,hx⟩ from congrArg Prod.snd eq) ▸ spec y
  exact ⟨i,cls_eq.mpr ((iso_iff (typed ht y.val) (typed ht x)).mpr
    ⟨Unused.equipotent u (spec ⟨x,hx⟩),same y ⟨x,hx⟩ (congrArg Prod.fst eq)⟩)⟩

variable {R : ℕ → Type v} {σ : Normal.Formula R 0} {X : Type u} [MeasurableSpace X]
  {D : Occurrences X} {B : Blocks D}

/-- The exceptional class is defined on sorted models before the extra
coordinate for the unused points has been added. -/
def exceptionalSet (T : S.lang.Theory) (L : Labels B R)
    (input : X → Tables S.lang) (σ : Normal.Formula R 0) : Set (NatModel T) :=
  {M | ¬ ∃ x, L.original input x = tables M ∧ L.code x ∈ Relational.models σ}

def Clean (M : NatModel T) := ∀ x, ∃ i, S.member M.val i x

theorem clean_iff (M : NatModel T) : Clean M ↔ rest M = ∅ := by
  simp [Clean,rest,Set.eq_empty_iff_forall_notMem]

/-- Classification data used only on the sorted carriers. The complement
is unrestricted. No Borel choice of representatives of isomorphism
classes is required. -/
structure Classification (T : S.lang.Theory) (L : Labels B R)
    (input : X → Tables S.lang) (σ : Normal.Formula R 0) where
  typing : S.axioms ⊆ T
  embedding : MeasurableEmbedding input
  segments : ∀ M N : NatModel T, ∀ k, S.Prefix M.val N.val k
  index : exceptionalSet T L input σ → ℕ
  classify : ∀ x y, index x = index y → S.Equivalent x.val.val y.val.val
  lift : ∀ (M N : NatModel T) (x y : L.positions.Domain),
    L.original input x = tables M → L.original input y = tables N →
    ∀ hx hy, (Relational.iso σ).r ⟨L.code x,hx⟩ ⟨L.code y,hy⟩ → S.Equivalent M.val N.val
  respect : ∀ (M N : NatModel T) (x y : L.positions.Domain),
    L.original input x = tables M → L.original input y = tables N →
    Clean M → Clean N →
    ∀ hx hy, S.Equivalent M.val N.val → (Relational.iso σ).r ⟨L.code x,hx⟩ ⟨L.code y,hy⟩
  onto : ∀ a : Relational.models σ, ∃ (M : NatModel T) (x : L.positions.Domain),
    L.original input x = tables M ∧ Clean M ∧
    ∃ hx, (Relational.iso σ).r ⟨L.code x,hx⟩ a

variable {L : Labels B R} {input : X → Tables S.lang}
  [Countable S.Idx] [∀ n, Countable (S.symbol n)]

theorem Classification.presentation (c : Classification T L input σ) (hu : S.Unbounded) :
    Nonempty (Presentation (Relational.models σ) (Relational.iso σ)) := by
  obtain ⟨i,_⟩ := hu 0
  have : Nonempty S.Idx := ⟨i⟩
  obtain ⟨a,ha⟩ := exists_surjective_nat S.Idx
  refine ⟨⟨S.lang,S.countable,T,S.level,?_,?_⟩⟩
  · intro M N k
    exact match_of_prefix hu (typed c.typing M) (typed c.typing N) k (c.segments M N k)
  · refine L.decoding σ T input (tags a) c.embedding (tags_measurable a)
      (exceptional c.typing _ c.index c.classify) ?_ ?_ ?_
    · intro M N x y hx hy eq h1 h2 e
      exact (iso ha c.typing M N).mpr ⟨eq,c.lift M N x y hx hy h1 h2 e⟩
    · intro M N x y hx hy em en h1 h2 e
      rw [unused ha] at em en
      exact c.respect M N x y hx hy ((clean_iff _).mpr em) ((clean_iff _).mpr en)
        h1 h2 ((iso ha c.typing M N).mp e).2
    · intro u
      obtain ⟨M,x,hx,em,h1,h2⟩ := c.onto u
      exact ⟨M,x,hx,(unused ha M).trans ((clean_iff _).mp em),h1,h2⟩

end Transfer.Sorted.Signature

#print axioms Transfer.Sorted.Signature.Classification.presentation
