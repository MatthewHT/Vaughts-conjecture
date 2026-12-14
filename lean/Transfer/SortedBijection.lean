/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelActual

/-!
# The sorted part of the transfer theorem

Using one copy of the natural numbers for the disjoint union of the
sorts, a sorted model has no unused elements. On this Borel subspace the
domain of the decoding is invariant. Its exceptional part is countable
up to isomorphism. The Borel map on presentations induces an actual
bijection of the sets of isomorphism classes.
-/

namespace Transfer.Concrete.Readout

open VaughtChallenge DiagramTypes Normal Sorted.Signature
open Transfer.ModelBorel
open scoped Classical
noncomputable section

set_option maxHeartbeats 850000
universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ}
  (C : Coding c) (T : L.Theory)

/-- Use only models exhausted by the sorts and having a successful readout. -/
def sortedDomain : Set (NatModel T) := {M | Clean M ∧ M ∉ Exceptions C T}

theorem sorted_measurable : MeasurableSet (sortedDomain C T) := by
  have h : Measurable (fun M : NatModel T => Clean M) :=
    Measurable.forall fun x => Measurable.exists fun i => member_measurable i x
  exact h.setOf.inter (borel_exceptions C T).compl

theorem sorted_tables : MeasurableSet (tables '' sortedDomain C T) :=
  (model_embedding T).measurableSet_image.mpr (sorted_measurable C T)

def sortedIso : Setoid (sortedDomain C T) where
  r x y := Isomorphic x.val y.val
  iseqv := ⟨fun _ => cls_eq.mp rfl,
    fun {_ _} h => cls_eq.mp (cls_eq.mpr h).symm,
    fun {_ _ _} h k => cls_eq.mp ((cls_eq.mpr h).trans (cls_eq.mpr k))⟩

variable {C T}

private theorem transfer_good (H : PathTheory C T) {M N : NatModel T}
    (hm : M ∈ sortedDomain C T) (h : Isomorphic M N) :
    N ∈ sortedDomain C T := by
  have iso := (iso_iff (typed H.typing M) (typed H.typing N)).mp h
  obtain ⟨e⟩ : Nonempty (↥(rest M) ≃ ↥(rest N)) := iso.1
  have cn : Clean N := by
    intro x
    by_contra bad
    have hx : x ∈ rest N := fun ⟨i,_,hi⟩ => bad ⟨i,hi⟩
    let y := e.symm ⟨x,hx⟩
    obtain ⟨i,hi⟩ := hm.1 y.val
    exact y.property ⟨i,trivial,hi⟩
  have u : M ∈ row.good T := ((in_domain C T M).mp hm.2).choose
  have v : N ∈ row.good T := (H.semantic.good_iff _).mpr
    ((H.semantic.family.invariant ((H.semantic.equivalence M N).mpr iso.2)).mp
      ((H.semantic.good_iff _).mp u))
  let m : Input T := ⟨M,u⟩
  let n : Input T := ⟨N,v⟩
  have p := (H.semantic.match_iff m n).mpr iso.2
  obtain ⟨perm⟩ := Permutes.exists_of_match H.semantic H.typing hm.1 cn p
  let _ : Infinite (H.path m).V := ((H.path m).accepted.mp hm.2).1
  let _ : Infinite (H.path m).Y := ((H.path m).accepted.mp hm.2).2
  obtain ⟨f,_⟩ := H.reflect m n hm.1 cn p
  exact ⟨cn,(H.path n).accepted.mpr
    ⟨Infinite.of_surjective _ (perm.symm.vertices_onto H.semantic (H.path n) (H.path m)),
      Infinite.of_injective _ f.injective⟩⟩

theorem sorted_invariant (H : PathTheory C T) (M N : NatModel T) (h : Isomorphic M N) :
    M ∈ sortedDomain C T ↔ N ∈ sortedDomain C T :=
  ⟨fun hm => transfer_good H hm h,fun hn => transfer_good H hn (cls_eq.mp (cls_eq.mpr h).symm)⟩

private theorem from_sorted (x : sortedDomain C T) :
    tables x.val ∈ Set.range ((labels C T).original row.input) :=
  not_not.mp x.property.2

def sortedOutput (x : sortedDomain C T) : Output C T :=
  (output_embedding C T).equivRange.symm ⟨tables x.val,from_sorted x⟩

theorem sorted_original (x : sortedDomain C T) :
    (labels C T).original row.input (sortedOutput x) = tables x.val := by
  obtain ⟨u,hu⟩ := from_sorted x
  have eq : (⟨tables x.val,from_sorted x⟩ :
      Set.range ((labels C T).original row.input)) =
      ⟨(labels C T).original row.input u,Set.mem_range_self u⟩ := Subtype.ext hu.symm
  unfold sortedOutput
  rw [eq,MeasurableEmbedding.equivRange_symm_apply_mk]
  exact hu

theorem sortedOutput_measurable :
    Measurable (sortedOutput (C := C) (T := T)) :=
  (output_embedding C T).equivRange.symm.measurable.comp
    (Measurable.subtype_mk (h := fun x : sortedDomain C T => from_sorted x)
      ((model_embedding T).measurable.comp measurable_subtype_coe))

variable (d : DiagramData T (labels C T) row.input c)

include d in
theorem sorted_exceptions :
    (cls '' ({M : NatModel T | Clean M} \ sortedDomain C T)).Countable := by
  apply (Sorted.Signature.exceptional d.typing _ d.index d.classify).mono
  apply Set.image_mono
  exact fun _ h => by
    by_contra hn
    exact h.2 ⟨h.1,hn⟩

def sortedDecode (d : DiagramData T (labels C T) row.input c)
    (x : sortedDomain C T) : Relational.models σ :=
  (d.localData (sortedOutput x)).model

theorem sortedDecode_measurable : Measurable (sortedDecode d) :=
  Measurable.subtype_mk (h := fun x : sortedDomain C T => (d.localData (sortedOutput x)).correct.1)
    ((borel_code C T).comp sortedOutput_measurable)

theorem sortedDecode_iff (x y : sortedDomain C T) :
    Isomorphic x.val y.val ↔ (Relational.iso σ).r (sortedDecode d x) (sortedDecode d y) := by
  have hx := (d.localData (sortedOutput x)).correct.1
  have hy := (d.localData (sortedOutput y)).correct.1
  have test := iso_iff (typed d.typing x.val) (typed d.typing y.val)
  have empty : Nonempty (↥(rest x.val) ≃ ↥(rest y.val)) := by
    rw [(clean_iff _).mp x.property.1,(clean_iff _).mp y.property.1]
    exact ⟨Equiv.refl _⟩
  constructor
  · intro h
    exact d.classification.respect _ _ _ _ (sorted_original x) (sorted_original y)
      x.property.1 y.property.1 hx hy (test.mp h).2
  · intro h
    exact test.mpr ⟨empty,d.classification.lift _ _ _ _ (sorted_original x) (sorted_original y)
      hx hy h⟩

theorem sortedDecode_onto (a : Relational.models σ) :
    ∃ x, (Relational.iso σ).r (sortedDecode d x) a := by
  obtain ⟨M,u,hu,hc,ha,h⟩ := d.classification.onto a
  let x : sortedDomain C T := ⟨M,hc,fun hn => hn ⟨u,hu⟩⟩
  have eq : sortedOutput x = u :=
    (output_embedding C T).injective ((sorted_original x).trans hu.symm)
  have e : sortedDecode d x = ⟨(labels C T).code u,ha⟩ :=
    Subtype.ext (congrArg (labels C T).code eq)
  exact ⟨x,by rw [e]; exact h⟩

/-- The map on isomorphism classes is obtained from the Borel readout,
without a choice of representatives for the orbits. -/
theorem sorted_quotient :
    ∃ e : Quotient (sortedIso C T) ≃ Quotient (Relational.iso σ),
      ∀ x, e (Quotient.mk _ x) = Quotient.mk (Relational.iso σ) (sortedDecode d x) := by
  let f : Quotient (sortedIso C T) → Quotient (Relational.iso σ) :=
    Quotient.lift (fun x => Quotient.mk (Relational.iso σ) (sortedDecode d x))
      (fun x y h => Quotient.sound ((sortedDecode_iff d x y).mp h))
  have inj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((sortedDecode_iff d x y).mpr (Quotient.exact h))
  have onto : Function.Surjective f := by
    intro a
    refine Quotient.inductionOn a ?_
    intro b
    obtain ⟨x,hx⟩ := sortedDecode_onto d b
    exact ⟨Quotient.mk _ x,Quotient.sound hx⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,fun _ => rfl⟩

/-- The precise sorted conclusion of the transfer principle. Both
isomorphism invariance and countability refer to the original model
space. The countable exceptional set is a set of classes. -/
theorem sorted_bijection (C : Coding c) (hl : Lifts C) (hr : Retains C) :
    let T := C.menu.theory
    let D := sortedDomain C T
    MeasurableSet D ∧ MeasurableSet (tables '' D) ∧
    D ⊆ {M | Clean M} ∧
    (∀ M N : NatModel T, Isomorphic M N → (M ∈ D ↔ N ∈ D)) ∧
    (cls '' ({M : NatModel T | Clean M} \ D)).Countable ∧
    ∃ f : D → Relational.models σ, Measurable f ∧
      (∀ x y : D, Isomorphic x.val y.val ↔ (Relational.iso σ).r (f x) (f y)) ∧
      (∀ a, ∃ x, (Relational.iso σ).r (f x) a) ∧
      ∃ e : Quotient (sortedIso C T) ≃ Quotient (Relational.iso σ),
        ∀ x : D, e (Quotient.mk _ x) = Quotient.mk (Relational.iso σ) (f x) := by
  let H := (actualFamily C hl hr).pathTheory
  obtain ⟨a⟩ := H.conditions
  obtain ⟨d⟩ := a.assemble
  exact ⟨sorted_measurable C _,sorted_tables C _,fun _ h => h.1,
    sorted_invariant H,sorted_exceptions d,sortedDecode d,
    sortedDecode_measurable d,sortedDecode_iff d,sortedDecode_onto d,sorted_quotient d⟩

end
end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.sorted_bijection

