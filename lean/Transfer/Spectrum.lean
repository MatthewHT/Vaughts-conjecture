/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Conclusion
import Transfer.Translate
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Preservation of the uncountable spectrum

A code for an ordinary isomorphism class consists of a piece number and
a decoded class. Use odd numbers for the countably many exceptions.
The zeroth piece embeds the input quotient into the output quotient.
-/
namespace Transfer
open FirstOrder VaughtChallenge Cardinal
open scoped Classical
noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X] {K : Set X} {r : Setoid K}
  {L : Language.{0,0}} {T : L.Theory}

namespace Decoding
variable (d : Decoding T K r)
include d

theorem lower : Nonempty (Quotient r ↪ IsoClasses T) := by
  choose M hm h using d.onto
  refine ⟨⟨fun q => cls (M q.out),?_⟩⟩
  intro a b hab
  have h₁ := d.respect _ _ (hm a.out) (hm b.out) (cls_eq.mp hab)
  have h₂ := r.trans (r.symm (h a.out)) (r.trans h₁ (h b.out))
  exact a.out_eq.symm.trans ((@Quotient.sound _ r _ _ h₂).trans b.out_eq)

theorem upper [Nonempty (Quotient r)] : Nonempty (IsoClasses T ↪ ℕ × Quotient r) := by
  let E := cls '' {M : NatModel T | ∀ i, tables M ∉ d.part i}
  have : Countable E := d.small.to_subtype
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat E
  let q : Quotient r := Classical.arbitrary _
  let has (x : IsoClasses T) := ∃ i, tables x.out ∈ d.part i
  have miss (x : IsoClasses T) (h : ¬ has x) : x ∈ E :=
    ⟨x.out,fun i hi => h ⟨i,hi⟩,x.out_eq⟩
  let f (x : IsoClasses T) : ℕ × Quotient r :=
    if h : has x then
      (2*h.choose,Quotient.mk r (d.read h.choose ⟨tables x.out,h.choose_spec⟩))
    else (2*j ⟨x,miss x h⟩+1,q)
  refine ⟨⟨f,?_⟩⟩
  intro a b hab
  change f a = f b at hab
  unfold f at hab
  split at hab <;> split at hab <;> simp only [Prod.mk.injEq] at hab
  · rename_i ha hb
    have key (i k) (ha : tables a.out ∈ d.part i) (hb : tables b.out ∈ d.part k)
        (eq : i = k) (v : Quotient.mk r (d.read i ⟨_,ha⟩) =
          Quotient.mk r (d.read k ⟨_,hb⟩)) : a = b := by
      subst k
      have iso := d.lift i a.out b.out ha hb (@Quotient.exact _ r _ _ v)
      exact a.out_eq.symm.trans ((cls_eq.mpr iso).trans b.out_eq)
    exact key _ _ ha.choose_spec hb.choose_spec (by omega) hab.2
  · omega
  · omega
  · exact congrArg Subtype.val (hj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.add_right_cancel hab.1)))

theorem spectrum [Infinite (Quotient r)] :
    Cardinal.lift.{u} #(IsoClasses T) = #(Quotient r) := by
  have lo := lift_mk_le'.mpr d.lower
  have hi := lift_mk_le'.mpr d.upper
  have aux : #(ℕ × Quotient r) = #(Quotient r) := by
    rw [mk_prod,mk_nat,lift_aleph0,lift_id'.{0,u},aleph0_mul_mk_eq]
  rw [aux,lift_id'.{0,u}] at hi
  rw [lift_id'.{0,u}] at lo
  exact le_antisymm hi lo
end Decoding

theorem quot_congr {U : L.Theory}
    (h : ∀ N : L.Structure ℕ,
      @Language.Theory.Model L ℕ N T ↔ @Language.Theory.Model L ℕ N U) :
    #(IsoClasses T) = #(IsoClasses U) := by
  let e : NatModel T ≃ NatModel U := Equiv.subtypeEquivRight h
  have same {M N : NatModel T} : Isomorphic M N ↔ Isomorphic (e M) (e N) := Iff.rfl
  exact mk_congr (Quotient.congr e (fun _ _ => same))

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

/-- The cardinal statement uses a lift because the input vocabulary
can be in a higher universe than the output. -/
def CompleteSpectrum (κ : Cardinal.{u}) : Prop :=
  ∃ L : Language.{0,0}, Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
    let U := @Language.completeTheory L ℕ A
    lift.{u} #(IsoClasses U) = κ ∧ Uncountable (IsoClasses U) ∧ ¬ HasPerfectSet U

theorem CompleteSpectrum.complete {κ : Cardinal.{u}} (h : CompleteSpectrum κ) :
    CompleteCounterexample := by
  obtain ⟨L,hL,A,_,many,thin⟩ := h
  exact ⟨L,hL,A,many,thin⟩

theorem Presentation.spectrum (p : Presentation K r) (s : ThinSource K r) :
    CompleteSpectrum #(Quotient r) := by
  have := s.many
  have := p.countable
  have hu := p.decoding.many s
  obtain ⟨q⟩ := (inferInstance : Nonempty (IsoClasses p.axioms))
  let A := q.out
  let U := @Language.completeTheory p.language ℕ A.val
  have h (N : p.language.Structure ℕ) :
      @Language.Theory.Model p.language ℕ N p.axioms ↔ @Language.Theory.Model p.language ℕ N U :=
    (complete_models A (p.reducts A) N).symm
  exact ⟨p.language,p.countable,A.val,
    (congrArg (lift.{u}) (quot_congr h).symm).trans p.decoding.spectrum,
    change_axioms h hu (p.decoding.thin s)⟩

theorem spectrum_of_construction {R : ℕ → Type u} [Countable (Σ n, R n)]
    (σ : Normal.Formula R 0)
    (h : ThinSource (Relational.models σ) (Relational.iso σ))
    (build : Construction R σ) : CompleteSpectrum #(Quotient (Relational.iso σ)) := by
  have := h.many
  obtain ⟨q⟩ := (inferInstance : Nonempty (Quotient (Relational.iso σ)))
  obtain ⟨p⟩ := build (Relational.countable_induced σ h) ⟨q.out.val, q.out.property⟩
  have : PolishSpace (Relational.Code R) := Relational.polish
  have : BorelSpace (Relational.Code R) := Relational.borel
  exact p.spectrum h

universe v
open FirstOrder.Language

/-- The syntactic translation leaves the labelled model space unchanged. -/
theorem Translate.spectrum {L : Language.{v,u}} [L.IsRelational] (p : L.Sentenceω)
    {K : Set (Relational.Code L.Relations)} {r : Setoid K}
    (sat : ∀ c, c ∈ K ↔
      letI := Translate.structureOfCode L c
      Language.BoundedFormulaInf.Realize (M := ℕ) p Empty.elim Fin.elim0)
    (iso : ∀ c d : K, r.r c d ↔ Nonempty (@Language.Equiv L ℕ ℕ
      (Translate.structureOfCode L c.val) (Translate.structureOfCode L d.val))) :
    Cardinal.mk (Quotient (Relational.iso (Translate.translate p id))) =
      Cardinal.mk (Quotient r) := by
  have hK : K = Relational.models (Translate.translate p id) :=
    Set.ext fun c => (sat c).trans
      (@Translate.sentence L _ p ℕ (Translate.structureOfCode L c)).symm
  subst K
  have he : r = Relational.iso (Translate.translate p id) := Setoid.ext fun c d =>
    (iso c d).trans (@Translate.equiv_iff L _ ℕ (Translate.structureOfCode L c.val)
      ℕ (Translate.structureOfCode L d.val))
  rw [he]

end
end Transfer

#print axioms Transfer.Decoding.spectrum
#print axioms Transfer.spectrum_of_construction

