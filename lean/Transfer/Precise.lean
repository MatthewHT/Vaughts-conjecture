/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.SortedTransfer

/-!
# Simultaneous conclusions for the same theory

The first-order schemes and the complete theory of the chosen model
have exactly the same models on ℕ. The sorted part consists of the
models in which the named sorts exhaust the universe. On this part
we retain the actual Borel map inducing the bijection of quotients.
-/

open FirstOrder VaughtChallenge Set
open scoped Classical

namespace Transfer.Sorted.Signature

open Readout

universe u v
variable {S : Signature} {T : S.lang.Theory}

variable {R : ℕ → Type v} {σ : Normal.Formula R 0} {X : Type u} [MeasurableSpace X]
  {D : Occurrences X} {B : Blocks D}

variable {L : Labels B R} {input : X → Tables S.lang}
  [Countable S.Idx] [∀ n, Countable (S.symbol n)]

theorem Classification.has_decoding (c : Classification T L input σ) (hu : S.Unbounded) :
    Nonempty (Decoding T (Relational.models σ) (Relational.iso σ)) := by
  obtain ⟨i,_⟩ := hu 0
  have : Nonempty S.Idx := ⟨i⟩
  obtain ⟨a,ha⟩ := exists_surjective_nat S.Idx
  refine ⟨L.decoding σ T input (tags a) c.embedding (tags_measurable a)
    (exceptional c.typing _ c.index c.classify) ?_ ?_ ?_⟩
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


namespace Transfer

universe u

theorem quot_bijection {X Y : Type*} (r : Setoid X) (s : Setoid Y)
    (f : X → Y) (respect : ∀ x y, r.r x y ↔ s.r (f x) (f y))
    (onto : ∀ y, ∃ x, s.r (f x) y) :
    ∃ e : Quotient r ≃ Quotient s, ∀ x, e (Quotient.mk r x) = Quotient.mk s (f x) := by
  let g : Quotient r → Quotient s :=
    Quotient.lift (fun x => Quotient.mk s (f x))
      (fun x y h => Quotient.sound ((respect x y).mp h))
  have inj : Function.Injective g := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((respect x y).mpr (@Quotient.exact _ s _ _ h))
  have sur : Function.Surjective g := by
    intro a
    refine Quotient.inductionOn a ?_
    intro y
    obtain ⟨x,hx⟩ := onto y
    exact ⟨Quotient.mk r x,Quotient.sound hx⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,fun _ => rfl⟩

open Concrete Sorted.Signature ModelBorel

def classesOn {T : Concrete.L.Theory} (D : Set (NatModel T)) : Setoid D where
  r x y := Isomorphic x.val y.val
  iseqv := ⟨fun _ => cls_eq.mp rfl,
    fun {_ _} h => cls_eq.mp (cls_eq.mpr h).symm,
    fun {_ _ _} h k => cls_eq.mp ((cls_eq.mpr h).trans (cls_eq.mpr k))⟩

theorem clean_invariant {T : Concrete.L.Theory} (ht : signature.axioms ⊆ T)
    (M N : NatModel T) (h : Isomorphic M N) : Clean M ↔ Clean N := by
  have go (M N : NatModel T) (he : Isomorphic M N) (hm : Clean M) : Clean N := by
    obtain ⟨e⟩ : Nonempty (↥(rest M) ≃ ↥(rest N)) :=
      ((iso_iff (typed ht M) (typed ht N)).mp he).1
    intro x
    by_contra bad
    have hx : x ∈ rest N := fun ⟨i,_,hi⟩ => bad ⟨i,hi⟩
    let y := e.symm ⟨x,hx⟩
    obtain ⟨i,hi⟩ := hm y.val
    exact y.property ⟨i,trivial,hi⟩
  exact ⟨go M N h,go N M (cls_eq.mp (cls_eq.mpr h).symm)⟩

/-- `T` is an axiomatization. Its model class on ℕ agrees with the
complete theory of `A`. The set `D` is the domain of the sorted decoding. -/
def Precise {Y : Type u} [MeasurableSpace Y] (s : Setoid Y) : Prop :=
  Countable Concrete.L.Symbols ∧
  ∃ (T : Concrete.L.Theory) (A : NatModel T),
    let U := @Language.completeTheory Concrete.L ℕ A.val
    (∀ N : Concrete.L.Structure ℕ,
      @Language.Theory.Model Concrete.L ℕ N T ↔ @Language.Theory.Model Concrete.L ℕ N U) ∧
    Uncountable (IsoClasses U) ∧ ¬ HasPerfectSet U ∧
    Cardinal.lift.{u} (Cardinal.mk (IsoClasses U)) = Cardinal.mk (Quotient s) ∧
    ∃ D : Set (NatModel T),
      MeasurableSet D ∧ MeasurableSet (tables '' D) ∧
      D ⊆ {M | Clean M} ∧
      (∀ M N : NatModel T, Isomorphic M N → (M ∈ D ↔ N ∈ D)) ∧
      MeasurableSet (tables '' ({M : NatModel T | Clean M} \ D)) ∧
      (∀ M N : NatModel T, Isomorphic M N → (Clean M ↔ Clean N)) ∧
      (cls '' ({M : NatModel T | Clean M} \ D)).Countable ∧
      ∃ f : D → Y, Measurable f ∧
        (∀ x y : D, Isomorphic x.val y.val ↔ s.r (f x) (f y)) ∧
        (∀ a, ∃ x, s.r (f x) a) ∧
        ∃ e : Quotient (classesOn D) ≃ Quotient s,
          ∀ x : D, e (Quotient.mk _ x) = Quotient.mk s (f x)

namespace Concrete.Readout
open Normal DiagramTypes

set_option maxHeartbeats 1600000
theorem precise_of_graph {R : ℕ → Type u} [Countable (Σ n, R n)]
    {σ : Formula R 0} (h : ThinSource (Relational.models σ) (Relational.iso σ))
    {Y : Type u} [MeasurableSpace Y] (s : Setoid Y)
    (g : Relational.models σ → Y) (mg : Measurable g)
    (rg : ∀ x y, (Relational.iso σ).r x y ↔ s.r (g x) (g y))
    (sg : ∀ y, ∃ x, s.r (g x) y) : Precise s := by
  have := h.many
  obtain ⟨q⟩ := (inferInstance : Nonempty (Quotient (Relational.iso σ)))
  obtain ⟨c⟩ := codes_exist σ
  obtain ⟨K⟩ := catalogue_of_thin c h q.out
  let C := K.coding
  let T := C.menu.theory
  obtain ⟨a⟩ := (actualFamily C (lifts C) (retains C)).pathTheory.conditions
  obtain ⟨d⟩ := a.assemble
  obtain ⟨b⟩ := d.classification.has_decoding unbounded
  have : Countable L.Symbols := signature.countable
  have : PolishSpace (Relational.Code R) := Relational.polish
  have : BorelSpace (Relational.Code R) := Relational.borel
  have hu : Uncountable (IsoClasses T) := b.many h
  obtain ⟨z⟩ := (inferInstance : Nonempty (IsoClasses T))
  let A := z.out
  let U := @Language.completeTheory L ℕ A.val
  have eq (N : L.Structure ℕ) :
      @Language.Theory.Model L ℕ N T ↔ @Language.Theory.Model L ℕ N U :=
    (C.menu.complete_models A N).symm
  obtain ⟨many,thin⟩ := change_axioms eq hu (b.thin h)
  obtain ⟨j,_⟩ := quot_bijection (Relational.iso σ) s g rg sg
  have size := (congrArg (Cardinal.lift.{u}) (quot_congr eq).symm).trans
    (b.spectrum.trans (Cardinal.mk_congr j))
  obtain ⟨m,mt,cl,iv,ct,f,mf,rf,sf,_⟩ := sorted_transfer C
  let D := sortedDomain C T
  have r (x y : D) : Isomorphic x.val y.val ↔ s.r (g (f x)) (g (f y)) :=
    (rf x y).trans (rg _ _)
  have sur (y) : ∃ x : D, s.r (g (f x)) y := by
    obtain ⟨u,hu⟩ := sg y
    obtain ⟨v,hv⟩ := sf u
    exact ⟨v,s.iseqv.trans ((rg _ _).mp hv) hu⟩
  have cm : Measurable (fun M : NatModel T => Clean M) :=
    Measurable.forall fun x => Measurable.exists fun i => member_measurable i x
  exact ⟨signature.countable,T,A,eq,many,thin,size,D,m,mt,cl,iv,
    (model_embedding T).measurableSet_image.mpr (cm.setOf.diff m),clean_invariant d.typing,ct,
    g ∘ f,mg.comp mf,r,sur,quot_bijection (classesOn D) s (g ∘ f) r sur⟩

end Concrete.Readout
end Transfer
#print axioms Transfer.Concrete.Readout.precise_of_graph
