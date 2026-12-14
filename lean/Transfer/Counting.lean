/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Challenge
import Transfer.Perfect
import Transfer.Source

/-!
# Counting models and excluding perfect antichains

The exceptional family is counted up to isomorphism. Its set of presentations
need not be countable. The pieces allow different sizes of the unused set
in the one-sorted presentation. Decoding need not choose representatives
invariantly.
-/

open FirstOrder VaughtChallenge Set

namespace Transfer
universe u

abbrev Tables (L : Language.{0,0}) :=
  (Coordinates L.Functions → ℕ) × (Coordinates L.Relations → Bool)

variable {L : Language.{0,0}} {T : L.Theory}

private theorem coord_countable {S : ℕ → Type} (hc : Countable (Σ n, S n)) :
    Countable (Coordinates S) := by
  have : ∀ n, Countable (S n) := fun n =>
    (show Function.Injective (fun s : S n => (⟨n,s⟩ : Σ k, S k)) from
        fun _ _ h => by cases h; rfl).countable
  unfold Coordinates
  infer_instance

private theorem bool_polish (I : Type) [Countable I] : PolishSpace (I → Bool) := by
  constructor

private theorem tables_polish [hL : Countable L.Symbols] : PolishSpace (Tables L) := by
  have : Countable (Coordinates L.Functions) :=
    coord_countable (@Function.Injective.countable _ _ hL _ Sum.inl_injective)
  have : Countable (Coordinates L.Relations) :=
    coord_countable (@Function.Injective.countable _ _ hL _ Sum.inr_injective)
  have : PolishSpace (Coordinates L.Functions → ℕ) := by infer_instance
  have : PolishSpace (Coordinates L.Relations → Bool) := bool_polish _
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (Coordinates L.Functions → ℕ)
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (Coordinates L.Relations → Bool)
  unfold Tables
  infer_instance

private theorem tables_borel [hL : Countable L.Symbols] : BorelSpace (Tables L) := by
  have : Countable (Coordinates L.Functions) :=
    coord_countable (@Function.Injective.countable _ _ hL _ Sum.inl_injective)
  have : Countable (Coordinates L.Relations) :=
    coord_countable (@Function.Injective.countable _ _ hL _ Sum.inr_injective)
  unfold Tables
  infer_instance

def cls (M : NatModel T) : IsoClasses T := Quotient.mk (isoSetoid T) M

theorem cls_eq {M N : NatModel T} : cls M = cls N ↔ Isomorphic M N :=
  ⟨@Quotient.exact _ (isoSetoid T) M N, @Quotient.sound _ (isoSetoid T) M N⟩

theorem antichain_eq {P : Set (NatModel T)}
    (hp : P.Pairwise fun M N => ¬ Isomorphic M N)
    {M N : NatModel T} (hm : M ∈ P) (hn : N ∈ P) (hi : Isomorphic M N) : M = N :=
  Classical.byContradiction fun h => hp hm hn h hi

theorem small_exceptions {P E : Set (NatModel T)}
    (hp : P.Pairwise fun M N => ¬ Isomorphic M N)
    (he : (cls '' E).Countable) : (tables '' (P ∩ E)).Countable := by
  have hinj : InjOn cls (P ∩ E) :=
    fun _ hm _ hn h => antichain_eq hp hm.1 hn.1 (cls_eq.mp h)
  exact (countable_of_injective_of_countable_image hinj
    (he.mono (image_mono inter_subset_right))).image tables

variable {X : Type u} [MeasurableSpace X] {K : Set X} {r : Setoid K}

/-- The Borel and isomorphism properties needed after the construction.
The index zero is reserved for presentations with no unused points. -/
structure Decoding (T : L.Theory) (K : Set X) (r : Setoid K) where
  part : ℕ → Set (Tables L)
  measurable : ∀ i, MeasurableSet (part i)
  read : ∀ i, part i → K
  borel : ∀ i, Measurable (fun x => (read i x).val)
  small : (cls '' {M : NatModel T | ∀ i, tables M ∉ part i}).Countable
  lift : ∀ i (M N : NatModel T) (hm : tables M ∈ part i) (hn : tables N ∈ part i),
    r.r (read i ⟨tables M,hm⟩) (read i ⟨tables N,hn⟩) → Isomorphic M N
  respect : ∀ (M N : NatModel T) (hm : tables M ∈ part 0) (hn : tables N ∈ part 0),
    Isomorphic M N → r.r (read 0 ⟨tables M,hm⟩) (read 0 ⟨tables N,hn⟩)
  onto : ∀ x : K, ∃ (M : NatModel T) (hm : tables M ∈ part 0),
    r.r (read 0 ⟨tables M,hm⟩) x

variable [TopologicalSpace X]

theorem Decoding.many (d : Decoding T K r) (s : ThinSource K r) :
    Uncountable (IsoClasses T) := by
  have := s.many
  choose M hm h using d.onto
  let f : Quotient r → IsoClasses T := fun q => cls (M q.out)
  have hi : Function.Injective f := by
    intro a b hab
    have h₁ := d.respect _ _ (hm a.out) (hm b.out) (cls_eq.mp hab)
    have h₂ := r.trans (r.symm (h a.out)) (r.trans h₁ (h b.out))
    exact a.out_eq.symm.trans ((@Quotient.sound _ r _ _ h₂).trans b.out_eq)
  exact hi.uncountable


/-- Decode an antichain on one fixed piece. Its image is an antichain
even if the original codes were chosen with arbitrary enumerations. -/
theorem Decoding.thin [Countable L.Symbols] [PolishSpace X] [BorelSpace X]
    (d : Decoding T K r) (s : ThinSource K r) : ¬ HasPerfectSet T := by
  have : PolishSpace (Tables L) := tables_polish
  have : BorelSpace (Tables L) := tables_borel
  rintro ⟨P, hne, hp, ha⟩
  let E := {M : NatModel T | ∀ i, tables M ∉ d.part i}
  have hc : tables '' P ⊆ tables '' (P ∩ E) ∪ ⋃ i, d.part i := by
    rintro _ ⟨M, hm, rfl⟩
    by_cases h : ∃ i, tables M ∈ d.part i
    · exact Or.inr (mem_iUnion.mpr h)
    · exact Or.inl ⟨M, ⟨hm, not_exists.mp h⟩, rfl⟩
  obtain ⟨i, hm, hu⟩ := uncountable_piece hp (hne.image tables)
    (small_exceptions ha d.small) d.part d.measurable hc
  let A := (tables '' P) ∩ d.part i
  let g : A → d.part i := fun z => ⟨z.val, z.property.2⟩
  let f : A → K := fun z => d.read i (g z)
  have hf : Measurable (fun z => (f z).val) :=
    (d.borel i).comp measurable_subtype_coe.subtype_mk
  have inj : ∀ z w : A, r.r (f z) (f w) → z = w := by
    rintro ⟨z, ⟨⟨M,hM,rfl⟩,hz⟩⟩ ⟨w, ⟨⟨N,hN,rfl⟩,hw⟩⟩ hr
    apply Subtype.ext
    exact congrArg tables (antichain_eq ha hM hN (d.lift i M N hz hw hr))
  have hi : Function.Injective (fun z => (f z).val) := by
    intro z w h
    apply inj
    rw [show f z = f w from Subtype.ext h]

  obtain ⟨Q, hQ, ne, pq⟩ := perfect_image hm hu _ hf hi
  apply s.thin
  refine ⟨Q, ?_, ne, pq, ?_⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := hQ hx
    exact (f z).property
  · intro x y hx hy hxy
    obtain ⟨z,hz⟩ := hQ hx
    obtain ⟨w,hw⟩ := hQ hy
    have ex : f z = x := Subtype.ext hz
    have ey : f w = y := Subtype.ext hw
    rw [← ex, ← ey] at hxy ⊢
    exact congrArg f (inj z w hxy)

end Transfer
