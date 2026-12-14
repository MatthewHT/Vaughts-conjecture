-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.G3b71da7504669
import VaughtConjecture.Scheme.Row
import AFKBatch.Gc07a484e1bf61
import VaughtConjecture.Label.Cap
import VaughtConjecture.Label.Transform
import Mathlib.Data.Finset.Max


-- VaughtConjecture.Extension.SectionTheorem
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.WitnessAlgebra
-- import VaughtConjecture.Scheme.Row

/-!
# Lawful transformations of sections, and the section theorem

Roadmap, Layer 3, 3.1 (the section theorem and the shared decoding lemma) and 3.1, row 6,
checkpoint 2.3 (lawful transformations); Layer 1 (capping a lawful section at a self-visible cap);
semantic contract, item 3.

Let `R` be semantic rows of a cell scheme `D` whose cells have grades at most `K`, and let `p` be
a lawful section.  Three operations on `p` keep it lawful, with the rows unchanged.

* **Capping** at a label `c` (`CellScheme.Rows.IsLawful.min_const`, [Kni26, Lemma 2.5.8], in
  `VaughtConjecture.Scheme.Row`): the capped section is lawful when `c` is self-visible at the
  grade of every cell whose label is at least `c`.  Below a pair:
  `CellScheme.Rows.IsLawfulBelow.min_const`.  The special case of a cap self-visible at a bound
  `K` of all grades is `CellScheme.Rows.IsLawful.min_const_of_isSelfVisible` and, at the grade of
  a pair, `CellScheme.Rows.IsLawfulBelow.min_const_of_isSelfVisible`.  Capping at a cutoff that is
  not self-visible need not keep lawfulness.
* **The section theorem** (`CellScheme.Rows.IsLawful.map_of_isShort_or`, roadmap, 3.1): for a
  witness `ν` bounded by grade `K` (a witness whose suppressor is the formal top at the grades `≤ K`
  and bottom above; the bound is on the grades, not on the values of `ν`), `ν ∘ p` is lawful
  provided every owner (a cell with its row) is **short** (every entry of its row is short at its
  grade, `Label.IsShort`) or satisfies the **mapped locality**
  `E(s) ⇒ (d ↦ min (ν (p d)) (ν (p s)))`.  Orderliness and availability pass through `ν` once;
  locality is proved owner by owner, at a short owner by `Label.TransformsTo.map_of_isShort` and at
  any other owner by the hypothesis.  Neither lawfulness of `ν ∘ p`, nor bottom reflection of `ν`,
  nor shortness of every row is assumed.  For the strongly coded decoder, which does not reflect
  bottom, the owners are treated one by one (`CellScheme.Rows.IsLawful.strongDecode_of_ownerwise`):
  new owners by the shortness of their rows, inherited owners because the decoded labels below them
  are those of a lawful section.
* **A bottom-reflecting witness** `ν` bounded by grade `K`
  (`CellScheme.Rows.IsLawful.map_of_bot_reflecting`): `ν ∘ p` is lawful when `ν` sends a label to
  bottom only if it is bottom.  This is the section theorem with every owner on the branch of
  the mapped locality, which `Label.TransformsTo.map_of_bot_reflecting` proves.

Lawfulness below a pair is lawfulness for the pulled-back rows (`Rows.isLawfulBelow_iff`), so
the last two statements apply below a pair as they stand.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.

## References

Lawful sections are [Kni26, Definition 2.5.4]; capping is [Kni26, Lemma 2.5.8]; witnesses are
[Kni26, Definition 2.3.9].
-/

universe u

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {p : ι → Label.{u}} {K : ℕ}
  {ν : Label.{u} → Label.{u}}

/-- The cells below a cell have grade at most the grade of that cell. -/
private theorem grade_le_of_mem_below (s : ι) (d : D.below (D.gradedIndex s)) :
    D.grade d ≤ D.grade s :=
  d.2.2

namespace IsLawful

/-- **The section theorem** (roadmap, Layer 3, 3.1).  Let `p` be lawful, the grades at most `K`,
and `ν` a witness bounded by grade `K`.  If every owner `s` is short (every entry of its row is
short at the grade of `s`) or satisfies the mapped locality
`E(s) ⇒ (d ↦ min (ν (p d)) (ν (p s)))`, then `ν ∘ p` is lawful.  No bottom reflection of `ν` and
no shortness of the other rows is assumed.  It proves ownerwise decoding
(`CellScheme.Rows.IsLawful.strongDecode_of_ownerwise`): the decoded section is lawful when the new
owners have short rows (a property of the construction of those rows, not of the normal form,
whose finite parts reach `K + 1`) and the decoded labels below each inherited owner are those of
a lawful section, which gives its mapped locality. -/
theorem map_of_isShort_or (hp : R.IsLawful p) (hK : ∀ d, D.grade d ≤ K)
    (hν : IsWitness (stepSuppressor K) ν)
    (howner : ∀ s, (∀ t, IsShort (D.grade s) (R.row s t)) ∨
      TransformsTo (fun d : D.below (D.gradedIndex s) ↦ D.grade d) (R.row s)
        (fun d ↦ min (ν (p d)) (ν (p s)))) :
    R.IsLawful (ν ∘ p) where
  orderly d := hν.isSelfVisible_apply (hp.orderly d) (by simp [hK d])
  locality s := (howner s).elim
    (fun hs ↦ TransformsTo.map_of_isShort (grade := fun d : D.below (D.gradedIndex s) ↦
      D.grade d) (E := R.row s) (p := fun d ↦ p d) (c := ⟨s, D.mem_below_gradedIndex s⟩)
      (grade_le_of_mem_below s) (hK s) hs (hp.orderly s) (hp.locality s) hν) id
  availability s t hst hg := by
    obtain ⟨u, hu, hle⟩ := hp.availability s t hst hg
    exact ⟨u, hu, hν.monotone hle⟩

/-- **Lawfulness through a bottom-reflecting witness.**  If the grades are at most `K` and `ν` is
a witness bounded by grade `K` that sends a label to bottom only if it is bottom, then `ν ∘ p` is
lawful: the section theorem with every owner on the branch of the mapped locality
(`Label.TransformsTo.map_of_bot_reflecting`).  It proves that the normal form of a lawful section
is lawful (`CellScheme.Rows.IsLawful.strongEncode`). -/
theorem map_of_bot_reflecting (hp : R.IsLawful p) (hK : ∀ d, D.grade d ≤ K)
    (hν : IsWitness (stepSuppressor K) ν) (hbot : ∀ x, ν x = ⊥ → x = ⊥) : R.IsLawful (ν ∘ p) :=
  hp.map_of_isShort_or hK hν fun s ↦ .inr (TransformsTo.map_of_bot_reflecting
    (grade := fun d : D.below (D.gradedIndex s) ↦ D.grade d) (E := R.row s) (p := fun d ↦ p d)
    (c := ⟨s, D.mem_below_gradedIndex s⟩) (grade_le_of_mem_below s) (hK s) (hp.orderly s)
    (hp.locality s) hν hbot)

end IsLawful

end VaughtConjecture.CellScheme.Rows

end

-- VaughtConjecture.Extension.Encoders
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Coding
-- import VaughtConjecture.Extension.CodedSection
-- import VaughtConjecture.Extension.SectionTheorem

/-!
# The strongly coded encoder and its decoder

Roadmap, Layer 3, 3.1, row 6, checkpoint 2.3 (coded encoders and decoders; the numerical decoding
identities kept apart from lawfulness and from cap preservation) and 3.1 (catalogues and
decoders); semantic contract, item 3.

The block coding `blockEncode V K` of `VaughtConjecture.Extension.CodedSection` relabels the blocks
of the labels of a finite set `V` and keeps their finite parts, so its codes lie below `ω ^ 2`
(the range normalization of [Kni26, Lemma 2.5.13]) but need not be strongly coded at `K`
(`Label.IsStronglyCoded K`: bottom or `ω · i + j` with `j ≤ K + 1`, a bound on the finite part in
addition to the bound `ω ^ 2` of coding).  The **strongly coded encoder** first gives every
ordinal whose finite part exceeds `K` a block of its own and then applies the block coding; every
code it produces is strongly coded at `K`.  This is a theorem about the codes this encoder
constructs, not a bound on the rows of arbitrary legal inputs, which are only coded.

The codes are strongly coded at `K`, not short at `K` (`Label.IsShort`): a label whose finite
part exceeds `K` is sent to finite part `K + 1` (`Label.isShort_spread`), and the code of `3` at
`K = 1` is not short at `1` (`VaughtConjecture.Extension.TransformationExamples`).  A row built
from codes need not satisfy the shortness branch of the section theorem at its grade; shortness
of a new row of full scope is a property of the construction of that row, not of the encoder.

**Spreading** (`Label.spread K`).  An ordinal `ω * b + n` (`n < ω`) goes to `ω * (ω * b) + n` if
`n ≤ K` and to `ω * (ω * b + n) + (K + 1)` otherwise: the part of each block up to `K` is kept in
one block, and each point above `K` gets a block of its own, at finite part `K + 1`.  The
**unspreading** `Label.unspread K` sends `ω * (ω * b + j) + x` to `ω * b + min x K` if `j = 0` and
to `ω * b + max j K` otherwise, so that `unspread K ∘ spread K = id` (`Label.unspread_spread`).
Both are monotone, send only bottom to bottom, and commute with visibility replacement at every
threshold `k ≤ K`; they are witnesses bounded by grade `K` (`Label.isWitness_spread`,
`Label.isWitness_unspread`).  A value map is a *witness bounded by grade `K`* when it is a witness
with the suppressor `stepSuppressor K` (the formal top at the grades `≤ K` and bottom above); the
bound is on the grades, not on the values of the map.

**The encoder and decoder.**  For a finite set `V` of labels,
`Label.strongEncode V K = blockEncode (V.image (spread K)) K ∘ spread K` and
`Label.strongDecode V K = unspread K ∘ blockDecode (V.image (spread K))`.  The *normal form* of a
labelling `w` with values in `V` is `strongEncode V K ∘ w`
(`VaughtConjecture.Extension.NormalForm`).

* *Witness laws.*  Both are witnesses bounded by grade `K` (`Label.isWitness_strongEncode`,
  `Label.isWitness_strongDecode`); the encoder sends only bottom to bottom
  (`Label.strongEncode_eq_bot_iff`).  So are the block coding and decoding themselves
  (`Label.isWitness_blockEncode_stepSuppressor`, and `Label.isWitness_blockDecode_stepSuppressor`,
  `Label.isWitness_blockDecode` with its suppressor replaced by bottom above `K`).
* *Coding.*  Every code is strongly coded at `K` (`Label.isStronglyCoded_strongEncode`) and lies
  in the coded alphabet with block bound `2 * #V + 1` and offset bound `K + 1`
  (`Label.strongEncode_mem_codedAlphabet`); the formal top has a proper code.
* *Numerical decoding identities.*  The decoder recovers every label of `V`
  (`Label.strongDecode_strongEncode`), so the encoder is injective on `V`
  (`Label.injOn_strongEncode`); both are monotone (`Label.monotone_strongEncode`,
  `Label.monotone_strongDecode`), so both commute with `min` (`Monotone.map_min`).
* *Cap preservation*, numerical, per coordinate, and separate from lawfulness.  The caps
  preserved are the labels `c` of `V`: capping commutes with decoding at the code of `c`
  (`Label.strongDecode_min_strongEncode`), so two codes that agree capped at the code of `c`
  decode to labels that agree capped at `c` (`Label.min_strongDecode_eq_min_strongDecode`, and
  `Label.min_strongDecode_eq_of_min_eq` when one code is the code of a label of `V`); capped
  agreement at `c` is preserved and reflected by the encoder
  (`Label.forall_min_strongEncode_eq_iff`).  The code of a cap self-visible at the grade bound `K`
  is self-visible at `K` (`Label.isSelfVisible_strongEncode`), so capping a lawful code section at
  such a code keeps it lawful ([Kni26, Lemma 2.5.8]).
* *Lawfulness* (`CellScheme.Rows.IsLawful.strongEncode`): the encoded section of a lawful
  section is lawful, for every `V`, since the encoder is a bottom-reflecting witness.  The
  decoder does not reflect bottom (it sends the codes below `ω` to bottom), and the decoded section
  of a lawful section need not be lawful; decoding is lawful ownerwise
  (`CellScheme.Rows.IsLawful.strongDecode_of_ownerwise`, in
  `VaughtConjecture.Extension.OwnerwiseDecoding`).

**Coded copies relative to every finite set of labels.**  The block coding is itself a
bottom-reflecting witness bounded by grade `K` (`Label.isWitness_blockEncode_stepSuppressor`), so
`CellScheme.Rows.IsLawful.map_of_bot_reflecting` makes the coded copy `blockEncode V K ∘ w` lawful
for every finite set `V` of labels and every lawful section `w` on cells of grade at most `K`, with
no finiteness of the cells, as `CellScheme.Rows.IsLawful.strongEncode` does for the strongly coded
encoder.  This contains the existential `CellScheme.Rows.IsLawful.exists_blockEncode` of
`VaughtConjecture.Extension.CodedSection` (on finitely many cells, take `V := univ.image w`), with
no witness transfer (`Label.IsWitness.blockEncode`).

## Placement

The label statements belong in a `Label/Coding.lean` beside the block coding, and the lawfulness
statements in `VaughtConjecture.Scheme.Row`.  They are stated here so that those folders are
unchanged.  The block arithmetic they use is that of `VaughtConjecture.Extension.WitnessAlgebra`;
`VaughtConjecture.Extension.CodedSection` keeps private copies of some of those rules.

## References

The coding of rows below `ω ^ 2` is the range normalization of [Kni26, Lemma 2.5.13]; the strong
coding of the codes is proved here for this encoder.  Witnesses are [Kni26, Definition 2.3.9], and
visibility replacement is [Kni26, Definition 2.2.3].
-/

universe u

namespace VaughtConjecture.Label

open Finset Ordinal

/-! ### Spreading -/

open Classical in
/-- Spreading of an ordinal at `K`: `ω * b + n` goes to `ω * (ω * b) + n` if `n ≤ K`, and to
`ω * (ω * b + n) + (K + 1)` otherwise. -/
noncomputable def spreadOrd (K : ℕ) (o : Ordinal.{u}) : Ordinal.{u} :=
  if o % ω ≤ K then ω * (ω * (o / ω)) + o % ω else ω * (ω * (o / ω) + o % ω) + (K + 1 : ℕ)

open Classical in
/-- Unspreading of an ordinal at `K`: `ω * (ω * b + j) + x` goes to `ω * b + min x K` if `j = 0`
and to `ω * b + max j K` otherwise. -/
noncomputable def unspreadOrd (K : ℕ) (z : Ordinal.{u}) : Ordinal.{u} :=
  ω * (z / ω / ω) + if z / ω % ω = 0 then min (z % ω) K else max (z / ω % ω) K

/-- The **spreading** of labels at `K`: bottom and the formal top are fixed, and ordinals are
spread by `spreadOrd K`. -/
noncomputable def spread (K : ℕ) : Label.{u} → Label.{u} := WithBot.map (WithTop.map (spreadOrd K))

/-- The **unspreading** of labels at `K`: bottom and the formal top are fixed, and ordinals are
unspread by `unspreadOrd K`. -/
noncomputable def unspread (K : ℕ) : Label.{u} → Label.{u} :=
  WithBot.map (WithTop.map (unspreadOrd K))

variable {K k i : ℕ}

/-- The block index of a spread ordinal, as a natural number. -/
private def spreadBlock (K n : ℕ) : ℕ := if n ≤ K then 0 else n

/-- The finite part of a spread ordinal. -/
private def spreadFin (K n : ℕ) : ℕ := if n ≤ K then n else K + 1

/-- Spreading of `ω * b + n`. -/
private theorem spreadOrd_omega0_mul_add (b : Ordinal.{u}) (n : ℕ) :
    spreadOrd K (ω * b + n) = ω * (ω * b + spreadBlock K n) + spreadFin K n := by
  rw [spreadOrd, omega0_mul_add_natCast_div, omega0_mul_add_natCast_mod, spreadBlock, spreadFin]
  by_cases h : n ≤ K
  · simp [h]
  · simp [h, show ¬ (n : Ordinal.{u}) ≤ K by exact_mod_cast h]

/-- The value of an unspread ordinal in its block, as a natural number. -/
private def unspreadFin (K j x : ℕ) : ℕ := if j = 0 then min x K else max j K

/-- Unspreading of `ω * (ω * b + j) + x`. -/
private theorem unspreadOrd_omega0_mul_add (b : Ordinal.{u}) (j x : ℕ) :
    unspreadOrd K (ω * (ω * b + j) + x) = ω * b + unspreadFin K j x := by
  rw [unspreadOrd, omega0_mul_add_natCast_div, omega0_mul_add_natCast_div,
    omega0_mul_add_natCast_mod, omega0_mul_add_natCast_mod, unspreadFin]
  by_cases h : j = 0
  · simp [h, Nat.mono_cast.map_min]
  · simp [h, Nat.mono_cast.map_max]

/-- Every ordinal is `ω * (ω * b + j) + x` for natural numbers `j` and `x`. -/
private theorem exists_eq_omega0_mul_omega0_mul_add (z : Ordinal.{u}) :
    ∃ (b : Ordinal.{u}) (j x : ℕ), z = ω * (ω * b + j) + x := by
  obtain ⟨c, x, rfl⟩ := exists_eq_omega0_mul_add_natCast z
  obtain ⟨b, j, rfl⟩ := exists_eq_omega0_mul_add_natCast c
  exact ⟨b, j, x, rfl⟩

/-- **Unspreading undoes spreading**, on ordinals. -/
private theorem unspreadOrd_spreadOrd (o : Ordinal.{u}) : unspreadOrd K (spreadOrd K o) = o := by
  obtain ⟨b, n, rfl⟩ := exists_eq_omega0_mul_add_natCast o
  rw [spreadOrd_omega0_mul_add, unspreadOrd_omega0_mul_add]
  congr 2
  simp only [unspreadFin, spreadBlock, spreadFin]
  split_ifs <;> omega

/-- Spreading of ordinals is monotone. -/
private theorem spreadOrd_mono {o o' : Ordinal.{u}} (h : o ≤ o') :
    spreadOrd K o ≤ spreadOrd K o' := by
  obtain ⟨b, n, rfl⟩ := exists_eq_omega0_mul_add_natCast o
  obtain ⟨b', n', rfl⟩ := exists_eq_omega0_mul_add_natCast o'
  rw [spreadOrd_omega0_mul_add, spreadOrd_omega0_mul_add]
  rcases omega0_mul_add_natCast_le_iff.mp h with hb | ⟨rfl, hn⟩
  · exact (omega0_mul_add_natCast_lt (omega0_mul_add_natCast_lt hb _ _) _ _).le
  · refine omega0_mul_add_natCast_le_iff.mpr ?_
    simp only [spreadBlock, spreadFin, add_right_inj, Nat.cast_inj]
    rcases (show spreadBlock K n ≤ spreadBlock K n' by simp only [spreadBlock]; split_ifs <;> omega)
      |>.lt_or_eq with hlt | heq
    · exact .inl (add_lt_add_right (by exact_mod_cast hlt) _)
    · refine .inr ⟨by simpa [spreadBlock] using heq, ?_⟩
      simp only [spreadBlock] at heq
      split_ifs at heq ⊢ <;> omega

/-- Unspreading of ordinals is monotone. -/
private theorem unspreadOrd_mono {z z' : Ordinal.{u}} (h : z ≤ z') :
    unspreadOrd K z ≤ unspreadOrd K z' := by
  obtain ⟨b, j, x, rfl⟩ := exists_eq_omega0_mul_omega0_mul_add z
  obtain ⟨b', j', x', rfl⟩ := exists_eq_omega0_mul_omega0_mul_add z'
  rw [unspreadOrd_omega0_mul_add, unspreadOrd_omega0_mul_add]
  rcases omega0_mul_add_natCast_le_iff.mp h with hc | ⟨hc, hx⟩
  · rcases lt_or_ge (ω * b + j) (ω * b' + j') |>.resolve_right (not_le.mpr hc) with hc
    have hc' := (omega0_mul_add_natCast_le_iff (m := j) (n := j')).mp hc.le
    rcases hc' with hb | ⟨rfl, hj⟩
    · exact (omega0_mul_add_natCast_lt hb _ _).le
    · have hj' : j < j' := by exact_mod_cast (add_lt_add_iff_left _).mp hc
      exact omega0_mul_add_natCast_le_iff.mpr
        (.inr ⟨rfl, by simp only [unspreadFin]; split_ifs <;> omega⟩)
  · obtain ⟨rfl, rfl⟩ : b = b' ∧ j = j' := by
      have := (omega0_mul_add_natCast_le_iff (m := j) (n := j')).mp hc.le
      rcases this with hb | ⟨rfl, -⟩
      · exact absurd hc (omega0_mul_add_natCast_lt hb _ _).ne
      · exact ⟨rfl, by exact_mod_cast (add_right_inj _).mp hc⟩
    exact omega0_mul_add_natCast_le_iff.mpr
      (.inr ⟨rfl, by simp only [unspreadFin]; split_ifs <;> omega⟩)

/-- Spreading commutes with visibility replacement at every threshold `k ≤ K`, on ordinals. -/
private theorem spreadOrd_visibilityReplace (hk : k ≤ K) (hi : i ≤ k) (o : Ordinal.{u}) :
    spreadOrd K (Ordinal.visibilityReplace k i o) =
      Ordinal.visibilityReplace k i (spreadOrd K o) := by
  obtain ⟨b, n, rfl⟩ := exists_eq_omega0_mul_add_natCast o
  have hblock : spreadBlock K (if n < k then i else n) = spreadBlock K n := by
    simp only [spreadBlock]; split_ifs <;> omega
  have hfin : spreadFin K (if n < k then i else n) =
      if spreadFin K n < k then i else spreadFin K n := by
    simp only [spreadFin]; split_ifs <;> omega
  rw [visibilityReplace_omega0_mul_add_natCast, spreadOrd_omega0_mul_add, spreadOrd_omega0_mul_add,
    visibilityReplace_omega0_mul_add_natCast, hblock, hfin]

/-- Unspreading commutes with visibility replacement at every threshold `k ≤ K`, on ordinals. -/
private theorem unspreadOrd_visibilityReplace (hk : k ≤ K) (hi : i ≤ k) (z : Ordinal.{u}) :
    unspreadOrd K (Ordinal.visibilityReplace k i z) =
      Ordinal.visibilityReplace k i (unspreadOrd K z) := by
  obtain ⟨b, j, x, rfl⟩ := exists_eq_omega0_mul_omega0_mul_add z
  rw [visibilityReplace_omega0_mul_add_natCast, unspreadOrd_omega0_mul_add,
    unspreadOrd_omega0_mul_add, visibilityReplace_omega0_mul_add_natCast]
  congr 2
  simp only [unspreadFin]
  split_ifs <;> omega

/-- Spreading fixes bottom. -/
@[simp] theorem spread_bot (K : ℕ) : spread K (⊥ : Label.{u}) = ⊥ := rfl

/-- Spreading fixes the formal top. -/
@[simp] theorem spread_top (K : ℕ) : spread K (⊤ : Label.{u}) = ⊤ := rfl

/-- Spreading of an ordinal label. -/
@[simp] theorem spread_coe (K : ℕ) (o : Ordinal.{u}) :
    spread K (o : Label.{u}) = (spreadOrd K o : Label.{u}) := rfl

/-- Unspreading fixes bottom. -/
@[simp] theorem unspread_bot (K : ℕ) : unspread K (⊥ : Label.{u}) = ⊥ := rfl

/-- Unspreading fixes the formal top. -/
@[simp] theorem unspread_top (K : ℕ) : unspread K (⊤ : Label.{u}) = ⊤ := rfl

/-- Unspreading of an ordinal label. -/
@[simp] theorem unspread_coe (K : ℕ) (z : Ordinal.{u}) :
    unspread K (z : Label.{u}) = (unspreadOrd K z : Label.{u}) := rfl

/-- **Unspreading undoes spreading.** -/
@[simp] theorem unspread_spread (K : ℕ) (x : Label.{u}) : unspread K (spread K x) = x := by
  induction x using recBotCoeTop <;> simp [unspreadOrd_spreadOrd]

/-- Spreading sends a label to bottom only if it is bottom. -/
@[simp] theorem spread_eq_bot_iff {x : Label.{u}} : spread K x = ⊥ ↔ x = ⊥ := by
  induction x using recBotCoeTop <;> simp

/-- Unspreading sends a label to bottom only if it is bottom. -/
@[simp] theorem unspread_eq_bot_iff {x : Label.{u}} : unspread K x = ⊥ ↔ x = ⊥ := by
  induction x using recBotCoeTop <;> simp

/-- Spreading is monotone. -/
theorem monotone_spread (K : ℕ) : Monotone (spread K : Label.{u} → Label.{u}) :=
  (Monotone.withTop_map fun _ _ ↦ spreadOrd_mono).withBot_map

/-- Unspreading is monotone. -/
theorem monotone_unspread (K : ℕ) : Monotone (unspread K : Label.{u} → Label.{u}) :=
  (Monotone.withTop_map fun _ _ ↦ unspreadOrd_mono).withBot_map

/-- A map on labels that fixes bottom, is monotone, sends only bottom to bottom, and commutes
with visibility replacement at every threshold `k ≤ K`, is a witness bounded by grade `K`. -/
private theorem isWitness_of_bot_reflecting {f : Label.{u} → Label.{u}} (hbot : f ⊥ = ⊥)
    (hmono : Monotone f) (hrefl : ∀ x, f x = ⊥ → x = ⊥)
    (hcomm : ∀ x, ∀ k ≤ K, ∀ i ≤ k, f (visibilityReplace k i x) = visibilityReplace k i (f x)) :
    IsWitness (stepSuppressor.{u} K) f where
  antitone := (IsWitness.id_step K).antitone
  isSelfVisible := (IsWitness.id_step K).isSelfVisible
  map_bot := hbot
  monotone := hmono
  visibilityReplace_comm x k hx i hi := by
    by_cases hk : k ≤ K
    · exact hcomm x k hk i hi
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
      rw [hrefl x hx, visibilityReplace_bot, hbot, visibilityReplace_bot]

/-- **Spreading is a witness bounded by grade `K`.** -/
theorem isWitness_spread (K : ℕ) : IsWitness (stepSuppressor.{u} K) (spread K) :=
  isWitness_of_bot_reflecting rfl (monotone_spread K) (fun _ ↦ spread_eq_bot_iff.mp)
    fun x k hk i hi ↦ by
      induction x using recBotCoeTop <;> simp [spreadOrd_visibilityReplace hk hi]

/-- **Unspreading is a witness bounded by grade `K`.** -/
theorem isWitness_unspread (K : ℕ) : IsWitness (stepSuppressor.{u} K) (unspread K) :=
  isWitness_of_bot_reflecting rfl (monotone_unspread K) (fun _ ↦ unspread_eq_bot_iff.mp)
    fun x k hk i hi ↦ by
      induction x using recBotCoeTop <;> simp [unspreadOrd_visibilityReplace hk hi]

/-- The finite part of a spread ordinal is at most `K + 1`. -/
private theorem spreadOrd_mod_le (K : ℕ) (o : Ordinal.{u}) : spreadOrd K o % ω ≤ (K + 1 : ℕ) := by
  obtain ⟨b, n, rfl⟩ := exists_eq_omega0_mul_add_natCast o
  rw [spreadOrd_omega0_mul_add, omega0_mul_add_natCast_mod, Nat.cast_le, spreadFin]
  split_ifs <;> omega

/-- **A spread label is short at `K + 1`**: its finite part, if any, is at most `K + 1`.  It
need not be short at `K`. -/
theorem isShort_spread (K : ℕ) (x : Label.{u}) : IsShort (K + 1) (spread K x) := by
  induction x using recBotCoeTop with
  | bot => exact isShort_bot _
  | top => exact isShort_top _
  | coe o => exact isShort_coe.mpr (spreadOrd_mod_le K o)

/-! ### The block coding as a witness bounded by grade `K` -/

variable {V : Finset Label.{u}}

/-- **The block coding is a witness bounded by grade `K`**: it commutes with visibility replacement
at the thresholds `≤ K` and sends only bottom to bottom.  So `blockEncode V K ∘ w` is lawful for
every `V` and every lawful `w` on cells of grade at most `K`
(`CellScheme.Rows.IsLawful.map_of_bot_reflecting`). -/
theorem isWitness_blockEncode_stepSuppressor (V : Finset Label.{u}) (K : ℕ) :
    IsWitness (stepSuppressor.{u} K) (blockEncode V K) :=
  isWitness_of_bot_reflecting rfl monotone_blockEncode (fun _ ↦ blockEncode_eq_bot_iff.mp)
    fun x _ hk i _ ↦ blockEncode_visibilityReplace hk i x

/-- **The block decoding is a witness bounded by grade `K`**, for every `K`: the block decoding
with the constant suppressor `⊤` (`Label.isWitness_blockDecode`), its suppressor replaced by bottom
above `K`. -/
theorem isWitness_blockDecode_stepSuppressor (V : Finset Label.{u}) (K : ℕ) :
    IsWitness (stepSuppressor.{u} K) (blockDecode V) :=
  isWitness_blockDecode.truncate K

/-- The number of code blocks is at most twice the number of labels. -/
private theorem card_codeBlocks_le (V : Finset Label.{u}) : #(codeBlocks V) ≤ 2 * #V := by
  classical
  have hv : #(valueBlocks V) ≤ #V := by
    refine card_image_le.trans ?_
    rw [card_preimage]
    exact card_filter_le _ _
  calc #(codeBlocks V) ≤ #(valueBlocks V) + #((valueBlocks V).image Order.succ) := card_union_le _ _
    _ ≤ #(valueBlocks V) + #(valueBlocks V) := add_le_add_right card_image_le _
    _ ≤ 2 * #V := by omega

/-- The block code of a label short at `j ≥ K` lies in the coded alphabet with block bound the
number of code blocks plus one and offset bound `j`. -/
private theorem blockEncode_mem_codedAlphabet {j : ℕ} (hK : K ≤ j) {x : Label.{u}}
    (hx : IsShort j x) :
    blockEncode V K x ∈ codedAlphabet (#(codeBlocks V) + 1) j := by
  induction x using recBotCoeTop with
  | bot => exact mem_codedAlphabet.mpr (.inl rfl)
  | top => exact mem_codedAlphabet.mpr (.inr ⟨_, le_rfl, K, hK, rfl⟩)
  | coe o =>
    have hfin : (if o / ω ∈ valueBlocks V then o % ω else (K : Ordinal.{u})) ≤ j := by
      split_ifs
      · exact isShort_coe.mp hx
      · exact_mod_cast hK
    obtain ⟨n, hn⟩ := lt_omega0.mp (hfin.trans_lt (natCast_lt_omega0 j))
    refine mem_codedAlphabet.mpr (.inr ⟨codeRank V (o / ω), (codeRank_le _).trans (by omega), n,
      by exact_mod_cast hn ▸ hfin, ?_⟩)
    rw [blockEncode_coe, blockEncodeOrd, hn]

/-! ### The strongly coded encoder and its decoder -/

/-- The **strongly coded encoder** relative to a finite set `V` of labels at grade `K`: spreading
at `K` followed by the block coding of the spread labels of `V`. -/
noncomputable def strongEncode (V : Finset Label.{u}) (K : ℕ) : Label.{u} → Label.{u} :=
  blockEncode (V.image (spread K)) K ∘ spread K

/-- The **strongly coded decoder** relative to `V` at grade `K`: the block decoding of the spread
labels of `V` followed by unspreading at `K`. -/
noncomputable def strongDecode (V : Finset Label.{u}) (K : ℕ) : Label.{u} → Label.{u} :=
  unspread K ∘ blockDecode (V.image (spread K))

/-- The encoder, applied. -/
theorem strongEncode_apply (x : Label.{u}) :
    strongEncode V K x = blockEncode (V.image (spread K)) K (spread K x) := rfl

/-- The decoder, applied. -/
theorem strongDecode_apply (x : Label.{u}) :
    strongDecode V K x = unspread K (blockDecode (V.image (spread K)) x) := rfl

/-- The encoder sends a label to bottom exactly when it is bottom. -/
@[simp] theorem strongEncode_eq_bot_iff {x : Label.{u}} : strongEncode V K x = ⊥ ↔ x = ⊥ := by
  simp [strongEncode_apply]

/-- The encoder is monotone. -/
theorem monotone_strongEncode : Monotone (strongEncode V K) :=
  monotone_blockEncode.comp (monotone_spread K)

/-- The decoder is monotone. -/
theorem monotone_strongDecode : Monotone (strongDecode V K) :=
  (monotone_unspread K).comp (isWitness_blockDecode_stepSuppressor _ K).monotone

/-- **The encoder is a witness bounded by grade `K`.**  So a labelling of cells of grade at most `K`
transforms to its normal form (`Label.transformsTo_strongEncode_comp`), which is lawful when the
labelling is (`CellScheme.Rows.IsLawful.strongEncode`). -/
theorem isWitness_strongEncode : IsWitness (stepSuppressor.{u} K) (strongEncode V K) :=
  (isWitness_spread K).comp_of_bot_reflecting (isWitness_blockEncode_stepSuppressor _ K)
    fun _ ↦ blockEncode_eq_bot_iff.mp

/-- **The decoder is a witness bounded by grade `K`.**  So the normal form of a labelling transforms
back to it (`Label.strongEncode_comp_transformsTo`), and the decoded section of a lawful section is
lawful under the hypotheses of ownerwise decoding
(`CellScheme.Rows.IsLawful.strongDecode_of_ownerwise`). -/
theorem isWitness_strongDecode : IsWitness (stepSuppressor.{u} K) (strongDecode V K) :=
  (isWitness_blockDecode_stepSuppressor _ K).comp_of_bot_reflecting (isWitness_unspread K)
    fun _ ↦ unspread_eq_bot_iff.mp

/-- **Every code is strongly coded at `K`**: its finite part is at most `K + 1`.  It need not be
short at `K` (`VaughtConjecture.Extension.TransformationExamples`).  So a new cell of grade `K`
whose row takes its values among the codes is strongly coded (`CellScheme.Rows.IsStronglyCodedAt`),
and appending it preserves coding
(`CellScheme.Rows.isCoded_of_isLowerEmbedding_of_isStronglyCodedAt`). -/
theorem isStronglyCoded_strongEncode (x : Label.{u}) : IsStronglyCoded K (strongEncode V K x) := by
  have h := blockEncode_mem_codedAlphabet (V := V.image (spread K)) (Nat.le_succ K)
    (isShort_spread K x)
  rcases mem_codedAlphabet.mp h with h | ⟨a, -, b, hb, h⟩
  · exact .inl h
  · exact .inr ⟨a, b, hb, h⟩

/-- **The codes lie in one coded alphabet**, with block bound `2 * #V + 1` and offset bound
`K + 1`.  So a catalogue at grade `K` whose vectors take their values among the codes is finite
(`Label.finite_setOf_isStronglyCoded_lt`). -/
theorem strongEncode_mem_codedAlphabet (x : Label.{u}) :
    strongEncode V K x ∈ codedAlphabet (2 * #V + 1) (K + 1) := by
  have hcard : #(codeBlocks (V.image (spread K))) + 1 ≤ 2 * #V + 1 :=
    Nat.succ_le_succ ((card_codeBlocks_le _).trans (Nat.mul_le_mul_left 2 card_image_le))
  rcases (isStronglyCoded_strongEncode (V := V) x) with h | ⟨a, b, hb, h⟩
  · exact mem_codedAlphabet.mpr (.inl h)
  · refine mem_codedAlphabet.mpr (.inr ⟨a, ?_, b, hb, h⟩)
    have hmem := blockEncode_mem_codedAlphabet (V := V.image (spread K)) (Nat.le_succ K)
      (isShort_spread K x)
    rw [← strongEncode_apply, h] at hmem
    rcases mem_codedAlphabet.mp hmem with h' | ⟨a', ha', b', -, h'⟩
    · exact absurd h' (by simp)
    · have he : (ω * a + b : Ordinal.{u}) = ω * a' + b' := WithTop.coe_injective
        (WithBot.coe_injective h')
      have ha : a = a' := by
        have := congrArg (· / ω) he
        simp only [omega0_mul_add_natCast_div] at this
        exact_mod_cast this
      omega

/-! #### Numerical decoding identities -/

/-- **The decoder recovers every label of `V`.** -/
theorem strongDecode_strongEncode {z : Label.{u}} (hz : z ∈ V) :
    strongDecode V K (strongEncode V K z) = z := by
  rw [strongDecode_apply, strongEncode_apply, blockDecode_blockEncode (mem_image_of_mem _ hz),
    unspread_spread]

/-- The encoder is injective on `V`: the decoder is a left inverse on `V`.  It gives the reflection
of capped agreement by the encoder (`Label.forall_min_strongEncode_eq_iff`). -/
theorem injOn_strongEncode : Set.InjOn (strongEncode V K) V :=
  Set.LeftInvOn.injOn (f₁' := strongDecode V K) fun _ hx ↦ strongDecode_strongEncode hx

/-! #### Cap preservation -/

/-- **The code of a cap self-visible at `K` is self-visible at `K`**, since the encoder is a
witness bounded by grade `K`.  So capping a lawful code section at the code of such a cap keeps it
lawful ([Kni26, Lemma 2.5.8], `CellScheme.Rows.IsLawful.min_const_of_isSelfVisible`). -/
theorem isSelfVisible_strongEncode {c : Label.{u}} (hc : IsSelfVisible K c) :
    IsSelfVisible K (strongEncode V K c) :=
  isWitness_strongEncode.isSelfVisible_apply hc (by simp)

/-- **Capping commutes with decoding at the code of a cap of `V`**: for a cap `c` in `V`, the
decoded label of any code `x` capped at `c` is the decoded label of `x` capped at the code of `c`.
So `min (strongDecode V K x) c` is determined by `min x (strongEncode V K c)`.  This is numerical,
per coordinate, and separate from lawfulness.  Applied cell by cell, a labelling by codes capped at
the code of a cap decodes to the decoded labelling capped at the cap. -/
theorem strongDecode_min_strongEncode {c : Label.{u}} (hc : c ∈ V) (x : Label.{u}) :
    strongDecode V K (min x (strongEncode V K c)) = min (strongDecode V K x) c := by
  rw [monotone_strongDecode.map_min, strongDecode_strongEncode hc]

/-- **Capped agreement of codes decodes**, per coordinate: for a cap `c` in `V`, two codes that
agree capped at the code of `c` decode to labels that agree capped at `c`.  The caps preserved are
the labels of `V`; when such a cap is self-visible at the grade bound `K`, so is its code
(`Label.isSelfVisible_strongEncode`).  Applied cell by cell, two labellings by codes that agree
capped at the code of a cap decode to labellings that agree capped at the cap. -/
theorem min_strongDecode_eq_min_strongDecode {x x' c : Label.{u}} (hc : c ∈ V)
    (h : min x' (strongEncode V K c) = min x (strongEncode V K c)) :
    min (strongDecode V K x') c = min (strongDecode V K x) c := by
  rw [← strongDecode_min_strongEncode hc, h, strongDecode_min_strongEncode hc]

/-- **Capped agreement is preserved and reflected by the encoder**, for labellings with values in
`V` and a cap in `V`: two such labellings agree capped at the cap exactly when their encodings
agree capped at the code of the cap. -/
theorem forall_min_strongEncode_eq_iff {D : Type*} {q q' : D → Label.{u}} {c : Label.{u}}
    (hq : ∀ d, q d ∈ V) (hq' : ∀ d, q' d ∈ V) (hc : c ∈ V) :
    (∀ d, min (strongEncode V K (q' d)) (strongEncode V K c) =
      min (strongEncode V K (q d)) (strongEncode V K c)) ↔ ∀ d, min (q' d) c = min (q d) c := by
  have hmin (x : Label.{u}) (hx : x ∈ V) : min x c ∈ V := by
    rcases min_choice x c with h | h <;> rw [h] <;> assumption
  simp only [← (monotone_strongEncode (V := V) (K := K)).map_min]
  exact forall_congr' fun d ↦ injOn_strongEncode.eq_iff (hmin _ (hq' d)) (hmin _ (hq d))

/-- **Capped agreement with a code decodes**: a code `x` that agrees with the code of a label `y`
of `V` capped at the code of a cap `c` in `V` decodes to a label that agrees with `y` capped at
`c`; the case of `Label.min_strongDecode_eq_min_strongDecode` in which the second code is the code
of a label of `V`.  Applied cell by cell, a labelling by codes that agrees with the encoding of a
labelling with values in `V`, capped at the code of a cap, decodes to a labelling that agrees with
it capped at the cap. -/
theorem min_strongDecode_eq_of_min_eq {x y c : Label.{u}} (hy : y ∈ V) (hc : c ∈ V)
    (h : min x (strongEncode V K c) = min (strongEncode V K y) (strongEncode V K c)) :
    min (strongDecode V K x) c = min y c := by
  rw [min_strongDecode_eq_min_strongDecode hc h, strongDecode_strongEncode hy]

end VaughtConjecture.Label

/-! ### Lawfulness along the encoder -/

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {p : ι → Label.{u}} {K : ℕ}
  {V : Finset Label.{u}}

/-- **The encoded section of a lawful section is lawful**, for every finite set `V` of labels,
when the grades are at most `K`, with no finiteness of the cells.  In particular the normal form
of a lawful section is lawful (`VaughtConjecture.Extension.NormalForm`). -/
theorem IsLawful.strongEncode (hp : R.IsLawful p) (hK : ∀ d, D.grade d ≤ K) :
    R.IsLawful (Label.strongEncode V K ∘ p) :=
  hp.map_of_bot_reflecting hK isWitness_strongEncode fun _ ↦ strongEncode_eq_bot_iff.mp

end VaughtConjecture.CellScheme.Rows

end

-- VaughtConjecture.Extension.FlattenedSource
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CapTransport
-- import VaughtConjecture.Extension.Encoders

/-!
# The flattened source

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.4 (owner alignment: the source section of an owner,
short at the grade of the owner); semantic contract, item 3.

The owner alignment of the completion aligns a lawful prescription `p` below the graded index of
an owner `o` of grade `m` with a lawful **coded source section** `s` below `o`, which must be
**short at `m`** (`Label.IsShort m`: every finite part at most `m`) and never the formal top.  The
normal forms are not short: the codes of the strongly coded encoder `strongEncode V m` are
**strongly coded at `m`** (finite parts at most `m + 1`, `Label.IsStronglyCoded m`), and a label
whose finite part exceeds `m` gets the finite part `m + 1` (the code of `3` at grade `1`,
`VaughtConjecture.Extension.TransformationExamples`).
Strongly coded at `m` and short at `m` are different conditions; this file produces the second
from the first by flattening.

**The flattened source** (`Label.flattenedSource V m w`) of a labelling `w` with values in a
finite set `V` of labels is `flatten m ∘ (strongEncode V m ∘ w)`: the flattening of finite parts
at `m` (`Label.flatten`) of the normal form `strongEncode V m ∘ w`, which is strongly coded at `m`.

* **Lawful** (`CellScheme.Rows.IsLawful.flattenedSource`,
  `CellScheme.Rows.IsLawfulBelow.flattenedSource`): flattening is a witness bounded by grade `m`
  (`Label.isWitness_flatten`, from `Label.isWitness_comp_flatten`) that sends only bottom to bottom,
  so it maps the lawful normal form to a lawful section on the cells of grade at most `m`.
* **Short at `m`, strongly coded at `m`, never the formal top** (`Label.isShort_flattenedSource`,
  `Label.isStronglyCoded_flattenedSource`, `Label.flattenedSource_ne_top`).
* **Read literally by the decoder** (`Label.strongDecode_flattenedSource`):
  `strongDecode V m (flattenedSource V m w d) = w d` whenever `w d ∈ V`.

**Non-merging.**  Flattening is not injective: `flatten m` identifies the finite parts `≥ m` of a
block.  It merges no two labels that the decoder separates: for a coding grade `K ≤ m`,
`strongDecode V K ∘ flatten m = strongDecode V K` (`Label.strongDecode_flatten`, so
`Label.strongDecode_eq_of_flatten_eq`).  The block decoding keeps finite parts and commutes with
flattening (`Label.blockDecode_flatten`), and unspreading at `K` reads a finite part only up to
`K` on the blocks of the labels of finite part `≤ K` and not at all on the blocks of their own
that spreading gives to the other labels (`Label.unspread_flatten`).  So the flattened codes of
the labels of `V` are distinct (`Label.injOn_flatten_strongEncode`).  The hypothesis `K ≤ m` is
necessary: for `K > m` flattening at `m` merges the finite parts `m, …, K` of one value block,
which unspreading at `K` separates (`Label.strongDecode_flatten_strongEncode_eq`; the code of `2` at
`K = 2`, flattened at `m = 1`, decodes to `1`, `VaughtConjecture.Extension.FlatteningExamples`).
The decoder must be the decoder of the encoder: an arbitrary strongly coded normal form with an
arbitrary decoder bounded by `m` (as in `CellScheme.Rows.IsLawful.exists_stronglyCoded`) may be
merged by flattening (the identity decoder of the label `2` at grade `1`, in the same file).

**The flattening step preserves the prescribed face and every cap.**  Through the encoder's own
decoder, the flattened source of a labelling `w` reads what `w` reads, cell by cell: the
prescription `min p (p o)` below `(C, j + 1)` literally
(`CellScheme.Rows.strongDecode_flattenedSource_inclusion`), and the observation at every cap `c`
at every cell (`CellScheme.Rows.min_strongDecode_flattenedSource`).  These are statements about
the flattening step and the decoder `strongDecode V m`, not about the decoder `ρ` of the owner
alignment.  For `ρ`, the reading capped at a cap `γ` transfers from the agreement of `ρ` with the
capped decoder on the labels short at `m`, at every cell that carries a flattened code
(`Label.min_apply_flattenedSource_of_agree`).  The transfer holds at the cap `γ`; it is
the ambient condition of the lift only when `γ` is the cap `c` of the lift.  The reading above
`γ`, up to the owner label, is the content of the alignment itself.

**The source of the alignment** (`CellScheme.Rows.IsLawfulBelow.flattenedSource_prescription`).
For a prescription `p` lawful below a pair `X` with values in `V`, its flattened source at the
grade of `X` is lawful below `X`, short at that grade, strongly coded there, never the formal top,
read literally by `strongDecode V X.2`, and decoded to `min p γ` by a witness `τ` bounded by that
grade with values at most `γ`, for every cap `γ` self-visible at that grade
(`Label.exists_isWitness_flattenedSource`).

## Placement

Checkpoint 2.4 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Witnesses are [Kni26, Definition 2.3.9]; the range normalization of rows below `ω ^ 2` is that of
[Kni26, Lemma 2.5.13], and the strong coding, flattening, and literal reading of the codes are
proved in this library.
-/

universe u

namespace VaughtConjecture.Label

open Finset Ordinal

variable {V : Finset Label.{u}} {K m : ℕ} {x y γ : Label.{u}}

/-! ### Flattening -/

/-- The flattened finite part is finite. -/
private theorem min_mod_lt_omega0 (m : ℕ) (o : Ordinal.{u}) : min (o % ω) (m : Ordinal.{u}) < ω :=
  (min_le_left _ _).trans_lt (mod_lt _ omega0_ne_zero)

/-- The block of a flattened ordinal. -/
private theorem flattenOrd_div (m : ℕ) (o : Ordinal.{u}) : flattenOrd m o / ω = o / ω := by
  rw [flattenOrd, omega0_mul_add_div (min_mod_lt_omega0 m o)]

/-- The finite part of a flattened ordinal. -/
private theorem flattenOrd_mod (m : ℕ) (o : Ordinal.{u}) :
    flattenOrd m o % ω = min (o % ω) (m : Ordinal.{u}) := by
  rw [flattenOrd, omega0_mul_add_mod (min_mod_lt_omega0 m o)]

/-- **Flattening of finite parts at `m` is a witness bounded by grade `m`**, sending only bottom
to bottom.  It makes the flattened source of a lawful section lawful
(`CellScheme.Rows.IsLawful.flattenedSource`). -/
theorem isWitness_flatten (m : ℕ) : IsWitness (stepSuppressor.{u} m) (flatten m) :=
  isWitness_comp_flatten (f := id) rfl monotone_id fun _ _ _ _ _ ↦ rfl

/-- **Every flattened label is short at `m`.** -/
theorem isShort_flatten (m : ℕ) (x : Label.{u}) : IsShort m (flatten m x) := by
  induction x using recBotCoeTop with
  | bot => exact isShort_bot m
  | top => exact isShort_top m
  | coe o => rw [flatten_coe, isShort_coe, flattenOrd_mod]; exact min_le_right _ _

/-- Flattening sends a label to the formal top only if it is the formal top. -/
@[simp] theorem flatten_eq_top_iff : flatten m x = ⊤ ↔ x = ⊤ := by
  induction x using recBotCoeTop <;> simp

/-- Flattening keeps strong coding at every grade `k`: it keeps the block and lowers the finite
part. -/
theorem IsStronglyCoded.flatten {k : ℕ} (h : IsStronglyCoded k x) (m : ℕ) :
    IsStronglyCoded k (Label.flatten m x) := by
  induction x using recBotCoeTop with
  | bot => exact isStronglyCoded_bot k
  | top => exact absurd h (not_isStronglyCoded_top k)
  | coe o =>
    obtain ⟨ho, hk⟩ := isStronglyCoded_coe.mp h
    rw [flatten_coe, isStronglyCoded_coe, flattenOrd_mod]
    refine ⟨lt_of_le_of_lt ?_ ho, (min_le_left _ _).trans hk⟩
    calc flattenOrd m o = ω * (o / ω) + min (o % ω) (m : Ordinal.{u}) := rfl
      _ ≤ ω * (o / ω) + o % ω := add_le_add_right (min_le_left _ _) _
      _ = o := div_add_mod o ω

/-- The block decoding keeps finite parts, so it commutes with flattening. -/
theorem blockDecode_flatten (V : Finset Label.{u}) (m : ℕ) (z : Label.{u}) :
    blockDecode V (flatten m z) = flatten m (blockDecode V z) := by
  induction z using recBotCoeTop with
  | bot => rfl
  | top => rfl
  | coe o =>
    rw [flatten_coe, blockDecode_coe, blockDecode_coe]
    by_cases hex : ∃ i : Fin #(codeBlocks V), o / ω = ((i + 1 : ℕ) : Ordinal.{u})
    · obtain ⟨i, hi⟩ := hex
      rw [blockDecodeOrd_of_eq i ((flattenOrd_div m o).trans hi), blockDecodeOrd_of_eq i hi,
        flatten_coe, flattenOrd_mod]
      rw [flattenOrd, omega0_mul_add_div (mod_lt _ omega0_ne_zero),
        omega0_mul_add_mod (mod_lt _ omega0_ne_zero)]
    · have hex' : ¬ ∃ i : Fin #(codeBlocks V), flattenOrd m o / ω = ((i + 1 : ℕ) : Ordinal.{u}) :=
        by rwa [flattenOrd_div]
      by_cases h0 : o / ω = 0
      · rw [blockDecodeOrd_of_eq_zero h0, blockDecodeOrd_of_eq_zero ((flattenOrd_div m o).trans h0)]
        rfl
      · rw [blockDecodeOrd, dite_eq_right hex', ite_eq_right (by rwa [flattenOrd_div]),
          blockDecodeOrd, dite_eq_right hex, ite_eq_right h0]
        rfl

/-- **Unspreading at `K` ignores flattening at every `m ≥ K`**: on the blocks of the labels of
finite part `≤ K` it reads the finite part only up to `K`, and on the other blocks not at all. -/
theorem unspread_flatten (hKm : K ≤ m) (z : Label.{u}) :
    unspread K (flatten m z) = unspread K z := by
  induction z using recBotCoeTop with
  | bot => rfl
  | top => rfl
  | coe o =>
    rw [flatten_coe, unspread_coe, unspread_coe, unspreadOrd, unspreadOrd, flattenOrd_div,
      flattenOrd_mod, min_assoc,
      min_eq_right (show (K : Ordinal.{u}) ≤ m by exact_mod_cast hKm)]

/-- **The decoder factors through flattening** at every `m` at least the coding grade `K`. -/
theorem strongDecode_flatten (hKm : K ≤ m) (z : Label.{u}) :
    strongDecode V K (flatten m z) = strongDecode V K z := by
  rw [strongDecode_apply, strongDecode_apply, blockDecode_flatten, unspread_flatten hKm]

/-- **Non-merging for the encoder's own decoder.**  For a coding grade `K ≤ m`, flattening at
`m` identifies only labels that `strongDecode V K` identifies.  It is specific to this decoder:
another witness bounded by the grade may separate labels that flattening merges (the identity
decoder in `VaughtConjecture.Extension.FlatteningExamples`). -/
theorem strongDecode_eq_of_flatten_eq (hKm : K ≤ m) (h : flatten m x = flatten m y) :
    strongDecode V K x = strongDecode V K y := by
  rw [← strongDecode_flatten hKm x, h, strongDecode_flatten hKm y]

/-- The decoded flattened code of a label of `V`, at every coding grade `K` and every flattening
grade `m`: unspreading at `K` of the flattened spread label.  For `K ≤ m` it is the label
(`strongDecode_flatten_strongEncode`); for `K > m` it may differ
(`VaughtConjecture.Extension.FlatteningExamples`). -/
theorem strongDecode_flatten_strongEncode_eq {z : Label.{u}} (hz : z ∈ V) :
    strongDecode V K (flatten m (strongEncode V K z)) = unspread K (flatten m (spread K z)) := by
  rw [strongDecode_apply, blockDecode_flatten, strongEncode_apply,
    blockDecode_blockEncode (mem_image_of_mem _ hz)]

/-- **The decoder reads the flattened codes of the labels of `V` literally**, for `K ≤ m`. -/
theorem strongDecode_flatten_strongEncode (hKm : K ≤ m) {z : Label.{u}} (hz : z ∈ V) :
    strongDecode V K (flatten m (strongEncode V K z)) = z := by
  rw [strongDecode_flatten hKm, strongDecode_strongEncode hz]

/-- **The flattened codes of the labels of `V` are distinct**, for `K ≤ m`. -/
theorem injOn_flatten_strongEncode (hKm : K ≤ m) :
    Set.InjOn (flatten m ∘ strongEncode V K) V := fun _ hx _ hy h ↦ by
  rw [← strongDecode_flatten_strongEncode hKm hx, ← strongDecode_flatten_strongEncode hKm hy]
  exact congrArg _ h

/-- The decoder reads a flattened code of a label of `V` as bottom only if the code is bottom,
for `K ≤ m`: the decoded label is the label itself.  So the decoder sends no non-bottom value of a
labelling of flattened codes to bottom (`CellScheme.Rows.IsLawful.map_of_apply_eq_bot`). -/
theorem eq_bot_of_strongDecode_flatten_strongEncode_eq_bot (hKm : K ≤ m) {x : Label.{u}}
    (hx : x ∈ V) (h : strongDecode V K (flatten m (strongEncode V K x)) = ⊥) :
    flatten m (strongEncode V K x) = ⊥ := by
  rw [strongDecode_flatten_strongEncode hKm hx] at h
  rw [h, strongEncode_eq_bot_iff.mpr rfl, flatten_bot]

/-- **Capping a witness bounded by grade `m`** at a label `γ` self-visible at `m` gives a witness
bounded by grade `m` with values at most `γ`.  It gives the capped decoder of the flattened source
(`exists_isWitness_flattenedSource`). -/
theorem IsWitness.min_const {σ : Label.{u} → Label.{u}} (hσ : IsWitness (stepSuppressor m) σ)
    (hγ : IsSelfVisible m γ) : IsWitness (stepSuppressor.{u} m) fun x ↦ min (σ x) γ where
  antitone := hσ.antitone
  isSelfVisible := hσ.isSelfVisible
  map_bot := by simp [hσ.map_bot]
  monotone _ _ h := min_le_min_right _ (hσ.monotone h)
  visibilityReplace_comm x k hx i hi := by
    by_cases hk : k ≤ m
    · rw [hσ.visibilityReplace_comm x k (by simp [hk]) i hi,
        visibilityReplace_min_of_isSelfVisible hi (hγ.mono hk)]
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff, min_eq_bot] at hx
      rcases hx with hx | hx
      · rw [hσ.apply_visibilityReplace_eq_bot hx k hi, hx, min_eq_left bot_le,
          visibilityReplace_bot]
      · rw [hx, min_eq_right bot_le, min_eq_right bot_le, visibilityReplace_bot]

/-! ### The flattened source -/

variable {ι : Type*} {w : ι → Label.{u}}

/-- The **flattened source** of a labelling `w` relative to a finite set `V` of labels at the grade
`m` (the grade of an owner): the flattening of finite parts at `m` of the normal form
`strongEncode V m ∘ w`.  The normal form is strongly coded at `m`; the flattened source is short at
`m` and never the formal top, and the decoder `strongDecode V m` reads it literally on the labels
of `V`. -/
noncomputable def flattenedSource (V : Finset Label.{u}) (m : ℕ) (w : ι → Label.{u}) :
    ι → Label.{u} :=
  flatten m ∘ (strongEncode V m ∘ w)

/-- The flattened source, applied. -/
theorem flattenedSource_apply (d : ι) :
    flattenedSource V m w d = flatten m (strongEncode V m (w d)) := rfl

/-- **The flattened source is short at `m`.** -/
theorem isShort_flattenedSource (d : ι) : IsShort m (flattenedSource V m w d) :=
  isShort_flatten m _

/-- **The flattened source is strongly coded at `m`**, as the normal form is. -/
theorem isStronglyCoded_flattenedSource (d : ι) : IsStronglyCoded m (flattenedSource V m w d) :=
  (isStronglyCoded_strongEncode _).flatten m

/-- **The flattened source is never the formal top**: no code of the encoder is. -/
theorem flattenedSource_ne_top (d : ι) : flattenedSource V m w d ≠ ⊤ := by
  rw [flattenedSource_apply, Ne, flatten_eq_top_iff]
  exact fun h ↦ not_isStronglyCoded_top m (h ▸ isStronglyCoded_strongEncode (V := V) (w d))

/-- **The decoder reads the flattened source literally** at every cell whose label lies in `V`. -/
theorem strongDecode_flattenedSource {d : ι} (hd : w d ∈ V) :
    strongDecode V m (flattenedSource V m w d) = w d :=
  strongDecode_flatten_strongEncode le_rfl hd

/-- **The flattened source is bottom exactly where the labelling is**: encoding and flattening
send only bottom to bottom.  So an owner label above a positive cap has a code above bottom. -/
@[simp] theorem flattenedSource_eq_bot_iff {d : ι} : flattenedSource V m w d = ⊥ ↔ w d = ⊥ := by
  rw [flattenedSource_apply, flatten_eq_bot_iff, strongEncode_eq_bot_iff]

/-- **Agreement with the decoder on short labels reads the flattened source.**  If a value map
`ρ` agrees with the decoder `strongDecode V m` capped at `γ` at every label short at `m`, then
`ρ` reads `w` capped at `γ` at every cell whose label lies in `V`.  The hypothesis is the last
conclusion of the owner-local alignment with the capped decoder
`τ := fun z ↦ min (strongDecode V m z) γ` of `exists_isWitness_flattenedSource`, since
`min (τ z) γ = min (strongDecode V m z) γ`; so the decoder `ρ` of the alignment keeps the
observation at the cap `γ` at every cell that carries a flattened code.  This is the
ambient condition of the lift only when `γ` is the cap `c` of the lift. -/
theorem min_apply_flattenedSource_of_agree {ρ : Label.{u} → Label.{u}}
    (hagree : ∀ z, IsShort m z → min (ρ z) γ = min (strongDecode V m z) γ) {d : ι}
    (hd : w d ∈ V) : min (ρ (flattenedSource V m w d)) γ = min (w d) γ := by
  rw [hagree _ (isShort_flattenedSource d), strongDecode_flattenedSource hd]

/-- **The capped decoder of the flattened source.**  For a cap `γ` self-visible at `m`, some
witness `τ` bounded by grade `m`, with values at most `γ`, decodes the flattened source of `w`
to `w` capped at `γ` at every cell whose label lies in `V`.  These are the source hypotheses of
the owner-local alignment: a witness `τ` bounded by the grade of the owner, `τ ≤ γ`,
`τ ∘ s = min w γ`, on a source `s` short at that grade and never the formal top. -/
theorem exists_isWitness_flattenedSource (hγ : IsSelfVisible m γ) :
    ∃ τ, IsWitness (stepSuppressor.{u} m) τ ∧ (∀ x, τ x ≤ γ) ∧
      ∀ d, w d ∈ V → τ (flattenedSource V m w d) = min (w d) γ :=
  ⟨_, isWitness_strongDecode.min_const hγ, fun _ ↦ min_le_right _ _,
    fun _ hd ↦ by rw [strongDecode_flattenedSource hd]⟩

end VaughtConjecture.Label

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {V : Finset Label.{u}} {m : ℕ}

/-- **The flattened source of a lawful section is lawful** on cells of grade at most `m`: the
normal form is lawful, and flattening is a witness bounded by grade `m` that sends only bottom to
bottom. -/
theorem IsLawful.flattenedSource {w : ι → Label.{u}} (hw : R.IsLawful w)
    (hm : ∀ d, D.grade d ≤ m) : R.IsLawful (Label.flattenedSource V m w) :=
  (hw.strongEncode hm).map_of_bot_reflecting hm (isWitness_flatten m)
    fun _ ↦ flatten_eq_bot_iff.mp

/-- **The flattened source of a labelling lawful below a pair `X` is lawful below `X`**, at every
grade `m` at least that of `X`. -/
theorem IsLawfulBelow.flattenedSource {X : Finset α × ℕ} {w : D.below X → Label.{u}}
    (hw : R.IsLawfulBelow X w) (hm : X.2 ≤ m) :
    R.IsLawfulBelow X (Label.flattenedSource V m w) :=
  isLawfulBelow_iff.mpr ((isLawfulBelow_iff.mp hw).flattenedSource fun d ↦ d.2.2.trans hm)

variable {C B : Finset α} {j : ℕ}

/-- **The flattening step keeps the prescribed face literally.**  If a labelling `w` below
`(B, j + 1)` reads `min p (p o)` below `(C, j + 1)`, with values there in `V`, the decoder
`strongDecode V (j + 1)` reads `min p (p o)` from its flattened source there; restoration
(`VaughtConjecture.Extension.Restoration`) then gives `p` itself.  It is a statement about the
flattening step and the encoder's own decoder, not about the decoder of the owner alignment. -/
theorem strongDecode_flattenedSource_inclusion (hCB : C ⊆ B) {p : D.below (C, j + 1) → Label.{u}}
    {o : D.below (C, j + 1)} {w : D.below (B, j + 1) → Label.{u}}
    (hV : ∀ e, w (Set.inclusion (D.below_mono
      (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)) e) ∈ V)
    (hread : ∀ e, w (Set.inclusion (D.below_mono
      (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)) e) = min (p e) (p o))
    (e : D.below (C, j + 1)) :
    strongDecode V (j + 1) (Label.flattenedSource V (j + 1) w (Set.inclusion (D.below_mono
      (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)) e)) =
      min (p e) (p o) := by
  rw [strongDecode_flattenedSource (hV e), hread]

/-- **The flattening step keeps the observation at every cap `c`** at every cell below the target
pair, the auxiliary cells (the new cells of full scope and the cells of the other coatom)
included, when read by the encoder's own decoder `strongDecode V m`. -/
theorem min_strongDecode_flattenedSource {Y : Finset α × ℕ} {w q : D.below Y → Label.{u}}
    {c : Label.{u}} (hV : ∀ d, w d ∈ V) (hamb : ∀ d, min (w d) c = min (q d) c)
    (d : D.below Y) : min (strongDecode V m (Label.flattenedSource V m w d)) c = min (q d) c := by
  rw [strongDecode_flattenedSource (hV d), hamb]

/-- **The flattened source of a prescription.**  Let `p` be lawful below a pair `X` (in the owner
alignment, the prescription below the graded index `(C, j + 1)` of an owner), with values in `V`.
Its flattened source `s` at the grade of `X` is a coded source section for the owner-local
alignment: lawful below `X`, short at the grade of `X`, strongly coded there, never the formal
top, bottom exactly where `p` is, read literally by `strongDecode V X.2`, and, at every cap `γ`
self-visible at the grade of `X`, decoded to `min p γ` by a witness `τ` bounded by that grade with
values at most `γ`. -/
theorem IsLawfulBelow.flattenedSource_prescription {X : Finset α × ℕ}
    {p : D.below X → Label.{u}} (hp : R.IsLawfulBelow X p) (hV : ∀ e, p e ∈ V) :
    R.IsLawfulBelow X (Label.flattenedSource V X.2 p) ∧
      (∀ e, IsShort X.2 (Label.flattenedSource V X.2 p e)) ∧
      (∀ e, Label.IsStronglyCoded X.2 (Label.flattenedSource V X.2 p e)) ∧
      (∀ e, Label.flattenedSource V X.2 p e ≠ ⊤) ∧
      (∀ e, Label.flattenedSource V X.2 p e = ⊥ ↔ p e = ⊥) ∧
      strongDecode V X.2 ∘ Label.flattenedSource V X.2 p = p ∧
      ∀ γ, IsSelfVisible X.2 γ → ∃ τ, IsWitness (stepSuppressor.{u} X.2) τ ∧ (∀ x, τ x ≤ γ) ∧
        ∀ e, τ (Label.flattenedSource V X.2 p e) = min (p e) γ :=
  ⟨hp.flattenedSource le_rfl, isShort_flattenedSource, isStronglyCoded_flattenedSource,
    flattenedSource_ne_top, fun _ ↦ flattenedSource_eq_bot_iff,
    funext fun e ↦ strongDecode_flattenedSource (hV e), fun _ hγ ↦
      (exists_isWitness_flattenedSource hγ).imp fun _ ⟨hτ, hle, h⟩ ↦ ⟨hτ, hle, fun e ↦ h e (hV e)⟩⟩

end VaughtConjecture.CellScheme.Rows

end

-- VaughtConjecture.Label.Band
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Label.Cap
-- import VaughtConjecture.Label.Transform

/-!
# The band map and the band rule

Roadmap, Layer 1 (the bounded transformations used by the construction: the band rule; guarded
composition retains its guards); semantic contract, item 3.

Fix ordinals `α` and `β` and a natural number `K`.  The *translation* `translate α β` sends an
ordinal `ν` to `α + (ν - β)` and fixes bottom and the formal top; it carries the band
`[β, β + K]` onto the band `[α, α + K]`, and every ordinal below `β` to `α`.  The *band map*
`bandMap α β K` is the translation capped at `α + K`:

* bottom goes to bottom, and the formal top to `α + K` (`bandMap_bot`, `bandMap_top`);
* an ordinal `ν ≤ β` goes to `α` (`bandMap_coe_of_le`);
* `β + j` goes to `α + min j K` for a natural number `j` (`bandMap_coe_add_natCast`);
* every label at least `β + K` goes to `α + K` (`bandMap_of_le`).

The band map is monotone, lies between `α` and `α + K` off bottom, and, when `α` and `β` are zero
or limits, commutes on the labels `≥ β` with visibility replacement at every threshold `k ≤ K`
(`bandMap_visibilityReplace`).

**The band rule** (`IsWitness.transformsTo_bandMap`).  Let `σ` be a witness bounded by grade `K`
(`VaughtConjecture.Label.Transform`: `(stepSuppressor K, σ)` is a witness), `α` a limit, and `β`
zero or a limit, on a finite family of cells of grades `≤ K`.  If the source labelling `p` is sent
by `σ` below `α` or to the formal top, and to the formal top only from labels `≥ β`, then `p`
transforms to the labelling that keeps the values of `σ ∘ p` below `α` and replaces each formal top
by the band map of its source label.  The shifter (`IsWitness.band`) keeps the values of `σ` below
`α` capped at a permitted cutoff `c`, self-visible at `K`, that bounds the finitely many values
used; it applies the band map to the labels `≥ β` sent to `α` or above, and sends the remaining
labels to `c`.

**The splice of two witnesses** (`TransformsTo.splice_bandMap`).  On a finite family of cells of
grades at most `K`, if a source transforms to `q`, with values below a limit `β` or the formal top,
and to `r`, at least `μ` (zero or a limit) where `q` is the formal top, then it transforms to the
labelling equal to `q` where `q` is below `β` and to the band map from `μ` to `β` at `K` of `r`
where `q` is the formal top.  The band map keeps self-visibility at the grades at most `K` on the
labels at least `μ` (`isSelfVisible_bandMap`) and is strictly increasing below `μ + K`
(`bandMap_lt_bandMap`).

## References

The band rule is the post-composition, in the proof of [Kni26, Lemma 5.3.5], for the row of the
*top-witness cell* (the cell of full scope and grade `K` labelled by the formal top), and the band
map is the map it composes with; the rows of the other cells labelled by the formal top need a
splice of two witnesses with the same source (roadmap, Layer 3, 3.1), stated here in a general
form (`TransformsTo.splice_bandMap`).  The transformation relation is [Kni26, Definition 2.3.9].
-/

universe u

namespace VaughtConjecture.Label

open Order

variable {D : Type*} {grade : D → ℕ} {p q : D → Label.{u}}
  {σ : Label.{u} → Label.{u}} {α β ν : Ordinal.{u}} {K k i : ℕ} {x c : Label.{u}}

/-! ### Translation -/

/-- Translation of labels from `β` to `α`: an ordinal `ν` goes to `α + (ν - β)` (so every
ordinal `≤ β` goes to `α`), and bottom and the formal top are fixed. -/
noncomputable def translate (α β : Ordinal.{u}) : Label.{u} → Label.{u} :=
  WithBot.map (WithTop.map fun ν ↦ α + (ν - β))

/-- Translation fixes bottom. -/
@[simp] theorem translate_bot (α β : Ordinal.{u}) : translate α β (⊥ : Label.{u}) = ⊥ := rfl

/-- Translation fixes the formal top. -/
@[simp] theorem translate_top (α β : Ordinal.{u}) : translate α β (⊤ : Label.{u}) = ⊤ := rfl

/-- Translation of an ordinal label. -/
@[simp] theorem translate_coe (α β ν : Ordinal.{u}) :
    translate α β (ν : Label.{u}) = ((α + (ν - β) : Ordinal.{u}) : Label.{u}) := rfl

/-- Translation is monotone. -/
theorem monotone_translate (α β : Ordinal.{u}) : Monotone (translate α β) := by
  have h : Monotone fun ν : Ordinal.{u} ↦ α + (ν - β) := fun a b h ↦
    (add_le_add_iff_left α).mpr (Ordinal.sub_le.mpr (h.trans (Ordinal.le_add_sub b β)))
  exact h.withTop_map.withBot_map

/-- Translation sends every label other than bottom to a label at least `α`. -/
theorem coe_le_translate (hx : x ≠ ⊥) : (α : Label.{u}) ≤ translate α β x := by
  induction x using recBotCoeTop with
  | bot => exact absurd rfl hx
  | coe ν => exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr le_self_add)
  | top => exact le_top

/-- When `α` and `β` are zero or limits, translation from `β` to `α` commutes with visibility
replacement on the labels `≥ β`. -/
theorem translate_visibilityReplace (hα : IsSuccPrelimit α) (hβ : IsSuccPrelimit β)
    (hx : (β : Label.{u}) ≤ x) (k i : ℕ) :
    translate α β (visibilityReplace k i x) = visibilityReplace k i (translate α β x) := by
  induction x using recBotCoeTop with
  | bot => rfl
  | coe ν =>
    obtain ⟨δ, rfl⟩ : ∃ δ, ν = β + δ :=
      ⟨ν - β,
        (Ordinal.add_sub_cancel_of_le (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hx))).symm⟩
    simp only [visibilityReplace_coe, translate_coe]
    rw [Ordinal.visibilityReplace_add hβ, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel,
      Ordinal.visibilityReplace_add hα]
  | top => rfl

/-! ### The band map -/

/-- The band map from `β` to `α` at `K`: the translation from `β` to `α` capped at
`α + K`.  It sends bottom to bottom, an ordinal `ν ≤ β` to `α`, `β + j` to `α + min j K`, and
every label at least `β + K`, including the formal top, to `α + K`. -/
noncomputable def bandMap (α β : Ordinal.{u}) (K : ℕ) (x : Label.{u}) : Label.{u} :=
  min (translate α β x) ((α + K : Ordinal.{u}) : Label.{u})

/-- The band map fixes bottom. -/
@[simp] theorem bandMap_bot (α β : Ordinal.{u}) (K : ℕ) : bandMap α β K ⊥ = ⊥ := by
  simp [bandMap]

/-- The band map sends the formal top to `α + K`. -/
@[simp] theorem bandMap_top (α β : Ordinal.{u}) (K : ℕ) :
    bandMap α β K ⊤ = ((α + K : Ordinal.{u}) : Label.{u}) := by
  simp only [bandMap, translate_top, min_eq_right le_top]

/-- The band map sends an ordinal `ν` to `α + min (ν - β) K`. -/
@[simp] theorem bandMap_coe (α β : Ordinal.{u}) (K : ℕ) (ν : Ordinal.{u}) :
    bandMap α β K ν = ((α + min (ν - β) K : Ordinal.{u}) : Label.{u}) := by
  rw [bandMap, translate_coe, ← min_add_add_left, WithTop.coe_min, WithBot.coe_min]

/-- The band map sends every ordinal `ν ≤ β` to `α`. -/
theorem bandMap_coe_of_le (h : ν ≤ β) (K : ℕ) : bandMap α β K ν = α := by
  rw [bandMap_coe, Ordinal.sub_eq_zero_iff_le.mpr h, min_eq_left (by simp), add_zero]

/-- The band map sends `β + j` to `α + min j K`. -/
theorem bandMap_coe_add_natCast (K j : ℕ) :
    bandMap α β K ((β + j : Ordinal.{u}) : Label.{u}) =
      ((α + (min j K : ℕ) : Ordinal.{u}) : Label.{u}) := by
  rw [bandMap_coe, Ordinal.add_sub_cancel, Nat.mono_cast.map_min]

/-- The band map sends every label at least `β + K` to `α + K`. -/
theorem bandMap_of_le (h : ((β + K : Ordinal.{u}) : Label.{u}) ≤ x) :
    bandMap α β K x = ((α + K : Ordinal.{u}) : Label.{u}) := by
  refine min_eq_right ((monotone_translate α β h).trans' ?_)
  rw [translate_coe, Ordinal.add_sub_cancel]

/-- The band map is monotone. -/
theorem monotone_bandMap (α β : Ordinal.{u}) (K : ℕ) : Monotone (bandMap α β K) :=
  (monotone_translate α β).min monotone_const

/-- The band map sends every label other than bottom to a label at least `α`. -/
theorem coe_le_bandMap (hx : x ≠ ⊥) : (α : Label.{u}) ≤ bandMap α β K x :=
  le_min (coe_le_translate hx) (coe_le_coe_add α K)

/-- The band map is at most `α + K`. -/
theorem bandMap_le (x : Label.{u}) : bandMap α β K x ≤ ((α + K : Ordinal.{u}) : Label.{u}) :=
  min_le_right _ _

/-- When `α` and `β` are zero or limits, the band map commutes on the labels `≥ β` with
visibility replacement at every threshold `k ≤ K` and every value `i ≤ k`. -/
theorem bandMap_visibilityReplace (hα : IsSuccPrelimit α) (hβ : IsSuccPrelimit β) (hk : k ≤ K)
    (hi : i ≤ k) (hx : (β : Label.{u}) ≤ x) :
    bandMap α β K (visibilityReplace k i x) = visibilityReplace k i (bandMap α β K x) := by
  rw [bandMap, bandMap, translate_visibilityReplace hα hβ hx,
    visibilityReplace_min_of_isSelfVisible hi (isSelfVisible_coe_add hα hk)]

/-! ### The band rule -/

/-- **The band shifter.**  Let `σ` be a witness bounded by grade `K`, let `α` and `β` be zero or
limits, and let `c` be a permitted cutoff at stage `α` that is self-visible at `K`.
The shifter that caps the values of `σ` below `α` at `c`, applies the band map from `β` to `α` at
`K` to the labels `≥ β` that `σ` sends to `α` or above, and sends the remaining labels to `c`, is
a witness bounded by grade `K`. -/
theorem IsWitness.band (hσ : IsWitness (stepSuppressor K) σ) (hα : IsSuccPrelimit α)
    (hβ : IsSuccPrelimit β) (hc : IsPermittedCutoff α c) (hcK : IsSelfVisible K c) :
    IsWitness (stepSuppressor K) fun x ↦
      if σ x < α then min (σ x) c else if (β : Label.{u}) ≤ x then bandMap α β K x else c := by
  set τ : Label.{u} → Label.{u} := fun x ↦
    if σ x < α then min (σ x) c else if (β : Label.{u}) ≤ x then bandMap α β K x else c
  have hge (x : Label.{u}) (hx : ¬ σ x < α) : c ≤ τ x := by
    simp only [τ, ite_eq_right hx]
    split_ifs with hβx
    · exact hc.2.le.trans (coe_le_bandMap ((WithBot.bot_lt_coe _).trans_le hβx).ne')
    · exact le_rfl
  refine ⟨hσ.antitone, hσ.isSelfVisible, ?_, fun x y hxy ↦ ?_, fun x k hx i hi ↦ ?_⟩
  · simp [τ, hσ.map_bot]
  · by_cases hy : σ y < α
    · have hx : σ x < α := (hσ.monotone hxy).trans_lt hy
      simp only [τ, ite_eq_left hx, ite_eq_left hy]
      exact min_le_min_right _ (hσ.monotone hxy)
    by_cases hx : σ x < α
    · exact (by simp only [τ, ite_eq_left hx]; exact min_le_right _ _ : τ x ≤ c).trans (hge y hy)
    simp only [τ, ite_eq_right hx, ite_eq_right hy]
    split_ifs with hβx hβy hβy
    · exact monotone_bandMap α β K hxy
    · exact absurd (hβx.trans hxy) hβy
    · exact hc.2.le.trans (coe_le_bandMap ((WithBot.bot_lt_coe _).trans_le hβy).ne')
    · exact le_rfl
  · rcases le_or_gt k K with hk | hk
    · have hcomm := hσ.visibilityReplace_comm x k (by simp [hk]) i hi
      have hlt : σ (visibilityReplace k i x) < α ↔ σ x < α := by
        rw [hcomm, visibilityReplace_lt_iff hα]
      have hβ' : (β : Label.{u}) ≤ visibilityReplace k i x ↔ (β : Label.{u}) ≤ x := by
        simpa only [not_lt] using (visibilityReplace_lt_iff hβ (k := k) (i := i) (x := x)).not
      simp only [τ]
      by_cases hσx : σ x < α
      · rw [ite_eq_left (hlt.mpr hσx), ite_eq_left hσx, hcomm,
          visibilityReplace_min_of_isSelfVisible hi (hcK.mono hk)]
      rw [ite_eq_right (mt hlt.mp hσx), ite_eq_right hσx]
      by_cases hβx : (β : Label.{u}) ≤ x
      · rw [ite_eq_left (hβ'.mpr hβx), ite_eq_left hβx, bandMap_visibilityReplace hα hβ hk hi hβx]
      · rw [ite_eq_right (mt hβ'.mp hβx), ite_eq_right hβx, (hcK.mono hk).visibilityReplace_eq]
    · rw [stepSuppressor_of_lt hk, le_bot_iff] at hx
      have hσx : σ x < α := by_contra fun h ↦ (hc.1.trans_le (hge x h)).ne' hx
      have hσx' : σ x = ⊥ := by
        simp only [τ, ite_eq_left hσx] at hx
        exact (min_eq_bot.mp hx).resolve_right hc.1.ne'
      have hvr := hσ.visibilityReplace_comm x k (hσx' ▸ bot_le) i hi
      rw [hσx', visibilityReplace_bot] at hvr
      rw [hx, visibilityReplace_bot]
      simp only [τ, hvr, ite_eq_left (WithBot.bot_lt_coe _), min_eq_left bot_le]

/-- **The band rule.**  Let `σ` be a witness bounded by grade `K`, let `α` be a limit and `β`
zero or a limit, and let the family of cells be finite with all grades `≤ K`.
Suppose that `σ` sends each source label `p d` below `α` or to the formal top, and to the formal
top only when `β ≤ p d`.  Then `p` transforms to any labelling `q` that agrees with `σ ∘ p` where
it is below `α` and is the band map of the source label where `σ ∘ p` is the formal top.  This is
the post-composition for the row of the top-witness cell in the proof of [Kni26, Lemma 5.3.5]; the
rows of the other cells labelled by the formal top need a splice of two witnesses (the band map
applied to a row `r` with `p ⇒ r`, at grades `≤ J ≤ K`), `TransformsTo.splice_bandMap`. -/
theorem IsWitness.transformsTo_bandMap [Finite D] (hσ : IsWitness (stepSuppressor K) σ)
    (hα : IsSuccLimit α) (hβ : IsSuccPrelimit β) (hgr : ∀ d, grade d ≤ K)
    (hbound : ∀ d, σ (p d) < α ∨ σ (p d) = ⊤) (hlow : ∀ d, σ (p d) < α → q d = σ (p d))
    (htop : ∀ d, σ (p d) = ⊤ → (β : Label.{u}) ≤ p d ∧ q d = bandMap α β K (p d)) :
    TransformsTo grade p q := by
  obtain ⟨c, h0c, hcα, hcK, hbd⟩ := exists_isSelfVisible_bound hα.isSuccPrelimit K
    (b := ((0 : Ordinal.{u}) : Label.{u}))
    (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hα.pos)) (σ ∘ p)
  refine ⟨_, _, hσ.band hα.isSuccPrelimit hβ ⟨(WithBot.bot_lt_coe _).trans_le h0c, hcα⟩ hcK,
    fun d ↦ ?_⟩
  rw [stepSuppressor_of_le (hgr d), min_top_right]
  rcases hbound d with hd | hd
  · rw [ite_eq_left hd, hlow d hd]
    exact (min_eq_left (hbd d hd)).symm
  · obtain ⟨hβd, hqd⟩ := htop d hd
    rw [ite_eq_right (hd ▸ not_top_lt), ite_eq_left hβd, hqd]

/-! ### The splice of two witnesses -/

section Splice

variable {D : Type*} {grade : D → ℕ} {e q r T : D → Label.{u}} {β μ : Ordinal.{u}} {K : ℕ}

/-- A label between an ordinal and a stage is an ordinal below the stage. -/
private theorem exists_coe_eq_of_le_of_lt {x : Label.{u}} {o : Ordinal.{u}}
    (h₀ : (o : Label.{u}) ≤ x) (h : x < β) : ∃ ν : Ordinal.{u}, x = ν ∧ ν < β := by
  induction x using recBotCoeTop with
  | bot => exact absurd h₀ (not_le.mpr (WithBot.bot_lt_coe _))
  | coe ν => exact ⟨ν, rfl, WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h)⟩
  | top => exact absurd h (not_lt.mpr le_top)

/-- On the labels at least `μ`, the band map at `K` keeps self-visibility at every `n ≤ K`. -/
theorem isSelfVisible_bandMap (hβ : IsSuccPrelimit β) (hμ : IsSuccPrelimit μ) {n : ℕ}
    (hn : n ≤ K) {y : Label.{u}} (hy : (μ : Label.{u}) ≤ y) (hv : IsSelfVisible n y) :
    IsSelfVisible n (bandMap β μ K y) := by
  unfold IsSelfVisible
  rw [← bandMap_visibilityReplace hβ hμ hn le_rfl hy, hv.visibilityReplace_eq]

/-- **The band map is strictly increasing below `μ + K`**: if `μ ≤ z < μ + K` and `z < y`, then
the band map at `K` is larger at `y` than at `z`. -/
theorem bandMap_lt_bandMap {y z : Label.{u}} (hz : (μ : Label.{u}) ≤ z)
    (hzK : z < ((μ + K : Ordinal.{u}) : Label.{u})) (hzy : z < y) :
    bandMap β μ K z < bandMap β μ K y := by
  obtain ⟨ν, rfl, -⟩ := exists_coe_eq_of_le_of_lt hz hzK
  have hν₁ : μ ≤ ν := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hz)
  have hν₂ : ν < μ + K := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hzK)
  obtain ⟨j, rfl⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0 hν₁
    (hν₂.trans (add_lt_add_right (Ordinal.natCast_lt_omega0 K) μ))
  have hjK : j < K := by
    have := (add_lt_add_iff_left μ).mp hν₂
    exact_mod_cast this
  have hy : ((μ + (j + 1 : ℕ) : Ordinal.{u}) : Label.{u}) ≤ y := by
    rw [Nat.cast_add_one, ← add_assoc]
    exact not_lt.mp fun h ↦ hzy.not_ge (lt_coe_add_one_iff.mp h)
  refine lt_of_lt_of_le ?_ (monotone_bandMap β μ K hy)
  rw [bandMap_coe_add_natCast, bandMap_coe_add_natCast, min_eq_left hjK.le,
    min_eq_left (Nat.succ_le_of_lt hjK)]
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ((add_lt_add_iff_left β).mpr
    (by exact_mod_cast j.lt_succ_self)))

/-- **The splice of two witnesses with the same source.**  Let `β` be a limit and `μ` zero or a
limit, and let the family of cells be finite with all grades at most `K`.  Let the source `e`
transform to `q`, whose values are below `β` or the formal top, and to `r`, which is at least `μ`
at every cell where `q` is the formal top.  Then `e` transforms to every labelling `T` that agrees
with `q` where `q` is below `β` and is the band map of `r` (from `μ` to `β` at `K`) where `q` is
the formal top. -/
theorem TransformsTo.splice_bandMap [Finite D] (hβ : IsSuccLimit β) (hμ : IsSuccPrelimit μ)
    (hgr : ∀ d, grade d ≤ K) (h₁ : TransformsTo grade e q) (h₂ : TransformsTo grade e r)
    (hq : ∀ d, q d < β ∨ q d = ⊤) (hr : ∀ d, q d = ⊤ → (μ : Label.{u}) ≤ r d)
    (hlow : ∀ d, q d < β → T d = q d) (htop : ∀ d, q d = ⊤ → T d = bandMap β μ K (r d)) :
    TransformsTo grade e T := by
  classical
  obtain ⟨g₁, σ₁, hw₁, heq₁⟩ := h₁
  obtain ⟨g₂, σ₂, hw₂, heq₂⟩ := h₂
  have hβ' := hβ.isSuccPrelimit
  have h0β : ((0 : Ordinal.{u}) : Label.{u}) < β :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hβ.pos)
  -- two cutoffs `c₀ < c` below `β`, self-visible at `K`, with `c₀` above the values of `q` below
  -- `β`
  obtain ⟨c₀', h0c₀, hc₀β, hc₀K, hbd⟩ := exists_isSelfVisible_bound hβ' K h0β q
  obtain ⟨ν₀, rfl, hν₀β⟩ := exists_coe_eq_of_le_of_lt h0c₀ hc₀β
  obtain ⟨ν, hν₀ν, hνβ, hνK⟩ := exists_lt_lt_isSelfVisible hβ' hν₀β K
  have hc₀c : (ν₀ : Label.{u}) < ν := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hν₀ν)
  have hcβ : (ν : Label.{u}) < β := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hνβ)
  have hcband (y : Label.{u}) (hy : (μ : Label.{u}) ≤ y) : (ν : Label.{u}) < bandMap β μ K y :=
    hcβ.trans_le (coe_le_bandMap ((WithBot.bot_lt_coe _).trans_le hy).ne')
  set σ : Label.{u} → Label.{u} := fun x ↦
    if σ₁ x < β then min (σ₁ x) ν
    else if (μ : Label.{u}) ≤ σ₂ x then bandMap β μ K (σ₂ x) else ν with hσdef
  set g : ℕ → Label.{u} := fun n ↦
    if K < n then ⊥
    else if g₁ n = ⊤ then (if (μ : Label.{u}) ≤ g₂ n then bandMap β μ K (g₂ n) else ν₀)
    else min (g₁ n) ν₀ with hgdef
  -- the three values of the shifter
  have hσlow (x : Label.{u}) (hx : σ₁ x < β) : σ x = min (σ₁ x) ν := ite_eq_left hx
  have hσband (x : Label.{u}) (hx : ¬ σ₁ x < β) (h2 : (μ : Label.{u}) ≤ σ₂ x) :
      σ x = bandMap β μ K (σ₂ x) :=
    (ite_eq_right hx).trans (ite_eq_left h2)
  have hσc (x : Label.{u}) (hx : ¬ σ₁ x < β) (h2 : ¬ (μ : Label.{u}) ≤ σ₂ x) : σ x = ν :=
    (ite_eq_right hx).trans (ite_eq_right h2)
  -- the four values of the suppressor
  have hgK (n : ℕ) (hn : K < n) : g n = ⊥ := ite_eq_left hn
  have hgB (n : ℕ) (hn : n ≤ K) (h1 : g₁ n = ⊤) (h2 : (μ : Label.{u}) ≤ g₂ n) :
      g n = bandMap β μ K (g₂ n) :=
    (ite_eq_right (not_lt.mpr hn)).trans ((ite_eq_left h1).trans (ite_eq_left h2))
  have hgC (n : ℕ) (hn : n ≤ K) (h1 : g₁ n = ⊤) (h2 : ¬ (μ : Label.{u}) ≤ g₂ n) : g n = ν₀ :=
    (ite_eq_right (not_lt.mpr hn)).trans ((ite_eq_left h1).trans (ite_eq_right h2))
  have hgA (n : ℕ) (hn : n ≤ K) (h1 : g₁ n ≠ ⊤) : g n = min (g₁ n) ν₀ :=
    (ite_eq_right (not_lt.mpr hn)).trans (ite_eq_right h1)
  have hσge (x : Label.{u}) (hx : ¬ σ₁ x < β) : (ν : Label.{u}) ≤ σ x := by
    by_cases h2 : (μ : Label.{u}) ≤ σ₂ x
    · rw [hσband x hx h2]
      exact (hcband _ h2).le
    · rw [hσc x hx h2]
  have hgge (n : ℕ) (hn : n ≤ K) (h1 : g₁ n = ⊤) : (ν₀ : Label.{u}) ≤ g n := by
    by_cases h2 : (μ : Label.{u}) ≤ g₂ n
    · rw [hgB n hn h1 h2]
      exact (hc₀c.trans (hcband _ h2)).le
    · rw [hgC n hn h1 h2]
  have hw : IsWitness g σ := by
    refine ⟨fun n n' hnn' ↦ ?_, fun n ↦ ?_, ?_, fun x y hxy ↦ ?_, fun x k hx i hi ↦ ?_⟩
    · -- the suppressor is antitone
      by_cases hn' : K < n'
      · rw [hgK n' hn']
        exact bot_le
      have hn'K : n' ≤ K := not_lt.mp hn'
      have hn : n ≤ K := hnn'.trans hn'K
      by_cases h1' : g₁ n' = ⊤
      · have h1 : g₁ n = ⊤ := top_le_iff.mp (h1' ▸ hw₁.antitone hnn')
        by_cases h2' : (μ : Label.{u}) ≤ g₂ n'
        · rw [hgB n' hn'K h1' h2', hgB n hn h1 (h2'.trans (hw₂.antitone hnn'))]
          exact monotone_bandMap β μ K (hw₂.antitone hnn')
        · rw [hgC n' hn'K h1' h2']
          exact hgge n hn h1
      · have hle : g n' ≤ ν₀ := by
          rw [hgA n' hn'K h1']
          exact min_le_right _ _
        by_cases h1 : g₁ n = ⊤
        · exact hle.trans (hgge n hn h1)
        · rw [hgA n' hn'K h1', hgA n hn h1]
          exact min_le_min_right _ (hw₁.antitone hnn')
    · -- every value of the suppressor is self-visible at its grade
      by_cases hn : K < n
      · rw [hgK n hn]
        exact isSelfVisible_bot n
      have hnK : n ≤ K := not_lt.mp hn
      by_cases h1 : g₁ n = ⊤
      · by_cases h2 : (μ : Label.{u}) ≤ g₂ n
        · rw [hgB n hnK h1 h2]
          exact isSelfVisible_bandMap hβ' hμ hnK h2 (hw₂.isSelfVisible n)
        · rw [hgC n hnK h1 h2]
          exact hc₀K.mono hnK
      · rw [hgA n hnK h1]
        exact (hw₁.isSelfVisible n).min (hc₀K.mono hnK)
    · -- the shifter fixes bottom
      rw [hσlow ⊥ (by rw [hw₁.map_bot]; exact WithBot.bot_lt_coe _), hw₁.map_bot]
      exact min_eq_left bot_le
    · -- the shifter is monotone
      by_cases hy : σ₁ y < β
      · have hx : σ₁ x < β := (hw₁.monotone hxy).trans_lt hy
        rw [hσlow x hx, hσlow y hy]
        exact min_le_min_right _ (hw₁.monotone hxy)
      by_cases hx : σ₁ x < β
      · exact (hσlow x hx ▸ min_le_right _ _).trans (hσge y hy)
      by_cases h2x : (μ : Label.{u}) ≤ σ₂ x
      · have h2y : (μ : Label.{u}) ≤ σ₂ y := h2x.trans (hw₂.monotone hxy)
        rw [hσband x hx h2x, hσband y hy h2y]
        exact monotone_bandMap β μ K (hw₂.monotone hxy)
      · rw [hσc x hx h2x]
        exact hσge y hy
    · -- the shifter commutes with visibility replacement under the guard
      rcases lt_or_ge K k with hk | hk
      · -- above `K` the suppressor is bottom, so `σ x = ⊥`, hence `σ₁ x = ⊥`
        rw [hgK k hk, le_bot_iff] at hx
        have hx1 : σ₁ x < β := by
          by_contra h
          exact (WithBot.bot_lt_coe _).ne' (le_bot_iff.mp (hx ▸ hσge x h))
        rw [hσlow x hx1] at hx
        have hx1' : σ₁ x = ⊥ :=
          (min_eq_bot.mp hx).resolve_right (WithBot.bot_lt_coe _).ne'
        have hc := hw₁.visibilityReplace_comm x k (hx1' ▸ bot_le) i hi
        rw [hx1', visibilityReplace_bot] at hc
        rw [hσlow _ (hc ▸ WithBot.bot_lt_coe _), hc, hσlow x hx1, hx1', min_eq_left bot_le,
          visibilityReplace_bot]
      have hsub (y : Label.{u}) (hy : σ₁ y < β) (hyg : σ₁ y ≤ g₁ k) :
          σ (visibilityReplace k i y) = visibilityReplace k i (σ y) := by
        have hc := hw₁.visibilityReplace_comm y k hyg i hi
        have hlt : σ₁ (visibilityReplace k i y) < β := by
          rw [hc, visibilityReplace_lt_iff hβ']
          exact hy
        rw [hσlow _ hlt, hσlow y hy, hc]
        exact (visibilityReplace_min_of_isSelfVisible hi (hνK.mono hk) _).symm
      by_cases hx1 : σ₁ x < β
      · refine hsub x hx1 ?_
        by_cases hg1 : g₁ k = ⊤
        · rw [hg1]
          exact le_top
        rw [hgA k hk hg1, hσlow x hx1] at hx
        have hxc : σ₁ x < ν := by
          by_contra h
          rw [min_eq_right (not_lt.mp h)] at hx
          exact (hx.trans (min_le_right _ _)).not_gt hc₀c
        rw [min_eq_left hxc.le] at hx
        exact hx.trans (min_le_left _ _)
      -- here `σ₁ x ≥ β`, so the guard forces `g₁ k = ⊤` and `μ ≤ g₂ k`
      have hcx : (ν : Label.{u}) ≤ σ x := hσge x hx1
      have hg1 : g₁ k = ⊤ := by
        by_contra hg1
        rw [hgA k hk hg1] at hx
        exact (hcx.trans (hx.trans (min_le_right _ _))).not_gt hc₀c
      have hg2 : (μ : Label.{u}) ≤ g₂ k := by
        by_contra hg2
        rw [hgC k hk hg1 hg2] at hx
        exact (hcx.trans hx).not_gt hc₀c
      rw [hgB k hk hg1 hg2] at hx
      have hc1 := hw₁.visibilityReplace_comm x k (hg1 ▸ le_top) i hi
      have hx1' : ¬ σ₁ (visibilityReplace k i x) < β := by
        rw [hc1, visibilityReplace_lt_iff hβ']
        exact hx1
      by_cases hx2 : (μ : Label.{u}) ≤ σ₂ x
      · rw [hσband x hx1 hx2] at hx ⊢
        rcases le_or_gt (σ₂ x) (g₂ k) with h22 | h22
        · have hc2 := hw₂.visibilityReplace_comm x k h22 i hi
          have hx2' : (μ : Label.{u}) ≤ σ₂ (visibilityReplace k i x) := by
            rw [hc2]
            exact not_lt.mp fun h ↦ not_lt.mpr hx2 ((visibilityReplace_lt_iff hμ).mp h)
          rw [hσband _ hx1' hx2', hc2]
          exact bandMap_visibilityReplace hβ' hμ hk hi hx2
        · have h22' := hw₂.lt_apply_visibilityReplace h22 hi
          by_cases hK : ((μ + K : Ordinal.{u}) : Label.{u}) ≤ g₂ k
          · rw [hσband _ hx1' (hg2.trans h22'.le), bandMap_of_le (hK.trans h22'.le),
              bandMap_of_le (hK.trans h22.le), (isSelfVisible_coe_add hβ' hk).visibilityReplace_eq]
          · exact absurd hx (not_le.mpr (bandMap_lt_bandMap hg2 (not_le.mp hK) h22))
      · have h22 : σ₂ x ≤ g₂ k := (not_le.mp hx2).le.trans hg2
        have hc2 := hw₂.visibilityReplace_comm x k h22 i hi
        have hx2' : ¬ (μ : Label.{u}) ≤ σ₂ (visibilityReplace k i x) := by
          rw [hc2, not_le, visibilityReplace_lt_iff hμ]
          exact not_le.mp hx2
        rw [hσc _ hx1' hx2', hσc x hx1 hx2]
        exact ((hνK.mono hk).visibilityReplace_eq i).symm
  refine ⟨g, σ, hw, fun d ↦ ?_⟩
  have hdK := hgr d
  rcases hq d with hqd | hqd
  · -- a cell where `q` is below `β`
    have hqc₀ : q d ≤ ν₀ := hbd d hqd
    rw [hlow d hqd]
    rw [heq₁ d] at hqd hqc₀ ⊢
    by_cases hb : g₁ (grade d) = ⊤
    · rw [hb, min_top_right] at hqd hqc₀ ⊢
      rw [hσlow _ hqd, min_eq_left (hqc₀.trans hc₀c.le)]
      exact (min_eq_left (hqc₀.trans (hgge _ hdK hb))).symm
    rw [hgA _ hdK hb]
    by_cases ha : σ₁ (e d) < β
    · rw [hσlow _ ha, min_min_min_comm, min_eq_right hc₀c.le]
      exact (min_eq_left hqc₀).symm
    · have hmin : min (σ₁ (e d)) (g₁ (grade d)) = g₁ (grade d) :=
        min_eq_right (not_lt.mp fun h ↦ ha (lt_of_eq_of_lt (min_eq_left h.le).symm hqd))
      rw [hmin] at hqc₀ ⊢
      rw [min_eq_left hqc₀]
      exact (min_eq_right (hqc₀.trans (hc₀c.le.trans (hσge _ ha)))).symm
  · -- a cell where `q` is the formal top
    have hμr := hr d hqd
    rw [htop d hqd, heq₂ d]
    rw [heq₂ d] at hμr
    rw [heq₁ d] at hqd
    obtain ⟨ha, hb⟩ := min_eq_top.mp hqd
    have hμa : (μ : Label.{u}) ≤ σ₂ (e d) := hμr.trans (min_le_left _ _)
    have hμb : (μ : Label.{u}) ≤ g₂ (grade d) := hμr.trans (min_le_right _ _)
    rw [hσband _ (by rw [ha]; exact not_top_lt) hμa, hgB _ hdK hb hμb]
    exact (monotone_bandMap β μ K).map_min

end Splice

end VaughtConjecture.Label

end

-- VaughtConjecture.Label.BlockCode
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Finset.Max
-- import VaughtConjecture.Label.Transform

/-!
# Block codes: relabelling finitely many blocks by a witness

Roadmap, Layer 3 (the template of the growth construction).

A **block code** (`Label.BlockCode`) relabels the blocks of labels: it assigns to a block `μ` (an
ordinal `ω * b`) either no target, sending the block to `⊥`, or a target strip `Λ μ = l` (zero or a
limit), monotonically, strictly on the **listed** blocks; on a listed block the finite part is
kept up to `N`, on an unlisted block with a target the whole block goes to `l + N`; the formal top
goes to a code `htop` whose finite part is at least `R < N`, above every `l + N`.  The code
(`Label.BlockCode.code`) is monotone (`Label.BlockCode.monotone_code`), fixes `⊥`, and commutes
with visibility replacement at every threshold `k ≤ R` with every value `i ≤ k`
(`Label.BlockCode.code_visibilityReplace`); so it is a witness bounded by the grade `R`
(`Label.BlockCode.isWitness_code`).

## References

Visibility replacement is [Kni26, Definition 2.2.3].
-/

universe u

namespace VaughtConjecture.Label

open Ordinal

/-- The finite part of an ordinal, as a natural number: `o % ω`. -/
noncomputable def finNat (o : Ordinal.{u}) : ℕ :=
  Classical.choose (lt_omega0.mp (Ordinal.mod_lt o omega0_ne_zero))

theorem finNat_spec (o : Ordinal.{u}) : o % ω = (finNat o : Ordinal.{u}) :=
  Classical.choose_spec (lt_omega0.mp (Ordinal.mod_lt o omega0_ne_zero))

/-- The block of an ordinal: `ω * (o / ω)`, zero or a limit. -/
noncomputable def blockOf (o : Ordinal.{u}) : Ordinal.{u} := ω * (o / ω)

theorem isSuccPrelimit_blockOf (o : Ordinal.{u}) : Order.IsSuccPrelimit (blockOf o) :=
  isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _)

theorem blockOf_add_finNat (o : Ordinal.{u}) : blockOf o + finNat o = o := by
  rw [blockOf, ← finNat_spec, Ordinal.div_add_mod]

/-- The block of a block start plus a natural number is the block start. -/
theorem blockOf_add_natCast {l : Ordinal.{u}} (hl : Order.IsSuccPrelimit l) (n : ℕ) :
    blockOf (l + n) = l := by
  obtain ⟨b, rfl⟩ := isSuccPrelimit_iff_omega0_dvd.mp hl
  rw [blockOf, Ordinal.mul_add_div _ omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 n), add_zero]

/-- The finite part of a block start plus a natural number is that number. -/
theorem finNat_add_natCast {l : Ordinal.{u}} (hl : Order.IsSuccPrelimit l) (n : ℕ) :
    finNat (l + n) = n := by
  have h := blockOf_add_finNat (l + n)
  rw [blockOf_add_natCast hl] at h
  exact_mod_cast (add_left_cancel h)

/-- Visibility replacement of an ordinal in its block. -/
theorem visibilityReplace_eq_blockOf (k i : ℕ) (o : Ordinal.{u}) :
    Ordinal.visibilityReplace k i o =
      blockOf o + ((if finNat o < k then i else finNat o : ℕ) : Ordinal.{u}) := by
  conv_lhs => rw [← blockOf_add_finNat o]
  rw [Ordinal.visibilityReplace_add (isSuccPrelimit_blockOf o), Ordinal.visibilityReplace_natCast]
  split_ifs <;> rfl

/-- A block start plus `n` is below a larger block start plus `m`. -/
theorem add_natCast_lt_of_lt {l l' : Ordinal.{u}} (hl' : Order.IsSuccPrelimit l') (h : l < l')
    (n : ℕ) : l + n < l' :=
  hl'.add_natCast_lt h n

/-- **A block code.** -/
structure BlockCode : Type (u + 1) where
  /-- The listed-offset bound. -/
  N : ℕ
  /-- The grade through which the code commutes. -/
  R : ℕ
  R_lt_N : R < N
  /-- The target strip of a block, if any. -/
  Λ : Ordinal.{u} → Option Ordinal.{u}
  /-- The listed blocks. -/
  listed : Ordinal.{u} → Prop
  [dec : DecidablePred listed]
  /-- The top code. -/
  htop : Ordinal.{u}
  R_le_htop : R ≤ finNat htop
  Λ_limit : ∀ μ l, Λ μ = some l → Order.IsSuccPrelimit l
  Λ_le : ∀ μ l, Λ μ = some l → l + N ≤ htop
  low_down : ∀ μ μ', μ ≤ μ' → Λ μ' = none → Λ μ = none
  Λ_mono : ∀ μ μ' l l', μ ≤ μ' → Λ μ = some l → Λ μ' = some l' → l ≤ l'
  Λ_strict : ∀ μ μ' l l', μ < μ' → listed μ' → Λ μ = some l → Λ μ' = some l' → l < l'

namespace BlockCode

variable (B : BlockCode.{u})

attribute [instance] BlockCode.dec

/-- The offset kept on a value: its finite part up to `N` on a listed block, `N` otherwise. -/
noncomputable def off (a : Ordinal.{u}) : ℕ :=
  if B.listed (blockOf a) then min (finNat a) B.N else B.N

theorem off_le_N (a : Ordinal.{u}) : B.off a ≤ B.N := by
  unfold off; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- The code of an ordinal label. -/
noncomputable def codeOrd (a : Ordinal.{u}) : Label.{u} :=
  match B.Λ (blockOf a) with
  | none => ⊥
  | some l => ((l + B.off a : Ordinal.{u}) : Label.{u})

/-- **The code.** -/
noncomputable def code (x : Label.{u}) : Label.{u} :=
  match x with
  | none => ⊥
  | some none => ((B.htop : Ordinal.{u}) : Label.{u})
  | some (some a) => B.codeOrd a

@[simp] theorem code_bot : B.code ⊥ = ⊥ := rfl

@[simp] theorem code_top : B.code ⊤ = ((B.htop : Ordinal.{u}) : Label.{u}) := rfl

@[simp] theorem code_coe (a : Ordinal.{u}) : B.code (a : Label.{u}) = B.codeOrd a := rfl

theorem codeOrd_of_none {a : Ordinal.{u}} (h : B.Λ (blockOf a) = none) : B.codeOrd a = ⊥ := by
  unfold codeOrd; rw [h]

theorem codeOrd_of_some {a l : Ordinal.{u}} (h : B.Λ (blockOf a) = some l) :
    B.codeOrd a = ((l + B.off a : Ordinal.{u}) : Label.{u}) := by
  unfold codeOrd; rw [h]

/-- On a listed block with target `l`, a value with finite part at most `N` goes to `l` plus its
finite part. -/
theorem codeOrd_listed {a l : Ordinal.{u}} (hl : B.listed (blockOf a))
    (h : B.Λ (blockOf a) = some l) (hfp : finNat a ≤ B.N) :
    B.codeOrd a = ((l + finNat a : Ordinal.{u}) : Label.{u}) := by
  rw [B.codeOrd_of_some h, off, ite_eq_left hl, min_eq_left hfp]

end BlockCode

theorem coe_le_coe_iff {a b : Ordinal.{u}} : (a : Label.{u}) ≤ (b : Label.{u}) ↔ a ≤ b := by
  rw [WithBot.coe_le_coe, WithTop.coe_le_coe]

theorem blockOf_mono {a b : Ordinal.{u}} (h : a ≤ b) : blockOf a ≤ blockOf b :=
  mul_le_mul_right (Ordinal.div_le_left h ω) ω

/-- Within one block, the order of values is the order of their finite parts. -/
theorem finNat_le_of_le {a b : Ordinal.{u}} (h : a ≤ b) (hab : blockOf a = blockOf b) :
    finNat a ≤ finNat b := by
  have h1 : blockOf b + (finNat a : Ordinal.{u}) = a := hab ▸ blockOf_add_finNat a
  have h2 := blockOf_add_finNat b
  have h3 : blockOf b + (finNat a : Ordinal.{u}) ≤ blockOf b + finNat b := by rw [h1, h2]; exact h
  exact_mod_cast (add_le_add_iff_left _).mp h3

namespace BlockCode

variable (B : BlockCode.{u})

theorem strip_le_htop {μ l : Ordinal.{u}} (h : B.Λ μ = some l) {n : ℕ} (hn : n ≤ B.N) :
    l + n ≤ B.htop :=
  ((add_le_add_iff_left l).mpr (Nat.cast_le.mpr hn)).trans (B.Λ_le μ l h)

/-- **The code is monotone.** -/
theorem monotone_code : Monotone B.code := by
  intro x y hxy
  induction x using Label.recBotCoeTop with
  | bot => exact bot_le
  | top =>
    obtain rfl : y = ⊤ := top_le_iff.mp hxy
    exact le_rfl
  | coe a =>
    induction y using Label.recBotCoeTop with
    | bot => exact absurd (le_bot_iff.mp hxy) (by simp)
    | top =>
      rw [code_coe, code_top]
      rcases h : B.Λ (blockOf a) with _ | l
      · rw [B.codeOrd_of_none h]; exact bot_le
      · rw [B.codeOrd_of_some h, coe_le_coe_iff]
        exact B.strip_le_htop h (B.off_le_N a)
    | coe b =>
      rw [coe_le_coe_iff] at hxy
      rw [code_coe, code_coe]
      have hlp := blockOf_mono hxy
      rcases ha : B.Λ (blockOf a) with _ | l
      · rw [B.codeOrd_of_none ha]; exact bot_le
      rcases hb : B.Λ (blockOf b) with _ | l'
      · exact absurd (B.low_down _ _ hlp hb) (by rw [ha]; exact Option.some_ne_none l)
      rw [B.codeOrd_of_some ha, B.codeOrd_of_some hb, coe_le_coe_iff]
      have hll' : l ≤ l' := B.Λ_mono _ _ l l' hlp ha hb
      rcases hll'.lt_or_eq with hlt | rfl
      · exact ((add_natCast_lt_of_lt (B.Λ_limit _ l' hb) hlt _).trans_le le_self_add).le
      · refine (add_le_add_iff_left l).mpr (Nat.cast_le.mpr ?_)
        rcases hlp.lt_or_eq with hlt | heq
        · have hnl : ¬ B.listed (blockOf b) := fun hl ↦
            lt_irrefl l (B.Λ_strict _ _ l l hlt hl ha hb)
          have : B.off b = B.N := by unfold off; simp [hnl]
          rw [this]
          exact B.off_le_N a
        · have hfp := finNat_le_of_le hxy heq
          unfold off
          rw [heq]
          split_ifs
          · exact min_le_min_right _ hfp
          · exact le_rfl

/-- **The code commutes with visibility replacement** at every threshold `k ≤ R` with every value
`i ≤ k`. -/
theorem code_visibilityReplace (x : Label.{u}) {k i : ℕ} (hk : k ≤ B.R) (hi : i ≤ k) :
    B.code (visibilityReplace k i x) = visibilityReplace k i (B.code x) := by
  have hkN : k ≤ B.N := hk.trans B.R_lt_N.le
  induction x using Label.recBotCoeTop with
  | bot => rfl
  | top =>
    rw [visibilityReplace_top, code_top, visibilityReplace_coe, visibilityReplace_eq_blockOf,
      ite_eq_right (not_lt.mpr (hk.trans B.R_le_htop)), blockOf_add_finNat]
  | coe a =>
    rw [visibilityReplace_coe, visibilityReplace_eq_blockOf, code_coe, code_coe]
    have hμ := isSuccPrelimit_blockOf a
    by_cases hfa : finNat a < k
    · rw [ite_eq_left hfa]
      have hb : blockOf (blockOf a + i) = blockOf a := blockOf_add_natCast hμ i
      have hf : finNat (blockOf a + i) = i := finNat_add_natCast hμ i
      rcases h : B.Λ (blockOf a) with _ | l
      · rw [B.codeOrd_of_none h, B.codeOrd_of_none (by rw [hb]; exact h)]
        rfl
      · have hl := B.Λ_limit _ l h
        rw [B.codeOrd_of_some h, B.codeOrd_of_some (by rw [hb]; exact h), off, off, hb, hf]
        by_cases hls : B.listed (blockOf a)
        · rw [ite_eq_left hls, ite_eq_left hls, min_eq_left (hi.trans hkN),
            min_eq_left (hfa.le.trans hkN), visibilityReplace_coe_add hl, ite_eq_left hfa]
        · rw [ite_eq_right hls, ite_eq_right hls, visibilityReplace_coe_add hl,
            ite_eq_right (not_lt.mpr hkN)]
    · rw [ite_eq_right hfa, blockOf_add_finNat]
      rcases h : B.Λ (blockOf a) with _ | l
      · rw [B.codeOrd_of_none h]; rfl
      · have hl := B.Λ_limit _ l h
        rw [B.codeOrd_of_some h, visibilityReplace_coe_add hl, ite_eq_right]
        unfold off
        split_ifs
        · exact not_lt.mpr (le_min (not_lt.mp hfa) hkN)
        · exact not_lt.mpr hkN

/-- **The code is a witness bounded by the grade `R`**: above `R` the suppressor is `⊥`, and the
only label sent below it is `⊥`'s preimage, closed under visibility replacement. -/
theorem isWitness_code (hbotinv : ∀ x, B.code x = ⊥ → ∀ k i, i ≤ k →
    B.code (visibilityReplace k i x) = ⊥) : IsWitness (stepSuppressor B.R) B.code where
  antitone := (IsWitness.id_step B.R).antitone
  isSelfVisible := (IsWitness.id_step B.R).isSelfVisible
  map_bot := rfl
  monotone := B.monotone_code
  visibilityReplace_comm x k hx i hi := by
    by_cases hk : k ≤ B.R
    · exact B.code_visibilityReplace x hk hi
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
      rw [hx, visibilityReplace_bot]
      exact hbotinv x hx k i hi

end BlockCode

/-- Visibility replacement keeps the block. -/
theorem blockOf_visibilityReplace (k i : ℕ) (a : Ordinal.{u}) :
    blockOf (Ordinal.visibilityReplace k i a) = blockOf a := by
  rw [visibilityReplace_eq_blockOf]
  exact blockOf_add_natCast (isSuccPrelimit_blockOf a) _

namespace BlockCode

variable (B : BlockCode.{u})

/-- The labels the code sends to `⊥` stay there under every visibility replacement. -/
theorem code_visibilityReplace_eq_bot {x : Label.{u}} (hx : B.code x = ⊥) (k i : ℕ) :
    B.code (visibilityReplace k i x) = ⊥ := by
  induction x using Label.recBotCoeTop with
  | bot => rfl
  | top => exact absurd hx (by simp)
  | coe a =>
    rw [code_coe] at hx
    rw [visibilityReplace_coe, code_coe]
    rcases h : B.Λ (blockOf a) with _ | l
    · exact B.codeOrd_of_none (by rw [blockOf_visibilityReplace]; exact h)
    · rw [B.codeOrd_of_some h] at hx
      exact absurd hx (by simp)

/-- **The code is a witness bounded by the grade `R`.** -/
theorem isWitness_code' : IsWitness (stepSuppressor B.R) B.code :=
  B.isWitness_code fun _ hx k i _ ↦ B.code_visibilityReplace_eq_bot hx k i

/-! ### A block code from finitely many listed blocks -/

end BlockCode

section OfFinset

variable (N R : ℕ) (hR : R < N) (S : Finset Ordinal.{u}) (strip : Ordinal.{u} → Ordinal.{u})
  (htop : Ordinal.{u})

/-- The target of a block: the strip of the largest listed block at or below it. -/
noncomputable def targetOf (μ : Ordinal.{u}) : Option Ordinal.{u} :=
  if h : (S.filter fun μ' ↦ μ' ≤ μ).Nonempty then some (strip ((S.filter fun μ' ↦ μ' ≤ μ).max' h))
  else none

theorem targetOf_eq_none_iff (μ : Ordinal.{u}) :
    targetOf S strip μ = none ↔ ¬ (S.filter fun μ' ↦ μ' ≤ μ).Nonempty := by
  unfold targetOf
  split_ifs with h <;> simp [h]

theorem targetOf_eq_some {μ : Ordinal.{u}} (h : (S.filter fun μ' ↦ μ' ≤ μ).Nonempty) :
    targetOf S strip μ = some (strip ((S.filter fun μ' ↦ μ' ≤ μ).max' h)) := by
  unfold targetOf
  rw [dite_eq_left h]

theorem max'_filter_spec {μ : Ordinal.{u}} (h : (S.filter fun μ' ↦ μ' ≤ μ).Nonempty) :
    (S.filter fun μ' ↦ μ' ≤ μ).max' h ∈ S ∧ (S.filter fun μ' ↦ μ' ≤ μ).max' h ≤ μ ∧
      ∀ μ' ∈ S, μ' ≤ μ → μ' ≤ (S.filter fun μ' ↦ μ' ≤ μ).max' h := by
  have hm := Finset.max'_mem _ h
  rw [Finset.mem_filter] at hm
  refine ⟨hm.1, hm.2, fun μ' hμ' hle ↦ Finset.le_max' _ _ ?_⟩
  rw [Finset.mem_filter]
  exact ⟨hμ', hle⟩

/-- **A block code from finitely many listed blocks** with a strip function, zero or a limit,
strictly increasing on them, with `strip μ + N ≤ htop`, and `R` at most the finite part of
`htop`. -/
noncomputable def BlockCode.ofFinset (hlim : ∀ μ ∈ S, Order.IsSuccPrelimit (strip μ))
    (hle : ∀ μ ∈ S, strip μ + N ≤ htop)
    (hstrict : ∀ μ ∈ S, ∀ μ' ∈ S, μ < μ' → strip μ < strip μ')
    (hRtop : R ≤ finNat htop) : BlockCode.{u} where
  N := N
  R := R
  R_lt_N := hR
  Λ := targetOf S strip
  listed := fun μ ↦ μ ∈ S
  dec := fun _ ↦ Classical.propDecidable _
  htop := htop
  R_le_htop := hRtop
  Λ_limit := by
    intro μ l hl
    by_cases h : (S.filter fun μ' ↦ μ' ≤ μ).Nonempty
    · rw [targetOf_eq_some S strip h, Option.some.injEq] at hl
      rw [← hl]
      exact hlim _ (max'_filter_spec S h).1
    · rw [(targetOf_eq_none_iff S strip μ).mpr h] at hl
      exact absurd hl (Option.some_ne_none l).symm
  Λ_le := by
    intro μ l hl
    by_cases h : (S.filter fun μ' ↦ μ' ≤ μ).Nonempty
    · rw [targetOf_eq_some S strip h, Option.some.injEq] at hl
      rw [← hl]
      exact hle _ (max'_filter_spec S h).1
    · rw [(targetOf_eq_none_iff S strip μ).mpr h] at hl
      exact absurd hl (Option.some_ne_none l).symm
  low_down := by
    intro μ μ' hμμ' hnone
    rw [targetOf_eq_none_iff] at hnone ⊢
    intro ⟨ν, hν⟩
    rw [Finset.mem_filter] at hν
    exact hnone ⟨ν, Finset.mem_filter.mpr ⟨hν.1, hν.2.trans hμμ'⟩⟩
  Λ_mono := by
    intro μ μ' l l' hμμ' hl hl'
    by_cases h : (S.filter fun ν ↦ ν ≤ μ).Nonempty
    swap
    · rw [(targetOf_eq_none_iff S strip μ).mpr h] at hl
      exact absurd hl (Option.some_ne_none l).symm
    by_cases h' : (S.filter fun ν ↦ ν ≤ μ').Nonempty
    swap
    · rw [(targetOf_eq_none_iff S strip μ').mpr h'] at hl'
      exact absurd hl' (Option.some_ne_none l').symm
    rw [targetOf_eq_some S strip h, Option.some.injEq] at hl
    rw [targetOf_eq_some S strip h', Option.some.injEq] at hl'
    rw [← hl, ← hl']
    obtain ⟨hm1, hm2, -⟩ := max'_filter_spec S h
    obtain ⟨hm1', -, hm3'⟩ := max'_filter_spec S h'
    have hle' := hm3' _ hm1 (hm2.trans hμμ')
    rcases hle'.lt_or_eq with hlt | heq
    · exact (hstrict _ hm1 _ hm1' hlt).le
    · rw [heq]
  Λ_strict := by
    intro μ μ' l l' hμμ' hμ'S hl hl'
    by_cases h : (S.filter fun ν ↦ ν ≤ μ).Nonempty
    swap
    · rw [(targetOf_eq_none_iff S strip μ).mpr h] at hl
      exact absurd hl (Option.some_ne_none l).symm
    have h' : (S.filter fun ν ↦ ν ≤ μ').Nonempty := ⟨μ', Finset.mem_filter.mpr ⟨hμ'S, le_rfl⟩⟩
    rw [targetOf_eq_some S strip h, Option.some.injEq] at hl
    rw [targetOf_eq_some S strip h', Option.some.injEq] at hl'
    rw [← hl, ← hl']
    obtain ⟨hm1, hm2, -⟩ := max'_filter_spec S h
    obtain ⟨-, -, hm3'⟩ := max'_filter_spec S h'
    have hmax' : (S.filter fun ν ↦ ν ≤ μ').max' h' = μ' :=
      le_antisymm (max'_filter_spec S h').2.1 (hm3' _ hμ'S le_rfl)
    rw [hmax']
    exact hstrict _ hm1 _ hμ'S (hm2.trans_lt hμμ')

/-- A listed block's target is its own strip. -/
theorem BlockCode.ofFinset_Λ (hlim : ∀ μ ∈ S, Order.IsSuccPrelimit (strip μ))
    (hle : ∀ μ ∈ S, strip μ + N ≤ htop)
    (hstrict : ∀ μ ∈ S, ∀ μ' ∈ S, μ < μ' → strip μ < strip μ')
    (hRtop : R ≤ finNat htop) {μ : Ordinal.{u}} (hμ : μ ∈ S) :
    (BlockCode.ofFinset N R hR S strip htop hlim hle hstrict hRtop).Λ μ = some (strip μ) := by
  classical
  have h : (S.filter fun ν ↦ ν ≤ μ).Nonempty := ⟨μ, Finset.mem_filter.mpr ⟨hμ, le_rfl⟩⟩
  change targetOf S strip μ = some (strip μ)
  rw [targetOf_eq_some S strip h]
  congr 2
  exact le_antisymm (max'_filter_spec S h).2.1 ((max'_filter_spec S h).2.2 _ hμ le_rfl)

end OfFinset

end VaughtConjecture.Label

end
