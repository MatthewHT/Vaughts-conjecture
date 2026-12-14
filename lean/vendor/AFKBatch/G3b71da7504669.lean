-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import VaughtConjecture.Label.Transform
import VaughtConjecture.Scheme.Row


-- VaughtConjecture.Extension.WitnessAlgebra
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Label.Transform

/-!
# The witness algebra of the coatom completion

Roadmap, Layer 3, 3.1 (the section theorem and the witnesses bounded by a grade) and 3.1, row 6,
checkpoint 2.3 (transformation algebra); Layer 1 (guarded composition retains its guards, and no
transitivity is declared); semantic contract, item 3.

A value map `ν` is a **witness bounded by grade `K`** when `(stepSuppressor K, ν)` is a witness
([Kni26, Definition 2.3.9]): a witness whose suppressor is the formal top at the grades `≤ K` and
bottom above, which bounds the grades where the guard is vacuous, not the values of `ν`.  Such a
`ν` fixes bottom, is monotone, commutes with visibility replacement at every threshold `k ≤ K`
without a guard, and above `K` sends the replacements of a label to bottom whenever it sends the
label to bottom.  This file proves the rules for such witnesses on which the lawfulness of
transformed sections rests: the section theorem (`VaughtConjecture.Extension.SectionTheorem`), the
normal forms (`VaughtConjecture.Extension.NormalForm`), and ownerwise decoding
(`VaughtConjecture.Extension.OwnerwiseDecoding`); the maxima of shifters are for the shifters of
the new cells in the completion of a seed, not formalized here.  Each rule is stated with the
statement it is used to prove.

* **Block arithmetic.**  An ordinal `o` is `ω * (o / ω) + o % ω`, its block and its finite part.
  The rules for ordinals `ω * a + x` with `x < ω` (`omega0_mul_add_div`, `omega0_mul_add_mod`,
  `omega0_mul_add_lt`, `mod_le_mod_of_div_eq`, `Ordinal.visibilityReplace_omega0_mul_add`, and
  their forms with a natural number `x`) are stated once, here, for this file and for
  `VaughtConjecture.Extension.Encoders`.
* **Short labels** (`IsShort m x`): bottom, the formal top, or an ordinal whose finite part is at
  most `m` (`isShort_coe`).  The **flattening of finite parts** at `m`, `flatten m`, replaces a
  finite part above `m` by `m` (`flatten_coe`); it is monotone (`monotone_flatten`), fixes the short
  labels (`IsShort.flatten_eq`), and commutes with visibility replacement at thresholds `k ≤ m`
  (`flatten_visibilityReplace`).
* **Repair of the bottom guard** (`isWitness_comp_flatten`): a monotone map fixing bottom that
  commutes with visibility replacement at the thresholds `≤ m` becomes a witness bounded by grade
  `m` after flattening of finite parts at `m`, because a map commuting with the replacements at
  `m` sends every flattened point of a block to bottom once it sends one of them to bottom.
* **Composition without bottom reflection on short labels**
  (`IsWitness.exists_eq_comp_of_isShort`): for witnesses `τ` bounded by grade `m` and `ν` bounded
  by a grade `K ≥ m`, some witness bounded by grade `m` agrees with `ν ∘ τ` at every label short at
  `m`.  The composite `ν ∘ τ` itself need not be a witness, and the library's guarded composition
  `IsWitness.comp_of_bot_reflecting` needs bottom reflection for it
  (`VaughtConjecture.Extension.TransformationExamples`).
* **The capped witness** (`TransformsTo.exists_isWitness_capped`): the locality at a cell `c`
  of maximal grade, with a label `p c` self-visible at that grade, has a witness bounded by the
  grade of `c` whose values are at most `p c` and which sends each source label exactly to its
  capped target.  The key step is `IsWitness.le_apply_visibilityReplace`: past a self-visible
  cap below the suppressor, a shifter stays past it at every replacement.
* **Mapped locality** (`TransformsTo.map_of_isShort`, `TransformsTo.map_of_bot_reflecting`): a
  locality `E ⇒ (d ↦ min (p d) (p c))` gives `E ⇒ (d ↦ min (ν (p d)) (ν (p c)))` for a witness
  `ν` bounded by a grade `K ≥` the grade of `c`, when the source row `E` is short at the grade of
  `c`, or when `ν` reflects bottom.
* **Maxima of shifters** (`IsWitness.max`, and over a nonempty finite set
  `IsWitness.finsetSup`) and **postcomposition** (`IsWitness.transformsTo_comp`): a witness
  bounded by grade `K` transforms every labelling of cells of grade `≤ K` to its image.

Two further rules are already in the library: capping the target at a self-visible label
is `TransformsTo.min_const` (a related target-capping variant of [Kni26, Lemma 2.3.12]), and a
transformation does not reverse two sources of the same grade (the fixed-grade case of
`TransformsTo.le_of_le`).

**Witnesses bounded by a grade suffice.**  The witnesses of the section theorem, of the normal
forms, and of ownerwise decoding are witnesses bounded by a grade `K`: their suppressor is
`stepSuppressor K` itself, and no witness with another suppressor is brought to that form.  The
laws they need are the rules above (`isWitness_comp_flatten`,
`IsWitness.exists_eq_comp_of_isShort`, `TransformsTo.exists_isWitness_capped`,
`IsWitness.transformsTo_comp`), the replacement of the suppressor by bottom above a grade
(`IsWitness.truncate`) of the library, and the witness laws of the encoders
(`Label.isWitness_spread`, `Label.isWitness_unspread`, `Label.isWitness_blockEncode_stepSuppressor`,
`Label.isWitness_blockDecode_stepSuppressor`, `Label.isWitness_strongEncode`,
`Label.isWitness_strongDecode`, in `VaughtConjecture.Extension.Encoders`).

## Placement

These statements belong in `VaughtConjecture.Label.Transform`, after the guarded composition, with
`IsShort` and `flatten` beside the self-visible labels of `VaughtConjecture.Label.Visibility`, and
the block arithmetic beside the blocks of `VaughtConjecture.Label.OrdinalVisibility`.  They are
stated here so that those files are unchanged.

## References

Witnesses are [Kni26, Definition 2.3.9] and visibility replacement is [Kni26, Definition 2.2.3].
-/

universe u

namespace VaughtConjecture.Label

open Ordinal

/-! ### Block arithmetic -/

section Blocks

variable {a b x y : Ordinal.{u}}

/-- The block of `ω * a + x`, for `x < ω`. -/
theorem omega0_mul_add_div (hx : x < ω) : (ω * a + x) / ω = a := by
  rw [mul_add_div _ omega0_ne_zero, div_eq_zero_of_lt hx, add_zero]

/-- The finite part of `ω * a + x`, for `x < ω`. -/
theorem omega0_mul_add_mod (hx : x < ω) : (ω * a + x) % ω = x := by
  rw [mul_add_mod_self, mod_eq_of_lt hx]

/-- The block of `ω * a + n`, for a natural number `n`. -/
theorem omega0_mul_add_natCast_div (a : Ordinal.{u}) (n : ℕ) : (ω * a + n) / ω = a :=
  omega0_mul_add_div (natCast_lt_omega0 n)

/-- The finite part of `ω * a + n`, for a natural number `n`. -/
theorem omega0_mul_add_natCast_mod (a : Ordinal.{u}) (n : ℕ) : (ω * a + n) % ω = n :=
  omega0_mul_add_mod (natCast_lt_omega0 n)

/-- An ordinal of a lower block lies below every ordinal of a higher block. -/
theorem omega0_mul_add_lt (hx : x < ω) (h : a < b) (y : Ordinal.{u}) :
    ω * a + x < ω * b + y :=
  calc ω * a + x < ω * a + ω := add_lt_add_right hx _
    _ = ω * Order.succ a := (mul_succ _ _).symm
    _ ≤ ω * b := by gcongr; exact Order.succ_le_of_lt h
    _ ≤ ω * b + y := le_self_add

/-- An ordinal of a lower block lies below every ordinal of a higher block, for a natural number
as the finite part of the first. -/
theorem omega0_mul_add_natCast_lt (h : a < b) (n : ℕ) (y : Ordinal.{u}) :
    ω * a + n < ω * b + y :=
  omega0_mul_add_lt (natCast_lt_omega0 n) h y

/-- Ordinals with natural finite parts compare lexicographically in block and finite part. -/
theorem omega0_mul_add_natCast_le_iff {m n : ℕ} :
    ω * a + m ≤ ω * b + n ↔ a < b ∨ a = b ∧ m ≤ n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact .inl hlt
    · exact .inr ⟨rfl, by exact_mod_cast (add_le_add_iff_left _).mp h⟩
    · exact absurd h (not_le.mpr (omega0_mul_add_natCast_lt hgt n _))
  · rintro (h | ⟨rfl, h⟩)
    · exact (omega0_mul_add_natCast_lt h m _).le
    · exact add_le_add_right (by exact_mod_cast h) _

/-- In one block, ordinals compare as their finite parts. -/
theorem mod_le_mod_of_div_eq (h : x ≤ y) (he : x / ω = y / ω) : x % ω ≤ y % ω := by
  have := div_add_mod x ω ▸ div_add_mod y ω ▸ h
  rwa [he, add_le_add_iff_left] at this

/-- In one block, ordinals compare strictly as their finite parts. -/
theorem mod_lt_mod_of_div_eq (h : x < y) (he : x / ω = y / ω) : x % ω < y % ω := by
  have := div_add_mod x ω ▸ div_add_mod y ω ▸ h
  rwa [he, add_lt_add_iff_left] at this

/-- `ω * n + x` lies below `ω ^ 2` for a natural number `n` and `x < ω`. -/
theorem omega0_mul_natCast_add_lt (n : ℕ) (hx : x < ω) : ω * (n : Ordinal.{u}) + x < ω ^ 2 :=
  calc ω * (n : Ordinal.{u}) + x < ω * ((n + 1 : ℕ) : Ordinal.{u}) + 0 :=
        omega0_mul_add_lt hx (by exact_mod_cast Nat.lt_succ_self n) 0
    _ ≤ ω * ω := by rw [add_zero]; gcongr; exact (natCast_lt_omega0 _).le
    _ = ω ^ 2 := (sq _).symm

/-- Visibility replacement of `ω * a + x`, for `x < ω`, replaces `x`. -/
theorem _root_.Ordinal.visibilityReplace_omega0_mul_add (hx : x < ω) (k i : ℕ) :
    Ordinal.visibilityReplace k i (ω * a + x) = ω * a + if x < k then (i : Ordinal) else x := by
  rw [Ordinal.visibilityReplace, omega0_mul_add_div hx, omega0_mul_add_mod hx]

/-- Visibility replacement of `ω * a + n`, for a natural number `n`, replaces `n`. -/
theorem _root_.Ordinal.visibilityReplace_omega0_mul_add_natCast (a : Ordinal.{u}) (k i n : ℕ) :
    Ordinal.visibilityReplace k i (ω * a + n) =
      ω * a + ((if n < k then i else n : ℕ) : Ordinal.{u}) := by
  rw [Ordinal.visibilityReplace_omega0_mul_add (natCast_lt_omega0 n)]
  split_ifs <;> simp_all

end Blocks

variable {D : Type*} {grade : D → ℕ} {g : ℕ → Label.{u}} {σ τ ν f : Label.{u} → Label.{u}}
  {m K k i : ℕ} {x c : Label.{u}}

/-! ### Short labels and flattening of finite parts -/

/-- A label is **short** at grade `m`: it is bottom, the formal top, or an ordinal whose finite
part is at most `m`.  An owner is short when every entry of its row is short at its grade, and
the section theorem (`CellScheme.Rows.IsLawful.map_of_isShort_or`) needs no other condition at
such an owner.  Shortness of a row is not a consequence of the normal form: the normal forms of
`VaughtConjecture.Extension.NormalForm` have finite parts up to `K + 1`, so they are strongly
coded at `K` but not short at `K`.  Shortness of a new row of full scope is a property of the
construction of that row. -/
def IsShort (m : ℕ) (x : Label.{u}) : Prop := ∀ o : Ordinal.{u}, (o : Label.{u}) = x → o % ω ≤ m

/-- Bottom is short at every grade. -/
@[simp] theorem isShort_bot (m : ℕ) : IsShort m (⊥ : Label.{u}) := fun _ h ↦ absurd h (by simp)

/-- The formal top is short at every grade. -/
@[simp] theorem isShort_top (m : ℕ) : IsShort m (⊤ : Label.{u}) := fun _ h ↦ absurd h (by simp)

/-- An ordinal is short at `m` exactly when its finite part is at most `m`. -/
@[simp] theorem isShort_coe {o : Ordinal.{u}} : IsShort m (o : Label.{u}) ↔ o % ω ≤ m :=
  ⟨fun h ↦ h o rfl, fun h _ he ↦ by rwa [WithTop.coe_injective (WithBot.coe_injective he)]⟩

/-- The flattening of the finite part of an ordinal at `m`: its finite part is replaced by the
smaller of it and `m`, in the same block. -/
noncomputable def flattenOrd (m : ℕ) (o : Ordinal.{u}) : Ordinal.{u} :=
  ω * (o / ω) + min (o % ω) m

/-- The **flattening of finite parts** of labels at `m`: bottom and the formal top are fixed, and an
ordinal `ω * b + n` (`n < ω`) goes to `ω * b + min n m`. -/
noncomputable def flatten (m : ℕ) : Label.{u} → Label.{u} :=
  WithBot.map (WithTop.map (flattenOrd m))

/-- Flattening of finite parts fixes bottom. -/
@[simp] theorem flatten_bot (m : ℕ) : flatten m (⊥ : Label.{u}) = ⊥ := rfl

/-- Flattening of finite parts fixes the formal top. -/
@[simp] theorem flatten_top (m : ℕ) : flatten m (⊤ : Label.{u}) = ⊤ := rfl

/-- Flattening of the finite part of an ordinal label. -/
@[simp] theorem flatten_coe (m : ℕ) (o : Ordinal.{u}) :
    flatten m (o : Label.{u}) = (flattenOrd m o : Label.{u}) := rfl

/-- The flattened finite part is finite. -/
private theorem min_mod_lt (m : ℕ) (o : Ordinal.{u}) : min (o % ω) (m : Ordinal.{u}) < ω :=
  (min_le_left _ _).trans_lt (mod_lt _ omega0_ne_zero)

/-- Flattening of the finite part keeps the block. -/
private theorem flattenOrd_div (m : ℕ) (o : Ordinal.{u}) : flattenOrd m o / ω = o / ω := by
  rw [flattenOrd, omega0_mul_add_div (min_mod_lt m o)]

/-- The finite part after flattening. -/
private theorem flattenOrd_mod (m : ℕ) (o : Ordinal.{u}) :
    flattenOrd m o % ω = min (o % ω) (m : Ordinal.{u}) := by
  rw [flattenOrd, omega0_mul_add_mod (min_mod_lt m o)]

/-- Flattening of finite parts of ordinals is monotone. -/
private theorem flattenOrd_mono (m : ℕ) {o o' : Ordinal.{u}} (h : o ≤ o') :
    flattenOrd m o ≤ flattenOrd m o' := by
  rcases (div_le_left h ω).lt_or_eq with hlt | he
  · exact (omega0_mul_add_lt (min_mod_lt m o) hlt _).le
  · rw [flattenOrd, flattenOrd, he]
    exact add_le_add_right (min_le_min_right _ (mod_le_mod_of_div_eq h he)) _

/-- **Flattening of finite parts is monotone.** -/
theorem monotone_flatten (m : ℕ) : Monotone (flatten m : Label.{u} → Label.{u}) :=
  (Monotone.withTop_map fun _ _ ↦ flattenOrd_mono m).withBot_map

/-- Flattening of finite parts sends a label to bottom only if it is bottom. -/
@[simp] theorem flatten_eq_bot_iff : flatten m x = ⊥ ↔ x = ⊥ := by
  induction x using recBotCoeTop <;> simp

/-- **Flattening of finite parts at `m` fixes the labels short at `m`.** -/
theorem IsShort.flatten_eq (h : IsShort m x) : flatten m x = x := by
  induction x using recBotCoeTop with
  | bot => rfl
  | top => rfl
  | coe o =>
    rw [flatten_coe, flattenOrd, min_eq_left (isShort_coe.mp h), div_add_mod]

/-- **Flattening of finite parts commutes with visibility replacement** at every threshold `k ≤ m`
and every value `i ≤ k`. -/
theorem flatten_visibilityReplace (hk : k ≤ m) (hi : i ≤ k) (x : Label.{u}) :
    flatten m (visibilityReplace k i x) = visibilityReplace k i (flatten m x) := by
  induction x using recBotCoeTop with
  | bot => rfl
  | top => rfl
  | coe o =>
    have hkm : (k : Ordinal.{u}) ≤ m := by exact_mod_cast hk
    have him : (i : Ordinal.{u}) ≤ m := by exact_mod_cast hi.trans hk
    simp only [visibilityReplace_coe, flatten_coe, WithBot.coe_inj, WithTop.coe_inj]
    rw [flattenOrd, Ordinal.visibilityReplace_div, Ordinal.visibilityReplace_mod,
      Ordinal.visibilityReplace, flattenOrd_div, flattenOrd_mod]
    by_cases ho : o % ω < k
    · rw [ite_eq_left ho, ite_eq_left ((min_le_left _ _).trans_lt ho), min_eq_left him]
    · rw [ite_eq_right ho, ite_eq_right (not_lt.mpr (le_min (not_lt.mp ho) hkm))]

/-! ### Repair of the bottom guard -/

/-- A map commuting with visibility replacement at `m` that sends one flattened point of a block
to bottom sends every flattened point of that block to bottom. -/
private theorem apply_flatten_eq_bot (hmono : Monotone f)
    (hcomm : ∀ x, ∀ k ≤ m, ∀ i ≤ k, f (visibilityReplace k i x) = visibilityReplace k i (f x))
    {o o' : Ordinal.{u}} (he : o / ω = o' / ω) (ho : f (flatten m (o : Label.{u})) = ⊥) :
    f (flatten m (o' : Label.{u})) = ⊥ := by
  -- The start `ω * (o / ω)` of the block is sent to bottom.
  have h0 : f ((ω * (o / ω) : Ordinal.{u}) : Label.{u}) = ⊥ :=
    le_bot_iff.mp (ho ▸ hmono (show ((ω * (o / ω) : Ordinal.{u}) : Label.{u}) ≤ flatten m o from
      WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr le_self_add)))
  obtain ⟨n, hn⟩ := lt_omega0.mp (mod_lt o' omega0_ne_zero)
  have hflatten : flattenOrd m o' = ω * (o / ω) + (min n m : ℕ) := by
    rw [flattenOrd, hn, he, Nat.mono_cast.map_min]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [flatten_coe, hflatten, Nat.min_zero, Nat.cast_zero, add_zero, h0]
  · -- Otherwise the flattened point is a replacement of the block start at threshold `m`.
    have hvr : Ordinal.visibilityReplace m (min n m) (ω * (o / ω)) = flattenOrd m o' := by
      rw [hflatten, Ordinal.visibilityReplace_of_lt (by rw [mul_mod]; exact_mod_cast hm),
        mul_div_cancel _ omega0_ne_zero]
    rw [flatten_coe, ← hvr, ← visibilityReplace_coe, hcomm _ m le_rfl _ (min_le_right n m), h0,
      visibilityReplace_bot]

/-- **Repair of the bottom guard.**  A monotone map `f` fixing bottom and commuting with
visibility replacement at every threshold `≤ m` gives the witness `f ∘ flatten m` bounded by grade
`m`.  It gives the composition on short labels (`IsWitness.exists_eq_comp_of_isShort`). -/
theorem isWitness_comp_flatten (hbot : f ⊥ = ⊥) (hmono : Monotone f)
    (hcomm : ∀ x, ∀ k ≤ m, ∀ i ≤ k, f (visibilityReplace k i x) = visibilityReplace k i (f x)) :
    IsWitness (stepSuppressor.{u} m) (f ∘ flatten m) where
  antitone := (IsWitness.id_step m).antitone
  isSelfVisible := (IsWitness.id_step m).isSelfVisible
  map_bot := by simp [hbot]
  monotone := hmono.comp (monotone_flatten m)
  visibilityReplace_comm x k hx i hi := by
    simp only [Function.comp_apply] at hx ⊢
    by_cases hk : k ≤ m
    · rw [flatten_visibilityReplace hk hi, hcomm _ k hk i hi]
    rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
    rw [hx, visibilityReplace_bot]
    induction x using recBotCoeTop with
    | bot => simpa using hbot
    | top => exact hx
    | coe o =>
      rw [visibilityReplace_coe]
      exact apply_flatten_eq_bot hmono hcomm (Ordinal.visibilityReplace_div k i o).symm hx

/-! ### Composition on short labels -/

/-- **Composition without bottom reflection on short labels.**  For a witness `τ` bounded by grade
`m` and a witness `ν` bounded by a grade `K ≥ m`, some witness bounded by grade `m` agrees with
`ν ∘ τ` at every label short at `m`: the composite after flattening of finite parts at `m`.  It
gives the mapped locality of a short row (`TransformsTo.map_of_isShort`), and through it the
locality of the short owners in the section theorem. -/
theorem IsWitness.exists_eq_comp_of_isShort (hτ : IsWitness (stepSuppressor m) τ)
    (hν : IsWitness (stepSuppressor K) ν) (hmK : m ≤ K) :
    ∃ ρ, IsWitness (stepSuppressor.{u} m) ρ ∧ ∀ x, IsShort m x → ρ x = ν (τ x) := by
  refine ⟨(ν ∘ τ) ∘ flatten m, isWitness_comp_flatten (by simp [hτ.map_bot, hν.map_bot])
    (hν.monotone.comp hτ.monotone) fun x k hk i hi ↦ ?_, fun x hx ↦ by simp [hx.flatten_eq]⟩
  simp only [Function.comp_apply]
  rw [hτ.visibilityReplace_comm x k (by simp [hk]) i hi,
    hν.visibilityReplace_comm _ k (by simp [hk.trans hmK]) i hi]

/-! ### The capped witness -/

/-- **Past a self-visible cap below the suppressor, a shifter stays past it at every
replacement.**  If `c` is self-visible at `k`, `c ≤ g k`, and `c < σ x`, then
`c ≤ σ (visibilityReplace k i x)` for every `i ≤ k`.  It is the key step of the capped witness
(`TransformsTo.exists_isWitness_capped`). -/
theorem IsWitness.le_apply_visibilityReplace (hw : IsWitness g σ) (hc : IsSelfVisible k c)
    (hcg : c ≤ g k) (hx : c < σ x) (hi : i ≤ k) : c ≤ σ (visibilityReplace k i x) := by
  by_contra hlt
  rw [not_le] at hlt
  rcases hi.lt_or_eq with hi | rfl
  · -- The label is recovered by a second replacement, with which the shifter commutes.
    obtain ⟨j, hj, hx'⟩ := exists_visibilityReplace_visibilityReplace hi x
    have h := hw.visibilityReplace_comm _ k (hlt.le.trans hcg) j hj.le
    rw [hx'] at h
    exact hx.not_ge (h ▸ visibilityReplace_le_of_le hj.le hc hlt.le)
  · exact hx.not_ge ((hw.monotone (le_visibilityReplace (by omega) x)).trans hlt.le)

/-- **The capped witness.**  Let `c` be a cell of maximal grade whose label `p c` is
self-visible at its grade, and suppose `E ⇒ (d ↦ min (p d) (p c))`.  Then some witness `τ`
bounded by the grade of `c` has all its values at most `p c` and sends each source label exactly
to its capped target, `τ (E d) = min (p d) (p c)`.  It is the first step of the mapped locality
(`TransformsTo.map_of_isShort`, `TransformsTo.map_of_bot_reflecting`), and so of the locality of
an owner in the section theorem. -/
theorem TransformsTo.exists_isWitness_capped {E p : D → Label.{u}} {c : D}
    (hmax : ∀ d, grade d ≤ grade c) (hvis : IsSelfVisible (grade c) (p c))
    (hloc : TransformsTo grade E fun d ↦ min (p d) (p c)) :
    ∃ τ, IsWitness (stepSuppressor.{u} (grade c)) τ ∧ (∀ x, τ x ≤ p c) ∧
      ∀ d, τ (E d) = min (p d) (p c) := by
  by_cases hb : p c = ⊥
  · refine ⟨fun _ ↦ ⊥, IsWitness.bot_top.of_le (fun _ ↦ le_top)
      (IsWitness.id_step _).antitone (IsWitness.id_step _).isSelfVisible, fun _ ↦ bot_le,
      fun d ↦ by simp [hb]⟩
  obtain ⟨g, σ, hw, heq⟩ := hloc
  -- The cap lies below the suppressor at every grade up to that of `c`.
  have hcg (k : ℕ) (hk : k ≤ grade c) : p c ≤ g k := by
    have h := heq c
    simp only [min_self] at h
    exact h.le.trans ((min_le_right _ _).trans (hw.antitone hk))
  refine ⟨fun x ↦ min (σ x) (p c), ⟨(IsWitness.id_step _).antitone,
    (IsWitness.id_step _).isSelfVisible, by simp [hw.map_bot],
    fun _ _ h ↦ min_le_min_right _ (hw.monotone h), fun x k hx i hi ↦ ?_⟩,
    fun _ ↦ min_le_right _ _, fun d ↦ ?_⟩
  · by_cases hk : k ≤ grade c
    · have hck : IsSelfVisible k (p c) := hvis.mono hk
      rcases le_or_gt (σ x) (p c) with hle | hlt
      · rw [min_eq_left hle, hw.visibilityReplace_comm x k (hle.trans (hcg k hk)) i hi,
          min_eq_left (visibilityReplace_le_of_le hi hck hle)]
      · rw [min_eq_right hlt.le, hck.visibilityReplace_eq,
          min_eq_right (hw.le_apply_visibilityReplace hck (hcg k hk) hlt hi)]
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff, min_eq_bot] at hx
      have hσ : σ x = ⊥ := hx.resolve_right hb
      rw [hw.visibilityReplace_comm x k (hσ ▸ bot_le) i hi, hσ]
      simp
  · have h := heq d
    simp only at h
    calc min (σ (E d)) (p c) = min (min (σ (E d)) (g (grade d))) (p c) := by
          rw [min_assoc, min_eq_right (hcg _ (hmax d))]
      _ = min (p d) (p c) := by rw [← h, min_assoc, min_self]

/-! ### Mapped locality -/

/-- **Mapped locality of a short row.**  Let `c` be a cell of maximal grade, at most `K`, whose
label is self-visible at its grade, let the source row `E` be short at the grade of `c`, and let
`ν` be a witness bounded by grade `K`.  A locality `E ⇒ (d ↦ min (p d) (p c))` gives
`E ⇒ (d ↦ min (ν (p d)) (ν (p c)))`; no bottom reflection of `ν` is needed.  It proves the
locality of the short owners in the section theorem (`CellScheme.Rows.IsLawful.map_of_isShort_or`).
-/
theorem TransformsTo.map_of_isShort {E p : D → Label.{u}} {c : D}
    (hmax : ∀ d, grade d ≤ grade c) (hcK : grade c ≤ K) (hshort : ∀ d, IsShort (grade c) (E d))
    (hvis : IsSelfVisible (grade c) (p c)) (hloc : TransformsTo grade E fun d ↦ min (p d) (p c))
    (hν : IsWitness (stepSuppressor K) ν) :
    TransformsTo grade E fun d ↦ min (ν (p d)) (ν (p c)) := by
  obtain ⟨τ, hτ, -, hcap⟩ := hloc.exists_isWitness_capped hmax hvis
  obtain ⟨ρ, hρ, hρτ⟩ := hτ.exists_eq_comp_of_isShort hν hcK
  refine ⟨_, ρ, hρ, fun d ↦ ?_⟩
  rw [stepSuppressor_of_le (hmax d), min_top_right, hρτ _ (hshort d), hcap,
    hν.monotone.map_min]

/-- **Mapped locality through a bottom-reflecting witness.**  As `TransformsTo.map_of_isShort`,
with no condition on the source row and a witness `ν` bounded by grade `K` that sends a label to
bottom only if it is bottom.  It proves that a bottom-reflecting witness maps lawful sections to
lawful sections (`CellScheme.Rows.IsLawful.map_of_bot_reflecting`), and so that the normal form of
a lawful section is lawful (`CellScheme.Rows.IsLawful.strongEncode`). -/
theorem TransformsTo.map_of_bot_reflecting {E p : D → Label.{u}} {c : D}
    (hmax : ∀ d, grade d ≤ grade c) (hcK : grade c ≤ K) (hvis : IsSelfVisible (grade c) (p c))
    (hloc : TransformsTo grade E fun d ↦ min (p d) (p c)) (hν : IsWitness (stepSuppressor K) ν)
    (hbot : ∀ x, ν x = ⊥ → x = ⊥) :
    TransformsTo grade E fun d ↦ min (ν (p d)) (ν (p c)) := by
  obtain ⟨τ, hτ, -, hcap⟩ := hloc.exists_isWitness_capped hmax hvis
  refine ⟨_, _, hτ.comp_of_bot_reflecting (hν.of_le_stepSuppressor hcK) fun x ↦ hbot (τ x),
    fun d ↦ ?_⟩
  rw [stepSuppressor_of_le (hmax d), min_top_right, Function.comp_apply, hcap,
    hν.monotone.map_min]

/-! ### Maximum and postcomposition -/

/-- **The maximum of two shifters** with the same suppressor is a shifter for it: the guard of
the maximum implies the guards of both.  It gives the shifter of the locality of a new cell of
full scope in the completion of a seed: the maximum of the capped witness of an owner
(`TransformsTo.exists_isWitness_capped`) and a second witness bounded by the same grade, with
values in a new block. -/
theorem IsWitness.max (hσ : IsWitness g σ) (hτ : IsWitness g τ) :
    IsWitness g fun x ↦ max (σ x) (τ x) where
  antitone := hσ.antitone
  isSelfVisible := hσ.isSelfVisible
  map_bot := by simp [hσ.map_bot, hτ.map_bot]
  monotone _ _ h := max_le_max (hσ.monotone h) (hτ.monotone h)
  visibilityReplace_comm x k hx i hi := by
    rw [hσ.visibilityReplace_comm x k ((le_max_left _ _).trans hx) i hi,
      hτ.visibilityReplace_comm x k ((le_max_right _ _).trans hx) i hi,
      visibilityReplace_max hi]

/-- **The maximum of finitely many shifters** with the same suppressor, over a nonempty finite
set, is a shifter for it.  It gives the shifter of the interpolation across cells of different
grades in the completion of a seed, the maximum of finitely many shifters with one suppressor,
which enters the decoder of that construction. -/
theorem IsWitness.finsetSup {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {σ : ι → Label.{u} → Label.{u}} (h : ∀ j ∈ s, IsWitness g (σ j)) :
    IsWitness g fun x ↦ s.sup fun j ↦ σ j x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a s ha _ ih =>
    simp only [Finset.sup_cons]
    exact (h a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- **Postcomposition.**  On cells of grade at most `K`, every labelling transforms to its image
under a witness bounded by grade `K`.  It proves that a labelling transforms to its normal form
and back (`Label.transformsTo_strongEncode_comp`, `Label.strongEncode_comp_transformsTo`). -/
theorem IsWitness.transformsTo_comp (hν : IsWitness (stepSuppressor K) ν)
    (hK : ∀ d, grade d ≤ K) (p : D → Label.{u}) : TransformsTo grade p (ν ∘ p) :=
  ⟨_, ν, hν, fun d ↦ by rw [stepSuppressor_of_le (hK d), min_top_right, Function.comp_apply]⟩

end VaughtConjecture.Label

end

-- VaughtConjecture.Extension.CapTransport
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.WitnessAlgebra
-- import VaughtConjecture.Scheme.Row

/-!
# Positive-cap transport of lawfulness

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.4 (owner alignment: the transport of lawfulness through
a decoder that agrees with a lawful labelling at a positive cap); Layer 1 (guarded composition
retains its guards); semantic contract, item 3.

A witness `ν` bounded by grade `K` (a value map with `IsWitness (stepSuppressor K) ν`: the guard
is vacuous at the grades `≤ K`, whatever the values of `ν`) need not send lawful sections to
lawful sections, because it may send a label that is not bottom to bottom
(`VaughtConjecture.Extension.TransformationExamples`: the rows `(1, 1)`, `(1, 2)` and the section
`(1, ω * 5 + 1)` decode to `(⊥, ⊤)`).  The statements here show that the **bottom pattern** is the
only obstruction: if `ν ∘ r` is bottom exactly where some lawful labelling `q` is bottom (a
**lawful companion**), then `ν ∘ r` is lawful; conversely, a lawful `ν ∘ r` is its own companion
(`CellScheme.Rows.isLawful_comp_iff_exists_bot_iff`).  Agreement of `ν ∘ r` with a lawful `q`
capped at a label `γ ≠ ⊥` gives the same bottom pattern, hence the **positive-cap transport**
(`CellScheme.Rows.IsLawfulBelow.map_of_min_eq`); at `γ = ⊥` the agreement is automatic and the
conclusion can fail (`VaughtConjecture.Extension.FlatteningExamples`).  When `ν` sends no
non-bottom value of `r` to bottom, `r` is its own companion
(`CellScheme.Rows.IsLawful.map_of_apply_eq_bot`), which generalizes the transport through a
witness that reflects bottom everywhere (`CellScheme.Rows.IsLawful.map_of_bot_reflecting`).

* **The zero set of a witness** (`Label.IsWitness.apply_visibilityReplace_eq_bot`): the labels a
  shifter sends to bottom form a lower set closed under every visibility replacement, at every
  threshold, since the guard `σ x ≤ g k` holds at such a label.
* **Witness interpolation** (`Label.exists_isWitness_interpolation`).  Let `f` be monotone, fix
  bottom, and commute with visibility replacement at every threshold `≤ m` (such as the composite
  `ν ∘ τ` of witnesses bounded by grades `K ≥ m` and `m`, which may fail the guard above `m`).
  Let `S` be a lower set of labels closed under every visibility replacement.  Then some witness
  `ρ` bounded by grade `m` is bottom on `S` and equals `f` at every label outside `S` that `f`
  does not send to bottom.  The interpolant is bottom on `S` and on the blocks that `f` sends
  entirely to bottom; elsewhere it is the maximum of `f` and the finite part of the label capped
  at `m`, which is at most `f` wherever `f` is not bottom and keeps the interpolant away from
  bottom in a block that `f` sends to bottom only in part.
* **Mapped locality with a lawful companion** (`Label.TransformsTo.map_of_bot_iff`).  For a cell
  `c` of maximal grade, if `E ⇒ (d ↦ min (p d) (p c))` and `E ⇒ (d ↦ min (q d) (q c))` with
  labels at `c` self-visible at its grade, and `ν (p d) = ⊥ ↔ q d = ⊥`, then
  `E ⇒ (d ↦ min (ν (p d)) (ν (p c)))`: interpolate `ν ∘ τ` (`τ` the capped witness of `p`) off the
  zero set of the capped witness of `q`.
* **Transport of lawfulness** (`CellScheme.Rows.IsLawful.map_of_bot_iff`,
  `CellScheme.Rows.IsLawful.map_of_min_eq`, `CellScheme.Rows.IsLawful.map_of_apply_eq_bot`, and
  their forms below a pair).

The hypothesis `γ ≠ ⊥` is the only condition on the cap: `γ` need not be self-visible, and only the
grades of the cells below the pair, at most `K`, enter.  The application is to the owner
alignment of the completion (`VaughtConjecture.Extension.OwnerCappedLift`): there, a labelling `r`
lawful below the target pair of a lift, extending the aligned encoding, is decoded by the extended
decoder `ν` of the alignment decoder, and the decoded labelling `ν ∘ r`, agreeing at the positive
cap of the lift with the lawful ambient labelling, is lawful by the transport here
(`CellScheme.Rows.hasOwnerCappedLifts_of_source`).  The cap `⊥` is treated separately, by the
boundary lift of the prescription capped at the owner label
(`CellScheme.Rows.hasOwnerCappedLifts_bot_of_boundary`).

## Placement

Checkpoint 2.4 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Witnesses are [Kni26, Definition 2.3.9] and visibility replacement is [Kni26, Definition 2.2.3];
lawful sections are [Kni26, Definition 2.5.4].
-/

universe u

namespace VaughtConjecture.Label

open Ordinal

variable {f σ ν : Label.{u} → Label.{u}} {g : ℕ → Label.{u}} {m n k i N M K : ℕ}
  {x y γ : Label.{u}}

/-! ### Replacement rules -/

/-- Replacing at a threshold `M ≥ k` with value `M` forgets an earlier replacement at `k` with a
value `i ≤ k`. -/
theorem _root_.Ordinal.visibilityReplace_self_visibilityReplace_of_le (hi : i ≤ k) (hkM : k ≤ M)
    (o : Ordinal.{u}) :
    Ordinal.visibilityReplace M M (Ordinal.visibilityReplace k i o) =
      Ordinal.visibilityReplace M M o := by
  have hik : (i : Ordinal.{u}) ≤ k := by exact_mod_cast hi
  have hkM' : (k : Ordinal.{u}) ≤ M := by exact_mod_cast hkM
  conv_lhs => rw [Ordinal.visibilityReplace, Ordinal.visibilityReplace_div,
    Ordinal.visibilityReplace_mod]
  rw [Ordinal.visibilityReplace]
  by_cases hm : o % ω < k
  · rw [ite_eq_left hm, ite_eq_left (hm.trans_le hkM')]
    by_cases hiM : (i : Ordinal.{u}) < M
    · rw [ite_eq_left hiM]
    · rw [ite_eq_right hiM, le_antisymm (hik.trans hkM') (not_lt.mp hiM)]
  · rw [ite_eq_right hm]

/-- Replacing at a threshold `M ≥ k` with value `M` forgets an earlier replacement at `k` with a
value `i ≤ k`. -/
theorem visibilityReplace_self_visibilityReplace_of_le (hi : i ≤ k) (hkM : k ≤ M)
    (x : Label.{u}) :
    visibilityReplace M M (visibilityReplace k i x) = visibilityReplace M M x := by
  induction x using recBotCoeTop with
  | bot => rfl
  | coe o => simp [Ordinal.visibilityReplace_self_visibilityReplace_of_le hi hkM]
  | top => rfl

/-- A replacement at threshold `M` with value `M` is self-visible at `M`. -/
theorem isSelfVisible_visibilityReplace_self (M : ℕ) (x : Label.{u}) :
    IsSelfVisible M (visibilityReplace M M x) :=
  visibilityReplace_self_visibilityReplace le_rfl x

/-- A label that is not bottom and is self-visible at `n` is at least the ordinal `n`. -/
theorem natCast_le_of_isSelfVisible (h : IsSelfVisible n y) (hy : y ≠ ⊥) :
    ((n : Ordinal.{u}) : Label.{u}) ≤ y := by
  induction y using recBotCoeTop with
  | bot => exact absurd rfl hy
  | coe o => exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
      ((isSelfVisible_coe.mp h).trans (Ordinal.mod_le o ω)))
  | top => exact le_top

/-- **The zero set of a shifter is closed under every visibility replacement**, at every
threshold: at a label sent to bottom the guard holds. -/
theorem IsWitness.apply_visibilityReplace_eq_bot (hw : IsWitness g σ) (hx : σ x = ⊥) (k : ℕ)
    (hi : i ≤ k) : σ (visibilityReplace k i x) = ⊥ := by
  rw [hw.visibilityReplace_comm x k (hx ▸ bot_le) i hi, hx, visibilityReplace_bot]

/-- A map commuting with the replacements at the thresholds `≤ m` keeps self-visibility at every
threshold `n ≤ m`. -/
private theorem isSelfVisible_apply
    (hcomm : ∀ x, ∀ k ≤ m, ∀ i ≤ k, f (visibilityReplace k i x) = visibilityReplace k i (f x))
    (hn : n ≤ m) (hx : IsSelfVisible n x) : IsSelfVisible n (f x) := by
  have h := hcomm x n hn n le_rfl
  rw [hx] at h
  exact h.symm

/-! ### The finite part capped at a grade -/

/-- The finite part of a label capped at `m`, as an ordinal label: bottom for bottom, the ordinal
`min (o % ω) m` for an ordinal `o`, and `m` for the formal top.  It is the lower bound that keeps
the interpolant of `exists_isWitness_interpolation` away from bottom. -/
private noncomputable def finitePartCap (m : ℕ) : Label.{u} → Label.{u} :=
  recBotCoeTop ⊥ (fun o ↦ ((min (o % ω) (m : Ordinal.{u}) : Ordinal.{u}) : Label.{u}))
    ((m : Ordinal.{u}) : Label.{u})

private theorem finitePartCap_bot : finitePartCap m (⊥ : Label.{u}) = ⊥ := rfl

private theorem finitePartCap_top : finitePartCap m (⊤ : Label.{u}) = ((m : Ordinal.{u}) : Label) :=
  rfl

private theorem finitePartCap_coe (o : Ordinal.{u}) :
    finitePartCap m (o : Label.{u}) = ((min (o % ω) (m : Ordinal.{u}) : Ordinal.{u}) : Label.{u}) :=
  rfl

/-- The finite part of an ordinal is a natural number. -/
private theorem exists_mod_eq (o : Ordinal.{u}) : ∃ n : ℕ, o % ω = n :=
  lt_omega0.mp (mod_lt o omega0_ne_zero)

private theorem finitePartCap_ne_bot (hx : x ≠ ⊥) : finitePartCap m x ≠ ⊥ := by
  induction x using recBotCoeTop with
  | bot => exact absurd rfl hx
  | coe o => simp [finitePartCap_coe]
  | top => simp [finitePartCap_top]

private theorem finitePartCap_le (m : ℕ) (x : Label.{u}) :
    finitePartCap m x ≤ ((m : Ordinal.{u}) : Label.{u}) := by
  induction x using recBotCoeTop with
  | bot => exact bot_le
  | coe o => exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (min_le_right _ _))
  | top => exact le_rfl

/-- The finite part capped at `m` commutes with visibility replacement at the thresholds `≤ m`. -/
private theorem finitePartCap_visibilityReplace (hk : k ≤ m) (hi : i ≤ k) (x : Label.{u}) :
    finitePartCap m (visibilityReplace k i x) = visibilityReplace k i (finitePartCap m x) := by
  induction x using recBotCoeTop with
  | bot => rfl
  | coe o =>
    obtain ⟨n, hn⟩ := exists_mod_eq o
    rw [visibilityReplace_coe, finitePartCap_coe, finitePartCap_coe, visibilityReplace_coe,
      Ordinal.visibilityReplace_mod, hn, ← Nat.mono_cast.map_min, Ordinal.visibilityReplace_natCast]
    by_cases hnk : n < k
    · have : min n m < k := (min_le_left n m).trans_lt hnk
      simp only [Nat.cast_lt, hnk, this, ↓reduceIte, ← Nat.mono_cast.map_min,
        min_eq_left (hi.trans hk)]
    · have : ¬ min n m < k := by omega
      simp only [Nat.cast_lt, hnk, this, ↓reduceIte, ← Nat.mono_cast.map_min]
  | top =>
    rw [visibilityReplace_top, finitePartCap_top, visibilityReplace_coe,
      Ordinal.visibilityReplace_natCast, ite_eq_right (by omega)]

/-- **The finite part capped at `m` lies below a map commuting with the replacements at the
thresholds `≤ m`** at every label that the map does not send to bottom: such a value is
self-visible at the capped finite part. -/
private theorem finitePartCap_le_apply
    (hcomm : ∀ x, ∀ k ≤ m, ∀ i ≤ k, f (visibilityReplace k i x) = visibilityReplace k i (f x))
    (hx : f x ≠ ⊥) : finitePartCap m x ≤ f x := by
  induction x using recBotCoeTop with
  | bot => exact bot_le
  | coe o =>
    obtain ⟨n, hn⟩ := exists_mod_eq o
    rw [finitePartCap_coe, hn, ← Nat.mono_cast.map_min]
    refine natCast_le_of_isSelfVisible (isSelfVisible_apply hcomm (min_le_right n m) ?_) hx
    exact isSelfVisible_coe.mpr (by rw [hn]; exact_mod_cast min_le_left n m)
  | top =>
    rw [finitePartCap_top]
    exact natCast_le_of_isSelfVisible (isSelfVisible_apply hcomm le_rfl (isSelfVisible_top m)) hx

/-- In one block, the finite part capped at `m` is monotone: `x ≤ y ≤ vr M M x`. -/
private theorem finitePartCap_mono_of_le_visibilityReplace (hxy : x ≤ y)
    (hy : y ≤ visibilityReplace M M x) : finitePartCap m x ≤ finitePartCap m y := by
  induction x using recBotCoeTop with
  | bot => exact bot_le
  | top => rw [top_le_iff.mp hxy]
  | coe o =>
    induction y using recBotCoeTop with
    | bot => exact absurd hxy (not_le.mpr (WithBot.bot_lt_coe _))
    | top => exact absurd hy (by simp [visibilityReplace_coe])
    | coe o' =>
      have h₁ : o ≤ o' := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hxy)
      have h₂ : o' ≤ Ordinal.visibilityReplace M M o := by
        rw [visibilityReplace_coe] at hy
        exact WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hy)
      have hdiv : o / ω = o' / ω := by
        refine le_antisymm (Ordinal.div_le_left h₁ ω) (Order.lt_succ_iff.mp ?_)
        rw [← lt_mul_iff_div_lt omega0_ne_zero, Ordinal.mul_succ]
        exact h₂.trans_lt (Ordinal.visibilityReplace_lt M M o)
      rw [finitePartCap_coe, finitePartCap_coe]
      exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
        (min_le_min_right _ (mod_le_mod_of_div_eq h₁ hdiv)))

/-! ### Witness interpolation -/

/-- The labels sent to bottom by the interpolant: those of `S`, and those whose replacements
`vr N N x`, for every `N`, are sent to bottom by `f` (the blocks that `f` sends entirely to
bottom). -/
private def IsInterpolantZero (f : Label.{u} → Label.{u}) (S : Set Label.{u}) (x : Label.{u}) :
    Prop :=
  x ∈ S ∨ ∀ N : ℕ, f (visibilityReplace N N x) = ⊥

open Classical in
/-- The interpolant of `exists_isWitness_interpolation`. -/
private noncomputable def interpolant (f : Label.{u} → Label.{u}) (S : Set Label.{u}) (m : ℕ)
    (x : Label.{u}) : Label.{u} :=
  if IsInterpolantZero f S x then ⊥ else max (f x) (finitePartCap m x)

/-- **Witness interpolation.**  Let `f` fix bottom, be monotone, and commute with visibility
replacement at every threshold `≤ m`, and let `S` be a lower set of labels closed under every
visibility replacement.  Then some witness `ρ` bounded by grade `m` is bottom on `S` and equals
`f` at every label outside `S` that `f` does not send to bottom.  It repairs the guard of a
composite of witnesses above `m` without bottom reflection, when the labels it must send to
bottom form such a set `S` (`TransformsTo.map_of_bot_iff`). -/
theorem exists_isWitness_interpolation (hbot : f ⊥ = ⊥) (hmono : Monotone f)
    (hcomm : ∀ x, ∀ k ≤ m, ∀ i ≤ k, f (visibilityReplace k i x) = visibilityReplace k i (f x))
    {S : Set Label.{u}} (hdown : ∀ ⦃x y : Label.{u}⦄, x ≤ y → y ∈ S → x ∈ S)
    (hvr : ∀ x ∈ S, ∀ k, ∀ i ≤ k, visibilityReplace k i x ∈ S) :
    ∃ ρ, IsWitness (stepSuppressor.{u} m) ρ ∧ (∀ x ∈ S, ρ x = ⊥) ∧
      ∀ x ∉ S, f x ≠ ⊥ → ρ x = f x := by
  classical
  set Z := IsInterpolantZero f S
  -- The zero set is a lower set closed under every replacement, and reflected by them.
  have hZdown {x y : Label.{u}} (hxy : x ≤ y) (hy : Z y) : Z x := by
    rcases (hy : y ∈ S ∨ ∀ N : ℕ, f (visibilityReplace N N y) = ⊥) with h | h
    · exact Or.inl (hdown hxy h)
    · exact Or.inr fun N ↦ le_bot_iff.mp ((h N) ▸ hmono (monotone_visibilityReplace le_rfl hxy))
  have hZvr {x : Label.{u}} (hx : Z x) (k : ℕ) {i : ℕ} (hi : i ≤ k) :
      Z (visibilityReplace k i x) := by
    rcases (hx : x ∈ S ∨ ∀ N : ℕ, f (visibilityReplace N N x) = ⊥) with h | h
    · exact Or.inl (hvr x h k i hi)
    refine Or.inr fun N ↦ le_bot_iff.mp ?_
    have hM : IsSelfVisible N (visibilityReplace (max N k) (max N k) x) :=
      (isSelfVisible_visibilityReplace_self _ x).mono (le_max_left N k)
    calc f (visibilityReplace N N (visibilityReplace k i x))
        ≤ f (visibilityReplace N N (visibilityReplace (max N k) (max N k)
            (visibilityReplace k i x))) :=
          hmono (monotone_visibilityReplace le_rfl (le_visibilityReplace (by omega) _))
      _ = f (visibilityReplace (max N k) (max N k) x) := by
          rw [visibilityReplace_self_visibilityReplace_of_le hi (le_max_right N k),
            hM.visibilityReplace_eq]
      _ = ⊥ := h _
  have hZback {x : Label.{u}} {k i : ℕ} (hi : i ≤ k) (hx : Z (visibilityReplace k i x)) :
      Z x := by
    have h := hZvr hx k le_rfl
    rw [visibilityReplace_self_visibilityReplace hi] at h
    exact hZdown (le_visibilityReplace (by omega) x) h
  have hZbot : Z ⊥ := Or.inr fun N ↦ by rw [visibilityReplace_bot, hbot]
  have hρZ {x : Label.{u}} (hx : Z x) : interpolant f S m x = ⊥ := ite_eq_left hx
  have hρnZ {x : Label.{u}} (hx : ¬ Z x) :
      interpolant f S m x = max (f x) (finitePartCap m x) := ite_eq_right hx
  have hρne {x : Label.{u}} (hx : ¬ Z x) : interpolant f S m x ≠ ⊥ := by
    rw [hρnZ hx]
    exact ne_bot_of_le_ne_bot (finitePartCap_ne_bot fun (h : x = ⊥) ↦ hx (h ▸ hZbot))
      (le_max_right _ _)
  refine ⟨interpolant f S m, ⟨(IsWitness.id_step m).antitone, (IsWitness.id_step m).isSelfVisible,
    hρZ hZbot, fun x y hxy ↦ ?_, fun x k hx i hi ↦ ?_⟩, fun x hx ↦ hρZ (.inl hx),
    fun x hxS hfx ↦ ?_⟩
  · -- Monotonicity.
    by_cases hy : Z y
    · rw [hρZ (hZdown hxy hy)]
      exact bot_le
    by_cases hx : Z x
    · rw [hρZ hx]
      exact bot_le
    rw [hρnZ hx, hρnZ hy]
    refine max_le (le_max_of_le_left (hmono hxy)) ?_
    obtain ⟨N, hN⟩ : ∃ N, f (visibilityReplace N N x) ≠ ⊥ := by
      by_contra h
      exact hx (Or.inr fun N ↦ by_contra fun hN ↦ h ⟨N, hN⟩)
    set M := max N m
    set z := visibilityReplace M M x
    have hz : f z ≠ ⊥ := ne_bot_of_le_ne_bot hN (hmono (by
      calc visibilityReplace N N x ≤ visibilityReplace M M (visibilityReplace N N x) :=
            le_visibilityReplace (by omega) _
        _ = z := visibilityReplace_self_visibilityReplace_of_le le_rfl (le_max_left N m) x))
    rcases le_or_gt z y with hzy | hyz
    · refine le_max_of_le_left ((finitePartCap_le m x).trans ?_)
      refine (natCast_le_of_isSelfVisible (isSelfVisible_apply hcomm le_rfl ?_) hz).trans
        (hmono hzy)
      exact (isSelfVisible_visibilityReplace_self M x).mono (le_max_right N m)
    · exact le_max_of_le_right (finitePartCap_mono_of_le_visibilityReplace hxy hyz.le)
  · -- Commutation with visibility replacement, and the guard above `m`.
    by_cases hk : k ≤ m
    · by_cases hZ : Z x
      · rw [hρZ hZ, hρZ (hZvr hZ k hi), visibilityReplace_bot]
      · rw [hρnZ hZ, hρnZ fun h ↦ hZ (hZback hi h), hcomm x k hk i hi,
          finitePartCap_visibilityReplace hk hi, visibilityReplace_max hi]
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
      have hZ : Z x := by
        by_contra h
        exact hρne h hx
      rw [hρZ hZ, hρZ (hZvr hZ k hi), visibilityReplace_bot]
  · -- Agreement with `f` off `S` where `f` is not bottom.
    have hZ : ¬ Z x := by
      rintro (h | h : x ∈ S ∨ ∀ N : ℕ, f (visibilityReplace N N x) = ⊥)
      · exact hxS h
      · exact hfx (le_bot_iff.mp ((h 0) ▸ hmono (le_visibilityReplace (by omega) x)))
    rw [hρnZ hZ, max_eq_left (finitePartCap_le_apply hcomm hfx)]

/-! ### Mapped locality with a lawful companion -/

variable {D : Type*} {grade : D → ℕ}

/-- **Mapped locality with a lawful companion.**  Let `c` be a cell of maximal grade, at most `K`,
let `E ⇒ (d ↦ min (p d) (p c))` and `E ⇒ (d ↦ min (q d) (q c))` with `p c` and `q c` self-visible
at the grade of `c`, and let `ν` be a witness bounded by grade `K` that sends `p d` to bottom
exactly when `q d` is bottom.  Then `E ⇒ (d ↦ min (ν (p d)) (ν (p c)))`.  No bottom reflection of
`ν` and no shortness of `E` is assumed.  It proves the locality in the transport of lawfulness
(`CellScheme.Rows.IsLawful.map_of_bot_iff`). -/
theorem TransformsTo.map_of_bot_iff {E p q : D → Label.{u}} {c : D}
    (hmax : ∀ d, grade d ≤ grade c) (hcK : grade c ≤ K)
    (hvis : IsSelfVisible (grade c) (p c)) (hloc : TransformsTo grade E fun d ↦ min (p d) (p c))
    (hvisq : IsSelfVisible (grade c) (q c))
    (hlocq : TransformsTo grade E fun d ↦ min (q d) (q c))
    (hν : IsWitness (stepSuppressor K) ν) (hbot : ∀ d, ν (p d) = ⊥ ↔ q d = ⊥) :
    TransformsTo grade E fun d ↦ min (ν (p d)) (ν (p c)) := by
  obtain ⟨τ, hτ, -, hcap⟩ := hloc.exists_isWitness_capped hmax hvis
  obtain ⟨τq, hτq, -, hcapq⟩ := hlocq.exists_isWitness_capped hmax hvisq
  have hcomm : ∀ x, ∀ k ≤ grade c, ∀ i ≤ k,
      (ν ∘ τ) (visibilityReplace k i x) = visibilityReplace k i ((ν ∘ τ) x) := by
    intro x k hk i hi
    simp only [Function.comp_apply]
    rw [hτ.visibilityReplace_comm x k (by simp [hk]) i hi,
      hν.visibilityReplace_comm _ k (by simp [hk.trans hcK]) i hi]
  obtain ⟨ρ, hρ, hS, hf⟩ := exists_isWitness_interpolation (f := ν ∘ τ) (m := grade c)
    (S := {x | τq x = ⊥}) (by simp [hτ.map_bot, hν.map_bot]) (hν.monotone.comp hτ.monotone)
    hcomm (fun x y hxy hy ↦ le_bot_iff.mp ((show τq y = ⊥ from hy) ▸ hτq.monotone hxy))
    (fun x hx k i hi ↦ hτq.apply_visibilityReplace_eq_bot hx k hi)
  refine ⟨_, ρ, hρ, fun d ↦ ?_⟩
  -- Beta-reduce the target and expose the step suppressor at the grade of `d`.
  change min (ν (p d)) (ν (p c)) = min (ρ (E d)) (stepSuppressor (grade c) (grade d))
  rw [stepSuppressor_of_le (hmax d), min_top_right]
  by_cases hd : τq (E d) = ⊥
  · rw [hS _ hd]
    rw [hcapq, min_eq_bot] at hd
    rcases hd with h | h
    · rw [(hbot d).mpr h, min_eq_left bot_le]
    · rw [(hbot c).mpr h, min_eq_right bot_le]
  · have hne : (ν ∘ τ) (E d) ≠ ⊥ := by
      rw [hcapq, min_eq_bot, not_or] at hd
      rw [Function.comp_apply, hcap, hν.monotone.map_min, Ne, min_eq_bot, not_or,
        hbot d, hbot c]
      exact hd
    rw [hf _ hd hne, Function.comp_apply, hcap, hν.monotone.map_min]

/-- Two labels that agree capped at a label `γ ≠ ⊥` are bottom together. -/
theorem eq_bot_iff_of_min_eq (h : min x γ = min y γ) (hγ : γ ≠ ⊥) : x = ⊥ ↔ y = ⊥ := by
  have key : ∀ z, z = ⊥ ↔ min z γ = ⊥ := fun z ↦ by rw [min_eq_bot, or_iff_left hγ]
  rw [key x, key y, h]

end VaughtConjecture.Label

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {K : ℕ}
  {ν : Label.{u} → Label.{u}} {γ : Label.{u}}

namespace IsLawful

variable {r q : ι → Label.{u}}

/-- **Transport of lawfulness through a witness with a lawful companion.**  Let `r` and `q` be
lawful, the grades at most `K`, and `ν` a witness bounded by grade `K` that sends `r d` to bottom
exactly when `q d` is bottom.  Then `ν ∘ r` is lawful.  It proves the positive-cap transport
(`IsLawful.map_of_min_eq`), by which the decoded labelling is lawful in the owner alignment of the
completion (`CellScheme.Rows.hasOwnerCappedLifts_of_source`). -/
theorem map_of_bot_iff (hr : R.IsLawful r) (hq : R.IsLawful q) (hK : ∀ d, D.grade d ≤ K)
    (hν : IsWitness (stepSuppressor K) ν) (hbot : ∀ d, ν (r d) = ⊥ ↔ q d = ⊥) :
    R.IsLawful (ν ∘ r) where
  orderly d := hν.isSelfVisible_apply (hr.orderly d) (by simp [hK d])
  locality s := TransformsTo.map_of_bot_iff
    (grade := fun d : D.below (D.gradedIndex s) ↦ D.grade d) (E := R.row s)
    (p := fun d ↦ r d) (q := fun d ↦ q d) (c := ⟨s, D.mem_below_gradedIndex s⟩)
    (fun d ↦ d.2.2) (hK s) (hr.orderly s) (hr.locality s) (hq.orderly s) (hq.locality s) hν
    fun d ↦ hbot d
  availability s t hst hg := by
    obtain ⟨u, hu, hle⟩ := hr.availability s t hst hg
    exact ⟨u, hu, hν.monotone hle⟩

/-- **Positive-cap transport of lawfulness.**  Let `r` and `q` be lawful, the grades at most `K`,
`ν` a witness bounded by grade `K`, and `γ ≠ ⊥` a label at which `ν ∘ r` agrees with `q` capped:
`min (ν (r d)) γ = min (q d) γ`.  Then `ν ∘ r` is lawful.  The cap need not be self-visible. -/
theorem map_of_min_eq (hr : R.IsLawful r) (hq : R.IsLawful q) (hK : ∀ d, D.grade d ≤ K)
    (hν : IsWitness (stepSuppressor K) ν) (hγ : γ ≠ ⊥)
    (hag : ∀ d, min (ν (r d)) γ = min (q d) γ) : R.IsLawful (ν ∘ r) :=
  hr.map_of_bot_iff hq hK hν fun d ↦ eq_bot_iff_of_min_eq (hag d) hγ

/-- **Transport of lawfulness without global bottom reflection.**  If `ν` sends no non-bottom
value of the lawful section `r` to bottom, then `ν ∘ r` is lawful: `r` is its own lawful companion
(`IsLawful.map_of_bot_iff`).  It generalizes `IsLawful.map_of_bot_reflecting`, which asks bottom
reflection at every label; in the completion, which is not constructed here, it is to decode a
labelling of codes whose non-bottom codes the decoder reads as non-bottom, such as the flattened
codes of `VaughtConjecture.Extension.FlattenedSource`. -/
theorem map_of_apply_eq_bot (hr : R.IsLawful r) (hK : ∀ d, D.grade d ≤ K)
    (hν : IsWitness (stepSuppressor K) ν) (hbot : ∀ d, ν (r d) = ⊥ → r d = ⊥) :
    R.IsLawful (ν ∘ r) :=
  hr.map_of_bot_iff hr hK hν fun d ↦ ⟨hbot d, fun h ↦ by rw [h, hν.map_bot]⟩

end IsLawful

/-- **The bottom pattern is the only obstruction.**  For a lawful section `r` on grades at most
`K` and a witness `ν` bounded by grade `K`, the section `ν ∘ r` is lawful exactly when some lawful
section is bottom at the same cells as `ν ∘ r`. -/
theorem isLawful_comp_iff_exists_bot_iff {r : ι → Label.{u}} (hr : R.IsLawful r)
    (hK : ∀ d, D.grade d ≤ K) (hν : IsWitness (stepSuppressor K) ν) :
    R.IsLawful (ν ∘ r) ↔ ∃ q, R.IsLawful q ∧ ∀ d, ν (r d) = ⊥ ↔ q d = ⊥ :=
  ⟨fun h ↦ ⟨ν ∘ r, h, fun _ ↦ Iff.rfl⟩, fun ⟨_, hq, hbot⟩ ↦ hr.map_of_bot_iff hq hK hν hbot⟩

namespace IsLawfulBelow

variable {X : Finset α × ℕ} {r q : D.below X → Label.{u}}

/-- **Transport of lawfulness through a witness with a lawful companion**, below a pair `X`
(`IsLawful.map_of_bot_iff`). -/
theorem map_of_bot_iff (hr : R.IsLawfulBelow X r) (hq : R.IsLawfulBelow X q)
    (hK : ∀ d : D.below X, D.grade d ≤ K) (hν : IsWitness (stepSuppressor K) ν)
    (hbot : ∀ d, ν (r d) = ⊥ ↔ q d = ⊥) : R.IsLawfulBelow X (ν ∘ r) :=
  isLawfulBelow_iff.mpr ((isLawfulBelow_iff.mp hr).map_of_bot_iff (isLawfulBelow_iff.mp hq) hK hν
    hbot)

/-- **Positive-cap transport of lawfulness**, below a pair `X` (`IsLawful.map_of_min_eq`).  Let
`r` and `q` be lawful below `X`, the grades of the cells below `X` at most `K`, `ν` a witness
bounded by grade `K`, and `γ ≠ ⊥` with `min (ν (r d)) γ = min (q d) γ`.  Then `ν ∘ r` is lawful
below `X`.  In the owner alignment of the completion
(`CellScheme.Rows.hasOwnerCappedLifts_of_source`), `r` is a labelling lawful below the target pair
of a lift, `ν` the extended decoder of the alignment decoder, and `q` the ambient labelling at the
positive cap of the lift, so that the decoded labelling is lawful. -/
theorem map_of_min_eq (hr : R.IsLawfulBelow X r) (hq : R.IsLawfulBelow X q)
    (hK : ∀ d : D.below X, D.grade d ≤ K) (hν : IsWitness (stepSuppressor K) ν) (hγ : γ ≠ ⊥)
    (hag : ∀ d, min (ν (r d)) γ = min (q d) γ) : R.IsLawfulBelow X (ν ∘ r) :=
  hr.map_of_bot_iff hq hK hν fun d ↦ eq_bot_iff_of_min_eq (hag d) hγ

/-- **Transport of lawfulness without global bottom reflection**, below a pair `X`
(`IsLawful.map_of_apply_eq_bot`). -/
theorem map_of_apply_eq_bot (hr : R.IsLawfulBelow X r) (hK : ∀ d : D.below X, D.grade d ≤ K)
    (hν : IsWitness (stepSuppressor K) ν) (hbot : ∀ d, ν (r d) = ⊥ → r d = ⊥) :
    R.IsLawfulBelow X (ν ∘ r) :=
  isLawfulBelow_iff.mpr ((isLawfulBelow_iff.mp hr).map_of_apply_eq_bot hK hν hbot)

end IsLawfulBelow

end VaughtConjecture.CellScheme.Rows

end
