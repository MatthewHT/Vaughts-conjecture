-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.Gd535b871c3fd8
import AFKBatch.G145c172bfe096
import VaughtConjecture.Label.StepWitness
import VaughtConjecture.Label.Transform


-- VaughtConjecture.Extension.OwnerAlignment
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FlattenedSource
-- import VaughtConjecture.Extension.Restoration
-- import VaughtConjecture.Label.Band

/-!
# Owner-local alignment

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.4 (the alignment of owners); Layer 1 (guarded
composition retains its guards); semantic contract, item 3.

Let `o` be an owner of grade `m` (a cell with its row `E`) of maximal grade among the cells below
it, and let `p` be a lawful prescription below `o`.  The owner-capped lift of the completion
(`CellScheme.Rows.HasOwnerCappedLifts`) must read `p` capped at the label `p o` literally on the
cells below `o`, while keeping the observation of an ambient labelling at a cap `γ < p o`.  The
ambient is known only through a **source** `s` below `o`: a lawful labelling, **short** at `m`
(`Label.IsShort m`: every finite part at most `m`), with `s o ≠ ⊤`, and a witness `τ` bounded by
grade `m` (a value map with `IsWitness (stepSuppressor m) τ`, a bound on the grades where its guard
is vacuous, not on its values) with `τ ≤ γ` and `τ ∘ s = min p γ`.  The **owner-local alignment**
(`Label.exists_ownerAlignment`, and below a pair
`CellScheme.Rows.IsLawfulBelow.exists_ownerAlignment`) produces

* a **source cap** `h`, with `⊥ < h ≤ s o`, `h ≠ ⊤`, and `h` self-visible and short at `m`;
* a **reading cap** `δ`, with `γ ≤ δ ≤ p o` and `δ` self-visible at `m`;
* a witness `ρ` bounded by grade `m`, the **alignment decoder**, with `ρ h = δ`,

such that `ρ` reads the prescription from the source capped at `δ`,
`min (p e) δ = min (ρ (s e)) δ`; every cell whose prescription capped at the owner label exceeds
`δ` has its source at least `h` (the **alignment**); and `ρ` agrees with `τ` capped at `γ` at every
label short at `m`.  The source and the prescription are lawful labellings of the same cells; no
relation between them is assumed beyond `τ ∘ s = min p γ`.

**The source cap.**  A cell `e` is *saturated* when `τ (s e) = γ`; the owner is saturated, since
`γ < p o`.  The source cap is the least value of `visibilityReplace m m (s e)` over the saturated
cells: the end `ω * b + m` of the *strip* `[ω * b, ω * b + m]` of `s e` when the finite part of
`s e` is below `m`, and `s e` itself otherwise.  It is short at `m`, since the source is
(`Label.isShort_visibilityReplace_self`).  A saturated cell whose source lies below `h` lies in the
strip that ends at `h`.

**The two cases.**  If every cell `e` with `γ < min (p e) (p o)` has `h ≤ s e`, the alignment
holds with `δ = γ` and `ρ = τ`.  Otherwise some such cell `d` has `s d < h`: its source is
`ω * b + i` with `i < m`, and `h = ω * b + m`.  Write `α` and `β` for the capped witnesses of the
localities of `s` and `p` at `o` (`Label.TransformsTo.exists_isWitness_capped`):
`α (E e) = min (s e) (s o)` and `β (E e) = min (p e) (p o)`.  Since `α (E d) = ω * b + i` is not
self-visible at `m`, the row entry `E d` is `ω * b' + i`, and `α` carries the strip of `b'` onto the
strip of `b` point by point (`α (ω * b' + n) = ω * b + n` for `n ≤ m`).  The alignment decoder is
the maximum of `τ` and of `β` after the *block shift* from the strip of `b` to the strip of `b'`,
repaired above `m` by flattening of finite parts (`Label.isWitness_comp_flatten`); the reading
cap is `δ = β (ω * b' + m)`.  It reads every saturated source in the strip of `h` through `β`,
because the strip of `b'` is the only strip that `α` carries onto the strip of `b`, and it reads
every source at least `h` as at least `δ`, because `α` reflects the order at the end of the strip.
In this second case the alignment decoder is **retuned**: it is no longer `τ`, but agrees with `τ`
capped at `γ` on the labels short at `m` and reads the strip of `h` through `β` above `γ`, and its
reading cap `δ` may exceed `γ` (`VaughtConjecture.Extension.AlignmentExamples` shows that it must,
in an example).

**The one-grade step.**  In the one-grade step of the recursion on the grade, `γ` is the cap of
the lift (when it is not `⊥`), `p` the prescription, and `s` the restriction to the cells below
the owner of the row of the full-scope cell that serves the lift: its locality for the ambient,
capped at `γ`, gives `τ`.  The alignment is the input of the aligned encoding
(`VaughtConjecture.Extension.AlignedEncoding`), which builds a lawful labelling of codes below the
owner that agrees with `s` capped at `h` and decodes literally to `p` capped at `p o`.  The
alignment also holds on the flattened source of the prescription
(`CellScheme.Rows.IsLawfulBelow.exists_ownerAlignment_flattenedSource`), the source of
`VaughtConjecture.Extension.FlattenedSource` with its witness.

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

variable {m i n k : ℕ} {b b' : Ordinal.{u}} {α β τ : Label.{u} → Label.{u}}
  {x z γ : Label.{u}}

/-! ### Points of a block -/

/-- The point `ω * b + n` of the block `b`, as a label. -/
private noncomputable abbrev pt (b : Ordinal.{u}) (n : ℕ) : Label.{u} :=
  ((ω * b + n : Ordinal.{u}) : Label.{u})

/-- Visibility replacement of a point of a block replaces its finite part. -/
private theorem pt_visibilityReplace (b : Ordinal.{u}) (k i n : ℕ) :
    visibilityReplace k i (pt b n) = pt b (if n < k then i else n) := by
  rw [visibilityReplace_coe, Ordinal.visibilityReplace_omega0_mul_add_natCast]

/-- Points of blocks compare lexicographically in block and finite part. -/
private theorem pt_le_pt_iff {b b' : Ordinal.{u}} {n n' : ℕ} :
    pt b n ≤ pt b' n' ↔ b < b' ∨ b = b' ∧ n ≤ n' := by
  rw [WithBot.coe_le_coe, WithTop.coe_le_coe, omega0_mul_add_natCast_le_iff]

/-- Points of blocks compare strictly lexicographically in block and finite part. -/
private theorem pt_lt_pt_iff {b b' : Ordinal.{u}} {n n' : ℕ} :
    pt b n < pt b' n' ↔ b < b' ∨ b = b' ∧ n < n' := by
  rw [lt_iff_le_not_ge, pt_le_pt_iff, pt_le_pt_iff]
  constructor
  · rintro ⟨h | ⟨rfl, h⟩, h'⟩
    · exact .inl h
    · exact .inr ⟨rfl, by by_contra hn; exact h' (.inr ⟨rfl, by omega⟩)⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact ⟨.inl h, fun h' ↦ h'.elim (fun h' ↦ h'.asymm h) fun h' ↦ h.ne h'.1.symm⟩
    · exact ⟨.inr ⟨rfl, h.le⟩, fun h' ↦ h'.elim (lt_irrefl _) fun h' ↦ by omega⟩

/-- A point of a block determines its block and its finite part. -/
private theorem pt_inj {b b' : Ordinal.{u}} {n n' : ℕ} (h : pt b n = pt b' n') :
    b = b' ∧ n = n' := by
  rcases (pt_le_pt_iff.mp h.le) with hb | ⟨rfl, hn⟩
  · exact absurd h (pt_lt_pt_iff.mpr (.inl hb)).ne
  · rcases (pt_le_pt_iff.mp h.ge) with hb | ⟨-, hn'⟩
    · exact absurd hb (lt_irrefl _)
    · exact ⟨rfl, le_antisymm hn hn'⟩

/-- A point of a block is self-visible at `k` exactly when its finite part is at least `k`. -/
private theorem isSelfVisible_pt {b : Ordinal.{u}} {k n : ℕ} :
    IsSelfVisible k (pt b n) ↔ k ≤ n := by
  rw [isSelfVisible_coe, omega0_mul_add_natCast_mod, Nat.cast_le]

/-- A point of a block is short at `m` exactly when its finite part is at most `m`. -/
private theorem isShort_pt {b : Ordinal.{u}} {m n : ℕ} : IsShort m (pt b n) ↔ n ≤ m := by
  rw [isShort_coe, omega0_mul_add_natCast_mod, Nat.cast_le]

/-- Every ordinal label is a point of a block. -/
private theorem exists_eq_pt (o : Ordinal.{u}) : ∃ b n, (o : Label.{u}) = pt b n := by
  obtain ⟨b, n, rfl⟩ := exists_eq_omega0_mul_add_natCast o
  exact ⟨b, n, rfl⟩

/-- A point of a block is not bottom. -/
private theorem pt_ne_bot (b : Ordinal.{u}) (n : ℕ) : pt b n ≠ ⊥ := WithBot.coe_ne_bot

/-- The point `ω * b + 0` is the start of the block. -/
private theorem pt_zero (b : Ordinal.{u}) : pt b 0 = ((ω * b : Ordinal.{u}) : Label.{u}) := by
  simp [pt]

/-- The start `ω * b` of a block is zero or a limit. -/
private theorem isSuccPrelimit_omega0_mul (b : Ordinal.{u}) : Order.IsSuccPrelimit (ω * b) :=
  isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right ω b)

/-- **Visibility replacement at `m` by `m` keeps a label short at `m`**: it replaces a finite part
below `m` by `m` and fixes the others.  The source cap of the owner-local alignment is such a
replacement of a source short at `m`, and so is short at `m`. -/
theorem isShort_visibilityReplace_self (h : IsShort m x) :
    IsShort m (visibilityReplace m m x) := by
  induction x using recBotCoeTop with
  | bot => exact isShort_bot m
  | top => exact isShort_top m
  | coe o =>
    obtain ⟨b, n, ho⟩ := exists_eq_pt o
    rw [ho] at h ⊢
    rw [pt_visibilityReplace, isShort_pt]
    split_ifs
    · exact le_rfl
    · exact isShort_pt.mp h

/-! ### Strips carried by a witness -/

/-- A witness bounded by grade `m` commutes with every replacement at a threshold `k ≤ m`. -/
private theorem IsWitness.comm_of_le (hα : IsWitness (stepSuppressor m) α) (x : Label.{u})
    (hk : k ≤ m) (hi : i ≤ k) : α (visibilityReplace k i x) = visibilityReplace k i (α x) :=
  hα.visibilityReplace_comm x k (by simp [hk]) i hi

/-- **Strips carried by a witness.**  If a witness `α` bounded by grade `m` sends `x` to the point
`ω * b + i` with `i < m`, then `x` is a point `ω * b' + i`, and `α` carries the strip
`[ω * b', ω * b' + m]` onto the strip `[ω * b, ω * b + m]` point by point. -/
private theorem exists_strip (hα : IsWitness (stepSuppressor m) α) (hi : i < m)
    (hx : α x = pt b i) : ∃ b', x = pt b' i ∧ ∀ n ≤ m, α (pt b' n) = pt b n := by
  have hnv : ¬ IsSelfVisible m x := fun hv ↦ by
    have h := hα.comm_of_le x le_rfl le_rfl
    rw [hv, hx, pt_visibilityReplace, ite_eq_left hi] at h
    exact absurd (pt_inj h).2 (by omega)
  induction x using recBotCoeTop with
  | bot => exact absurd (isSelfVisible_bot m) hnv
  | top => exact absurd (isSelfVisible_top m) hnv
  | coe o =>
    obtain ⟨b', i', ho⟩ := exists_eq_pt o
    rw [ho] at hx hnv ⊢
    have hi' : i' < m := by
      by_contra h
      exact hnv (isSelfVisible_pt.mpr (by omega))
    have horbit (n : ℕ) (hn : n ≤ m) : α (pt b' n) = pt b n := by
      have h := hα.comm_of_le (pt b' i') le_rfl hn
      rw [pt_visibilityReplace, ite_eq_left hi', hx, pt_visibilityReplace, ite_eq_left hi] at h
      exact h
    have hii : i' = i := (pt_inj ((horbit i' hi'.le).symm.trans hx)).2
    subst hii
    exact ⟨b', rfl, horbit⟩

/-- Two strips carried onto the same strip by a monotone map are the same strip. -/
private theorem strip_unique {b₁ b₂ : Ordinal.{u}} (hmono : Monotone α) (hm : 0 < m)
    (h₁ : ∀ n ≤ m, α (pt b₁ n) = pt b n) (h₂ : ∀ n ≤ m, α (pt b₂ n) = pt b n) : b₁ = b₂ := by
  have key {c₁ c₂ : Ordinal.{u}} (hc₁ : ∀ n ≤ m, α (pt c₁ n) = pt b n)
      (hc₂ : ∀ n ≤ m, α (pt c₂ n) = pt b n) : ¬ c₁ < c₂ := fun hlt ↦ by
    have h := hmono (pt_lt_pt_iff.mpr (.inl hlt) : pt c₁ m < pt c₂ 0).le
    rw [hc₁ m le_rfl, hc₂ 0 (Nat.zero_le m), pt_le_pt_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · omega
  exact le_antisymm (not_lt.mp (key h₂ h₁)) (not_lt.mp (key h₁ h₂))

/-- **The end of a carried strip reflects the order**: a label whose image is at least the end
`ω * b + m` of the image strip is at least the end `ω * b' + m` of the source strip. -/
private theorem pt_le_of_le_apply (hbot : α ⊥ = ⊥) (hmono : Monotone α) (hm : 0 < m)
    (hstrip : ∀ n ≤ m, α (pt b' n) = pt b n) (hz : pt b m ≤ α z) : pt b' m ≤ z := by
  by_contra hlt
  rw [not_le] at hlt
  induction z using recBotCoeTop with
  | bot => exact absurd (hz.trans_eq hbot) (not_le.mpr (WithBot.bot_lt_coe _))
  | top => exact absurd hlt (not_lt.mpr le_top)
  | coe o =>
    obtain ⟨c, n, ho⟩ := exists_eq_pt o
    rw [ho] at hz hlt
    rcases pt_lt_pt_iff.mp hlt with hc | ⟨rfl, hn⟩
    · have h := hz.trans (hmono (pt_lt_pt_iff.mpr (.inl hc) : pt c n < pt b' 0).le)
      rw [hstrip 0 (Nat.zero_le m), pt_le_pt_iff] at h
      rcases h with h | ⟨-, h⟩
      · exact lt_irrefl _ h
      · omega
    · rw [hstrip n hn.le, pt_le_pt_iff] at hz
      rcases hz with h | ⟨-, h⟩
      · exact lt_irrefl _ h
      · omega

/-- **The preimage of a point of a carried strip**: a label sent to the point `ω * b + n`,
`n < m`, of the image strip is the point `ω * b' + n` of the source strip. -/
private theorem eq_pt_of_apply_eq (hα : IsWitness (stepSuppressor m) α) (hn : n < m)
    (hstrip : ∀ k ≤ m, α (pt b' k) = pt b k) (hz : α z = pt b n) : z = pt b' n := by
  obtain ⟨b'', rfl, h''⟩ := exists_strip hα hn hz
  rw [strip_unique hα.monotone (by omega) h'' hstrip]

/-- **The floor bound**: a lower bound self-visible at `m` of a witness bounded by grade `m` at a
point `ω * b + i`, `i < m`, is a lower bound at the start of the block. -/
private theorem le_apply_pt_zero (hβ : IsWitness (stepSuppressor m) β) (hi : i < m)
    (hγ : IsSelfVisible m γ) (h : γ ≤ β (pt b i)) : γ ≤ β (pt b 0) := by
  have he := hβ.comm_of_le (pt b i) le_rfl (Nat.zero_le m)
  rw [pt_visibilityReplace, ite_eq_left hi] at he
  rw [he, ← hγ.visibilityReplace_eq 0]
  exact monotone_visibilityReplace (Nat.zero_le m) h

/-! ### The block shift -/

open Classical in
/-- The block shift from the strip of `b` to the strip of `b'` at `m`: bottom below the block `b`;
`ω * b + n ↦ ω * b' + min n m` on the block `b`; and `ω * b' + m` above it. -/
private noncomputable def ownerShift (b b' : Ordinal.{u}) (m : ℕ) (x : Label.{u}) : Label.{u} :=
  if x < ((ω * b : Ordinal.{u}) : Label.{u}) then ⊥ else bandMap (ω * b') (ω * b) m x

/-- Below the block `b` the block shift is bottom. -/
private theorem ownerShift_of_lt (h : x < ((ω * b : Ordinal.{u}) : Label.{u})) :
    ownerShift b b' m x = ⊥ := ite_eq_left h

/-- From the block `b` on, the block shift is the band map. -/
private theorem ownerShift_of_le (h : ((ω * b : Ordinal.{u}) : Label.{u}) ≤ x) :
    ownerShift b b' m x = bandMap (ω * b') (ω * b) m x := ite_eq_right (not_lt.mpr h)

/-- The block shift carries the strip of `b` onto the strip of `b'` point by point. -/
private theorem ownerShift_pt (hn : n ≤ m) : ownerShift b b' m (pt b n) = pt b' n := by
  rw [ownerShift_of_le (by rw [← pt_zero]; exact pt_le_pt_iff.mpr (.inr ⟨rfl, Nat.zero_le n⟩)),
    bandMap_coe_add_natCast, min_eq_left hn]

/-- The block shift is bottom, or its argument lies at or above the block `b` and its value at or
above the block `b'`. -/
private theorem ownerShift_eq_bot_or (x : Label.{u}) :
    ownerShift b b' m x = ⊥ ∨ ((ω * b : Ordinal.{u}) : Label.{u}) ≤ x ∧
      ((ω * b' : Ordinal.{u}) : Label.{u}) ≤ ownerShift b b' m x := by
  by_cases h : x < ((ω * b : Ordinal.{u}) : Label.{u})
  · exact .inl (ownerShift_of_lt h)
  · have hx : x ≠ ⊥ := fun hx ↦ h (hx ▸ WithBot.bot_lt_coe _)
    exact .inr ⟨not_lt.mp h, (ownerShift_of_le (not_lt.mp h)).symm ▸ coe_le_bandMap hx⟩

/-- **The block shift is a witness bounded by grade `m`.** -/
private theorem isWitness_ownerShift (b b' : Ordinal.{u}) (m : ℕ) :
    IsWitness (stepSuppressor.{u} m) (ownerShift b b' m) where
  antitone := (IsWitness.id_step m).antitone
  isSelfVisible := (IsWitness.id_step m).isSelfVisible
  map_bot := ownerShift_of_lt (WithBot.bot_lt_coe _)
  monotone x y hxy := by
    by_cases hy : y < ((ω * b : Ordinal.{u}) : Label.{u})
    · rw [ownerShift_of_lt (hxy.trans_lt hy)]; exact bot_le
    by_cases hx : x < ((ω * b : Ordinal.{u}) : Label.{u})
    · rw [ownerShift_of_lt hx]; exact bot_le
    rw [ownerShift_of_le (not_lt.mp hx), ownerShift_of_le (not_lt.mp hy)]
    exact monotone_bandMap _ _ _ hxy
  visibilityReplace_comm x k hx i hi := by
    have hlt : visibilityReplace k i x < ((ω * b : Ordinal.{u}) : Label.{u}) ↔
        x < ((ω * b : Ordinal.{u}) : Label.{u}) :=
      visibilityReplace_lt_iff (isSuccPrelimit_omega0_mul b)
    by_cases hxb : x < ((ω * b : Ordinal.{u}) : Label.{u})
    · rw [ownerShift_of_lt hxb, ownerShift_of_lt (hlt.mpr hxb), visibilityReplace_bot]
    by_cases hk : k ≤ m
    · rw [ownerShift_of_le (not_lt.mp hxb), ownerShift_of_le (not_lt.mp (mt hlt.mp hxb)),
        bandMap_visibilityReplace (isSuccPrelimit_omega0_mul b') (isSuccPrelimit_omega0_mul b) hk
          hi (not_lt.mp hxb)]
    · -- Above `m` the guard forces the value bottom, which happens only below the block.
      rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
      have hne : x ≠ ⊥ := fun h ↦ hxb (h ▸ WithBot.bot_lt_coe _)
      have h := (ownerShift_of_le (b' := b') (m := m) (not_lt.mp hxb)).symm ▸ coe_le_bandMap hne
      exact absurd (hx ▸ h) (not_le.mpr (WithBot.bot_lt_coe _))

/-! ### Retuning a saturated strip -/

/-- **Retuning a saturated strip** (the construction of the retuned decoder of the second case of
the alignment, see the module docstring).  Let `α`, `β`, `τ` be witnesses bounded by grade `m`, let
`α x = ω * b + i` with `i < m`, let `τ ≤ γ` with `γ` self-visible at `m`, `τ (ω * b + i) = γ`, and
`γ ≤ β x ≤ M`.  Some witness `ρ` bounded by grade `m` and some `δ` with `γ ≤ δ ≤ M`, self-visible
at `m`, have: `ρ (ω * b + m) = δ`; `ρ (α z) = β z` whenever `α z` lies in the strip of `b` below
its end; `δ ≤ β z` whenever `α z` is at least the end of the strip; and `ρ` agrees with `τ`
capped at `γ` at every label short at `m`. -/
private theorem exists_retuning {M : Label.{u}} (hα : IsWitness (stepSuppressor m) α)
    (hβ : IsWitness (stepSuppressor m) β) (hτ : IsWitness (stepSuppressor m) τ) (hi : i < m)
    (hx : α x = pt b i) (hγ : IsSelfVisible m γ) (hτγ : ∀ z, τ z ≤ γ) (hsat : τ (pt b i) = γ)
    (hp : γ ≤ β x) (hβM : ∀ z, β z ≤ M) :
    ∃ ρ δ, IsWitness (stepSuppressor.{u} m) ρ ∧ γ ≤ δ ∧ δ ≤ M ∧ IsSelfVisible m δ ∧
      ρ (pt b m) = δ ∧ (∀ z n, n < m → α z = pt b n → ρ (α z) = β z) ∧
      (∀ z, pt b m ≤ α z → δ ≤ β z) ∧ ∀ z, IsShort m z → min (ρ z) γ = min (τ z) γ := by
  obtain ⟨b', rfl, hstrip⟩ := exists_strip hα hi hx
  have hbf : γ ≤ β (pt b' 0) := le_apply_pt_zero hβ hi hγ hp
  have htf : τ (pt b 0) = γ := le_antisymm (hτγ _) (le_apply_pt_zero hτ hi hγ hsat.ge)
  have hβmono (n : ℕ) : β (pt b' 0) ≤ β (pt b' n) :=
    hβ.monotone (pt_le_pt_iff.mpr (.inr ⟨rfl, Nat.zero_le n⟩))
  -- The composite of the block shift and `β`, repaired above `m` by flattening.
  have hη := isWitness_ownerShift b b' m
  have hκ : IsWitness (stepSuppressor m) ((β ∘ ownerShift b b' m) ∘ flatten m) :=
    isWitness_comp_flatten (by simp [hη.map_bot, hβ.map_bot]) (hβ.monotone.comp hη.monotone)
      fun z k hk i hi ↦ by
        simp only [Function.comp_apply]
        rw [hη.comm_of_le z hk hi, hβ.comm_of_le _ hk hi]
  have hκshort (z : Label.{u}) (hz : IsShort m z) :
      ((β ∘ ownerShift b b' m) ∘ flatten m) z = β (ownerShift b b' m z) := by
    simp only [Function.comp_apply, hz.flatten_eq]
  set ρ : Label.{u} → Label.{u} :=
    fun z ↦ max (τ z) (((β ∘ ownerShift b b' m) ∘ flatten m) z) with hρ_def
  have hρ : IsWitness (stepSuppressor m) ρ := hτ.max hκ
  have hρstrip (n : ℕ) (hn : n ≤ m) : ρ (pt b n) = β (pt b' n) := by
    simp only [hρ_def]
    rw [hκshort _ (isShort_pt.mpr hn), ownerShift_pt hn]
    exact max_eq_right ((hτγ _).trans (hbf.trans (hβmono n)))
  have hδvis : IsSelfVisible m (β (pt b' m)) := by
    have h := hβ.comm_of_le (pt b' m) le_rfl le_rfl
    rw [pt_visibilityReplace, ite_eq_right (lt_irrefl m)] at h
    exact h.symm
  refine ⟨ρ, β (pt b' m), hρ, hbf.trans (hβmono m), hβM _, hδvis, hρstrip m le_rfl,
    fun z n hn hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hz, hρstrip n hn.le, eq_pt_of_apply_eq hα hn hstrip hz]
  · exact hβ.monotone (pt_le_of_le_apply hα.map_bot hα.monotone (by omega) hstrip hz)
  · simp only [hρ_def]
    rw [hκshort z hz]
    rcases ownerShift_eq_bot_or (b := b) (b' := b') (m := m) z with h | ⟨hzb, hηz⟩
    · rw [h, hβ.map_bot, max_bot_right]
    · have hτz : τ z = γ := le_antisymm (hτγ z) (htf ▸ hτ.monotone (pt_zero b ▸ hzb))
      have hβz : γ ≤ β (ownerShift b b' m z) := hbf.trans (hβ.monotone (pt_zero b' ▸ hηz))
      rw [hτz, max_eq_right hβz, min_eq_right hβz, min_self]

/-! ### The owner-local alignment -/

/-- The source cap lies below the visibility replacement at `m` of every saturated source. -/
private theorem exists_sourceCap {I : Type*} [Finite I] {s : I → Label.{u}} {o : I}
    (ho : τ (s o) = γ) :
    ∃ e₀, τ (s e₀) = γ ∧
      ∀ e, τ (s e) = γ → visibilityReplace m m (s e₀) ≤ visibilityReplace m m (s e) := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun e ↦ τ (s e) = γ)
    (fun e ↦ visibilityReplace m m (s e)) ⟨o, by simp [ho]⟩
  exact ⟨e₀, (Finset.mem_filter.mp he₀).2, fun e he ↦ hmin e (by simp [he])⟩

/-- **The owner-local alignment**, on a finite family of cells.  Let `o` be a cell of maximal
grade `m` (`grade o = m`), `E` its row, and `s`, `p` labellings of the cells with labels at `o`
self-visible at `m` and localities `E ⇒ (e ↦ min (s e) (s o))` and `E ⇒ (e ↦ min (p e) (p o))`.
Let `s` be short at `m` with `s o ≠ ⊤`, and let `τ` be a witness bounded by grade `m` with `τ ≤ γ`
and `τ ∘ s = min p γ`, where `⊥ < γ < p o` and `γ` is self-visible at `m`.  Then some source cap
`h`, reading cap `δ`, and alignment decoder `ρ` satisfy:

* `⊥ < h ≤ s o`, `h ≠ ⊤`, `h` self-visible at `m` and short at `m`;
* `ρ` is a witness bounded by grade `m`; `γ ≤ δ ≤ p o`, `δ` self-visible at `m`, and `ρ h = δ`;
* `min (p e) δ = min (ρ (s e)) δ` at every cell;
* the alignment: `h ≤ s e` at every cell with `δ < min (p e) (p o)`;
* `min (ρ z) γ = min (τ z) γ` at every label `z` short at `m`.

It is the alignment of the one-grade step at a positive cap (see the module docstring), and the
input of the aligned encoding
(`CellScheme.Rows.IsLawfulBelow.exists_alignedEncoding`). -/
theorem exists_ownerAlignment {I : Type*} [Finite I] {grade : I → ℕ} {E s p : I → Label.{u}}
    {o : I} (hmax : ∀ e, grade e ≤ m) (hom : grade o = m) (hso : IsSelfVisible m (s o))
    (hlocs : TransformsTo grade E fun e ↦ min (s e) (s o)) (hpo : IsSelfVisible m (p o))
    (hlocp : TransformsTo grade E fun e ↦ min (p e) (p o))
    (hshort : ∀ e, IsShort m (s e)) (htop : s o ≠ ⊤)
    (hτ : IsWitness (stepSuppressor m) τ) (hτγ : ∀ x, τ x ≤ γ)
    (hface : ∀ e, τ (s e) = min (p e) γ) (hγ : IsSelfVisible m γ) (hγbot : ⊥ < γ)
    (hγo : γ < p o) :
    ∃ h δ ρ, ⊥ < h ∧ h ≠ ⊤ ∧ IsSelfVisible m h ∧ IsShort m h ∧ h ≤ s o ∧
      IsWitness (stepSuppressor.{u} m) ρ ∧ γ ≤ δ ∧ δ ≤ p o ∧
      IsSelfVisible m δ ∧ ρ h = δ ∧ (∀ e, min (p e) δ = min (ρ (s e)) δ) ∧
      (∀ e, δ < min (p e) (p o) → h ≤ s e) ∧
      ∀ z, IsShort m z → min (ρ z) γ = min (τ z) γ := by
  subst hom
  set m := grade o with hm_def
  have hosat : τ (s o) = γ := by rw [hface o, min_eq_right hγo.le]
  -- The source cap: the least replacement at `m` of a saturated source.
  obtain ⟨e₀, he₀, hmin⟩ := exists_sourceCap (m := m) hosat
  set h := visibilityReplace m m (s e₀) with hh_def
  have hhvis : IsSelfVisible m h := isSelfVisible_visibilityReplace_self m _
  have hhshort : IsShort m h := isShort_visibilityReplace_self (hshort e₀)
  have hhτ : τ h = γ :=
    le_antisymm (hτγ h) (he₀ ▸ hτ.monotone (le_visibilityReplace (by omega) (s e₀)))
  have hhbot : ⊥ < h := bot_lt_iff_ne_bot.mpr fun hb ↦ by
    rw [hb, hτ.map_bot] at hhτ
    exact hγbot.ne hhτ
  have hho : h ≤ s o := (hmin o hosat).trans_eq hso
  have hhtop : h ≠ ⊤ := ne_top_of_le_ne_top htop hho
  -- A saturated source below the source cap lies in the strip that ends at the source cap.
  have hstripCap (e : I) (he : τ (s e) = γ) (hlt : s e < h) :
      visibilityReplace m m (s e) = h :=
    le_antisymm ((monotone_visibilityReplace le_rfl hlt.le).trans_eq hhvis) (hmin e he)
  by_cases halign : ∀ e, γ < min (p e) (p o) → h ≤ s e
  · -- The first case: `δ = γ` and `ρ = τ`.
    refine ⟨h, γ, τ, hhbot, hhtop, hhvis, hhshort, hho, hτ, le_rfl, hγo.le, hγ, hhτ, fun e ↦ ?_,
      halign, fun _ _ ↦ rfl⟩
    rw [hface e, min_assoc, min_self]
  push Not at halign
  obtain ⟨d, hpd, hsd⟩ := halign
  have hdsat : τ (s d) = γ := by
    rw [hface d, min_eq_right (hpd.trans_le (min_le_left _ _)).le]
  -- The source cap is the end `ω * b + m` of the strip of `s d`, which has finite part `i < m`.
  have hstrip_of (e : I) (he : τ (s e) = γ) (hlt : s e < h) :
      ∃ b n, n < m ∧ s e = pt b n ∧ h = pt b m := by
    have hv := hstripCap e he hlt
    induction hse : s e using recBotCoeTop with
    | bot => rw [hse, visibilityReplace_bot] at hv; exact absurd hv.symm hhbot.ne'
    | top => rw [hse] at hlt; exact absurd hlt (not_lt.mpr le_top)
    | coe o' =>
      obtain ⟨b, n, ho'⟩ := exists_eq_pt o'
      rw [hse, ho', pt_visibilityReplace] at hv
      rw [hse, ho'] at hlt
      by_cases hn : n < m
      · rw [ite_eq_left hn] at hv
        exact ⟨b, n, hn, ho', hv.symm⟩
      · rw [ite_eq_right hn] at hv
        exact absurd hv.symm hlt.ne'
  obtain ⟨b, i, hi, hsdi, hhb⟩ := hstrip_of d hdsat hsd
  -- The capped witnesses of the two localities at the owner.
  obtain ⟨α, hα, -, hαread⟩ := hlocs.exists_isWitness_capped hmax hso
  obtain ⟨β, hβ, hβle, hβread⟩ := hlocp.exists_isWitness_capped hmax hpo
  have hαlow (e : I) (he : s e < h) : α (E e) = s e :=
    (hαread e).trans (min_eq_left (he.le.trans hho))
  obtain ⟨ρ, δ, hρ, hγδ, hδo, hδvis, hρend, htransfer, habove, hcap⟩ :=
    exists_retuning (x := E d) hα hβ hτ hi ((hαlow d hsd).trans hsdi) hγ hτγ (hsdi ▸ hdsat)
      (by rw [hβread d]; exact hpd.le) hβle
  have hρh : ρ h = δ := hhb ▸ hρend
  -- Below the source cap, `ρ` reads the prescription capped at the owner label.
  have hsub (e : I) (he : s e < h) : min (p e) (p o) = ρ (s e) := by
    by_cases hlo : τ (s e) < γ
    · have hpe : p e = τ (s e) := by
        rw [hface e] at hlo ⊢
        exact (min_eq_left ((min_lt_iff.mp hlo).resolve_right (lt_irrefl γ)).le).symm
      have hρe : ρ (s e) = τ (s e) := by
        have h' := hcap (s e) (hshort e)
        rw [min_eq_left (hτγ _)] at h'
        have hργ : ρ (s e) < γ := by
          by_contra hc
          rw [min_eq_right (not_lt.mp hc)] at h'
          exact hlo.ne' h'
        rwa [min_eq_left hργ.le] at h'
      rw [hpe, hρe, min_eq_left (hlo.le.trans hγo.le)]
    · have hesat : τ (s e) = γ := le_antisymm (hτγ _) (not_lt.mp hlo)
      obtain ⟨b₁, n, hn, hsen, hhb₁⟩ := hstrip_of e hesat he
      have hb₁ : b₁ = b := (pt_inj (hhb₁.symm.trans hhb)).1
      subst hb₁
      have h' := htransfer (E e) n hn ((hαlow e he).trans hsen)
      rw [hαlow e he, hβread e] at h'
      exact h'.symm
  refine ⟨h, δ, ρ, hhbot, hhtop, hhvis, hhshort, hho, hρ, hγδ, hδo, hδvis, hρh, fun e ↦ ?_,
    fun e he ↦ ?_, hcap⟩
  · by_cases he : s e < h
    · rw [← hsub e he, min_assoc, min_eq_right hδo]
    · have hle : pt b m ≤ α (E e) := by
        rw [hαread e, ← hhb]
        exact le_min (not_lt.mp he) hho
      have hδp : δ ≤ p e := (habove _ hle).trans ((hβread e).le.trans (min_le_left _ _))
      rw [min_eq_right hδp, min_eq_right (hρh ▸ hρ.monotone (not_lt.mp he))]
  · by_contra hn
    have hle : min (p e) (p o) ≤ δ := by
      rw [hsub e (not_le.mp hn), ← hρh]
      exact hρ.monotone (not_le.mp hn).le
    exact absurd he (not_lt.mpr hle)

end VaughtConjecture.Label

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {X : Finset α × ℕ}
  {τ : Label.{u} → Label.{u}} {γ : Label.{u}}

/-- **The owner-local alignment below a pair.**  Let `o` be a cell of graded index `X` below `X`,
on finitely many cells, let `s` and `p` be lawful below `X`, `s` short at the grade of `X` with
`s o ≠ ⊤`, and let `τ` be a witness bounded by the grade of `X` with `τ ≤ γ` and
`τ ∘ s = min p γ`, where `⊥ < γ < p o` and `γ` is self-visible at the grade of `X`.  Then some
source cap `h`, reading cap `δ`, and alignment decoder `ρ` satisfy the conclusions of
`Label.exists_ownerAlignment`, at the grade of `X`.  In the one-grade step, `X = (C, j + 1)`, `p` is
the prescription, `o` its owner, `γ` the cap of the lift, and `s` the source below the owner; the
result is the input of the aligned encoding (`CellScheme.Rows.IsLawfulBelow.alignedEncode`). -/
theorem IsLawfulBelow.exists_ownerAlignment [Finite (D.below X)] {s p : D.below X → Label.{u}}
    (hs : R.IsLawfulBelow X s) (hp : R.IsLawfulBelow X p) {o : D.below X}
    (ho : D.gradedIndex o = X) (hshort : ∀ e, IsShort X.2 (s e)) (htop : s o ≠ ⊤)
    (hτ : IsWitness (stepSuppressor X.2) τ) (hτγ : ∀ x, τ x ≤ γ)
    (hface : ∀ e, τ (s e) = min (p e) γ) (hγ : IsSelfVisible X.2 γ) (hγbot : ⊥ < γ)
    (hγo : γ < p o) :
    ∃ h δ ρ, ⊥ < h ∧ h ≠ ⊤ ∧ IsSelfVisible X.2 h ∧ IsShort X.2 h ∧ h ≤ s o ∧
      IsWitness (stepSuppressor.{u} X.2) ρ ∧ γ ≤ δ ∧ δ ≤ p o ∧ IsSelfVisible X.2 δ ∧ ρ h = δ ∧
      (∀ e, min (p e) δ = min (ρ (s e)) δ) ∧ (∀ e, δ < min (p e) (p o) → h ≤ s e) ∧
      ∀ z, IsShort X.2 z → min (ρ z) γ = min (τ z) γ := by
  classical
  -- The cells below the owner are the cells below `X`.
  have hmem (e : D.below X) : e.1 ∈ D.below (D.gradedIndex o.1) := le_trans e.2 ho.ge
  have hgrade : D.grade o.1 = X.2 := congrArg Prod.snd ho
  have hcells : D.below (D.gradedIndex o.1) = D.below X := by rw [ho]
  have : Finite (D.below (D.gradedIndex o.1)) := by rw [hcells]; infer_instance
  have hext (w : D.below X → Label.{u}) (d : D.below (D.gradedIndex o.1)) :
      extendBot X w d = w ⟨d.1, le_trans d.2 ho.le⟩ := extendBot_of_mem w _
  have hexte (w : D.below X → Label.{u}) (e : D.below X) : extendBot X w e.1 = w e :=
    extendBot_of_mem w e.2
  have hloc (w : D.below X → Label.{u}) (hw : R.IsLawfulBelow X w) :
      TransformsTo (fun d : D.below (D.gradedIndex o.1) ↦ D.grade d) (R.row o.1)
        fun d ↦ min (extendBot X w d) (extendBot X w o.1) :=
    (isLawfulBelow_iff_forall.mp (isLawfulBelow_extendBot.mpr hw)).2.1 o.1 o.2
  have hvis (w : D.below X → Label.{u}) (hw : R.IsLawfulBelow X w) :
      IsSelfVisible X.2 (extendBot X w o.1) := by
    rw [hexte]
    exact hgrade ▸ (isLawfulBelow_iff.mp hw).orderly o
  obtain ⟨h, δ, ρ, hhbot, hhtop, hhvis, hhshort, hho, hρ, hγδ, hδo, hδvis, hρh, hread, halign,
    hcap⟩ := Label.exists_ownerAlignment (I := D.below (D.gradedIndex o.1))
      (grade := fun d ↦ D.grade d) (E := R.row o.1) (s := fun d ↦ extendBot X s d)
      (p := fun d ↦ extendBot X p d) (o := ⟨o.1, D.mem_below_gradedIndex o.1⟩) (τ := τ) (γ := γ)
      (fun d ↦ hgrade ▸ d.2.2) hgrade (hvis s hs) (hloc s hs) (hvis p hp) (hloc p hp)
      (fun d ↦ by rw [hext]; exact hshort _) (by rwa [hexte]) hτ hτγ
      (fun d ↦ by rw [hext, hext]; exact hface _) hγ hγbot (by rwa [hexte])
  simp only [hexte] at hho hδo halign
  refine ⟨h, δ, ρ, hhbot, hhtop, hhvis, hhshort, hho, hρ, hγδ, hδo, hδvis, hρh, fun e ↦ ?_,
    fun e he ↦ ?_, hcap⟩
  · have h' := hread ⟨e.1, hmem e⟩
    simp only [hexte] at h'
    exact h'
  · have h' := halign ⟨e.1, hmem e⟩
    simp only [hexte] at h'
    exact h' he

/-- **The owner-local alignment on the flattened source of the prescription.**  For `p` lawful
below `X` with values in `V`, on finitely many cells, and an owner `o` of graded index `X` with
`⊥ < γ < p o`, `γ` self-visible at the grade of `X`, the alignment holds with the source
`flattenedSource V X.2 p` and the witness `τ` that comes with it
(`CellScheme.Rows.IsLawfulBelow.flattenedSource_prescription`), which decodes it capped at `γ`. -/
theorem IsLawfulBelow.exists_ownerAlignment_flattenedSource [Finite (D.below X)]
    {V : Finset Label.{u}} {p : D.below X → Label.{u}} (hp : R.IsLawfulBelow X p)
    (hV : ∀ e, p e ∈ V) {o : D.below X} (ho : D.gradedIndex o = X) (hγ : IsSelfVisible X.2 γ)
    (hγbot : ⊥ < γ) (hγo : γ < p o) :
    ∃ τ, IsWitness (stepSuppressor.{u} X.2) τ ∧ (∀ x, τ x ≤ γ) ∧
      (∀ e, τ (Label.flattenedSource V X.2 p e) = min (p e) γ) ∧
      ∃ h δ ρ, ⊥ < h ∧ h ≠ ⊤ ∧ IsSelfVisible X.2 h ∧ IsShort X.2 h ∧
        h ≤ Label.flattenedSource V X.2 p o ∧
        IsWitness (stepSuppressor.{u} X.2) ρ ∧ γ ≤ δ ∧ δ ≤ p o ∧ IsSelfVisible X.2 δ ∧
        ρ h = δ ∧ (∀ e, min (p e) δ = min (ρ (Label.flattenedSource V X.2 p e)) δ) ∧
        (∀ e, δ < min (p e) (p o) → h ≤ Label.flattenedSource V X.2 p e) ∧
        ∀ z, IsShort X.2 z → min (ρ z) γ = min (τ z) γ := by
  obtain ⟨hs, hshort, -, htop, -, -, hτex⟩ := hp.flattenedSource_prescription hV
  obtain ⟨τ, hτ, hτγ, hface⟩ := hτex γ hγ
  exact ⟨τ, hτ, hτγ, hface, hs.exists_ownerAlignment hp ho hshort (htop o) hτ hτγ hface hγ hγbot
    hγo⟩

end VaughtConjecture.CellScheme.Rows

end

-- VaughtConjecture.Extension.AlignedEncoding
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.OwnerAlignment

/-!
# The aligned encoding and its literal reading

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.4 (the alignment of owners: an encoding of the
prescription below the owner, lawful under the alignment, that the alignment decoder reads
literally); Layer 1 (guarded composition retains its guards); semantic contract, item 3.

Let `s` and `p` be lawful labellings of the cells of a scheme of grades at most `m`, let `h` and `δ`
be labels self-visible at `m` with `h ≠ ⊥`, and suppose the **alignment**: every cell with
`δ < p d` has `h ≤ s d`.  (In the application `s` is the source below an owner `o`, `p` the
prescription capped at the owner label, and `h`, `δ` the source cap and the reading cap of the
owner-local alignment, `Label.exists_ownerAlignment`.)  Let `μ` be zero or a limit with `h < μ`,
and `V` a finite set of labels containing every value of `p` above `δ`.

* **Tail codes** (`Label.tailEncode μ V m`): a label `y` is coded by `μ + strongEncode V m y`, the
  translation by `μ` of its code `strongEncode V m y`, which is strongly coded at `m`
  (`Label.isStronglyCoded_strongEncode`); the formal top has a proper code.  The tail code itself
  need not be strongly coded: a strongly coded label lies below `ω ^ 2`, and `μ` may be `ω ^ 2` or
  larger.  The **tail decoder** (`Label.tailDecode μ V m`) is bottom below `μ` and reads `x ≥ μ`
  as `strongDecode V m (x - μ)`; it is a witness bounded by grade `m` (`Label.isWitness_tailDecode`)
  and recovers every label of `V` other than bottom from its tail code
  (`Label.tailDecode_tailEncode`).
* **The aligned encoding** (`Label.alignedEncode μ V m h δ s p`): at a cell `d`,
  `max (min (s d) h) (highCode (p d))`, where `highCode` is bottom at the labels `≤ δ` and the tail
  code above `δ` (`Label.highCode`).  The cells with `p d ≤ δ` keep their source capped at `h`;
  the others carry the tail code of `p d`, which lies above `μ > h`.
  - It agrees with `s` capped at `h` at every cell (`Label.min_alignedEncode`), by the alignment.
  - It is lawful (`CellScheme.Rows.IsLawful.alignedEncode`): orderliness and availability come from
    `s` and `p`; at every cell `c` the locality is read off the capped witnesses of `s` and `p` at
    `c` by the map `x ↦ max (min (σs x) h) (highCode (σp x))`, which commutes with visibility
    replacement at the thresholds at most the grade of `c` but need not satisfy the guard above it;
    the guard is repaired with `s` as the lawful companion (`Label.TransformsTo.of_read`), since the
    aligned encoding is bottom exactly where `s` is.
  - It is never the formal top when `h` is not (`Label.alignedEncode_ne_top`).
* **The extended decoder** (`Label.alignedDecode μ V m ρ δ`): `x ↦ max (min (ρ x) δ) (tailDecode x)`
  for a witness `ρ` bounded by grade `m` (the alignment decoder).  It is a witness bounded by grade
  `m` (`Label.isWitness_alignedDecode`), and:
  - **literal reading** (`Label.alignedDecode_alignedEncode`): if `δ ≤ ρ h` and
    `min (p d) δ = min (ρ (s d)) δ` at a cell, it reads the aligned encoding as `p d` there, at the
    cells below `δ` through `ρ` and the others through the tail decoder;
  - **the cap observation transfers** (`Label.min_alignedDecode_eq`): for `γ ≤ δ ≤ ρ h`, two labels
    that agree capped at `h` are read by the extended decoder and by `ρ` as labels that agree capped
    at `γ`.  This is the cap observation at every cell whose code agrees with a short source value
    capped at `h`, whether or not that cell carries a flattened code.

**The cells below an owner** (`CellScheme.Rows.IsLawfulBelow.exists_alignedEncoding`).  From the
data of the owner-local alignment it produces a source cap `h`, a decoder `ρ` bounded by the
grade, and a lawful labelling `f` of codes below the owner, never the formal top, agreeing with `s`
capped at `h`, read by `ρ` literally as `p` capped at the owner label, and such that `ρ` reads every
label that agrees capped at `h` with a short label `z` as `τ z` capped at `γ`.  These are the two
readings the flattening step of `VaughtConjecture.Extension.FlattenedSource` left to the alignment
decoder: the literal reading of the prescribed face above the cap `γ`, and the cap
observation at the cells that need not carry flattened codes.  In the one-grade step these data are
decoded to an owner-capped lift (`VaughtConjecture.Extension.OwnerCappedLift`).

## Placement

Checkpoint 2.4 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Witnesses are [Kni26, Definition 2.3.9] and visibility replacement is [Kni26, Definition 2.2.3];
lawful sections are [Kni26, Definition 2.5.4].
-/

universe u

namespace VaughtConjecture.Label

open Ordinal Order

variable {μ : Ordinal.{u}} {V : Finset Label.{u}} {m k i : ℕ} {h δ γ x y z : Label.{u}}
  {ρ σ : Label.{u} → Label.{u}} {g : ℕ → Label.{u}}

/-! ### Precomposition with a map commuting with every replacement -/

/-- **Precomposition with a map commuting with every replacement.**  If `σ` fixes bottom, is
monotone, and commutes with visibility replacement at every threshold and value `i ≤ k`, then
`ν ∘ σ` is a witness for every witness `ν` with the same suppressor.  It makes the tail decoder a
witness bounded by grade `m`. -/
theorem IsWitness.comp_of_commute {ν : Label.{u} → Label.{u}} (hν : IsWitness g ν)
    (hbot : σ ⊥ = ⊥) (hmono : Monotone σ)
    (hcomm : ∀ x k i, i ≤ k → σ (visibilityReplace k i x) = visibilityReplace k i (σ x)) :
    IsWitness g (ν ∘ σ) where
  antitone := hν.antitone
  isSelfVisible := hν.isSelfVisible
  map_bot := by simp [hbot, hν.map_bot]
  monotone := hν.monotone.comp hmono
  visibilityReplace_comm x k hx i hi := by
    simp only [Function.comp_apply] at hx ⊢
    rw [hcomm x k i hi, hν.visibilityReplace_comm _ k hx i hi]

/-! ### Tail codes -/

/-- Removal of the offset `μ`: bottom below `μ`, and `x - μ` at the labels `x ≥ μ` (the formal top
is fixed). -/
noncomputable def unshift (μ : Ordinal.{u}) (x : Label.{u}) : Label.{u} :=
  open Classical in if x < (μ : Label.{u}) then ⊥ else translate 0 μ x

/-- Below `μ` the removal of the offset is bottom. -/
theorem unshift_of_lt (hx : x < (μ : Label.{u})) : unshift μ x = ⊥ := ite_eq_left hx

/-- From `μ` on, the removal of the offset is translation from `μ` to `0`. -/
theorem unshift_of_le (hx : (μ : Label.{u}) ≤ x) : unshift μ x = translate 0 μ x :=
  ite_eq_right (not_lt.mpr hx)

/-- The removal of the offset is monotone. -/
theorem monotone_unshift (μ : Ordinal.{u}) : Monotone (unshift μ) := by
  intro x y hxy
  by_cases hx : x < (μ : Label.{u})
  · rw [unshift_of_lt hx]; exact bot_le
  · rw [unshift_of_le (not_lt.mp hx), unshift_of_le ((not_lt.mp hx).trans hxy)]
    exact monotone_translate 0 μ hxy

/-- At an offset `μ` that is zero or a limit, removal of the offset commutes with every visibility
replacement. -/
theorem unshift_visibilityReplace (hμ : IsSuccPrelimit μ) (k i : ℕ) (x : Label.{u}) :
    unshift μ (visibilityReplace k i x) = visibilityReplace k i (unshift μ x) := by
  by_cases hx : x < (μ : Label.{u})
  · rw [unshift_of_lt hx, unshift_of_lt ((visibilityReplace_lt_iff hμ).mpr hx),
      visibilityReplace_bot]
  · rw [unshift_of_le (not_lt.mp hx),
      unshift_of_le (not_lt.mp (mt (visibilityReplace_lt_iff hμ).mp hx)),
      translate_visibilityReplace (isSuccPrelimit_iff_omega0_dvd.mpr (dvd_zero ω)) hμ
        (not_lt.mp hx)]

/-- Removal of the offset undoes translation by it, at every label other than bottom. -/
theorem unshift_translate (hz : z ≠ ⊥) : unshift μ (translate μ 0 z) = z := by
  rw [unshift_of_le (coe_le_translate hz)]
  induction z using recBotCoeTop with
  | bot => exact absurd rfl hz
  | coe o => rw [translate_coe, translate_coe, Ordinal.sub_zero, Ordinal.add_sub_cancel, zero_add]
  | top => rfl

/-- The **tail code** of a label: the translation by `μ` of its code `strongEncode V m y`, which
is strongly coded at `m`; the translation need not be. -/
noncomputable def tailEncode (μ : Ordinal.{u}) (V : Finset Label.{u}) (m : ℕ) (y : Label.{u}) :
    Label.{u} :=
  translate μ 0 (strongEncode V m y)

/-- The **tail decoder**: the strongly coded decoder after removal of the offset `μ`. -/
noncomputable def tailDecode (μ : Ordinal.{u}) (V : Finset Label.{u}) (m : ℕ) :
    Label.{u} → Label.{u} :=
  strongDecode V m ∘ unshift μ

/-- The tail code is monotone. -/
theorem monotone_tailEncode : Monotone (tailEncode μ V m) :=
  (monotone_translate μ 0).comp monotone_strongEncode

/-- A tail code is never the formal top. -/
theorem tailEncode_ne_top (y : Label.{u}) : tailEncode μ V m y ≠ ⊤ := by
  have h := isStronglyCoded_strongEncode (V := V) (K := m) y
  induction hy : strongEncode V m y using recBotCoeTop with
  | bot => simp [tailEncode, hy]
  | coe o =>
    rw [tailEncode, hy, translate_coe]
    exact (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)).ne
  | top => exact absurd (hy ▸ h) (not_isStronglyCoded_top m)

/-- The tail code of a label other than bottom is at least `μ`. -/
theorem coe_le_tailEncode (hy : y ≠ ⊥) : (μ : Label.{u}) ≤ tailEncode μ V m y :=
  coe_le_translate (by rwa [Ne, strongEncode_eq_bot_iff])

/-- **The tail decoder is a witness bounded by grade `m`**, at an offset `μ` that is zero or a
limit. -/
theorem isWitness_tailDecode (hμ : IsSuccPrelimit μ) :
    IsWitness (stepSuppressor.{u} m) (tailDecode μ V m) :=
  isWitness_strongDecode.comp_of_commute (unshift_of_lt (WithBot.bot_lt_coe _))
    (monotone_unshift μ) fun x k i _ ↦ unshift_visibilityReplace hμ k i x

/-- The tail decoder is bottom below `μ`. -/
theorem tailDecode_of_lt (hx : x < (μ : Label.{u})) : tailDecode μ V m x = ⊥ := by
  rw [tailDecode, Function.comp_apply, unshift_of_lt hx]
  exact (isWitness_strongDecode (K := m)).map_bot

/-- **The tail decoder reads tail codes literally**, at the labels of `V` other than bottom. -/
theorem tailDecode_tailEncode (hy : y ∈ V) (hyb : y ≠ ⊥) :
    tailDecode μ V m (tailEncode μ V m y) = y := by
  rw [tailDecode, Function.comp_apply, tailEncode,
    unshift_translate (by rwa [Ne, strongEncode_eq_bot_iff]), strongDecode_strongEncode hy]

/-! ### The high code and the aligned encoding -/

/-- The **high code** above `δ`: bottom at the labels `≤ δ`, the tail code above `δ`. -/
noncomputable def highCode (μ : Ordinal.{u}) (V : Finset Label.{u}) (m : ℕ) (δ y : Label.{u}) :
    Label.{u} :=
  open Classical in if y ≤ δ then ⊥ else tailEncode μ V m y

/-- At the labels at most `δ` the high code is bottom. -/
theorem highCode_of_le (hy : y ≤ δ) : highCode μ V m δ y = ⊥ := ite_eq_left hy

/-- Above `δ` the high code is the tail code. -/
theorem highCode_of_lt (hy : δ < y) : highCode μ V m δ y = tailEncode μ V m y :=
  ite_eq_right (not_le.mpr hy)

/-- The high code fixes bottom. -/
theorem highCode_bot : highCode μ V m δ ⊥ = ⊥ := highCode_of_le bot_le

/-- The high code is monotone. -/
theorem monotone_highCode : Monotone (highCode μ V m δ) := by
  intro y y' hyy
  by_cases hy : y ≤ δ
  · rw [highCode_of_le hy]; exact bot_le
  · rw [highCode_of_lt (not_le.mp hy), highCode_of_lt ((not_le.mp hy).trans_le hyy)]
    exact monotone_tailEncode hyy

/-- Above `δ` the high code is at least `μ`. -/
theorem coe_le_highCode (hy : δ < y) : (μ : Label.{u}) ≤ highCode μ V m δ y := by
  rw [highCode_of_lt hy]
  exact coe_le_tailEncode (ne_bot_of_gt hy)

/-- Every label other than bottom is at least ordinal zero. -/
private theorem coe_zero_le (hx : x ≠ ⊥) : ((0 : Ordinal.{u}) : Label.{u}) ≤ x := by
  induction x using recBotCoeTop with
  | bot => exact absurd rfl hx
  | coe o => exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (zero_le (a := o)))
  | top => exact le_top

/-- Ordinal zero is zero or a limit. -/
private theorem isSuccPrelimit_zero : IsSuccPrelimit (0 : Ordinal.{u}) :=
  isSuccPrelimit_iff_omega0_dvd.mpr (dvd_zero ω)

/-- **The tail code commutes with visibility replacement** at every threshold `k ≤ m`, at an
offset `μ` that is zero or a limit. -/
theorem tailEncode_visibilityReplace (hμ : IsSuccPrelimit μ) (hk : k ≤ m) (hi : i ≤ k)
    {y : Label.{u}} (hy : y ≠ ⊥) :
    tailEncode μ V m (visibilityReplace k i y) = visibilityReplace k i (tailEncode μ V m y) := by
  rw [tailEncode, tailEncode, isWitness_strongEncode.visibilityReplace_comm y k (by simp [hk]) i hi,
    translate_visibilityReplace hμ isSuccPrelimit_zero
      (coe_zero_le (by rwa [Ne, strongEncode_eq_bot_iff]))]

/-- **The high code commutes with visibility replacement** at every threshold `k ≤ m`, when `δ` is
self-visible at `m` and `μ` is zero or a limit. -/
theorem highCode_visibilityReplace (hμ : IsSuccPrelimit μ) (hδ : IsSelfVisible m δ) (hk : k ≤ m)
    (hi : i ≤ k) (y : Label.{u}) :
    highCode μ V m δ (visibilityReplace k i y) = visibilityReplace k i (highCode μ V m δ y) := by
  by_cases hy : y ≤ δ
  · rw [highCode_of_le hy, highCode_of_le (visibilityReplace_le_of_le hi (hδ.mono hk) hy),
      visibilityReplace_bot]
  · have hy' := not_le.mp hy
    rw [highCode_of_lt hy', highCode_of_lt (lt_visibilityReplace_of_lt hi (hδ.mono hk) hy'),
      tailEncode_visibilityReplace hμ hk hi (ne_bot_of_gt hy')]

/-- The **aligned encoding**: at a cell `d`, the source capped at `h`, joined with the high code of
the prescription above `δ`. -/
noncomputable def alignedEncode {ι : Type*} (μ : Ordinal.{u}) (V : Finset Label.{u}) (m : ℕ)
    (h δ : Label.{u}) (s p : ι → Label.{u}) (d : ι) : Label.{u} :=
  max (min (s d) h) (highCode μ V m δ (p d))

section Encoding

variable {ι : Type*} {s p : ι → Label.{u}} {d c : ι}

/-- At a cell whose prescription is at most `δ`, the aligned encoding is the source capped at
`h`. -/
theorem alignedEncode_of_le (hd : p d ≤ δ) : alignedEncode μ V m h δ s p d = min (s d) h := by
  rw [alignedEncode, highCode_of_le hd, max_bot_right]

/-- At a cell whose prescription exceeds `δ`, the aligned encoding is the tail code of the
prescription, when `h < μ`. -/
theorem alignedEncode_of_lt (hhμ : h < (μ : Label.{u})) (hd : δ < p d) :
    alignedEncode μ V m h δ s p d = tailEncode μ V m (p d) := by
  rw [alignedEncode, max_eq_right ((min_le_right _ _).trans (hhμ.le.trans (coe_le_highCode hd))),
    highCode_of_lt hd]

/-- **The aligned encoding agrees with the source capped at `h`**, under the alignment at the
cell. -/
theorem min_alignedEncode (hhμ : h < (μ : Label.{u})) (halign : δ < p d → h ≤ s d) :
    min (alignedEncode μ V m h δ s p d) h = min (s d) h := by
  by_cases hd : p d ≤ δ
  · rw [alignedEncode_of_le hd, min_assoc, min_self]
  · have hd' := not_le.mp hd
    rw [alignedEncode_of_lt hhμ hd', min_eq_right (hhμ.le.trans (coe_le_tailEncode
      (ne_bot_of_gt hd'))), min_eq_right (halign hd')]

/-- The aligned encoding is never the formal top when `h` is not. -/
theorem alignedEncode_ne_top (hh : h ≠ ⊤) : alignedEncode μ V m h δ s p d ≠ ⊤ := by
  rw [alignedEncode, Ne, max_eq_top, not_or]
  refine ⟨ne_top_of_le_ne_top hh (min_le_right _ _), ?_⟩
  by_cases hd : p d ≤ δ
  · rw [highCode_of_le hd]; exact bot_ne_top
  · rw [highCode_of_lt (not_le.mp hd)]; exact tailEncode_ne_top _

/-- **The read identity of the aligned encoding**: the capped values at two cells `d` and `c`
combine to the aligned encoding at `d` capped at its value at `c`, under the alignment at both
cells.  It is the reading of the locality of the aligned encoding. -/
theorem max_min_highCode_min (hhμ : h < (μ : Label.{u})) (halignd : δ < p d → h ≤ s d)
    (halignc : δ < p c → h ≤ s c) :
    max (min (min (s d) (s c)) h) (highCode μ V m δ (min (p d) (p c))) =
      min (alignedEncode μ V m h δ s p d) (alignedEncode μ V m h δ s p c) := by
  rw [monotone_highCode.map_min]
  by_cases hd : p d ≤ δ <;> by_cases hc : p c ≤ δ
  · rw [highCode_of_le hd, highCode_of_le hc, min_self, max_bot_right, alignedEncode_of_le hd,
      alignedEncode_of_le hc, min_min_min_comm, min_self]
  · have hc' := not_le.mp hc
    rw [highCode_of_le hd, min_bot_left, max_bot_right, alignedEncode_of_le hd,
      alignedEncode_of_lt hhμ hc', min_eq_left ((min_le_right _ _).trans
        (hhμ.le.trans (coe_le_tailEncode (ne_bot_of_gt hc')))), min_assoc,
      min_eq_right (halignc hc')]
  · have hd' := not_le.mp hd
    rw [highCode_of_le hc, min_bot_right, max_bot_right, alignedEncode_of_lt hhμ hd',
      alignedEncode_of_le hc, min_eq_right ((min_le_right _ _).trans
        (hhμ.le.trans (coe_le_tailEncode (ne_bot_of_gt hd')))), min_comm (s d) (s c), min_assoc,
      min_eq_right (halignd hd')]
  · have hd' := not_le.mp hd
    have hc' := not_le.mp hc
    rw [alignedEncode_of_lt hhμ hd', alignedEncode_of_lt hhμ hc', highCode_of_lt hd',
      highCode_of_lt hc']
    exact max_eq_right ((min_le_right _ _).trans (hhμ.le.trans (le_min
      (coe_le_tailEncode (ne_bot_of_gt hd')) (coe_le_tailEncode (ne_bot_of_gt hc')))))

end Encoding

/-! ### The extended decoder -/

/-- The **extended decoder** of an alignment decoder `ρ`: `ρ` capped at `δ`, joined with the tail
decoder. -/
noncomputable def alignedDecode (μ : Ordinal.{u}) (V : Finset Label.{u}) (m : ℕ)
    (ρ : Label.{u} → Label.{u}) (δ x : Label.{u}) : Label.{u} :=
  max (min (ρ x) δ) (tailDecode μ V m x)

/-- **The extended decoder is a witness bounded by grade `m`**, for a witness `ρ` bounded by grade
`m`, `δ` self-visible at `m`, and `μ` zero or a limit. -/
theorem isWitness_alignedDecode (hμ : IsSuccPrelimit μ) (hρ : IsWitness (stepSuppressor m) ρ)
    (hδ : IsSelfVisible m δ) : IsWitness (stepSuppressor.{u} m) (alignedDecode μ V m ρ δ) :=
  (hρ.min_const hδ).max (isWitness_tailDecode hμ)

/-- Below `μ` the extended decoder is `ρ` capped at `δ`. -/
theorem alignedDecode_of_lt (hx : x < (μ : Label.{u})) :
    alignedDecode μ V m ρ δ x = min (ρ x) δ := by
  rw [alignedDecode, tailDecode_of_lt hx, max_bot_right]

/-- **Literal reading of the aligned encoding.**  If `ρ` is monotone, `δ ≤ ρ h`, `h < μ`,
`min (p d) δ = min (ρ (s d)) δ`, and `p d ∈ V` when `p d > δ`, the extended decoder reads the
aligned encoding at `d` as `p d`. -/
theorem alignedDecode_alignedEncode {ι : Type*} {s p : ι → Label.{u}} {d : ι}
    (hρ : Monotone ρ) (hhμ : h < (μ : Label.{u})) (hδρ : δ ≤ ρ h)
    (hread : min (p d) δ = min (ρ (s d)) δ) (hV : δ < p d → p d ∈ V) :
    alignedDecode μ V m ρ δ (alignedEncode μ V m h δ s p d) = p d := by
  by_cases hd : p d ≤ δ
  · rw [alignedEncode_of_le hd, alignedDecode_of_lt ((min_le_right _ _).trans_lt hhμ),
      hρ.map_min, min_assoc, min_eq_right hδρ, ← hread, min_eq_left hd]
  · have hd' := not_le.mp hd
    rw [alignedEncode_of_lt hhμ hd', alignedDecode,
      tailDecode_tailEncode (hV hd') (ne_bot_of_gt hd')]
    exact max_eq_right ((min_le_right _ _).trans hd'.le)

/-- **The cap observation transfers through the extended decoder.**  For a monotone `ρ`,
`γ ≤ δ ≤ ρ h`, and `h < μ`, two labels `x` and `y` that agree capped at `h` satisfy
`min (alignedDecode x) γ = min (ρ y) γ`. -/
theorem min_alignedDecode_eq (hρ : Monotone ρ) (hγδ : γ ≤ δ) (hδρ : δ ≤ ρ h)
    (hhμ : h < (μ : Label.{u})) (hxy : min x h = min y h) :
    min (alignedDecode μ V m ρ δ x) γ = min (ρ y) γ := by
  by_cases hx : x < h
  · have hyx : y = x := by
      rw [min_eq_left hx.le] at hxy
      by_contra hne
      rcases lt_or_ge y h with hy | hy
      · rw [min_eq_left hy.le] at hxy
        exact hne hxy.symm
      · rw [min_eq_right hy] at hxy
        exact hx.ne hxy
    rw [hyx, alignedDecode_of_lt (hx.trans hhμ), min_assoc, min_eq_right hγδ]
  · have hy : h ≤ y := by
      rw [min_eq_right (not_lt.mp hx)] at hxy
      by_contra hy
      rw [min_eq_left (not_le.mp hy).le] at hxy
      exact (not_le.mp hy).ne hxy.symm
    have hdec : γ ≤ alignedDecode μ V m ρ δ x :=
      (le_min (hγδ.trans hδρ) hγδ).trans ((min_le_min_right δ (hρ (not_lt.mp hx))).trans
        (le_max_left _ _))
    rw [min_eq_right hdec, min_eq_right (hγδ.trans (hδρ.trans (hρ hy)))]

/-! ### Locality from a read map with a lawful companion -/

/-- **Locality from a read map with a lawful companion.**  Let `c` be a cell of maximal grade, `q`
a labelling with `q c` self-visible at the grade of `c` and `E ⇒ (d ↦ min (q d) (q c))`, and `F` a
monotone map fixing bottom that commutes with visibility replacement at the thresholds `≤` the
grade of `c`.  If `F` reads the target from the row, `F (E d) = t d`, and `t` is bottom exactly
where `q` capped at `q c` is, then `E ⇒ t`.  The map `F` need not satisfy the guard above the
grade of `c`; it is repaired off the zero set of the capped witness of `q`
(`Label.exists_isWitness_interpolation`).  It proves the locality of the aligned encoding
(`CellScheme.Rows.IsLawful.alignedEncode`). -/
theorem TransformsTo.of_read {D : Type*} {grade : D → ℕ} {E q t : D → Label.{u}} {c : D}
    {F : Label.{u} → Label.{u}} (hmax : ∀ d, grade d ≤ grade c)
    (hvisq : IsSelfVisible (grade c) (q c)) (hlocq : TransformsTo grade E fun d ↦ min (q d) (q c))
    (hFbot : F ⊥ = ⊥) (hFmono : Monotone F)
    (hFcomm : ∀ x, ∀ k ≤ grade c, ∀ i ≤ k,
      F (visibilityReplace k i x) = visibilityReplace k i (F x))
    (hread : ∀ d, F (E d) = t d) (hbot : ∀ d, t d = ⊥ ↔ min (q d) (q c) = ⊥) :
    TransformsTo grade E t := by
  obtain ⟨τq, hτq, -, hcapq⟩ := hlocq.exists_isWitness_capped hmax hvisq
  obtain ⟨ρ, hρ, hS, hf⟩ := exists_isWitness_interpolation (f := F) (m := grade c)
    (S := {x | τq x = ⊥}) hFbot hFmono hFcomm
    (fun x y hxy hy ↦ le_bot_iff.mp ((show τq y = ⊥ from hy) ▸ hτq.monotone hxy))
    (fun x hx k i hi ↦ hτq.apply_visibilityReplace_eq_bot hx k hi)
  refine ⟨_, ρ, hρ, fun d ↦ ?_⟩
  rw [stepSuppressor_of_le (hmax d), min_top_right]
  by_cases hd : τq (E d) = ⊥
  · rw [hS _ hd]
    rw [hcapq] at hd
    exact (hbot d).mpr hd
  · have hne : F (E d) ≠ ⊥ := by
      rw [hread]
      exact fun h ↦ hd (by rw [hcapq]; exact (hbot d).mp h)
    rw [hf _ hd hne, hread]

/-! ### Room above the source cap -/

/-- Above every label other than the formal top lies an ordinal that is zero or a limit. -/
theorem exists_isSuccPrelimit_lt (hh : h ≠ ⊤) :
    ∃ μ : Ordinal.{u}, IsSuccPrelimit μ ∧ h < (μ : Label.{u}) := by
  induction h using recBotCoeTop with
  | bot => exact ⟨0, isSuccPrelimit_zero, WithBot.bot_lt_coe _⟩
  | coe o =>
    refine ⟨ω * succ (o / ω), isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right ω _), ?_⟩
    rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe, mul_succ]
    exact lt_mul_div_add o omega0_ne_zero
  | top => exact absurd rfl hh

end VaughtConjecture.Label

namespace VaughtConjecture.CellScheme.Rows

open Label Order

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {μ : Ordinal.{u}}
  {V : Finset Label.{u}} {m : ℕ} {h δ γ : Label.{u}} {τ : Label.{u} → Label.{u}}

/-- **The aligned encoding is lawful.**  Let `s` and `p` be lawful, the grades at most `m`, `h ≠ ⊥`
and `δ` self-visible at `m`, `μ` zero or a limit with `h < μ`, and suppose the alignment: every cell
with `δ < p d` has `h ≤ s d`.  Then `alignedEncode μ V m h δ s p` is lawful.  Its locality at a cell
is read off the capped witnesses of `s` and `p` there, with `s` as the lawful companion
(`Label.TransformsTo.of_read`). -/
theorem IsLawful.alignedEncode {s p : ι → Label.{u}} (hs : R.IsLawful s) (hp : R.IsLawful p)
    (hK : ∀ d, D.grade d ≤ m) (hh : IsSelfVisible m h) (hhb : h ≠ ⊥) (hδ : IsSelfVisible m δ)
    (hμ : IsSuccPrelimit μ) (hhμ : h < (μ : Label.{u})) (halign : ∀ d, δ < p d → h ≤ s d) :
    R.IsLawful (Label.alignedEncode μ V m h δ s p) where
  orderly d := by
    have hH : IsSelfVisible (D.grade d) (highCode μ V m δ (p d)) := by
      have h' := highCode_visibilityReplace (V := V) hμ hδ (hK d) le_rfl (p d)
      rw [hp.orderly d] at h'
      exact h'.symm
    exact ((hs.orderly d).min (hh.mono (hK d))).max hH
  locality c := by
    have hfbot (e : ι) : Label.alignedEncode μ V m h δ s p e = ⊥ ↔ s e = ⊥ :=
      eq_bot_iff_of_min_eq (min_alignedEncode hhμ (halign e)) hhb
    obtain ⟨σs, hσs, -, hσsr⟩ := TransformsTo.exists_isWitness_capped
      (grade := fun d : D.below (D.gradedIndex c) ↦ D.grade d) (E := R.row c)
      (p := fun d ↦ s d) (c := ⟨c, D.mem_below_gradedIndex c⟩) (fun d ↦ d.2.2) (hs.orderly c)
      (hs.locality c)
    obtain ⟨σp, hσp, -, hσpr⟩ := TransformsTo.exists_isWitness_capped
      (grade := fun d : D.below (D.gradedIndex c) ↦ D.grade d) (E := R.row c)
      (p := fun d ↦ p d) (c := ⟨c, D.mem_below_gradedIndex c⟩) (fun d ↦ d.2.2) (hp.orderly c)
      (hp.locality c)
    refine TransformsTo.of_read (grade := fun d : D.below (D.gradedIndex c) ↦ D.grade d)
      (E := R.row c) (q := fun d ↦ s d) (c := ⟨c, D.mem_below_gradedIndex c⟩)
      (F := fun x ↦ max (min (σs x) h) (highCode μ V m δ (σp x))) (fun d ↦ d.2.2) (hs.orderly c)
      (hs.locality c) (by simp [hσs.map_bot, hσp.map_bot, highCode_bot])
      (fun x y hxy ↦ max_le_max (min_le_min_right h (hσs.monotone hxy))
        (monotone_highCode (hσp.monotone hxy))) (fun x k hk i hi ↦ ?_) (fun d ↦ ?_)
      (fun d ↦ ?_)
    · have hkm : k ≤ m := hk.trans (hK c)
      rw [hσs.visibilityReplace_comm x k (by simp [hk]) i hi,
        hσp.visibilityReplace_comm x k (by simp [hk]) i hi,
        highCode_visibilityReplace hμ hδ hkm hi, visibilityReplace_max hi,
        visibilityReplace_min_of_isSelfVisible hi (hh.mono hkm)]
    · rw [hσsr d, hσpr d]
      exact max_min_highCode_min hhμ (halign d) (halign c)
    · rw [min_eq_bot, min_eq_bot, hfbot, hfbot]
  availability c t hct hg := by
    by_cases hle : highCode μ V m δ (p c) ≤ min (s c) h
    · obtain ⟨u, hu, hcu⟩ := hs.availability c t hct hg
      refine ⟨u, hu, ?_⟩
      rw [Label.alignedEncode, Label.alignedEncode, max_eq_left hle]
      exact (min_le_min_right h hcu).trans (le_max_left _ _)
    · obtain ⟨u, hu, hcu⟩ := hp.availability c t hct hg
      refine ⟨u, hu, ?_⟩
      rw [Label.alignedEncode, Label.alignedEncode, max_eq_right (not_le.mp hle).le]
      exact (monotone_highCode hcu).trans (le_max_right _ _)

/-- **The aligned encoding is lawful below a pair** (`CellScheme.Rows.IsLawful.alignedEncode`). -/
theorem IsLawfulBelow.alignedEncode {X : Finset α × ℕ} {s p : D.below X → Label.{u}}
    (hs : R.IsLawfulBelow X s) (hp : R.IsLawfulBelow X p) (hK : ∀ d : D.below X, D.grade d ≤ m)
    (hh : IsSelfVisible m h) (hhb : h ≠ ⊥) (hδ : IsSelfVisible m δ) (hμ : IsSuccPrelimit μ)
    (hhμ : h < (μ : Label.{u})) (halign : ∀ d, δ < p d → h ≤ s d) :
    R.IsLawfulBelow X (Label.alignedEncode μ V m h δ s p) :=
  isLawfulBelow_iff.mpr ((isLawfulBelow_iff.mp hs).alignedEncode (isLawfulBelow_iff.mp hp) hK hh
    hhb hδ hμ hhμ halign)

/-- **The aligned encoding below an owner, with its decoder.**  Let `o` be a cell of graded index
`X` below `X`, on finitely many cells, let `s` and `p` be lawful below `X`, `s` short at the grade
of `X` with `s o ≠ ⊤`, and let `τ` be a witness bounded by the grade of `X` with `τ ≤ γ` and
`τ ∘ s = min p γ`, where `⊥ < γ < p o` and `γ` is self-visible at the grade of `X`.  Then there are
a source cap `h` (`⊥ < h ≤ s o`, self-visible and short at the grade of `X`), a witness `ρ`
bounded by the grade of `X`, and a labelling `f` of codes lawful below `X`, such that

* `f` is never the formal top and agrees with `s` capped at `h`;
* **(i)** `ρ` reads `f` literally as the prescription capped at the owner label:
  `ρ (f e) = min (p e) (p o)`;
* **(ii)** `ρ` reads every label `x` that agrees capped at `h` with a label `z` short at the grade
  of `X` as `τ z` capped at `γ`: `min (ρ x) γ = min (τ z) γ`.

The decoder is the extended decoder of the alignment decoder of
`CellScheme.Rows.IsLawfulBelow.exists_ownerAlignment`, and `f` its aligned encoding.  In the
one-grade step, (ii) gives the ambient observation at the cap `γ` at every cell of a labelling of
codes that agrees with the source of the serving cell capped at `h`, and (i) the literal reading of
the prescribed face; with positive-cap transport the decoded labelling is an owner-capped lift
(`CellScheme.Rows.hasOwnerCappedLifts_of_source`). -/
theorem IsLawfulBelow.exists_alignedEncoding {X : Finset α × ℕ} [Finite (D.below X)]
    {s p : D.below X → Label.{u}} (hs : R.IsLawfulBelow X s) (hp : R.IsLawfulBelow X p)
    {o : D.below X} (ho : D.gradedIndex o = X) (hshort : ∀ e, IsShort X.2 (s e))
    (htop : s o ≠ ⊤) (hτ : IsWitness (stepSuppressor X.2) τ) (hτγ : ∀ x, τ x ≤ γ)
    (hface : ∀ e, τ (s e) = min (p e) γ) (hγ : IsSelfVisible X.2 γ) (hγbot : ⊥ < γ)
    (hγo : γ < p o) :
    ∃ h ρ f, ⊥ < h ∧ IsSelfVisible X.2 h ∧ IsShort X.2 h ∧ h ≤ s o ∧
      IsWitness (stepSuppressor.{u} X.2) ρ ∧ R.IsLawfulBelow X f ∧ (∀ e, f e ≠ ⊤) ∧
      (∀ e, min (f e) h = min (s e) h) ∧ (∀ e, ρ (f e) = min (p e) (p o)) ∧
      ∀ x z, IsShort X.2 z → min x h = min z h → min (ρ x) γ = min (τ z) γ := by
  classical
  have := Fintype.ofFinite (D.below X)
  obtain ⟨h, δ, ρ, hhbot, hhtop, hhvis, hhshort, hho, hρ, hγδ, hδo, hδvis, hρh, hread, halign,
    hcap⟩ := hs.exists_ownerAlignment hp ho hshort htop hτ hτγ hface hγ hγbot hγo
  obtain ⟨μ, hμ, hhμ⟩ := exists_isSuccPrelimit_lt hhtop
  set p₀ : D.below X → Label.{u} := fun e ↦ min (p e) (p o) with hp₀_def
  have hp₀ : R.IsLawfulBelow X p₀ :=
    hp.min_const_of_isSelfVisible (hp.isSelfVisible_of_gradedIndex_eq ho)
  set V : Finset Label.{u} := Finset.univ.image p₀
  refine ⟨h, alignedDecode μ V X.2 ρ δ, Label.alignedEncode μ V X.2 h δ s p₀, hhbot, hhvis,
    hhshort, hho, isWitness_alignedDecode hμ hρ hδvis,
    hs.alignedEncode hp₀ (fun d ↦ d.2.2) hhvis hhbot.ne' hδvis hμ hhμ halign,
    fun e ↦ alignedEncode_ne_top hhtop, fun e ↦ min_alignedEncode hhμ (halign e), fun e ↦ ?_,
    fun x z hz hxz ↦ (min_alignedDecode_eq hρ.monotone hγδ hρh.ge hhμ hxz).trans (hcap z hz)⟩
  refine alignedDecode_alignedEncode hρ.monotone hhμ hρh.ge ?_
    fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ e)
  rw [hp₀_def, min_assoc, min_eq_right hδo]
  exact hread e

end VaughtConjecture.CellScheme.Rows

end

-- VaughtConjecture.Extension.OwnerCappedLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AlignedEncoding

/-!
# Owner-capped lifts

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.4 (the alignment of owners; each lift preserves its cap
on every coordinate); Layer 1 (bountifulness, cap by cap); semantic contract, item 3.

Fix `C ⊆ B`, a grade `j`, the pairs `X = (C, j + 1) ≤ Y = (B, j + 1)`, and a cap `c` self-visible
at `j + 1`.  The one-grade lift (`CellScheme.Rows.cappedLift_of_ownerCappedLift`) needs
owner-capped lifts at every such cap (`CellScheme.Rows.HasOwnerCappedLifts`): for a prescription
`p` below `X`, an ambient `q` below `Y` with the same observation at `c` below `X`, and an owner
`o` of `p` with `c < p o`, a labelling lawful below `Y` that reads `min p (p o)` below `X` and has
the observation of `q` at `c` at every cell below `Y`.  This file constructs them from explicit
properties of the rows.

**A positive cap, from a source** (`CellScheme.Rows.hasOwnerCappedLifts_of_source`).  Suppose
that every ambient `q` that reaches `c` at a cell of grade `j + 1` below `Y` has a **source**: a
labelling `S` lawful below `Y`, short at `j + 1` and never the formal top, with a witness `τ`
bounded by grade `j + 1`, `τ ≤ c`, and `τ ∘ S = min q c`, such that the rows **lift capped at the
ambient `S`** from `X` to `Y` at the positive caps (`CellScheme.Rows.CappedLiftAt`: the special
case of `CellScheme.Rows.CappedLift` in which the ambient is `S`, the cap is positive, and the
prescription is never the formal top).  Then the rows have owner-capped lifts at `c > ⊥`.  The
restriction of `S` to `X` is a source of the owner-local alignment, since `q` and `p` agree at
`c` below `X`; the aligned encoding (`CellScheme.Rows.IsLawfulBelow.exists_alignedEncoding`) gives
a labelling `f` of codes below `X`, agreeing with `S` capped at the source cap `h`, and a decoder
`ρ`.  Its codes are the values of `S` capped at `h` and tail codes, which are translations of
strongly coded codes and need not be strongly coded themselves
(`VaughtConjecture.Extension.AlignedEncoding`).  The lift at the ambient `S` extends `f` to a
labelling `r` lawful below `Y` agreeing with `S` capped at `h`; and `ρ ∘ r` is the owner-capped
lift.  It is lawful by positive-cap transport with the ambient as lawful companion
(`CellScheme.Rows.IsLawfulBelow.map_of_min_eq`): at every cell
below `Y`, the new cells and the cells of the other coatom included, `r` agrees with the short
label `S d` capped at `h`, so `ρ` reads it as `τ (S d) = min (q d) c` capped at `c`; below `X`, `ρ`
reads `f` literally as `min p (p o)`.

**The serving cell** (`CellScheme.Rows.exists_isWitness_rowBelow`,
`CellScheme.Rows.hasOwnerCappedLifts_of_rows`).  When some cell has graded index `Y`, an ambient
`q` reaching `c` at a cell of grade `j + 1` below `Y` reaches it at a cell `u` of graded index `Y`
(availability); `u` is the cell that **serves** the lift.  Its row, read on the cells below `Y`
(`CellScheme.Rows.rowBelow`), is a source of `q` at `c` when it is lawful below `Y` (the
consistency of the rows at `u`), short at `j + 1`, and never the formal top: the capped witness of
the locality of `q` at `u`, capped again at `c`, decodes it.

**The boundary** (`CellScheme.Rows.exists_lift_of_boundary`).  Let `U, V ≤ Y` be pairs whose cells
below both lie below a pair `O`, with capped lifts from `X ≤ U` to `U` and from `O` to `V`.  The
*boundary* below `Y` is the set of cells below `Y` that lie below `U` or `V`; in the one-grade
step, `U` and `V` are the two coatoms at grade `j + 1`, the boundary is the set of cells of the
amalgam below `Y`, and the cells off the boundary are the new cells of full scope.  The rows
**extend from the boundary** at a cap `h` along a labelling `S` below `Y`
(`CellScheme.Rows.ExtendsFromBoundary`) when every labelling lawful below `U` and `V` that agrees
with `S` capped at `h` on the boundary extends, unchanged there, to one lawful below `Y` that
agrees with `S` capped at `h` everywhere.  A labelling lawful below `X` that agrees with `S` capped
at `h` is lifted in `U`, its trace on `O` is lifted in `V` (the extension across the other
coatom), the two are glued, and the result is extended from the boundary.  This gives:

* the lift at the ambient `S` (`CellScheme.Rows.cappedLiftAt_of_boundary`), when the rows extend
  from the boundary along `S` at every positive cap;
* the owner-capped lifts at the cap `⊥` (`CellScheme.Rows.hasOwnerCappedLifts_bot_of_boundary`),
  when the rows extend from the boundary at the cap `⊥`: the prescription capped at the owner
  label is lifted across the boundary and then through the new cells, and no ambient condition
  remains.

**The one-grade lift** (`CellScheme.Rows.hasOwnerCappedLifts_of_boundary`,
`CellScheme.Rows.cappedLift_of_boundary`).  Under the hypotheses that the one-grade step of the
recursion on the grade supplies, the rows have owner-capped lifts at every cap self-visible at
`j + 1`, and lift capped from `(C, j + 1)` to `(B, j + 1)`:

* the lift at the lower grade, from `(C, j)` to `(B, j)` (the scheme reached after the grade `j`);
* the boundary lifts, from `(C, j + 1)` to the coatom `U` containing it and from the common face `O`
  to the other coatom `V` (lifts of the amalgam);
* a cell of graded index `(B, j + 1)`, and, at every cell `u` of graded index `(B, j + 1)`, a row
  lawful below `(B, j + 1)`, short at `j + 1` and never the formal top, along which the rows
  extend from the boundary at every positive cap.  That the new rows of full scope and grade at
  least `2` are short by their support is to be proved with their construction (checkpoints 2.5
  and 2.6); at `j = 0` the new rows of grade `1` need not be short, their locality being the
  mapped locality of `VaughtConjecture.Extension.InheritedLocality`, so at `j = 0` this
  hypothesis is to be checked on the actual rows, or the lift proved directly.  Never the formal
  top is used only at the owner cell, where it bounds the source cap and leaves room for the tail
  codes;
* the extension from the boundary at the cap `⊥`.

Bountifulness enters only through the boundary lifts, which are instances of the bountifulness of
the amalgam; no consistency of the other rows is assumed, and no lift from `(C, j + 1)` to
`(B, j + 1)` at an ambient other than the rows of the serving cells.  The prescription may
contain the formal top and its lower labels may exceed the cap; the lift at every cap keeps the
ambient observation at every cell below `Y`.

**Short caps** (`CellScheme.Rows.CappedLiftAtShort`).  The source cap of the owner-local alignment
is the visibility replacement at `j + 1` of a value of the source, which is short at `j + 1`, so
the source cap is short at `j + 1` as well (`Label.isShort_visibilityReplace_self`).  The lift at
the ambient `S` is therefore used only at caps short and self-visible at `j + 1`, and so is the
extension from the boundary.  The variants whose positive-cap hypotheses are asked only at such
caps are `CellScheme.Rows.hasOwnerCappedLifts_of_source_short`,
`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`,
`CellScheme.Rows.cappedLiftAtShort_of_boundary`,
`CellScheme.Rows.hasOwnerCappedLifts_of_boundary_short`, and
`CellScheme.Rows.cappedLift_of_boundary_short`; the owner-capped lifts and the one-grade lift above
are derived from them.  The one-grade lift with one boundary triple at the cap `⊥` and another at
the positive caps is `CellScheme.Rows.cappedLift_of_boundaries_short`.

## Placement

Checkpoint 2.4 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Bountifulness is [Kni26, Definition 2.5.14]; lawful sections are [Kni26, Definition 2.5.4], with
availability its second clause.
-/

universe u

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}}
  {X Y I U V O U₀ V₀ O₀ : Finset α × ℕ} {B C : Finset α} {j : ℕ}

/-! ### The row of a cell, read below its graded index -/

/-- The row of a cell `u` of graded index `Y`, read as a labelling of the cells below `Y`.  In the
one-grade step, the row of the cell that serves a lift is the source of the ambient. -/
def rowBelow (R : D.Rows.{u}) (u : ι) (hu : D.gradedIndex u = Y) : D.below Y → Label.{u} :=
  fun d ↦ R.row u ⟨d.1, show d.1 ∈ D.below (D.gradedIndex u) from le_trans d.2 hu.ge⟩

/-- The row of a cell, read below its graded index, is lawful there when the rows are consistent at
the cell. -/
theorem isLawfulBelow_rowBelow {u : ι} (hu : D.gradedIndex u = Y)
    (h : R.IsLawfulBelow (D.gradedIndex u) (R.row u)) : R.IsLawfulBelow Y (R.rowBelow u hu) := by
  subst hu
  exact h

/-- **The serving cell decodes its row to the ambient.**  Let `u` be a cell of graded index `Y`,
`q` lawful below `Y`, and `c` self-visible at the grade of `Y` with `c ≤ q u`.  Some witness `τ`
bounded by the grade of `Y`, with values at most `c`, sends the row of `u` to the ambient capped
at `c`: `τ (row u d) = min (q d) c` at every cell below `Y`.  It makes the row of the serving cell
a source of the ambient (`CellScheme.Rows.hasOwnerCappedLifts_of_rows`). -/
theorem exists_isWitness_rowBelow {u : ι} (hu : D.gradedIndex u = Y) {q : D.below Y → Label.{u}}
    (hq : R.IsLawfulBelow Y q) {c : Label.{u}} (hc : IsSelfVisible Y.2 c)
    (hcu : c ≤ q ⟨u, hu.le⟩) :
    ∃ τ, IsWitness (stepSuppressor.{u} Y.2) τ ∧ (∀ x, τ x ≤ c) ∧
      ∀ d, τ (R.rowBelow u hu d) = min (q d) c := by
  have hgrade : D.grade u = Y.2 := congrArg Prod.snd hu
  have hext (d : D.below (D.gradedIndex u)) : extendBot Y q d = q ⟨d.1, le_trans d.2 hu.le⟩ :=
    extendBot_of_mem q _
  have hloc := (isLawfulBelow_iff_forall.mp (isLawfulBelow_extendBot.mpr hq)).2.1 u hu.le
  have hvis : IsSelfVisible (D.grade u) (extendBot Y q u) := by
    rw [extendBot_of_mem q hu.le]
    exact (isLawfulBelow_iff.mp hq).orderly ⟨u, hu.le⟩
  obtain ⟨τ', hτ', -, hτ'read⟩ := TransformsTo.exists_isWitness_capped
    (grade := fun d : D.below (D.gradedIndex u) ↦ D.grade d) (E := R.row u)
    (p := fun d ↦ extendBot Y q d) (c := ⟨u, D.mem_below_gradedIndex u⟩) (fun d ↦ d.2.2) hvis
    hloc
  refine ⟨fun x ↦ min (τ' x) c, (hgrade ▸ hτ').min_const hc, fun _ ↦ min_le_right _ _,
    fun d ↦ ?_⟩
  have h' := hτ'read ⟨d.1, show d.1 ∈ D.below (D.gradedIndex u) from le_trans d.2 hu.ge⟩
  simp only [extendBot_of_mem q d.2, extendBot_of_mem q hu.le] at h'
  change min (τ' (R.row u _)) c = min (q d) c
  rw [h', min_assoc, min_eq_right hcu]

/-! ### Lifts at a given ambient -/

/-- The rows **lift capped at the ambient `S`** from `X` to `Y ≥ X`, at the positive caps: for
every cap `h` self-visible at the grade of `Y` with `⊥ < h`, every labelling `f` lawful below `X`,
never the formal top, with the observation of `S` at `h` below `X`, extends to a labelling lawful
below `Y`, equal to `f` below `X`, with the observation of `S` at `h` at every cell below `Y`.  It
is the special case of `CellScheme.Rows.CappedLift` at the ambient `S`
(`CellScheme.Rows.CappedLift.cappedLiftAt`); in the one-grade step `S` is the row of a serving
cell. -/
def CappedLiftAt (R : D.Rows.{u}) (hXY : X ≤ Y) (S : D.below Y → Label.{u}) : Prop :=
  ∀ h : Label.{u}, IsSelfVisible Y.2 h → ⊥ < h → ∀ f : D.below X → Label.{u},
    R.IsLawfulBelow X f → (∀ e, f e ≠ ⊤) →
    (∀ e, min (f e) h = min (S (Set.inclusion (D.below_mono hXY) e)) h) →
    ∃ r : D.below Y → Label.{u}, R.IsLawfulBelow Y r ∧
      (∀ e, r (Set.inclusion (D.below_mono hXY) e) = f e) ∧ ∀ d, min (r d) h = min (S d) h

/-- A capped lift from `X` to `Y` lifts capped at every ambient lawful below `Y`. -/
theorem CappedLift.cappedLiftAt {hXY : X ≤ Y} (hl : R.CappedLift hXY) {S : D.below Y → Label.{u}}
    (hS : R.IsLawfulBelow Y S) : R.CappedLiftAt hXY S := fun h hh _ f hf _ hfS ↦ by
  obtain ⟨r, hr, hrS, hrf⟩ :=
    (cappedLift_iff_forall_exists hXY).mp hl h hh f S hf hS fun e ↦ (hfS e).symm
  exact ⟨r, hr, hrf, hrS⟩

/-- The rows **lift capped at the ambient `S` at the short caps** from `X` to `Y ≥ X`: the
condition of `CellScheme.Rows.CappedLiftAt`, asked only at the caps `h` short at the grade of `Y`.
The source caps of the owner-local alignment are such caps (`Label.isShort_visibilityReplace_self`),
so the one-grade step needs the lift at the ambient only there. -/
def CappedLiftAtShort (R : D.Rows.{u}) (hXY : X ≤ Y) (S : D.below Y → Label.{u}) : Prop :=
  ∀ h : Label.{u}, IsSelfVisible Y.2 h → IsShort Y.2 h → ⊥ < h → ∀ f : D.below X → Label.{u},
    R.IsLawfulBelow X f → (∀ e, f e ≠ ⊤) →
    (∀ e, min (f e) h = min (S (Set.inclusion (D.below_mono hXY) e)) h) →
    ∃ r : D.below Y → Label.{u}, R.IsLawfulBelow Y r ∧
      (∀ e, r (Set.inclusion (D.below_mono hXY) e) = f e) ∧ ∀ d, min (r d) h = min (S d) h

/-- A lift capped at the ambient `S` at every positive cap is in particular one at the short
caps. -/
theorem CappedLiftAt.cappedLiftAtShort {hXY : X ≤ Y} {S : D.below Y → Label.{u}}
    (hl : R.CappedLiftAt hXY S) : R.CappedLiftAtShort hXY S :=
  fun h hh _ hhb ↦ hl h hh hhb

/-! ### Owner-capped lifts at a positive cap -/

/-- **Owner-capped lifts at a positive cap, from a source, at the short caps.**  Let `C ⊆ B`, with
finitely many cells below `(C, j + 1)`, and let `c` be self-visible at `j + 1` with `⊥ < c`.
Suppose that every `q` lawful below `(B, j + 1)` that is at least `c` at some cell of grade `j + 1`
below `(B, j + 1)` has a source `S`: lawful below `(B, j + 1)`, short at `j + 1`, never the formal
top, decoded to `q` capped at `c` by a witness `τ` bounded by grade `j + 1` with values at most `c`,
and with capped lifts at the ambient `S` from `(C, j + 1)` to `(B, j + 1)` at the caps short at
`j + 1` (`CellScheme.Rows.CappedLiftAtShort`).  Then the rows have owner-capped lifts from
`(C, j + 1)` to `(B, j + 1)` at `c`.  The lift at the ambient is used only at the source cap of the
owner-local alignment, which is short at `j + 1`. -/
theorem hasOwnerCappedLifts_of_source_short [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    {c : Label.{u}} (hcbot : ⊥ < c) (hc : IsSelfVisible (j + 1) c)
    (hsrc : ∀ q : D.below (B, j + 1) → Label.{u}, R.IsLawfulBelow (B, j + 1) q →
      (∃ d : D.below (B, j + 1), D.grade d = j + 1 ∧ c ≤ q d) →
      ∃ (S : D.below (B, j + 1) → Label.{u}) (τ : Label.{u} → Label.{u}),
        R.IsLawfulBelow (B, j + 1) S ∧ (∀ d, IsShort (j + 1) (S d)) ∧ (∀ d, S d ≠ ⊤) ∧
        IsWitness (stepSuppressor (j + 1)) τ ∧ (∀ x, τ x ≤ c) ∧ (∀ d, τ (S d) = min (q d) c) ∧
        R.CappedLiftAtShort (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)
          S) :
    R.HasOwnerCappedLifts hCB j c := by
  intro p q hp hq hag o ho hop hco
  set incl := Set.inclusion (D.below_mono
    (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)) with hincl
  have hqo : c ≤ q (incl o) := by
    have h' := hag o
    rw [min_eq_right hco.le] at h'
    exact min_eq_right_iff.mp h'
  obtain ⟨S, τ, hS, hSshort, hStop, hτ, hτc, hτS, hSlift⟩ :=
    hsrc q hq ⟨incl o, congrArg Prod.snd ho, hqo⟩
  have hs : R.IsLawfulBelow (C, j + 1) (S ∘ incl) := hS.mono (X := (C, j + 1)) ⟨hCB, le_rfl⟩
  obtain ⟨h, ρ, f, hhbot, hhvis, hhshort, -, hρ, hf, hftop, hfcap, hfread, hρcap⟩ :=
    hs.exists_alignedEncoding hp ho (fun _ ↦ hSshort _) (hStop _) hτ hτc
      (fun e ↦ (hτS _).trans (hag e)) hc hcbot hco
  obtain ⟨r, hr, hrf, hrS⟩ := hSlift h hhvis hhshort hhbot f hf hftop hfcap
  have hamb (d : D.below (B, j + 1)) : min (ρ (r d)) c = min (q d) c := by
    rw [hρcap (r d) (S d) (hSshort d) (hrS d), hτS d, min_assoc, min_self]
  refine ⟨ρ ∘ r, hr.map_of_min_eq hq (fun d ↦ d.2.2) hρ hcbot.ne' hamb, fun e ↦ ?_, hamb⟩
  rw [Function.comp_apply, hrf e, hfread e]

/-- **Owner-capped lifts at a positive cap, from a source.**  Let `C ⊆ B`, with finitely many cells
below `(C, j + 1)`, and let `c` be self-visible at `j + 1` with `⊥ < c`.  Suppose that every `q`
lawful below `(B, j + 1)` that is at least `c` at some cell of grade `j + 1` below `(B, j + 1)` has
a source `S`: lawful below `(B, j + 1)`, short at `j + 1`, never the formal top, decoded to `q`
capped at `c` by a witness `τ` bounded by grade `j + 1` with values at most `c`, and with capped
lifts at the ambient `S` from `(C, j + 1)` to `(B, j + 1)`.  Then the rows have owner-capped lifts
from `(C, j + 1)` to `(B, j + 1)` at `c`: the case of
`CellScheme.Rows.hasOwnerCappedLifts_of_source_short` with the lift at the ambient at every positive
cap.  It is the positive-cap case of the one-grade step
(`CellScheme.Rows.hasOwnerCappedLifts_of_rows`). -/
theorem hasOwnerCappedLifts_of_source [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    {c : Label.{u}} (hcbot : ⊥ < c) (hc : IsSelfVisible (j + 1) c)
    (hsrc : ∀ q : D.below (B, j + 1) → Label.{u}, R.IsLawfulBelow (B, j + 1) q →
      (∃ d : D.below (B, j + 1), D.grade d = j + 1 ∧ c ≤ q d) →
      ∃ (S : D.below (B, j + 1) → Label.{u}) (τ : Label.{u} → Label.{u}),
        R.IsLawfulBelow (B, j + 1) S ∧ (∀ d, IsShort (j + 1) (S d)) ∧ (∀ d, S d ≠ ⊤) ∧
        IsWitness (stepSuppressor (j + 1)) τ ∧ (∀ x, τ x ≤ c) ∧ (∀ d, τ (S d) = min (q d) c) ∧
        R.CappedLiftAt (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩) S) :
    R.HasOwnerCappedLifts hCB j c :=
  hasOwnerCappedLifts_of_source_short hCB hcbot hc fun q hq hd ↦ by
    obtain ⟨S, τ, hS, hSshort, hStop, hτ, hτc, hτS, hSlift⟩ := hsrc q hq hd
    exact ⟨S, τ, hS, hSshort, hStop, hτ, hτc, hτS, hSlift.cappedLiftAtShort⟩

/-- **Owner-capped lifts at a positive cap, from the serving cells, at the short caps.**  Let
`C ⊆ B`, with finitely many cells below `(C, j + 1)` and some cell of graded index `(B, j + 1)`,
and let `c` be self-visible at `j + 1` with `⊥ < c`.  Suppose that the row of every cell `u` of
graded index `(B, j + 1)` is lawful below `(B, j + 1)`, short at `j + 1`, and never the formal top,
and that the rows lift capped at the ambient given by that row from `(C, j + 1)` to `(B, j + 1)` at
the caps short at `j + 1` (`CellScheme.Rows.CappedLiftAtShort`).  Then the rows have owner-capped
lifts from `(C, j + 1)` to `(B, j + 1)` at `c`.  The cell serving an ambient `q` is a cell of
graded index `(B, j + 1)` where `q` is at least `c`, chosen by availability. -/
theorem hasOwnerCappedLifts_of_rows_short [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    {c : Label.{u}} (hcbot : ⊥ < c) (hc : IsSelfVisible (j + 1) c)
    (hY : ∃ t, D.gradedIndex t = (B, j + 1))
    (hrow : ∀ u (hu : D.gradedIndex u = (B, j + 1)),
      R.IsLawfulBelow (D.gradedIndex u) (R.row u) ∧ (∀ d, IsShort (j + 1) (R.rowBelow u hu d)) ∧
      (∀ d, R.rowBelow u hu d ≠ ⊤) ∧
      R.CappedLiftAtShort (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)
        (R.rowBelow u hu)) :
    R.HasOwnerCappedLifts hCB j c := by
  refine hasOwnerCappedLifts_of_source_short hCB hcbot hc fun q hq ⟨d, hd, hcd⟩ ↦ ?_
  obtain ⟨t, ht⟩ := hY
  -- The serving cell: a cell of graded index `(B, j + 1)` where `q` is at least `c`.
  obtain ⟨u, hu, hle⟩ := (isLawfulBelow_iff_forall.mp (isLawfulBelow_extendBot.mpr hq)).2.2 d.1 t
    ht.le (d.2.1.trans (congrArg Prod.fst ht).ge) (hd.trans (congrArg Prod.snd ht).symm)
  have hu' : D.gradedIndex u = (B, j + 1) := hu.trans ht
  rw [extendBot_of_mem q d.2, extendBot_of_mem q hu'.le] at hle
  obtain ⟨hcons, hshort, htop, hlift⟩ := hrow u hu'
  obtain ⟨τ, hτ, hτc, hτS⟩ := exists_isWitness_rowBelow hu' hq hc (hcd.trans hle)
  exact ⟨R.rowBelow u hu', τ, isLawfulBelow_rowBelow hu' hcons, hshort, htop, hτ, hτc, hτS, hlift⟩

/-- **Owner-capped lifts at a positive cap, from the serving cells.**  Let `C ⊆ B`, with finitely
many cells below `(C, j + 1)` and some cell of graded index `(B, j + 1)`, and let `c` be
self-visible at `j + 1` with `⊥ < c`.  Suppose that the row of every cell `u` of graded index
`(B, j + 1)` is lawful below `(B, j + 1)` (the consistency of the rows at `u`), short at `j + 1`,
and never the formal top, and that the rows lift capped at the ambient given by that row from
`(C, j + 1)` to `(B, j + 1)`.  Then the rows have owner-capped lifts from `(C, j + 1)` to
`(B, j + 1)` at `c` (`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`).  The cell serving an
ambient `q` is a cell of graded index `(B, j + 1)` where `q` is at least `c`, chosen by
availability.  Of the hypothesis that the rows are never the formal top, only the value at the
owner cell is used. -/
theorem hasOwnerCappedLifts_of_rows [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    {c : Label.{u}} (hcbot : ⊥ < c) (hc : IsSelfVisible (j + 1) c)
    (hY : ∃ t, D.gradedIndex t = (B, j + 1))
    (hrow : ∀ u (hu : D.gradedIndex u = (B, j + 1)),
      R.IsLawfulBelow (D.gradedIndex u) (R.row u) ∧ (∀ d, IsShort (j + 1) (R.rowBelow u hu d)) ∧
      (∀ d, R.rowBelow u hu d ≠ ⊤) ∧
      R.CappedLiftAt (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)
        (R.rowBelow u hu)) :
    R.HasOwnerCappedLifts hCB j c :=
  hasOwnerCappedLifts_of_rows_short hCB hcbot hc hY fun u hu ↦
    let ⟨hcons, hshort, htop, hlift⟩ := hrow u hu
    ⟨hcons, hshort, htop, hlift.cappedLiftAtShort⟩

/-! ### The boundary -/

/-- The rows **extend from the boundary** below `Y` at the cap `h` along `S`, for pairs `U` and
`V`: every labelling of the cells lawful below `U` and below `V` that agrees with `S` capped at `h`
at the cells below `Y` and below `U` or `V` (the boundary) extends, unchanged on the boundary, to a
labelling lawful below `Y` that agrees with `S` capped at `h` at every cell below `Y`.  In the
one-grade step the cells off the boundary are the new cells of full scope, and this is the
extension through them; at the cap `⊥` the condition on `S` is empty. -/
def ExtendsFromBoundary (R : D.Rows.{u}) (U V Y : Finset α × ℕ) (h : Label.{u})
    (S : D.below Y → Label.{u}) : Prop :=
  ∀ w : ι → Label.{u}, R.IsLawfulBelow U (fun d ↦ w d) → R.IsLawfulBelow V (fun d ↦ w d) →
    (∀ d : D.below Y, (d : ι) ∈ D.below U ∨ (d : ι) ∈ D.below V →
      min (w d) h = min (S d) h) →
    ∃ r : D.below Y → Label.{u}, R.IsLawfulBelow Y r ∧
      (∀ d : D.below Y, (d : ι) ∈ D.below U ∨ (d : ι) ∈ D.below V → r d = w d) ∧
      ∀ d, min (r d) h = min (S d) h

/-- **The one-face case.**  When `U = V = Y`, every cell below `Y` lies on the boundary, and the
rows extend from the boundary at every cap along every labelling. -/
theorem extendsFromBoundary_self (Y : Finset α × ℕ) (h : Label.{u}) (S : D.below Y → Label.{u}) :
    R.ExtendsFromBoundary Y Y Y h S := fun w hw _ hwS ↦
  ⟨fun d ↦ w d, hw, fun _ _ ↦ rfl, fun d ↦ hwS d (.inl d.2)⟩

/-- **Lifting across the boundary.**  Let `I ≤ U` and `O ≤ U, V` with `U, V ≤ Y`, the cells below
both `U` and `V` lying below `O`, and capped lifts from `I` to `U` and from `O` to `V`.  Let `h` be
self-visible at the grade of `Y`, `S` lawful below `Y`, and suppose the rows extend from the
boundary at `h` along `S`.  Every `f` lawful below `I` that agrees with `S` capped at `h` extends to
a labelling lawful below `Y`, equal to `f` below `I`, that agrees with `S` capped at `h` at every
cell below `Y`: lift `f` in `U`, lift its trace on `O` in `V` (the extension across the other
coatom), glue, and extend from the boundary.  It gives the lifts at the ambient of a serving cell
(`CellScheme.Rows.cappedLiftAt_of_boundary`) and the owner-capped lifts at the cap `⊥`
(`CellScheme.Rows.hasOwnerCappedLifts_bot_of_boundary`). -/
theorem exists_lift_of_boundary (hIU : I ≤ U) (hOU : O ≤ U) (hOV : O ≤ V) (hUY : U ≤ Y)
    (hVY : V ≤ Y) (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hIU) (hright : R.CappedLift hOV) {h : Label.{u}}
    (hh : IsSelfVisible Y.2 h) {S : D.below Y → Label.{u}} (hS : R.IsLawfulBelow Y S)
    (hext : R.ExtendsFromBoundary U V Y h S) {f : D.below I → Label.{u}}
    (hf : R.IsLawfulBelow I f)
    (hfS : ∀ e, min (f e) h = min (S (Set.inclusion (D.below_mono (hIU.trans hUY)) e)) h) :
    ∃ r : D.below Y → Label.{u}, R.IsLawfulBelow Y r ∧
      (∀ e, r (Set.inclusion (D.below_mono (hIU.trans hUY)) e) = f e) ∧
      ∀ d, min (r d) h = min (S d) h := by
  classical
  -- Lift `f` within `U`.
  obtain ⟨u, hu, hucap, hup⟩ := (cappedLift_iff_forall_exists hIU).mp hleft h (hh.mono hUY.2) f
    (S ∘ Set.inclusion (D.below_mono hUY)) hf (hS.mono hUY) fun e ↦ (hfS e).symm
  -- Lift the trace of that lift on `O` within `V`.
  obtain ⟨v, hv, hvcap, hvo⟩ := (cappedLift_iff_forall_exists hOV).mp hright h (hh.mono hVY.2)
    (u ∘ Set.inclusion (D.below_mono hOU)) (S ∘ Set.inclusion (D.below_mono hVY))
    (hu.mono hOU) (hS.mono hVY) fun d ↦ (hucap (Set.inclusion (D.below_mono hOU) d)).symm
  -- Glue: below `U` read `u`, elsewhere read `v`.
  let w : ι → Label.{u} := fun d ↦ if hd : d ∈ D.below U then u ⟨d, hd⟩ else extendBot V v d
  have hwU (d : ι) (hd : d ∈ D.below U) : w d = u ⟨d, hd⟩ := dite_eq_left hd
  have hwV (d : ι) (hd : d ∈ D.below V) : w d = v ⟨d, hd⟩ := by
    by_cases hdU : d ∈ D.below U
    · rw [hwU d hdU]
      exact (hvo ⟨d, hinter d hdU hd⟩).symm
    · simp only [w, dite_eq_right hdU, extendBot_of_mem v hd]
  have hlU : R.IsLawfulBelow U (fun d ↦ w d) := by
    convert hu using 1
    exact funext fun d ↦ hwU d d.2
  have hlV : R.IsLawfulBelow V (fun d ↦ w d) := by
    convert hv using 1
    exact funext fun d ↦ hwV d d.2
  obtain ⟨r, hr, hrw, hrS⟩ := hext w hlU hlV fun d hd ↦ by
    rcases hd with hd | hd
    · exact (congrArg (min · h) (hwU d hd)).trans (hucap ⟨d, hd⟩)
    · exact (congrArg (min · h) (hwV d hd)).trans (hvcap ⟨d, hd⟩)
  refine ⟨r, hr, fun e ↦ ?_, hrS⟩
  have heU : (e : ι) ∈ D.below U := D.below_mono hIU e.2
  rw [hrw _ (.inl heU), hwU _ heU]
  exact hup e

/-- **Lifts at the ambient of a serving cell, across the boundary.**  Under the hypotheses of
`CellScheme.Rows.exists_lift_of_boundary`, if the rows extend from the boundary along `S` at
every positive cap self-visible at the grade of `Y`, they lift capped at the ambient `S` from `I`
to `Y`.  In the one-grade step, `S` is the row of a serving cell and the lifts from `I` to `U` and
from `O` to `V` are lifts of the amalgam: the extension across the other coatom. -/
theorem cappedLiftAt_of_boundary (hIU : I ≤ U) (hOU : O ≤ U) (hOV : O ≤ V) (hUY : U ≤ Y)
    (hVY : V ≤ Y) (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hIU) (hright : R.CappedLift hOV) {S : D.below Y → Label.{u}}
    (hS : R.IsLawfulBelow Y S)
    (hext : ∀ h, IsSelfVisible Y.2 h → ⊥ < h → R.ExtendsFromBoundary U V Y h S) :
    R.CappedLiftAt (hIU.trans hUY) S := fun h hh hhb _ hf _ hfS ↦
  exists_lift_of_boundary hIU hOU hOV hUY hVY hinter hleft hright hh hS (hext h hh hhb) hf hfS

/-- **Lifts at the ambient of a serving cell, across the boundary, at the short caps.**  Under the
hypotheses of `CellScheme.Rows.exists_lift_of_boundary`, if the rows extend from the boundary
along `S` at every positive cap short and self-visible at the grade of `Y`, they lift capped at the
ambient `S` from `I` to `Y` at the caps short at the grade of `Y`
(`CellScheme.Rows.CappedLiftAtShort`).  These are the caps at which the one-grade step uses the
lift at the ambient: the source caps of the owner-local alignment. -/
theorem cappedLiftAtShort_of_boundary (hIU : I ≤ U) (hOU : O ≤ U) (hOV : O ≤ V) (hUY : U ≤ Y)
    (hVY : V ≤ Y) (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hIU) (hright : R.CappedLift hOV) {S : D.below Y → Label.{u}}
    (hS : R.IsLawfulBelow Y S)
    (hext : ∀ h, IsSelfVisible Y.2 h → IsShort Y.2 h → ⊥ < h → R.ExtendsFromBoundary U V Y h S) :
    R.CappedLiftAtShort (hIU.trans hUY) S := fun h hh hhs hhb _ hf _ hfS ↦
  exists_lift_of_boundary hIU hOU hOV hUY hVY hinter hleft hright hh hS (hext h hh hhs hhb) hf hfS

/-! ### Owner-capped lifts at the cap `⊥` -/

/-- **Owner-capped lifts at the cap `⊥`.**  Let `C ⊆ B`, and let `(C, j + 1) ≤ U`, `O ≤ U, V`,
`U, V ≤ (B, j + 1)`, with the cells below both `U` and `V` lying below `O`, and capped lifts from
`(C, j + 1)` to `U` and from `O` to `V`.  If the rows extend from the boundary at the cap `⊥`, they
have owner-capped lifts from `(C, j + 1)` to `(B, j + 1)` at the cap `⊥`: the prescription capped
at the owner label (which may contain the formal top) is lifted across the boundary and then
through the cells off it.  It is the cap `⊥` of the one-grade step
(`CellScheme.Rows.hasOwnerCappedLifts_of_boundary`). -/
theorem hasOwnerCappedLifts_bot_of_boundary (hCB : C ⊆ B)
    (hCU : ((C, j + 1) : Finset α × ℕ) ≤ U) (hOU : O ≤ U) (hOV : O ≤ V)
    (hUY : U ≤ (B, j + 1)) (hVY : V ≤ (B, j + 1))
    (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hCU) (hright : R.CappedLift hOV)
    (hext : R.ExtendsFromBoundary U V (B, j + 1) ⊥ fun _ ↦ ⊥) :
    R.HasOwnerCappedLifts hCB j ⊥ := by
  intro p q hp _ _ o ho _ _
  obtain ⟨r, hr, hrp, -⟩ := exists_lift_of_boundary hCU hOU hOV hUY hVY hinter hleft hright
    (isSelfVisible_bot _) (isLawfulBelow_const_bot _) hext
    (hp.min_const_of_isSelfVisible (hp.isSelfVisible_of_gradedIndex_eq ho)) fun _ ↦ by simp
  exact ⟨r, hr, hrp, fun _ ↦ by simp⟩

/-! ### The one-grade lift -/

/-- **Owner-capped lifts at every cap, from the boundary and the serving cells, at the short
caps.**  Let `C ⊆ B`, with finitely many cells below `(C, j + 1)`, and let `(C, j + 1) ≤ U`,
`O ≤ U, V`, `U, V ≤ (B, j + 1)`, with the cells below both `U` and `V` lying below `O`.  Suppose:

* the boundary lifts: the rows lift capped from `(C, j + 1)` to `U` and from `O` to `V`;
* the rows extend from the boundary at the cap `⊥`;
* some cell has graded index `(B, j + 1)`, and at every cell `u` of graded index `(B, j + 1)` the
  row is lawful below `(B, j + 1)`, short at `j + 1`, never the formal top, and the rows extend
  from the boundary along it at every positive cap short and self-visible at `j + 1`.

Then the rows have owner-capped lifts from `(C, j + 1)` to `(B, j + 1)` at every cap `c`
self-visible at `j + 1`: at `⊥` by `CellScheme.Rows.hasOwnerCappedLifts_bot_of_boundary`, and at
a positive cap by the alignment, the aligned encoding, and the decoding of
`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`.  The extension from the boundary is asked
only at the caps short at `j + 1`, which are the source caps of the owner-local alignment. -/
theorem hasOwnerCappedLifts_of_boundary_short [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    (hCU : ((C, j + 1) : Finset α × ℕ) ≤ U) (hOU : O ≤ U) (hOV : O ≤ V)
    (hUY : U ≤ (B, j + 1)) (hVY : V ≤ (B, j + 1))
    (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hCU) (hright : R.CappedLift hOV)
    (hbot : R.ExtendsFromBoundary U V (B, j + 1) ⊥ fun _ ↦ ⊥)
    (hY : ∃ t, D.gradedIndex t = (B, j + 1))
    (hrow : ∀ u (hu : D.gradedIndex u = (B, j + 1)),
      R.IsLawfulBelow (D.gradedIndex u) (R.row u) ∧ (∀ d, IsShort (j + 1) (R.rowBelow u hu d)) ∧
      (∀ d, R.rowBelow u hu d ≠ ⊤) ∧
      ∀ h, IsSelfVisible (j + 1) h → IsShort (j + 1) h → ⊥ < h →
        R.ExtendsFromBoundary U V (B, j + 1) h (R.rowBelow u hu))
    (c : Label.{u}) (hc : IsSelfVisible (j + 1) c) : R.HasOwnerCappedLifts hCB j c := by
  rcases eq_bot_or_bot_lt c with rfl | hcbot
  · exact hasOwnerCappedLifts_bot_of_boundary hCB hCU hOU hOV hUY hVY hinter hleft hright hbot
  refine hasOwnerCappedLifts_of_rows_short hCB hcbot hc hY fun u hu ↦ ?_
  obtain ⟨hcons, hshort, htop, hext⟩ := hrow u hu
  exact ⟨hcons, hshort, htop, cappedLiftAtShort_of_boundary hCU hOU hOV hUY hVY hinter hleft
    hright (isLawfulBelow_rowBelow hu hcons) hext⟩

/-- **Owner-capped lifts at every cap, from the boundary and the serving cells.**  Let `C ⊆ B`,
with finitely many cells below `(C, j + 1)`, and let `(C, j + 1) ≤ U`, `O ≤ U, V`,
`U, V ≤ (B, j + 1)`, with the cells below both `U` and `V` lying below `O`.  Suppose:

* the boundary lifts: the rows lift capped from `(C, j + 1)` to `U` and from `O` to `V`;
* the rows extend from the boundary at the cap `⊥`;
* some cell has graded index `(B, j + 1)`, and at every cell `u` of graded index `(B, j + 1)` the
  row is lawful below `(B, j + 1)`, short at `j + 1`, never the formal top, and the rows extend
  from the boundary along it at every positive cap self-visible at `j + 1`.

Then the rows have owner-capped lifts from `(C, j + 1)` to `(B, j + 1)` at every cap `c`
self-visible at `j + 1`: the case of `CellScheme.Rows.hasOwnerCappedLifts_of_boundary_short` with
the extension from the boundary at every positive cap. -/
theorem hasOwnerCappedLifts_of_boundary [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    (hCU : ((C, j + 1) : Finset α × ℕ) ≤ U) (hOU : O ≤ U) (hOV : O ≤ V)
    (hUY : U ≤ (B, j + 1)) (hVY : V ≤ (B, j + 1))
    (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hCU) (hright : R.CappedLift hOV)
    (hbot : R.ExtendsFromBoundary U V (B, j + 1) ⊥ fun _ ↦ ⊥)
    (hY : ∃ t, D.gradedIndex t = (B, j + 1))
    (hrow : ∀ u (hu : D.gradedIndex u = (B, j + 1)),
      R.IsLawfulBelow (D.gradedIndex u) (R.row u) ∧ (∀ d, IsShort (j + 1) (R.rowBelow u hu d)) ∧
      (∀ d, R.rowBelow u hu d ≠ ⊤) ∧
      ∀ h, IsSelfVisible (j + 1) h → ⊥ < h → R.ExtendsFromBoundary U V (B, j + 1) h
        (R.rowBelow u hu))
    (c : Label.{u}) (hc : IsSelfVisible (j + 1) c) : R.HasOwnerCappedLifts hCB j c :=
  hasOwnerCappedLifts_of_boundary_short hCB hCU hOU hOV hUY hVY hinter hleft hright hbot hY
    (fun u hu ↦
      let ⟨hcons, hshort, htop, hext⟩ := hrow u hu
      ⟨hcons, hshort, htop, fun h hh _ hhb ↦ hext h hh hhb⟩) c hc

/-- **The one-grade lift from the boundary and the serving cells, at the short caps.**  Under the
hypotheses of `CellScheme.Rows.hasOwnerCappedLifts_of_boundary_short`, together with some cell of
graded index `(C, j + 1)` and the lift at the lower grade (the capped lift from `(C, j)` to
`(B, j)`), the rows lift capped from `(C, j + 1)` to `(B, j + 1)`
(`CellScheme.Rows.cappedLift_of_ownerCappedLift`).  The extension from the boundary along the row
of a serving cell is asked only at the positive caps short and self-visible at `j + 1`, which are
the source caps of the owner-local alignment. -/
theorem cappedLift_of_boundary_short [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    (hX : ∃ c, D.gradedIndex c = (C, j + 1))
    (hlift : R.CappedLift (X := (C, j)) (Y := (B, j)) ⟨hCB, le_rfl⟩)
    (hCU : ((C, j + 1) : Finset α × ℕ) ≤ U) (hOU : O ≤ U) (hOV : O ≤ V)
    (hUY : U ≤ (B, j + 1)) (hVY : V ≤ (B, j + 1))
    (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hCU) (hright : R.CappedLift hOV)
    (hbot : R.ExtendsFromBoundary U V (B, j + 1) ⊥ fun _ ↦ ⊥)
    (hY : ∃ t, D.gradedIndex t = (B, j + 1))
    (hrow : ∀ u (hu : D.gradedIndex u = (B, j + 1)),
      R.IsLawfulBelow (D.gradedIndex u) (R.row u) ∧ (∀ d, IsShort (j + 1) (R.rowBelow u hu d)) ∧
      (∀ d, R.rowBelow u hu d ≠ ⊤) ∧
      ∀ h, IsSelfVisible (j + 1) h → IsShort (j + 1) h → ⊥ < h →
        R.ExtendsFromBoundary U V (B, j + 1) h (R.rowBelow u hu)) :
    R.CappedLift (X := (C, j + 1)) (Y := (B, j + 1)) ⟨hCB, le_rfl⟩ :=
  cappedLift_of_ownerCappedLift hCB hX hlift fun c hc ↦
    hasOwnerCappedLifts_of_boundary_short hCB hCU hOU hOV hUY hVY hinter hleft hright hbot hY hrow
      c hc

/-- **The one-grade lift with one boundary triple at the cap `⊥` and another at the positive
caps.**  Let `C ⊆ B`, with finitely many cells below `(C, j + 1)`, some cell of graded index
`(C, j + 1)`, and the lift at the lower grade, from `(C, j)` to `(B, j)`.  Suppose:

* at the cap `⊥`: pairs `(C, j + 1) ≤ U₀`, `O₀ ≤ U₀, V₀`, `U₀, V₀ ≤ (B, j + 1)`, the cells below
  both `U₀` and `V₀` lying below `O₀`, capped lifts from `(C, j + 1)` to `U₀` and from `O₀` to
  `V₀`, and the extension from the boundary of `U₀` and `V₀` at `⊥`;
* at the positive caps: pairs `U`, `V`, `O` with the same properties, some cell of graded index
  `(B, j + 1)`, and at every such cell a row lawful below `(B, j + 1)`, short at `j + 1`, never the
  formal top, along which the rows extend from the boundary of `U` and `V` at every positive cap
  short and self-visible at `j + 1`.

Then the rows lift capped from `(C, j + 1)` to `(B, j + 1)`
(`CellScheme.Rows.cappedLift_of_ownerCappedLift`): at `⊥` by
`CellScheme.Rows.hasOwnerCappedLifts_bot_of_boundary` with the first triple, at a positive cap by
`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short` and
`CellScheme.Rows.cappedLiftAtShort_of_boundary` with the second.  With both triples equal it is
`CellScheme.Rows.cappedLift_of_boundary_short`. -/
theorem cappedLift_of_boundaries_short [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    (hX : ∃ c, D.gradedIndex c = (C, j + 1))
    (hlift : R.CappedLift (X := (C, j)) (Y := (B, j)) ⟨hCB, le_rfl⟩)
    (hCU₀ : ((C, j + 1) : Finset α × ℕ) ≤ U₀) (hOU₀ : O₀ ≤ U₀) (hOV₀ : O₀ ≤ V₀)
    (hUY₀ : U₀ ≤ (B, j + 1)) (hVY₀ : V₀ ≤ (B, j + 1))
    (hinter₀ : ∀ d ∈ D.below U₀, d ∈ D.below V₀ → d ∈ D.below O₀)
    (hleft₀ : R.CappedLift hCU₀) (hright₀ : R.CappedLift hOV₀)
    (hbot : R.ExtendsFromBoundary U₀ V₀ (B, j + 1) ⊥ fun _ ↦ ⊥)
    (hCU : ((C, j + 1) : Finset α × ℕ) ≤ U) (hOU : O ≤ U) (hOV : O ≤ V)
    (hUY : U ≤ (B, j + 1)) (hVY : V ≤ (B, j + 1))
    (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hCU) (hright : R.CappedLift hOV)
    (hY : ∃ t, D.gradedIndex t = (B, j + 1))
    (hrow : ∀ u (hu : D.gradedIndex u = (B, j + 1)),
      R.IsLawfulBelow (D.gradedIndex u) (R.row u) ∧ (∀ d, IsShort (j + 1) (R.rowBelow u hu d)) ∧
      (∀ d, R.rowBelow u hu d ≠ ⊤) ∧
      ∀ h, IsSelfVisible (j + 1) h → IsShort (j + 1) h → ⊥ < h →
        R.ExtendsFromBoundary U V (B, j + 1) h (R.rowBelow u hu)) :
    R.CappedLift (X := (C, j + 1)) (Y := (B, j + 1)) ⟨hCB, le_rfl⟩ := by
  refine cappedLift_of_ownerCappedLift hCB hX hlift fun c hc ↦ ?_
  rcases eq_bot_or_bot_lt c with rfl | hcbot
  · exact hasOwnerCappedLifts_bot_of_boundary hCB hCU₀ hOU₀ hOV₀ hUY₀ hVY₀ hinter₀ hleft₀
      hright₀ hbot
  refine hasOwnerCappedLifts_of_rows_short hCB hcbot hc hY fun u hu ↦ ?_
  obtain ⟨hcons, hshort, htop, hext⟩ := hrow u hu
  exact ⟨hcons, hshort, htop, cappedLiftAtShort_of_boundary hCU hOU hOV hUY hVY hinter hleft
    hright (isLawfulBelow_rowBelow hu hcons) hext⟩

/-- **The one-grade lift from the boundary and the serving cells.**  Under the hypotheses of
`CellScheme.Rows.hasOwnerCappedLifts_of_boundary`, together with some cell of graded index
`(C, j + 1)` and the lift at the lower grade (the capped lift from `(C, j)` to `(B, j)`), the rows
lift capped from `(C, j + 1)` to `(B, j + 1)` (`CellScheme.Rows.cappedLift_of_ownerCappedLift`):
the case of `CellScheme.Rows.cappedLift_of_boundary_short` with the extension from the boundary at
every positive cap.  In the recursion on the grade, `U` and `V` are the coatoms at grade `j + 1`,
`O` their common face, the boundary lifts are lifts of the amalgam, and the remaining hypotheses
are properties of the new rows of full scope. -/
theorem cappedLift_of_boundary [Finite (D.below (C, j + 1))] (hCB : C ⊆ B)
    (hX : ∃ c, D.gradedIndex c = (C, j + 1))
    (hlift : R.CappedLift (X := (C, j)) (Y := (B, j)) ⟨hCB, le_rfl⟩)
    (hCU : ((C, j + 1) : Finset α × ℕ) ≤ U) (hOU : O ≤ U) (hOV : O ≤ V)
    (hUY : U ≤ (B, j + 1)) (hVY : V ≤ (B, j + 1))
    (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hCU) (hright : R.CappedLift hOV)
    (hbot : R.ExtendsFromBoundary U V (B, j + 1) ⊥ fun _ ↦ ⊥)
    (hY : ∃ t, D.gradedIndex t = (B, j + 1))
    (hrow : ∀ u (hu : D.gradedIndex u = (B, j + 1)),
      R.IsLawfulBelow (D.gradedIndex u) (R.row u) ∧ (∀ d, IsShort (j + 1) (R.rowBelow u hu d)) ∧
      (∀ d, R.rowBelow u hu d ≠ ⊤) ∧
      ∀ h, IsSelfVisible (j + 1) h → ⊥ < h → R.ExtendsFromBoundary U V (B, j + 1) h
        (R.rowBelow u hu)) :
    R.CappedLift (X := (C, j + 1)) (Y := (B, j + 1)) ⟨hCB, le_rfl⟩ :=
  cappedLift_of_boundary_short hCB hX hlift hCU hOU hOV hUY hVY hinter hleft hright hbot hY
    fun u hu ↦
      let ⟨hcons, hshort, htop, hext⟩ := hrow u hu
      ⟨hcons, hshort, htop, fun h hh _ hhb ↦ hext h hh hhb⟩

end VaughtConjecture.CellScheme.Rows

end

-- VaughtConjecture.Extension.FieldLayer
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.OrbitCode
-- import VaughtConjecture.Extension.OwnerCappedLift

/-!
# The canonical field layer

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.5 (the two small arities: one layer of cells of full
scope over the amalgam, with the cap preserved on every auxiliary cell); semantic contract,
item 3.

Let `S` be a scheme on `n` points none of whose cells lies above `(univ, k)`.  The **field layer**
of `S` at grade `k` appends to `S` one cell of scope `univ` and grade `k` for each entry of a
finite catalogue of labellings of the cells of `S`; the row of a new cell reads its catalogue entry
on the old cells and, on the new cells, an agreement height of two catalogue entries.  This file
builds the **canonical field layer** (`Scheme.fieldLayer`), whose catalogue consists of
orbit-canonical labellings, and proves its laws and the extensions through the new cells.  The old
cells may have any grade: those of grade above `k` (not below `(univ, k)`) are kept and not read
by the new rows, and those of grade below `k` are read through the orbit code.  When no old cell
has a grade below `k`, the extensions from the boundary asked by the one-grade lift
(`CellScheme.Rows.cappedLift_of_boundary`) are proved here; with old cells of lower grades, only
the extension through the new cells is proved here, at caps short at `k`, and the extension from
the boundary, for the short-cap form `CellScheme.Rows.cappedLift_of_boundary_short`, is assembled
where the boundary is known (at arity one, in `VaughtConjecture.Extension.SmallArityOne`).  Off
the full grade, `S` is a source prefix of its field layer (`Scheme.isSourcePrefix_fieldLayer`).
The scalar part is in `VaughtConjecture.Extension.CanonicalCode` and
`VaughtConjecture.Extension.OrbitCode`.

**Appending cells of full scope** (`Scheme.appendFullCells S k M r h`, an `abbrev`, for the reason
recorded at `Scheme.appendFullCell`): the cells of `S` along `Fin.castAdd`, then `M` cells of scope
`univ` and grade `k` along `Fin.natAdd`, the `i`-th with row `r i`.  The old cells form a lower
embedding along which the rows pull back to those of `S`; below a pair not above `(univ, k)`
lawfulness is lawfulness in `S`; a labelling is lawful when it is lawful on the old cells and its
locality and availability hold at the new cells; consistency, well-formedness and coding pass to
the appended scheme.

**The canonical field layer** (`Scheme.fieldLayer S k hS`).  The **canonical catalogue**
(`Scheme.catalogue S k`) is the set of lawful labellings of the cells of `S` that are bottom at the
cells of grade above `k` and fixed by the orbit code (`Label.orbitCode`); they take values in the
code grid with block bound `2 N` for `N` cells, so it is finite.  The **splice at `k`** of a
labelling `p` with bottom (`CellScheme.splice`: `p` at the cells of grade at most `k`, bottom
above) is lawful when `p` is lawful below `(univ, k)` (`Scheme.isLawful_splice_bot`), and its orbit
code is an entry (`Scheme.orbitCode_splice_bot_mem_catalogue`).  The row of the new cell of an
entry `a` is its **field row** (`Scheme.fieldRow`): `a` on the old cells, the agreement height of
`a` and `b` in the grid with block bound `2 N + 2` at the cell of `b`, and the ceiling
`ω * (2 N + 2) + k` of the grid at its own cell.

* The field row of every entry is a lawful section of the layer (`Scheme.isLawful_fieldRow`): on
  the old cells it is the entry; at a new cell its locality is the identity capped at the agreement
  height, by the ultrametric inequality; availability holds at its own cell.  So the layer is
  consistent (`Scheme.isConsistent_fieldLayer`); it is well formed, coded, and its new rows are
  short at `k` and never the formal top.
* **Extension at the cap `⊥`** (`Scheme.exists_isLawfulBelow_fieldLayer`,
  `Scheme.exists_isLawful_fieldLayer`): every labelling lawful below `(univ, k)` extends to one
  lawful below `(univ, k)` in the layer, by the field row of the orbit code of its splice, read
  by the orbit decoder at the least grid point, which reads the old cells literally because the
  natural strip is kept; a lawful section of `S` extends to a lawful section of the layer.
* **Extension at a positive cap** (`Scheme.exists_extension_fieldLayer`): a labelling lawful below
  `(univ, k)` that agrees with an entry `a` capped at `h` (self-visible at `k`, `⊥ < h`) on the
  cells of grade at most `k` extends, unchanged there, to a labelling lawful below `(univ, k)` in
  the layer that agrees with the field row of `a` capped at `h` at every cell below `(univ, k)`.
  The extension is the field row of the orbit code `b` of the splice, read by its orbit decoder
  at `h`: relative room gives the agreement of `b` with `a` capped at `h`, the agreement heights
  follow, and the field row of `a` is the lawful companion of the positive-cap transport
  (`CellScheme.Rows.IsLawfulBelow.map_of_min_eq`).  It holds when `h` is **short** at `k` (relative
  room of the orbit code), or at every positive cap when no old cell has a grade below `k` (the
  orbit code is then the canonical code, with relative room at every cap).
* **Extension from the boundary** (`Scheme.extendsFromBoundary_bot_fieldLayer`,
  `Scheme.extendsFromBoundary_fieldLayer`): for pairs `U`, `V` below one of which lies every old
  cell of grade at most `k`, a labelling lawful below `U` and `V` is lawful below `(univ, k)` on
  the old cells (`Scheme.isLawfulBelow_castAdd_of_boundary`), and the two extensions above give the
  extension from the boundary at the cap `⊥`, and at every positive cap along every new row when no
  old cell has a grade below `k`.
* **Extension from the boundary from a fill below the layer**
  (`Scheme.extendsFromBoundary_fieldLayer_of_fill`): at a cap self-visible and short at `k`, if
  every boundary labelling agreeing capped with a catalogue entry is, on the boundary, some
  labelling lawful below `(univ, k)` agreeing capped with that entry, then the field layer extends
  from the boundary along every new row; old cells of lower grade are allowed.

## Placement

Checkpoint 2.5 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

The completion of [Kni26, Definition 4.3.14] has the same shape (cells of full scope indexed by
patterns of the cells below, rows between them given by meet heights); its catalogue of efficient
stacks is not the canonical catalogue here.  Witnesses are [Kni26, Definition 2.3.9], lawful
sections [Kni26, Definition 2.5.4], and bountifulness [Kni26, Definition 2.5.14].
-/

universe u

/-! ### Appending cells of full scope -/

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} (S : Scheme.{u} n) (k M : ℕ)

/-- The cell scheme of `S` with `M` more cells, last, of scope `univ` and grade `k`. -/
def appendFullCellsScheme : CellScheme (Fin (S.card + M)) (Fin n) where
  ground := S.toCellScheme.ground
  faces := S.toCellScheme.faces
  scope := Fin.append S.toCellScheme.scope fun _ ↦ univ
  grade := Fin.append S.toCellScheme.grade fun _ ↦ k

/-- An old cell keeps its scope. -/
@[simp] theorem appendFullCellsScheme_scope_castAdd (d : Fin S.card) :
    (S.appendFullCellsScheme k M).scope (Fin.castAdd M d) = S.toCellScheme.scope d :=
  Fin.append_left (u := S.toCellScheme.scope) (v := fun _ ↦ univ) d

/-- A new cell has full scope. -/
@[simp] theorem appendFullCellsScheme_scope_natAdd (i : Fin M) :
    (S.appendFullCellsScheme k M).scope (Fin.natAdd S.card i) = univ :=
  Fin.append_right (u := S.toCellScheme.scope) (v := fun _ ↦ univ) i

/-- An old cell keeps its grade. -/
@[simp] theorem appendFullCellsScheme_grade_castAdd (d : Fin S.card) :
    (S.appendFullCellsScheme k M).grade (Fin.castAdd M d) = S.toCellScheme.grade d :=
  Fin.append_left (u := S.toCellScheme.grade) (v := fun _ ↦ k) d

/-- A new cell has grade `k`. -/
@[simp] theorem appendFullCellsScheme_grade_natAdd (i : Fin M) :
    (S.appendFullCellsScheme k M).grade (Fin.natAdd S.card i) = k :=
  Fin.append_right (u := S.toCellScheme.grade) (v := fun _ ↦ k) i

/-- An old cell keeps its graded index. -/
@[simp] theorem appendFullCellsScheme_gradedIndex_castAdd (d : Fin S.card) :
    (S.appendFullCellsScheme k M).gradedIndex (Fin.castAdd M d) = S.toCellScheme.gradedIndex d := by
  simp [CellScheme.gradedIndex]

/-- A new cell has graded index `(univ, k)`. -/
@[simp] theorem appendFullCellsScheme_gradedIndex_natAdd (i : Fin M) :
    (S.appendFullCellsScheme k M).gradedIndex (Fin.natAdd S.card i) = (univ, k) := by
  simp [CellScheme.gradedIndex]

variable {S k M}

/-- The graded index of a cell of index below the number of old cells, read in `S`. -/
theorem appendFullCellsScheme_gradedIndex_of_lt {s : Fin (S.card + M)} (hs : (s : ℕ) < S.card) :
    (S.appendFullCellsScheme k M).gradedIndex s = S.toCellScheme.gradedIndex ⟨s, hs⟩ :=
  appendFullCellsScheme_gradedIndex_castAdd S k M ⟨s, hs⟩

/-- Below a pair that is not above `(univ, k)`, every cell is old. -/
theorem lt_card_of_mem_below {X : Finset (Fin n) × ℕ} (hX : ¬ ((univ : Finset (Fin n)), k) ≤ X)
    {d : Fin (S.card + M)} (hd : d ∈ (S.appendFullCellsScheme k M).below X) :
    (d : ℕ) < S.card := by
  by_contra hlt
  have hd' : d = Fin.natAdd S.card ⟨d - S.card, by omega⟩ := Fin.ext (by simp; omega)
  rw [hd', CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd] at hd
  exact hX hd

/-- No new cell lies below an old cell, when no cell of `S` lies above `(univ, k)`. -/
theorem not_le_gradedIndex_of_lt
    (h : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d)
    {s : Fin (S.card + M)} (hs : (s : ℕ) < S.card) :
    ¬ ((univ : Finset (Fin n)), k) ≤ (S.appendFullCellsScheme k M).gradedIndex s := by
  rw [appendFullCellsScheme_gradedIndex_of_lt hs]
  exact h _

/-- The cells below an old cell are old, and lie below it in `S`. -/
theorem mem_below_of_lt
    (h : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d)
    {s : Fin (S.card + M)} (hs : (s : ℕ) < S.card)
    (t : (S.appendFullCellsScheme k M).below ((S.appendFullCellsScheme k M).gradedIndex s)) :
    (⟨t.1, lt_card_of_mem_below (not_le_gradedIndex_of_lt h hs) t.2⟩ : Fin S.card) ∈
      S.toCellScheme.below (S.toCellScheme.gradedIndex ⟨s, hs⟩) := by
  rw [CellScheme.mem_below, ← appendFullCellsScheme_gradedIndex_of_lt (M := M) (k := k),
    ← appendFullCellsScheme_gradedIndex_of_lt hs]
  exact t.2

variable (S k M) in
/-- **Appending cells of full scope**: the scheme with the cells of `S`, in their order, followed
by `M` cells of scope `univ` and grade `k`, the `i`-th with row `r i` (a labelling of all cells,
read on those below `(univ, k)`).  The hypothesis says that no cell of `S` lies above `(univ, k)`,
so that the old rows, which are those of `S`, see only old cells.

It is an `abbrev`, not a `def`, for the reason recorded at `Scheme.appendFullCell`: its number of
cells must unfold reducibly to `S.card + M`, so that `Fin.castAdd` and `Fin.natAdd` apply to its
cells in rewriting and in `simp`. -/
abbrev appendFullCells (r : Fin M → Fin (S.card + M) → Label.{u})
    (h : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n where
  card := S.card + M
  toCellScheme := S.appendFullCellsScheme k M
  rows := ⟨fun s t ↦ if hs : (s : ℕ) < S.card then
      S.rows.row ⟨s, hs⟩ ⟨⟨t.1, lt_card_of_mem_below (not_le_gradedIndex_of_lt h hs) t.2⟩,
        mem_below_of_lt h hs t⟩
    else r ⟨s - S.card, by omega⟩ t.1⟩

variable {r : Fin M → Fin (S.card + M) → Label.{u}}
  {h : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- The row of the new cell `i` is `r i`. -/
theorem appendFullCells_row_natAdd (i : Fin M)
    (t : (S.appendFullCellsScheme k M).below
      ((S.appendFullCellsScheme k M).gradedIndex (Fin.natAdd S.card i))) :
    (S.appendFullCells k M r h).rows.row (Fin.natAdd S.card i) t = r i t.1 := by
  refine (dite_eq_right (by simp)).trans (congrArg (r · t.1) (Fin.ext ?_))
  simp

/-- The row of the new cell `i` is `r i`, as a function. -/
theorem appendFullCells_row_natAdd_eq (i : Fin M) :
    (S.appendFullCells k M r h).rows.row (Fin.natAdd S.card i) = fun t ↦ r i t.1 :=
  funext (appendFullCells_row_natAdd i)

/-- The row of an old cell after appending cells is its row before. -/
theorem appendFullCells_row_castAdd {n k M' : ℕ} {S : Scheme.{u} n}
    {r' : Fin M' → Fin (S.card + M') → Label.{u}}
    {h : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d} (s : Fin S.card)
    (t : (S.appendFullCells k M' r' h).toCellScheme.below
      ((S.appendFullCells k M' r' h).toCellScheme.gradedIndex (Fin.castAdd M' s))) :
    (S.appendFullCells k M' r' h).rows.row (Fin.castAdd M' s) t =
      S.rows.row s ⟨⟨t.1, Scheme.lt_card_of_mem_below
        (Scheme.not_le_gradedIndex_of_lt h s.isLt) t.2⟩, Scheme.mem_below_of_lt h s.isLt t⟩ :=
  dite_eq_left s.isLt

/-- **Old cells are read after appending cells of full scope as before**, at every grade. -/
theorem rowAt_appendFullCells_castAdd {n k M' : ℕ} {S : Scheme.{u} n}
    {r' : Fin M' → Fin (S.card + M') → Label.{u}}
    {h : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d} (a d : Fin S.card) :
    (S.appendFullCells k M' r' h).rowAt (Fin.castAdd M' a) (Fin.castAdd M' d) = S.rowAt a d := by
  have hiff : Fin.castAdd M' d ∈ (S.appendFullCells k M' r' h).toCellScheme.below
      ((S.appendFullCells k M' r' h).toCellScheme.gradedIndex (Fin.castAdd M' a)) ↔
      d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex a) := by
    rw [CellScheme.mem_below, CellScheme.mem_below, appendFullCellsScheme_gradedIndex_castAdd,
      appendFullCellsScheme_gradedIndex_castAdd]
  by_cases hd : d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex a)
  · rw [rowAt_of_mem (hiff.mpr hd), rowAt_of_mem hd, appendFullCells_row_castAdd]
    exact S.rows.row_congr rfl rfl
  · rw [rowAt_of_notMem (mt hiff.mp hd), rowAt_of_notMem hd]

/-- **Old cells are read after appending one cell of full scope as before**, at every grade. -/
theorem rowAt_appendFullCell_castSucc {n j : ℕ} {S : Scheme.{u} n}
    {r : Fin (S.card + 1) → Label.{u}}
    {h : ∀ d, ¬ ((univ : Finset (Fin n)), j) ≤ S.toCellScheme.gradedIndex d} (a d : Fin S.card) :
    (S.appendFullCell j r h).rowAt a.castSucc d.castSucc = S.rowAt a d := by
  have hiff : d.castSucc ∈ (S.appendFullCell j r h).toCellScheme.below
      ((S.appendFullCell j r h).toCellScheme.gradedIndex a.castSucc) ↔
      d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex a) := by
    rw [CellScheme.mem_below, CellScheme.mem_below, appendFullCell_toCellScheme,
      appendFullCellScheme_gradedIndex_castSucc, appendFullCellScheme_gradedIndex_castSucc]
  by_cases hd : d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex a)
  · rw [rowAt_of_mem (hiff.mpr hd), rowAt_of_mem hd]
    exact congrArg (fun R : S.toCellScheme.Rows ↦ R.row a ⟨d, hd⟩)
      (comap_rows_castSucc (S := S) (j := j) (r := r) (h := h))
  · rw [rowAt_of_notMem (mt hiff.mp hd), rowAt_of_notMem hd]

variable (k M r h) in
/-- **The old cells form a lower embedding** along `Fin.castAdd`. -/
theorem isLowerEmbedding_castAdd :
    S.toCellScheme.IsLowerEmbedding (S.appendFullCells k M r h).toCellScheme (Fin.castAdd M) where
  injective := Fin.castAdd_injective _ _
  grade_eq d := appendFullCellsScheme_grade_castAdd S k M d
  le_iff s t := by simp only [appendFullCellsScheme_gradedIndex_castAdd]
  mem_range t d hd := ⟨⟨d, lt_card_of_mem_below
    (by rw [appendFullCellsScheme_gradedIndex_castAdd]; exact h t) hd⟩, rfl⟩

/-- **The rows pull back to those of `S`** along the old cells. -/
theorem comap_rows_castAdd :
    (S.appendFullCells k M r h).rows.comap (isLowerEmbedding_castAdd k M r h) = S.rows := by
  ext s t
  rw [CellScheme.Rows.comap_row]
  exact (dite_eq_left s.2).trans (S.rows.row_congr rfl rfl)

/-- The old cells below a pair that is not above `(univ, k)` are all its cells. -/
theorem image_castAdd_below {X : Finset (Fin n) × ℕ} (hX : ¬ ((univ : Finset (Fin n)), k) ≤ X) :
    Fin.castAdd M '' S.toCellScheme.below X = (S.appendFullCells k M r h).toCellScheme.below X := by
  ext d
  constructor
  · rintro ⟨d, hd, rfl⟩
    rwa [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_castAdd]
  · intro hd
    refine ⟨⟨d, lt_card_of_mem_below hX hd⟩, ?_, rfl⟩
    rw [CellScheme.mem_below, ← appendFullCellsScheme_gradedIndex_of_lt]
    exact hd

/-- **Lawfulness below a pair that is not above `(univ, k)`** is lawfulness in `S`. -/
theorem isLawfulBelow_appendFullCells_iff {X : Finset (Fin n) × ℕ}
    (hX : ¬ ((univ : Finset (Fin n)), k) ≤ X) {v : Fin (S.card + M) → Label.{u}} :
    (S.appendFullCells k M r h).rows.IsLawfulBelow X (fun d ↦ v d) ↔
      S.rows.IsLawfulBelow X (fun d ↦ v (Fin.castAdd M d)) := by
  have := CellScheme.Rows.isLawfulBelow_comap_iff (R := (S.appendFullCells k M r h).rows)
    (isLowerEmbedding_castAdd k M r h) (image_castAdd_below hX) (r := fun d ↦ v d)
  rw [comap_rows_castAdd] at this
  exact this.symm

/-- **Capped lifts below a pair that is not above `(univ, k)`** are those of `S`: `S` is a source
prefix at such a pair, the cells below it being old. -/
theorem cappedLift_appendFullCells_iff {X Y : Finset (Fin n) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin n)), k) ≤ Y) :
    (S.appendFullCells k M r h).rows.CappedLift hXY ↔ S.rows.CappedLift hXY := by
  have hP : S.toCellScheme.IsSourcePrefix (S.appendFullCells k M r h).toCellScheme
      (Fin.castAdd _) Y :=
    ⟨isLowerEmbedding_castAdd k M r h, appendFullCellsScheme_scope_castAdd S k _,
      fun d hd ↦ ⟨⟨d, lt_card_of_mem_below hY hd⟩, rfl⟩⟩
  rw [← hP.cappedLift_iff hXY le_rfl, comap_rows_castAdd]

/-- **Lawful labellings after appending cells.**  A labelling `v` is lawful when it is lawful on
the old cells, its values at the new cells are self-visible at `k`, the row of every new cell
transforms to `v` capped at its value, and every cell of grade `k` has a value at most that of
some new cell. -/
theorem isLawful_appendFullCells {v : Fin (S.card + M) → Label.{u}}
    (hv : S.rows.IsLawful (v ∘ Fin.castAdd M))
    (hvis : ∀ i, IsSelfVisible k (v (Fin.natAdd S.card i)))
    (hloc : ∀ i, TransformsTo (fun t : (S.appendFullCellsScheme k M).below
        ((S.appendFullCellsScheme k M).gradedIndex (Fin.natAdd S.card i)) ↦
          (S.appendFullCellsScheme k M).grade t) (fun t ↦ r i t.1)
        fun t ↦ min (v t) (v (Fin.natAdd S.card i)))
    (havail : ∀ s, (S.appendFullCellsScheme k M).grade s = k →
      ∃ i, v s ≤ v (Fin.natAdd S.card i)) :
    (S.appendFullCells k M r h).rows.IsLawful v where
  orderly d := by
    induction d using Fin.addCases with
    | left d => rw [appendFullCellsScheme_grade_castAdd]; exact hv.orderly d
    | right i => rw [appendFullCellsScheme_grade_natAdd]; exact hvis i
  locality s := by
    induction s using Fin.addCases with
    | right i =>
      rw [appendFullCells_row_natAdd_eq]
      exact hloc i
    | left s =>
      have hX : ¬ ((univ : Finset (Fin n)), k) ≤
          (S.appendFullCellsScheme k M).gradedIndex (Fin.castAdd M s) := by
        rw [appendFullCellsScheme_gradedIndex_castAdd]
        exact h s
      have hb := (isLawfulBelow_appendFullCells_iff (r := r) (h := h) hX).mpr (hv.isLawfulBelow _)
      exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp hb).2.1 _
        (CellScheme.mem_below_gradedIndex _ _)
  availability s t hst hg := by
    induction t using Fin.addCases with
    | right i =>
      obtain ⟨j, hj⟩ := havail s (hg.trans (appendFullCellsScheme_grade_natAdd S k M i))
      exact ⟨Fin.natAdd S.card j, by simp, hj⟩
    | left t =>
      induction s using Fin.addCases with
      | right i =>
        refine absurd ?_ (h t)
        simp only [appendFullCellsScheme_scope_natAdd, appendFullCellsScheme_scope_castAdd,
          appendFullCellsScheme_grade_natAdd, appendFullCellsScheme_grade_castAdd] at hst hg
        exact ⟨hst, hg.le⟩
      | left s =>
        simp only [appendFullCellsScheme_scope_castAdd,
          appendFullCellsScheme_grade_castAdd] at hst hg
        obtain ⟨u, hu, hle⟩ := hv.availability s t hst hg
        exact ⟨Fin.castAdd M u, by simpa using hu, hle⟩

/-- **Consistency after appending cells**: the old rows are those of `S`, and the new rows are
lawful. -/
theorem isConsistent_appendFullCells (hS : S.rows.IsConsistent)
    (hr : ∀ i, (S.appendFullCells k M r h).rows.IsLawful (r i)) :
    (S.appendFullCells k M r h).rows.IsConsistent := by
  intro s
  induction s using Fin.addCases with
  | right i =>
    rw [appendFullCells_row_natAdd_eq]
    exact (hr i).isLawfulBelow _
  | left s =>
    have hφ := isLowerEmbedding_castAdd k M r h
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [comap_rows_castAdd]
    convert hS s using 1
    funext t
    exact congrArg (fun R : S.toCellScheme.Rows ↦ R.row s t) comap_rows_castAdd

/-- **Appending cells keeps well-formedness** when `(univ, k)` is a graded face. -/
theorem isWellFormed_appendFullCells (hS : S.IsWellFormed) (hk : 0 < k) (hkn : k ≤ n) :
    (S.appendFullCells k M r h).IsWellFormed where
  ground_eq := hS.ground_eq
  isWellFormed := by
    refine ⟨inferInstance, hS.isWellFormed.isPlan, fun d ↦ ?_⟩
    induction d using Fin.addCases with
    | right i =>
      rw [appendFullCellsScheme_gradedIndex_natAdd]
      exact ⟨hS.univ_mem_faces, hk, by simpa using hkn⟩
    | left d =>
      rw [appendFullCellsScheme_gradedIndex_castAdd]
      exact hS.isWellFormed.gradedIndex_mem d

/-- **Appending cells keeps coding** when the new rows are coded. -/
theorem isCoded_appendFullCells (hS : S.IsCoded)
    (hr : ∀ i d, r i d < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})) :
    (S.appendFullCells k M r h).IsCoded := by
  intro s t
  induction s using Fin.addCases with
  | right i => exact (appendFullCells_row_natAdd i t).trans_lt (hr i _)
  | left s => exact (dite_eq_left s.2).trans_lt (hS _ _)

end VaughtConjecture.Scheme

/-! ### The canonical field layer -/

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} (S : Scheme.{u} n) (k : ℕ)

/-- The grid of the field layer at grade `k`: block bound `2 N + 2` for `N` old cells. -/
noncomputable abbrev fieldGrid : Finset Label.{u} := grid k (2 * S.card + 2)

open Classical in
/-- The **canonical catalogue** at grade `k`: the lawful labellings of the cells of `S` that are
bottom at the cells of grade above `k` and orbit-canonical, fixed by the orbit code.  They take
values in the code grid with block bound `2 N`. -/
noncomputable def catalogue : Finset (Fin S.card → Label.{u}) :=
  {a ∈ Fintype.piFinset fun _ ↦ codeGrid k (2 * S.card) | S.rows.IsLawful a ∧
    (∀ d, k < S.toCellScheme.grade d → a d = ⊥) ∧ orbitCode k a = a}

variable {S k}

/-- Membership in the canonical catalogue: lawful, bottom above `k`, and orbit-canonical. -/
theorem mem_catalogue {a : Fin S.card → Label.{u}} :
    a ∈ S.catalogue k ↔ S.rows.IsLawful a ∧ (∀ d, k < S.toCellScheme.grade d → a d = ⊥) ∧
      orbitCode k a = a := by
  simp only [catalogue, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun d ↦ ?_, h⟩⟩
  rw [← congrFun h.2.2 d]
  exact orbitMap_mem_codeGrid (by simp) _

/-- A catalogue entry takes its values in the code grid with block bound `2 N`. -/
theorem mem_codeGrid_of_mem_catalogue {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue k)
    (d : Fin S.card) : a d ∈ codeGrid k (2 * S.card) := by
  simp only [catalogue, Finset.mem_filter, Fintype.mem_piFinset] at ha
  exact ha.1 d

variable (S k) in
/-- The catalogue entry of the new cell `i`. -/
noncomputable def catalogueEntry (i : Fin (S.catalogue k).card) : Fin S.card → Label.{u} :=
  ((S.catalogue k).equivFin.symm i).1

/-- A catalogue entry lies in the catalogue. -/
theorem catalogueEntry_mem (i : Fin (S.catalogue k).card) :
    S.catalogueEntry k i ∈ S.catalogue k :=
  ((S.catalogue k).equivFin.symm i).2

/-- Every member of the catalogue is the entry of some new cell. -/
theorem exists_catalogueEntry_eq {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue k) :
    ∃ i, S.catalogueEntry k i = a :=
  ⟨(S.catalogue k).equivFin ⟨a, ha⟩, by simp [catalogueEntry]⟩

/-- **The splice at `k` with bottom is lawful**: a labelling lawful below `(univ, k)`, made bottom
at the cells of grade above `k`, is lawful. -/
theorem isLawful_splice_bot {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, k) fun d ↦ p d) :
    S.rows.IsLawful (S.toCellScheme.splice k (fun _ ↦ ⊥) p) := by
  set J := (univ : Finset (Fin S.card)).sup S.toCellScheme.grade
  have hJ (d : Fin S.card) : S.toCellScheme.grade d ≤ J := le_sup (mem_univ d)
  exact (CellScheme.Rows.IsLawfulBelow.splice (B := univ) (J := J) (M := ⊥)
    (CellScheme.Rows.isLawfulBelow_const_bot _) hp (fun _ _ _ ↦ le_rfl)
    fun _ _ ↦ by simp).isLawful fun d ↦ ⟨subset_univ _, hJ d⟩

/-- **The orbit code of the splice at `k` with bottom is a catalogue entry**, for a labelling
lawful below `(univ, k)`. -/
theorem orbitCode_splice_bot_mem_catalogue {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, k) fun d ↦ p d) :
    orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) p) ∈ S.catalogue k := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) p
  have hbot (d : Fin S.card) (hd : k < S.toCellScheme.grade d) : orbitCode k t d = ⊥ := by
    rw [orbitCode_eq_bot_iff]
    exact CellScheme.splice_of_lt hd
  have heq : S.toCellScheme.splice k (fun _ ↦ ⊥) (orbitCode k t) = orbitCode k t := by
    funext d
    by_cases hd : S.toCellScheme.grade d ≤ k
    · exact CellScheme.splice_of_le hd
    · rw [CellScheme.splice_of_lt (not_le.mp hd), hbot d (not_le.mp hd)]
  refine mem_catalogue.mpr ⟨?_, hbot, orbitCode_orbitCode⟩
  rw [← heq]
  exact isLawful_splice_bot (((isLawful_splice_bot hp).isLawfulBelow _).orbitCode fun d ↦ d.2.2)

/-- The canonical code of a lawful section of `S` whose cells all have grade `k` lies in the
catalogue: there it is the orbit code. -/
theorem canonicalCode_mem_catalogue (hk : ∀ d, S.toCellScheme.grade d = k)
    {p : Fin S.card → Label.{u}} (hp : S.rows.IsLawful p) :
    canonicalCode k p ∈ S.catalogue k := by
  have hv (d : Fin S.card) : IsSelfVisible k (p d) := hk d ▸ hp.orderly d
  refine mem_catalogue.mpr ⟨hp.canonicalCode fun d ↦ (hk d).le, fun d hd ↦ absurd (hk d) hd.ne',
    ?_⟩
  rw [← orbitCode_eq_canonicalCode hv, orbitCode_orbitCode]

variable (S k) in
/-- The **field row** of a labelling `a` of the old cells: `a` on the old cells, and on the new
cell `j` the agreement height of `a` with its catalogue entry. -/
noncomputable def fieldRow (a : Fin S.card → Label.{u}) :
    Fin (S.card + (S.catalogue k).card) → Label.{u} :=
  Fin.append a fun j ↦ agreementHeight (S.fieldGrid k) a (S.catalogueEntry k j)

/-- The field row reads the labelling on the old cells. -/
@[simp] theorem fieldRow_castAdd (a : Fin S.card → Label.{u}) (d : Fin S.card) :
    S.fieldRow k a (Fin.castAdd _ d) = a d :=
  Fin.append_left _ _ d

/-- The field row reads an agreement height on the new cells. -/
@[simp] theorem fieldRow_natAdd (a : Fin S.card → Label.{u}) (j : Fin (S.catalogue k).card) :
    S.fieldRow k a (Fin.natAdd _ j) =
      agreementHeight (S.fieldGrid k) a (S.catalogueEntry k j) :=
  Fin.append_right _ _ j

/-- The field row of a catalogue entry takes its values in the code grid with block bound
`2 N + 2`: the entry on the old cells, grid points on the new cells. -/
theorem fieldRow_mem_codeGrid {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue k)
    (x : Fin (S.card + (S.catalogue k).card)) :
    S.fieldRow k a x ∈ codeGrid k (2 * S.card + 2) := by
  induction x using Fin.addCases with
  | left d =>
    rw [fieldRow_castAdd]
    exact codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue ha d)
  | right j =>
    rw [fieldRow_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- Two field rows agree capped at the agreement height of their labellings. -/
theorem min_fieldRow_agreementHeight (a b : Fin S.card → Label.{u})
    (x : Fin (S.card + (S.catalogue k).card)) :
    min (S.fieldRow k a x) (agreementHeight (S.fieldGrid k) a b) =
      min (S.fieldRow k b x) (agreementHeight (S.fieldGrid k) a b) := by
  induction x using Fin.addCases with
  | left d =>
    rw [fieldRow_castAdd, fieldRow_castAdd]
    exact (agreementHeight_spec (bot_mem_grid _ _) a b).2 d
  | right j =>
    rw [fieldRow_natAdd, fieldRow_natAdd]
    exact agreementHeight_tri (bot_mem_grid _ _) a b _

variable (S k) in
/-- **The canonical field layer** at grade `k`: the cells of `S`, followed by one cell of scope
`univ` and grade `k` for each entry of the canonical catalogue, whose row is the field row of the
entry. -/
noncomputable abbrev fieldLayer
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n :=
  S.appendFullCells k (S.catalogue k).card (fun i ↦ S.fieldRow k (S.catalogueEntry k i)) hS

variable {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- The row of a new cell is the field row of its catalogue entry. -/
theorem fieldLayer_row_natAdd (i : Fin (S.catalogue k).card) (t) :
    (S.fieldLayer k hS).rows.row (Fin.natAdd S.card i) t =
      S.fieldRow k (S.catalogueEntry k i) t.1 :=
  appendFullCells_row_natAdd i t

variable (S k hS) in
/-- **The old cells form a lower embedding** of `S` into the field layer, along `Fin.castAdd`. -/
theorem isLowerEmbedding_fieldLayer :
    S.toCellScheme.IsLowerEmbedding (S.fieldLayer k hS).toCellScheme (Fin.castAdd _) :=
  isLowerEmbedding_castAdd _ _ _ _

/-- **The rows of the field layer pull back to those of `S`** along the old cells. -/
theorem comap_rows_fieldLayer :
    (S.fieldLayer k hS).rows.comap (isLowerEmbedding_fieldLayer S k hS) = S.rows :=
  comap_rows_castAdd

/-- Every cell of the field layer has grade `k` when every cell of `S` has. -/
theorem fieldLayer_grade (hk : ∀ d, S.toCellScheme.grade d = k)
    (d : Fin (S.fieldLayer k hS).card) :
    (S.fieldLayer k hS).toCellScheme.grade d = k := by
  induction d using Fin.addCases with
  | left d => exact (appendFullCellsScheme_grade_castAdd S k _ d).trans (hk d)
  | right i => exact appendFullCellsScheme_grade_natAdd S k _ i

/-- **The field row of a catalogue entry is a lawful section of the field layer.**  On the old
cells it is the entry, lawful in `S`; at a new cell its locality is the identity capped at the
agreement height, by the ultrametric inequality; availability at the full face holds at the cell
of the entry itself, whose diagonal entry is the ceiling of the grid. -/
theorem isLawful_fieldRow {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue k) :
    (S.fieldLayer k hS).rows.IsLawful (S.fieldRow k a) := by
  refine isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) fun s _ ↦ ?_
  · convert (mem_catalogue.mp ha).1 using 1
    exact funext fun d ↦ fieldRow_castAdd a d
  · rw [fieldRow_natAdd]
    exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · have hc := (isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid k (2 * S.card + 2))
      a (S.catalogueEntry k i)).1)
    convert (TransformsTo.refl (fun t : (S.appendFullCellsScheme k (S.catalogue k).card).below
      ((S.appendFullCellsScheme k (S.catalogue k).card).gradedIndex (Fin.natAdd S.card i)) ↦
        (S.appendFullCellsScheme k (S.catalogue k).card).grade t)
          fun t ↦ S.fieldRow k (S.catalogueEntry k i) t.1)
      |>.min_const (K := k) (fun t ↦ t.2.2.trans (appendFullCellsScheme_grade_natAdd S k _ i).le)
        hc using 1
    funext t
    rw [fieldRow_natAdd]
    exact min_fieldRow_agreementHeight a _ t.1
  · obtain ⟨i, hi⟩ := exists_catalogueEntry_eq ha
    refine ⟨i, ?_⟩
    rw [fieldRow_natAdd, hi, agreementHeight_self (gridPoint_mem_grid le_rfl)
      fun x hx ↦ le_gridPoint_of_mem_grid hx]
    exact le_gridPoint_of_mem_codeGrid (fieldRow_mem_codeGrid ha s)

/-- **The field layer is consistent**: the old rows are those of `S`, and the new rows are field
rows of catalogue entries. -/
theorem isConsistent_fieldLayer (hcons : S.rows.IsConsistent) :
    (S.fieldLayer k hS).rows.IsConsistent :=
  isConsistent_appendFullCells hcons fun i ↦ isLawful_fieldRow (catalogueEntry_mem i)

/-- **The field layer is well formed.** -/
theorem isWellFormed_fieldLayer (hwf : S.IsWellFormed) (hk0 : 0 < k) (hkn : k ≤ n) :
    (S.fieldLayer k hS).IsWellFormed :=
  isWellFormed_appendFullCells hwf hk0 hkn

/-- **The field layer is coded**: the new rows take values in the code grid, below `ω ^ 2`. -/
theorem isCoded_fieldLayer (hc : S.IsCoded) : (S.fieldLayer k hS).IsCoded :=
  isCoded_appendFullCells hc fun i x ↦
    (lt_omega0_sq_of_mem_codeGrid (fieldRow_mem_codeGrid (catalogueEntry_mem i) x))

/-- **The new rows are short at `k` and never the formal top**: their values lie in the code
grid. -/
theorem isShort_ne_top_row_fieldLayer (i : Fin (S.catalogue k).card) (t) :
    IsShort k ((S.fieldLayer k hS).rows.row (Fin.natAdd S.card i) t) ∧
      (S.fieldLayer k hS).rows.row (Fin.natAdd S.card i) t ≠ ⊤ := by
  rw [fieldLayer_row_natAdd]
  exact ⟨isShort_of_mem_codeGrid (fieldRow_mem_codeGrid (catalogueEntry_mem i) t.1),
    ne_top_of_mem_codeGrid (fieldRow_mem_codeGrid (catalogueEntry_mem i) t.1)⟩

/-! ### Extension through the new cells -/

/-- An old cell of grade at most `k` lies below `(univ, k)` in the field layer. -/
theorem castAdd_mem_below {d : Fin S.card} (hd : S.toCellScheme.grade d ≤ k) :
    Fin.castAdd (S.catalogue k).card d ∈ (S.fieldLayer k hS).toCellScheme.below (univ, k) :=
  ⟨subset_univ _, (appendFullCellsScheme_grade_castAdd S k _ d).trans_le hd⟩

/-- A new cell lies below `(univ, k)` in the field layer. -/
theorem natAdd_mem_below (i : Fin (S.catalogue k).card) :
    Fin.natAdd S.card i ∈ (S.fieldLayer k hS).toCellScheme.below (univ, k) :=
  (appendFullCellsScheme_gradedIndex_natAdd S k _ i).le

variable (S k hS) in
/-- **`S` is a source prefix of its field layer** at every pair that is not above `(univ, k)`: the
cells below such a pair are old. -/
theorem isSourcePrefix_fieldLayer {Y : Finset (Fin n) × ℕ}
    (hY : ¬ ((univ : Finset (Fin n)), k) ≤ Y) :
    S.toCellScheme.IsSourcePrefix (S.fieldLayer k hS).toCellScheme (Fin.castAdd _) Y :=
  ⟨isLowerEmbedding_fieldLayer S k hS, appendFullCellsScheme_scope_castAdd S k _,
    fun d hd ↦ ⟨⟨d, lt_card_of_mem_below hY hd⟩, rfl⟩⟩

/-- A cell of the field layer below a pair that is not above `(univ, k)` is old. -/
theorem exists_castAdd_eq {X : Finset (Fin n) × ℕ} (hX : ¬ ((univ : Finset (Fin n)), k) ≤ X)
    {d : Fin (S.fieldLayer k hS).card} (hd : d ∈ (S.fieldLayer k hS).toCellScheme.below X) :
    ∃ e, Fin.castAdd _ e = d :=
  ⟨⟨d, lt_card_of_mem_below hX hd⟩, rfl⟩

/-- A cell of the field layer of graded index `(univ, k)` is new. -/
theorem exists_natAdd_eq {u : Fin (S.fieldLayer k hS).card}
    (hu : (S.fieldLayer k hS).toCellScheme.gradedIndex u = (univ, k)) :
    ∃ i, Fin.natAdd S.card i = u := by
  by_cases hlt : (u : ℕ) < S.card
  · refine absurd ?_ (hS ⟨u, hlt⟩)
    rw [← appendFullCellsScheme_gradedIndex_of_lt hlt]
    exact hu.ge
  · have hu' : (u : ℕ) < S.card + (S.catalogue k).card := u.2
    exact ⟨⟨u - S.card, by omega⟩, Fin.ext (by simp; omega)⟩

/-- **Extension at the cap `⊥`, below `(univ, k)`**: every labelling lawful below `(univ, k)` in
`S` extends, unchanged at the old cells of grade at most `k`, to a labelling lawful below
`(univ, k)` in the field layer.  It is the field row of the orbit code `b` of its splice, read
by the orbit decoder at the least grid point, which reads `b` literally (the natural strip is
kept) and sends no other label to bottom. -/
theorem exists_isLawfulBelow_fieldLayer {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, k) fun d ↦ p d) :
    ∃ r : (S.fieldLayer k hS).toCellScheme.below (univ, k) → Label.{u},
      (S.fieldLayer k hS).rows.IsLawfulBelow (univ, k) r ∧
        ∀ d (hd : S.toCellScheme.grade d ≤ k), r ⟨Fin.castAdd _ d, castAdd_mem_below hd⟩ = p d := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) p
  have hb := orbitCode_splice_bot_mem_catalogue hp
  refine ⟨fun x ↦ orbitDecoder k t (gridPoint k 0) (S.fieldRow k (orbitCode k t) x),
    ((isLawful_fieldRow (hS := hS) hb).isLawfulBelow _).map_of_apply_eq_bot (fun x ↦ x.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint k 0) (gridPoint_ne_bot k 0))
      fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot k 0), fun d hd ↦ ?_⟩
  -- The extension at the old cell `d` is the decoder applied to its code.
  change orbitDecoder k t (gridPoint k 0) (S.fieldRow k (orbitCode k t) (Fin.castAdd _ d)) = p d
  rw [fieldRow_castAdd, orbitDecoder_orbitCode (fun e ↦ min_orbitCode_gridPoint_zero e)]
  exact CellScheme.splice_of_le hd

/-- **Extension at the cap `⊥`**: every lawful section `p` of `S` extends to a lawful section of
the field layer: `p` on the old cells, and on the new cells the extension below `(univ, k)`. -/
theorem exists_isLawful_fieldLayer {p : Fin S.card → Label.{u}} (hp : S.rows.IsLawful p) :
    ∃ r, (S.fieldLayer k hS).rows.IsLawful r ∧ ∀ d, r (Fin.castAdd _ d) = p d := by
  obtain ⟨r₀, hr₀, hr₀p⟩ := exists_isLawfulBelow_fieldLayer (hS := hS) (hp.isLawfulBelow (univ, k))
  obtain ⟨i₀, -⟩ := exists_catalogueEntry_eq (orbitCode_splice_bot_mem_catalogue (k := k)
    (hp.isLawfulBelow (univ, k)))
  set r : Fin (S.card + (S.catalogue k).card) → Label.{u} :=
    Fin.append p fun i ↦ r₀ ⟨Fin.natAdd _ i, natAdd_mem_below i⟩ with hr_def
  -- Below `(univ, k)` the labelling `r` is `r₀`.
  have hrr₀ (x : (S.fieldLayer k hS).toCellScheme.below (univ, k)) : r x.1 = r₀ x := by
    obtain ⟨x, hx⟩ := x
    induction x using Fin.addCases with
    | left d =>
      rw [hr_def, Fin.append_left]
      exact (hr₀p d (by simpa using hx.2)).symm
    | right i => rw [hr_def, Fin.append_right]
  have hrb : (S.fieldLayer k hS).rows.IsLawfulBelow (univ, k) fun x ↦ r x := by
    convert hr₀ using 1
    exact funext hrr₀
  obtain ⟨hvis, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hrb
  refine ⟨r, isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) fun s hs ↦ ?_, fun d ↦ ?_⟩
  · convert hp using 1
    exact funext fun d ↦ Fin.append_left _ _ d
  · have hg : (S.fieldLayer k hS).toCellScheme.grade (Fin.natAdd S.card i) = k :=
      appendFullCellsScheme_grade_natAdd S k _ i
    have h := hvis _ (natAdd_mem_below i)
    rwa [hg] at h
  · have h := hloc _ (natAdd_mem_below i)
    rwa [appendFullCells_row_natAdd_eq] at h
  · have hsc : (S.fieldLayer k hS).toCellScheme.scope (Fin.natAdd S.card i₀) = univ :=
      appendFullCellsScheme_scope_natAdd S k _ i₀
    obtain ⟨u, hu, hle⟩ := havail s _ (natAdd_mem_below i₀) (hsc ▸ subset_univ _)
      (hs.trans (appendFullCellsScheme_grade_natAdd S k _ i₀).symm)
    obtain ⟨i, rfl⟩ := exists_natAdd_eq (hS := hS)
      (hu.trans (appendFullCellsScheme_gradedIndex_natAdd S k _ i₀))
    exact ⟨i, hle⟩
  · exact Fin.append_left _ _ d

/-- **Extension through the new cells at a positive cap.**  Let `p` be lawful below `(univ, k)` in
`S`, `a` a catalogue entry, and `h` self-visible at `k` with `⊥ < h`, such that `p` agrees with `a`
capped at `h` at the cells of grade at most `k`.  Suppose that `h` is short at `k`, or that no
cell of `S` has a grade below `k`.  Then some labelling lawful below `(univ, k)` in the field layer
reads `p` at the old cells of grade at most `k` and agrees with the field row of `a` capped at `h`
at every cell below `(univ, k)`.  It is the field row of the orbit code `b` of the splice of
`p`, read by the orbit decoder at `h`: relative room makes `b` agree with `a` capped at `h` (for a
short cap by `Label.min_orbitCode_eq`; without lower grades the orbit code is the canonical code,
`Label.min_canonicalCode_eq`), the agreement heights of `b` then agree with those of `a` capped at
`h`, the decoder reads the old cells literally and keeps the cap at the agreement heights, and the
field row of `a` is a lawful companion of the same bottom pattern. -/
theorem exists_extension_fieldLayer {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, k) fun d ↦ p d) {a : Fin S.card → Label.{u}}
    (ha : a ∈ S.catalogue k) {h : Label.{u}} (hh : IsSelfVisible k h) (hbot : ⊥ < h)
    (hcap : IsShort k h ∨ ∀ d, S.toCellScheme.grade d ≤ k → S.toCellScheme.grade d = k)
    (hag : ∀ d, S.toCellScheme.grade d ≤ k → min (p d) h = min (a d) h) :
    ∃ r : (S.fieldLayer k hS).toCellScheme.below (univ, k) → Label.{u},
      (S.fieldLayer k hS).rows.IsLawfulBelow (univ, k) r ∧
        (∀ d (hd : S.toCellScheme.grade d ≤ k), r ⟨Fin.castAdd _ d, castAdd_mem_below hd⟩ = p d) ∧
          ∀ x, min (r x) h = min (S.fieldRow k a x) h := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) p with ht_def
  have htle (d : Fin S.card) (hd : S.toCellScheme.grade d ≤ k) : t d = p d :=
    CellScheme.splice_of_le hd
  have htgt (d : Fin S.card) (hd : ¬ S.toCellScheme.grade d ≤ k) : t d = ⊥ :=
    CellScheme.splice_of_lt (not_le.mp hd)
  set b := orbitCode k t
  have hb : b ∈ S.catalogue k := orbitCode_splice_bot_mem_catalogue hp
  obtain ⟨-, haup, haa⟩ := mem_catalogue.mp ha
  -- The splice agrees with `a` capped at `h` at every cell.
  have hagt (d : Fin S.card) : min (t d) h = min (a d) h := by
    by_cases hd : S.toCellScheme.grade d ≤ k
    · rw [htle d hd]
      exact hag d hd
    · rw [htgt d hd, haup d (not_le.mp hd)]
  -- Relative room, and its transfer to the agreement heights.
  have hrow : (∀ d, min (b d) h = min (a d) h) ∧ ∀ x : Fin (S.card + (S.catalogue k).card),
      min (S.fieldRow k b x) h = min (S.fieldRow k a x) h := by
    have htransfer (hba : ∀ d, min (b d) h = min (a d) h)
        (hht : ∀ c, min (agreementHeight (S.fieldGrid k) b c) h =
          min (agreementHeight (S.fieldGrid k) a c) h) :
        ∀ x : Fin (S.card + (S.catalogue k).card),
          min (S.fieldRow k b x) h = min (S.fieldRow k a x) h := fun x ↦ by
      induction x using Fin.addCases with
      | left d => rw [fieldRow_castAdd, fieldRow_castAdd]; exact hba d
      | right j => rw [fieldRow_natAdd, fieldRow_natAdd]; exact hht _
    rcases hcap with hs | hk
    · have hba (d : Fin S.card) : min (b d) h = min (a d) h := min_orbitCode_eq hh hs haa hagt d
      refine ⟨hba, htransfer hba fun c ↦ min_agreementHeight_eq_of_isShort hh hs
        (fun d ↦ ⟨codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue hb d),
          codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue ha d)⟩) hba c⟩
    · -- Without lower grades, the values are self-visible and the codes canonical.
      have hvt (d : Fin S.card) : IsSelfVisible k (t d) := by
        by_cases hd : S.toCellScheme.grade d ≤ k
        · rw [htle d hd, ← hk d hd]
          exact (CellScheme.Rows.isLawfulBelow_iff.mp hp).orderly ⟨d, subset_univ _, hd⟩
        · rw [htgt d hd]
          exact isSelfVisible_bot k
      have hva (d : Fin S.card) : IsSelfVisible k (a d) := by
        by_cases hd : S.toCellScheme.grade d ≤ k
        · exact hk d hd ▸ (mem_catalogue.mp ha).1.orderly d
        · rw [haup d (not_le.mp hd)]
          exact isSelfVisible_bot k
      have hbt : b = canonicalCode k t := orbitCode_eq_canonicalCode hvt
      have hac : canonicalCode k a = a := by rw [← orbitCode_eq_canonicalCode hva, haa]
      have hba (d : Fin S.card) : min (b d) h = min (a d) h := by
        rw [hbt]
        exact min_canonicalCode_eq hvt hac hagt d
      refine ⟨hba, htransfer hba fun c ↦ min_agreementHeight_eq (bot_mem_grid _ _)
        (fun d ↦ ⟨?_, ?_⟩) hba c⟩
      · rw [hbt]
        exact canonicalMap_mem_grid (by simp; omega) _
      · rw [← hac]
        exact canonicalMap_mem_grid (by simp; omega) _
  obtain ⟨hba, hrowh⟩ := hrow
  -- The decoder reads the old cells literally and keeps the cap at the agreement heights.
  have hread (d : Fin S.card) : orbitDecoder k t h (b d) = t d :=
    orbitDecoder_orbitCode (fun e ↦ (hba e).trans (hagt e).symm) d
  have hcapr (x : Fin (S.card + (S.catalogue k).card)) :
      min (orbitDecoder k t h (S.fieldRow k b x)) h = min (S.fieldRow k a x) h := by
    induction x using Fin.addCases with
    | left d => rw [fieldRow_castAdd, fieldRow_castAdd, hread]; exact hagt d
    | right j =>
      rw [min_orbitDecoder_eq (by
          rw [fieldRow_natAdd]
          exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1)]
      exact hrowh _
  refine ⟨fun x ↦ orbitDecoder k t h (S.fieldRow k b x),
    ((isLawful_fieldRow (hS := hS) hb).isLawfulBelow _).map_of_min_eq
      ((isLawful_fieldRow (hS := hS) ha).isLawfulBelow _) (fun x ↦ x.2.2)
      (isWitness_orbitDecoder hh hbot.ne') hbot.ne' fun x ↦ hcapr x.1, fun d hd ↦ ?_,
    fun x ↦ hcapr x.1⟩
  -- The extension at the old cell `d` is the decoder applied to its code.
  change orbitDecoder k t h (S.fieldRow k b (Fin.castAdd _ d)) = p d
  rw [fieldRow_castAdd, hread, htle d hd]

/-! ### Extension from the boundary -/

variable {U V : Finset (Fin n) × ℕ}

/-- **The boundary labelling is lawful below `(univ, k)` in `S`**: a labelling of the field layer
lawful below two pairs `U` and `V`, neither above `(univ, k)`, below one of which lies every old
cell of grade at most `k`, is lawful below `(univ, k)` on the old cells. -/
theorem isLawfulBelow_castAdd_of_boundary
    (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U) (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    (hcover : ∀ d, S.toCellScheme.grade d ≤ k →
      S.toCellScheme.gradedIndex d ≤ U ∨ S.toCellScheme.gradedIndex d ≤ V)
    {w : Fin (S.fieldLayer k hS).card → Label.{u}}
    (hwU : (S.fieldLayer k hS).rows.IsLawfulBelow U (fun d ↦ w d))
    (hwV : (S.fieldLayer k hS).rows.IsLawfulBelow V (fun d ↦ w d)) :
    S.rows.IsLawfulBelow (univ, k) fun d ↦ w (Fin.castAdd _ d) :=
  CellScheme.Rows.IsLawfulBelow.glue (w := fun e ↦ w (Fin.castAdd _ e))
    ((isLawfulBelow_appendFullCells_iff hU).mp hwU)
    ((isLawfulBelow_appendFullCells_iff hV).mp hwV) fun d hd ↦ hcover d hd.2

/-- A boundary cell below `(univ, k)` is an old cell of grade at most `k`. -/
theorem exists_castAdd_eq_of_boundary (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U)
    (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    {d : (S.fieldLayer k hS).toCellScheme.below (univ, k)}
    (hd : (d : Fin (S.fieldLayer k hS).card) ∈ (S.fieldLayer k hS).toCellScheme.below U ∨
      (d : Fin (S.fieldLayer k hS).card) ∈ (S.fieldLayer k hS).toCellScheme.below V) :
    ∃ e, ∃ he : S.toCellScheme.grade e ≤ k, d = ⟨Fin.castAdd _ e, castAdd_mem_below he⟩ := by
  obtain ⟨e, he⟩ := hd.elim (exists_castAdd_eq hU) (exists_castAdd_eq hV)
  have hge : S.toCellScheme.grade e ≤ k := by
    have := d.2.2
    rw [← he] at this
    exact (appendFullCellsScheme_grade_castAdd S k _ e).symm.trans_le this
  exact ⟨e, hge, Subtype.ext he.symm⟩

/-- **Extension from the boundary at the cap `⊥`**: every labelling lawful below `U` and `V` (the
boundary, here every old cell of grade at most `k`) extends, unchanged there, to a labelling lawful
below `(univ, k)`. -/
theorem extendsFromBoundary_bot_fieldLayer
    (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U) (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    (hcover : ∀ d, S.toCellScheme.grade d ≤ k →
      S.toCellScheme.gradedIndex d ≤ U ∨ S.toCellScheme.gradedIndex d ≤ V) :
    (S.fieldLayer k hS).rows.ExtendsFromBoundary U V (univ, k) ⊥ fun _ ↦ ⊥ := by
  intro w hwU hwV _
  obtain ⟨r, hr, hre⟩ := exists_isLawfulBelow_fieldLayer (hS := hS)
    (p := fun d ↦ w (Fin.castAdd _ d)) (isLawfulBelow_castAdd_of_boundary hU hV hcover hwU hwV)
  refine ⟨r, hr, fun d hd ↦ ?_, fun _ ↦ by simp⟩
  obtain ⟨e, he, rfl⟩ := exists_castAdd_eq_of_boundary hU hV hd
  exact hre e he

/-- **Extension from the boundary at a positive cap, along a new row.**  Suppose that no cell of
`S` has a grade below `k`.  Let `u` be a new cell, of graded index `(univ, k)`, with catalogue
entry `a`, and `h` a cap self-visible at `k` other than bottom.  Every labelling `w` lawful below
`U` and `V` (every old cell of grade at most `k`) that agrees with the row of `u` capped at `h` on
the boundary extends, unchanged there, to a labelling lawful below `(univ, k)` that agrees with the
row of `u` capped at `h` at every cell (`Scheme.exists_extension_fieldLayer`). -/
theorem extendsFromBoundary_fieldLayer
    (hk : ∀ d, S.toCellScheme.grade d ≤ k → S.toCellScheme.grade d = k)
    (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U) (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    (hcover : ∀ d, S.toCellScheme.grade d ≤ k →
      S.toCellScheme.gradedIndex d ≤ U ∨ S.toCellScheme.gradedIndex d ≤ V)
    {u : Fin (S.fieldLayer k hS).card}
    (hu : (S.fieldLayer k hS).toCellScheme.gradedIndex u = (univ, k)) {h : Label.{u}}
    (hh : IsSelfVisible k h) (hbot : ⊥ < h) :
    (S.fieldLayer k hS).rows.ExtendsFromBoundary U V (univ, k) h
      ((S.fieldLayer k hS).rows.rowBelow u hu) := by
  intro w hwU hwV hwS
  obtain ⟨i, rfl⟩ := exists_natAdd_eq hu
  have hrowBelow (d : (S.fieldLayer k hS).toCellScheme.below (univ, k)) :
      (S.fieldLayer k hS).rows.rowBelow (Fin.natAdd S.card i) hu d =
        S.fieldRow k (S.catalogueEntry k i) d :=
    fieldLayer_row_natAdd i _
  have hag (d : Fin S.card) (hd : S.toCellScheme.grade d ≤ k) :
      min (w (Fin.castAdd _ d)) h = min (S.catalogueEntry k i d) h := by
    have hbd : Fin.castAdd (S.catalogue k).card d ∈ (S.fieldLayer k hS).toCellScheme.below U ∨
        Fin.castAdd (S.catalogue k).card d ∈ (S.fieldLayer k hS).toCellScheme.below V := by
      simpa [CellScheme.mem_below] using hcover d hd
    have := hwS ⟨_, castAdd_mem_below hd⟩ hbd
    rwa [hrowBelow, fieldRow_castAdd] at this
  obtain ⟨r, hr, hrp, hrS⟩ := exists_extension_fieldLayer (hS := hS)
    (p := fun d ↦ w (Fin.castAdd _ d)) (isLawfulBelow_castAdd_of_boundary hU hV hcover hwU hwV)
    (catalogueEntry_mem i) hh hbot
    (.inr hk) hag
  refine ⟨r, hr, fun d hd ↦ ?_, fun d ↦ by rw [hrowBelow]; exact hrS d⟩
  obtain ⟨e, he, rfl⟩ := exists_castAdd_eq_of_boundary hU hV hd
  exact hrp e he

end VaughtConjecture.Scheme

namespace VaughtConjecture.Scheme

open Finset Label CellScheme

/-! ### Extension from the boundary through a field layer, from a fill below it -/

variable {n : ℕ} (S : Scheme.{u} n) (k : ℕ)
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **Extension from the boundary through a field layer, from a fill below it.**  Let `U` and `V`
be pairs of grade at most `k` not above `(univ, k)`, and `h` self-visible and short at `k` with
`⊥ < h`.  If, along every catalogue entry `a`, every labelling of `S` lawful below `U` and `V`
that agrees with `a` capped at `h` on their cells is, on those cells, some labelling lawful below
`(univ, k)` agreeing with `a` capped at `h` below `(univ, k)`, then the field layer extends from
the boundary of `U` and `V` at `h` along the row of every new cell
(`Scheme.exists_extension_fieldLayer` at the short cap). -/
theorem extendsFromBoundary_fieldLayer_of_fill {U V : Finset (Fin n) × ℕ}
    (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U) (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    (hUk : U.2 ≤ k) (hVk : V.2 ≤ k)
    {h : Label.{u}} (hh : IsSelfVisible k h) (hs : IsShort k h) (hbot : ⊥ < h)
    (hfill : ∀ a ∈ S.catalogue k, ∀ w : Fin S.card → Label.{u},
      S.rows.IsLawfulBelow U (fun e ↦ w e) → S.rows.IsLawfulBelow V (fun e ↦ w e) →
      (∀ e, e ∈ S.toCellScheme.below U ∨ e ∈ S.toCellScheme.below V →
        min (w e) h = min (a e) h) →
      ∃ g : Fin S.card → Label.{u}, S.rows.IsLawfulBelow (univ, k) (fun e ↦ g e) ∧
        (∀ e, e ∈ S.toCellScheme.below U ∨ e ∈ S.toCellScheme.below V → g e = w e) ∧
        ∀ e ∈ S.toCellScheme.below (univ, k), min (g e) h = min (a e) h)
    {u : Fin (S.fieldLayer k hS).card}
    (hu : (S.fieldLayer k hS).toCellScheme.gradedIndex u = (univ, k)) :
    (S.fieldLayer k hS).rows.ExtendsFromBoundary U V (univ, k) h
      ((S.fieldLayer k hS).rows.rowBelow u hu) := by
  intro w hwU hwV hwS
  obtain ⟨i, rfl⟩ := exists_natAdd_eq (S := S) (k := k) (hS := hS) hu
  set a := S.catalogueEntry k i
  have ha := catalogueEntry_mem (S := S) (k := k) i
  have hrowBelow (d : (S.fieldLayer k hS).toCellScheme.below (univ, k)) :
      (S.fieldLayer k hS).rows.rowBelow (Fin.natAdd _ i) hu d = S.fieldRow k a d.1 :=
    fieldLayer_row_natAdd (hS := hS) i _
  have hw₁U : S.rows.IsLawfulBelow U fun e ↦ w (Fin.castAdd _ e) :=
    (isLawfulBelow_appendFullCells_iff (S := S) (k := k) (h := hS) (v := w) hU).mp hwU
  have hw₁V : S.rows.IsLawfulBelow V fun e ↦ w (Fin.castAdd _ e) :=
    (isLawfulBelow_appendFullCells_iff (S := S) (k := k) (h := hS) (v := w) hV).mp hwV
  have hmem {X : Finset (Fin n) × ℕ} (e : Fin S.card) :
      Fin.castAdd (S.catalogue k).card e ∈ (S.fieldLayer k hS).toCellScheme.below X ↔
        e ∈ S.toCellScheme.below X := by
    rw [CellScheme.mem_below, CellScheme.mem_below, appendFullCellsScheme_gradedIndex_castAdd]
  have hag (e : Fin S.card)
      (he : e ∈ S.toCellScheme.below U ∨ e ∈ S.toCellScheme.below V) :
      min (w (Fin.castAdd _ e)) h = min (a e) h := by
    have hle : S.toCellScheme.grade e ≤ k :=
      he.elim (fun h' ↦ h'.2.trans hUk) fun h' ↦ h'.2.trans hVk
    have := hwS ⟨_, castAdd_mem_below (hS := hS) hle⟩ (he.imp (hmem e).mpr (hmem e).mpr)
    rwa [hrowBelow, fieldRow_castAdd] at this
  obtain ⟨g, hg, hgw, hga⟩ := hfill a ha (fun e ↦ w (Fin.castAdd _ e)) hw₁U hw₁V hag
  obtain ⟨r, hr, hrg, hrS⟩ := exists_extension_fieldLayer (S := S) (k := k) (hS := hS) (p := g) hg
    ha hh hbot (.inl hs) fun d hd ↦ hga d ⟨subset_univ _, hd⟩
  refine ⟨r, hr, fun d hd ↦ ?_, fun d ↦ by rw [hrowBelow]; exact hrS d⟩
  obtain ⟨e, he, rfl⟩ := exists_castAdd_eq_of_boundary (S := S) (k := k) (hS := hS) hU hV hd
  rw [hrg e he]
  exact hgw e (hd.imp (hmem e).mp (hmem e).mp)

end VaughtConjecture.Scheme

/-! ### Forced tops in the field layer -/

namespace VaughtConjecture.Scheme

open Finset Label

variable {n k : ℕ} {S : Scheme.{u} n}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **Forced tops in the field layer.**  In a lawful labelling `q` of the field layer, if the new
cell of the entry `i` and the old cell `x` (of grade at most `k`) are labelled `⊤`, then the new
cell of every entry `j` whose agreement height with the entry `i` is at least its value at `x` is
labelled `⊤`. -/
theorem eq_top_natAdd_of_le_agreementHeight {q : Fin (S.fieldLayer k hS).card → Label.{u}}
    (hq : (S.fieldLayer k hS).rows.IsLawful q) {i j : Fin (S.catalogue k).card} {x : Fin S.card}
    (hx : S.toCellScheme.grade x ≤ k) (hi : q (Fin.natAdd S.card i) = ⊤)
    (hxq : q (Fin.castAdd _ x) = ⊤)
    (hle : S.catalogueEntry k i x ≤
      agreementHeight (S.fieldGrid k) (S.catalogueEntry k i) (S.catalogueEntry k j)) :
    q (Fin.natAdd S.card j) = ⊤ := by
  have hb : (S.fieldLayer k hS).toCellScheme.gradedIndex (Fin.natAdd S.card i) =
      ((univ : Finset (Fin n)), k) :=
    appendFullCellsScheme_gradedIndex_natAdd S k _ i
  have hxb : Fin.castAdd _ x ∈
      (S.fieldLayer k hS).toCellScheme.below
        ((S.fieldLayer k hS).toCellScheme.gradedIndex (Fin.natAdd S.card i)) := by
    rw [hb]
    exact castAdd_mem_below hx
  have hjb : Fin.natAdd S.card j ∈
      (S.fieldLayer k hS).toCellScheme.below
        ((S.fieldLayer k hS).toCellScheme.gradedIndex (Fin.natAdd S.card i)) := by
    rw [hb]
    exact natAdd_mem_below j
  refine hq.eq_top_of_row_le hxb hjb hi hxq ?_
  rw [fieldLayer_row_natAdd, fieldLayer_row_natAdd, fieldRow_castAdd, fieldRow_natAdd]
  exact hle

end VaughtConjecture.Scheme

/-! ### The `⊥` entry of the canonical catalogue -/

namespace VaughtConjecture.Scheme

open Finset Label CellScheme

variable {n : ℕ}

/-- **The constant `⊥` labelling is a catalogue entry**: lawful, bottom above `k`, and fixed by
the orbit code. -/
theorem bot_mem_catalogue (S : Scheme.{u} n) (k : ℕ) :
    (fun _ ↦ ⊥ : Fin S.card → Label.{u}) ∈ S.catalogue k :=
  mem_catalogue.mpr ⟨CellScheme.Rows.isLawful_const_bot, fun _ _ ↦ rfl,
    funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl⟩

/-- **The field layer has a cell reading `⊥`**: the cell of the `⊥` entry has graded index
`(univ, k)` and its row is `⊥` at every old cell. -/
theorem exists_fieldLayer_row_eq_bot (S : Scheme.{u} n) (k : ℕ)
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d) :
    ∃ u : Fin (S.fieldLayer k hS).card,
      (S.fieldLayer k hS).toCellScheme.gradedIndex u = ((univ : Finset (Fin n)), k) ∧
      ∀ (d : Fin S.card)
        (hd : Fin.castAdd _ d ∈ (S.fieldLayer k hS).toCellScheme.below
          ((S.fieldLayer k hS).toCellScheme.gradedIndex u)),
        (S.fieldLayer k hS).rows.row u ⟨_, hd⟩ = ⊥ := by
  obtain ⟨i, hi⟩ := exists_catalogueEntry_eq (bot_mem_catalogue S k)
  refine ⟨Fin.natAdd _ i, appendFullCellsScheme_gradedIndex_natAdd S k _ i, fun d hd ↦ ?_⟩
  rw [fieldLayer_row_natAdd, fieldRow_castAdd, hi]

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Label.BlockReading
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Label.BlockCode

/-!
# Reading blocks through a decoder

Roadmap, Layer 3 (the template of the growth construction).

Let `θ` be monotone and commute with visibility replacement at every threshold `k ≤ N` with every
value `i ≤ k` (as the capped decoder of a section at the cap does, `Scheme.exists_cappedDecoder`).
If `θ` reads an ordinal code `s` as `μ + j` (`μ` zero or a limit, `j < N`), then:

* the finite part of `s` is `j` (`Label.finNat_eq_of_read`);
* codes read in the same block lie in one block (`Label.blockOf_eq_of_read`), and codes read in
  increasing blocks lie in increasing blocks (`Label.blockOf_lt_of_read`);
* below a code `sa` read as `⊤`, the block of `s` plus `N` is at most the replacement of `sa` at
  the threshold `N` with value `R < N`, whose finite part is at least `R`
  (`Label.blockOf_add_le_of_read_top`).

These are the facts by which the strips of a block code are read off the cap's row.

## References

Visibility replacement is [Kni26, Definition 2.2.3].
-/

universe u

namespace VaughtConjecture.Label

open Ordinal

variable {θ : Label.{u} → Label.{u}} {N : ℕ}

/-- Ordinal labels are equal exactly when the ordinals are. -/
theorem coe_inj' {a b : Ordinal.{u}} : (a : Label.{u}) = (b : Label.{u}) ↔ a = b := by
  constructor
  · intro h; exact WithTop.coe_injective (WithBot.coe_injective h)
  · rintro rfl; rfl

theorem coe_lt_coe_iff {a b : Ordinal.{u}} : (a : Label.{u}) < (b : Label.{u}) ↔ a < b := by
  rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe]

/-- Visibility replacement of a block start plus a finite part, at a threshold above it. -/
theorem visibilityReplace_blockOf_of_lt {o : Ordinal.{u}} {k : ℕ} (h : finNat o < k) (i : ℕ) :
    Ordinal.visibilityReplace k i o = blockOf o + i := by
  rw [visibilityReplace_eq_blockOf, ite_eq_left h]

theorem visibilityReplace_blockOf_of_le {o : Ordinal.{u}} {k : ℕ} (h : k ≤ finNat o) (i : ℕ) :
    Ordinal.visibilityReplace k i o = o := by
  rw [visibilityReplace_eq_blockOf, ite_eq_right (not_lt.mpr h), blockOf_add_finNat]

section Read

variable (hθm : Monotone θ)
  (hθv : ∀ k ≤ N, ∀ i ≤ k, ∀ x, θ (visibilityReplace k i x) = visibilityReplace k i (θ x))
include hθv

/-- **The finite part is read**: a code read as `μ + j`, `j < N`, has finite part `j`. -/
theorem finNat_eq_of_read {s μ : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ) {j : ℕ} (hj : j < N)
    (hs : θ (s : Label.{u}) = ((μ + j : Ordinal.{u}) : Label.{u})) : finNat s = j := by
  by_cases hf : finNat s < j + 1
  · have h1 := hθv (j + 1) hj (finNat s) hf.le (s : Label.{u})
    rw [visibilityReplace_coe, visibilityReplace_blockOf_of_lt hf, blockOf_add_finNat, hs,
      visibilityReplace_coe_add hμ, ite_eq_left (Nat.lt_succ_self j)] at h1
    have h2 := coe_inj'.mp h1
    exact_mod_cast ((add_left_cancel h2).symm)
  · have h1 := hθv (j + 1) hj (j + 1) le_rfl (s : Label.{u})
    rw [visibilityReplace_coe, visibilityReplace_blockOf_of_le (not_lt.mp hf), hs,
      visibilityReplace_coe_add hμ, ite_eq_left (Nat.lt_succ_self j)] at h1
    have h2 := add_left_cancel (coe_inj'.mp h1)
    exact absurd (by exact_mod_cast h2 : j = j + 1) (Nat.succ_ne_self j).symm

include hθm in
/-- **Codes read in one block lie in one block.** -/
theorem blockOf_eq_of_read (hN : 0 < N) {s s' μ : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ)
    {j j' : ℕ} (hj : j < N) (hj' : j' < N)
    (hs : θ (s : Label.{u}) = ((μ + j : Ordinal.{u}) : Label.{u}))
    (hs' : θ (s' : Label.{u}) = ((μ + j' : Ordinal.{u}) : Label.{u})) : blockOf s = blockOf s' := by
  have hf := finNat_eq_of_read hθv hμ hj hs
  have hf' := finNat_eq_of_read hθv hμ hj' hs'
  -- a code in a lower block forces `μ + N ≤ μ`
  have key : ∀ {a b : Ordinal.{u}} {ja jb : ℕ}, ja < N → jb < N →
      θ (a : Label.{u}) = ((μ + ja : Ordinal.{u}) : Label.{u}) →
      θ (b : Label.{u}) = ((μ + jb : Ordinal.{u}) : Label.{u}) → blockOf a < blockOf b → False := by
    intro a b ja jb hja hjb ha hb hab
    have hfa := finNat_eq_of_read hθv hμ hja ha
    have hfb := finNat_eq_of_read hθv hμ hjb hb
    have h1 := hθv N le_rfl N le_rfl (a : Label.{u})
    rw [visibilityReplace_coe, visibilityReplace_blockOf_of_lt (hfa ▸ hja), ha,
      visibilityReplace_coe_add hμ, ite_eq_left hja] at h1
    have h2 := hθv N le_rfl 0 (Nat.zero_le _) (b : Label.{u})
    rw [visibilityReplace_coe, visibilityReplace_blockOf_of_lt (hfb ▸ hjb), hb,
      visibilityReplace_coe_add hμ, ite_eq_left hjb] at h2
    have hle : ((blockOf a + N : Ordinal.{u}) : Label.{u}) ≤
        ((blockOf b + ((0 : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u}) := by
      rw [coe_le_coe_iff, Nat.cast_zero, add_zero]
      exact (add_natCast_lt_of_lt (isSuccPrelimit_blockOf b) hab N).le
    have h3 := hθm hle
    rw [h1, h2, coe_le_coe_iff, Nat.cast_zero, add_zero] at h3
    have : (N : Ordinal.{u}) ≤ 0 := by
      have := (add_le_add_iff_left μ).mp (h3.trans_eq (add_zero μ).symm)
      exact this
    exact absurd (by exact_mod_cast this : N ≤ 0) (by omega)
  rcases lt_trichotomy (blockOf s) (blockOf s') with h | h | h
  · exact (key hj hj' hs hs' h).elim
  · exact h
  · exact (key hj' hj hs' hs h).elim

include hθm in
/-- **Codes read in increasing blocks lie in increasing blocks.** -/
theorem blockOf_lt_of_read {s s' μ μ' : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ)
    (hμ' : Order.IsSuccPrelimit μ') (hlt : μ < μ') {j j' : ℕ} (hj : j < N) (hj' : j' < N)
    (hs : θ (s : Label.{u}) = ((μ + j : Ordinal.{u}) : Label.{u}))
    (hs' : θ (s' : Label.{u}) = ((μ' + j' : Ordinal.{u}) : Label.{u})) :
    blockOf s < blockOf s' := by
  have hf := finNat_eq_of_read hθv hμ hj hs
  have hf' := finNat_eq_of_read hθv hμ' hj' hs'
  rcases lt_trichotomy (blockOf s) (blockOf s') with h | h | h
  · exact h
  · -- one block: `θ (λ + j)` is read in the block of `μ'`
    exfalso
    have h1 := hθv N le_rfl j hj.le (s' : Label.{u})
    rw [visibilityReplace_coe, visibilityReplace_blockOf_of_lt (hf' ▸ hj'), hs',
      visibilityReplace_coe_add hμ', ite_eq_left hj', ← h] at h1
    have hsj : blockOf s + (j : Ordinal.{u}) = s := hf ▸ blockOf_add_finNat s
    rw [hsj, hs] at h1
    have h2 := coe_inj'.mp h1
    have : μ = μ' := by
      have := congrArg blockOf h2
      rwa [blockOf_add_natCast hμ, blockOf_add_natCast hμ'] at this
    exact hlt.ne this
  · exfalso
    have hss : s' < s := by
      calc s' = blockOf s' + finNat s' := (blockOf_add_finNat s').symm
        _ < blockOf s := add_natCast_lt_of_lt (isSuccPrelimit_blockOf s) h _
        _ ≤ s := by
          conv_rhs => rw [← blockOf_add_finNat s]
          exact le_self_add
    have h3 := hθm (coe_le_coe_iff.mpr hss.le)
    rw [hs, hs', coe_le_coe_iff] at h3
    exact absurd h3 (not_le.mpr ((add_natCast_lt_of_lt hμ' hlt j).trans_le
      (le_self_add (a := μ') (b := (j' : Ordinal.{u})))))

include hθm in
/-- **Below a code read as `⊤`.**  If `θ` reads `sa` as `⊤` and `s` as `μ + j`, `j < N`, then
the block of `s` plus `N` is at most the replacement of `sa` at `N` with any value `R`. -/
theorem blockOf_add_le_of_read_top {s sa μ : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ) {j R : ℕ}
    (hj : j < N) (hs : θ (s : Label.{u}) = ((μ + j : Ordinal.{u}) : Label.{u}))
    (hsa : θ (sa : Label.{u}) = ⊤) :
    blockOf s + N ≤ Ordinal.visibilityReplace N R sa := by
  have hf := finNat_eq_of_read hθv hμ hj hs
  have hssa : s < sa := by
    by_contra hle
    have h3 := hθm (coe_le_coe_iff.mpr (not_lt.mp hle))
    rw [hs, hsa] at h3
    exact absurd (top_le_iff.mp h3) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)).ne
  rcases (blockOf_mono hssa.le).lt_or_eq with hlt | heq
  · have h1 : blockOf sa ≤ Ordinal.visibilityReplace N R sa := by
      rw [visibilityReplace_eq_blockOf]; exact le_self_add
    exact (add_natCast_lt_of_lt (isSuccPrelimit_blockOf sa) hlt N).le.trans h1
  · by_cases hfa : finNat sa < N
    · exfalso
      have h1 := hθv N le_rfl j hj.le (sa : Label.{u})
      rw [visibilityReplace_coe, visibilityReplace_blockOf_of_lt hfa, hsa, visibilityReplace_top,
        ← heq] at h1
      have hsj : blockOf s + (j : Ordinal.{u}) = s := hf ▸ blockOf_add_finNat s
      rw [hsj, hs] at h1
      exact absurd h1 (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)).ne
    · rw [visibilityReplace_blockOf_of_le (not_lt.mp hfa), heq]
      conv_rhs => rw [← blockOf_add_finNat sa]
      exact (add_le_add_iff_left _).mpr (by exact_mod_cast not_lt.mp hfa)

end Read

/-- The replacement of a code at `N` with value `R < N` has finite part at least `R`. -/
theorem le_finNat_visibilityReplace {sa : Ordinal.{u}} {R : ℕ} (hR : R < N) :
    R ≤ finNat (Ordinal.visibilityReplace N R sa) := by
  by_cases hfa : finNat sa < N
  · rw [visibilityReplace_blockOf_of_lt hfa, finNat_add_natCast (isSuccPrelimit_blockOf sa)]
  · rw [visibilityReplace_blockOf_of_le (not_lt.mp hfa)]
    omega

open Finset Label

/-- **Agreement at the cap of a reading by a reader of the maximal grade.**  The arithmetic of the
observation of the ambient: if a reader of label `z` reads `d` as `ℓ` (`min d z = min ℓ z`), the
ambient and the prescription agree capped at `c` at `ℓ` and at the reader (`min z c = min M c`),
and `d` is at most a label `w` with `min w c ≤ min M c`, then `min (min p M) c = min d c`. -/
theorem min_min_eq_of_reader {d z ℓ p M w c : Label.{u}} (hdz : min d z = min ℓ z)
    (hℓ : min ℓ c = min p c) (hzM : min z c = min M c) (hdw : d ≤ w)
    (hwM : min w c ≤ min M c) : min (min p M) c = min d c := by
  rcases le_or_gt d z with hle | hlt
  · rw [min_eq_left hle] at hdz
    rw [hdz]
    calc min (min p M) c = min (min p c) (min M c) := by rw [min_min_min_comm, min_self]
      _ = min (min ℓ c) (min z c) := by rw [hℓ, hzM]
      _ = min (min ℓ z) c := by rw [min_min_min_comm, min_self]
  · rcases le_or_gt c z with hcz | hzc
    · rw [min_eq_right (hcz.trans hlt.le)]
      rw [min_eq_right hlt.le] at hdz
      have hℓz : z ≤ ℓ := hdz ▸ min_le_left _ _
      have hpc : min p c = c := by rw [← hℓ]; exact min_eq_right (hcz.trans hℓz)
      have hMc : min M c = c := by rw [← hzM]; exact min_eq_right hcz
      rw [min_assoc, hMc, hpc]
    · exfalso
      have h1 : min w c ≤ z := hwM.trans (le_of_eq (hzM.symm.trans (min_eq_left hzc.le)))
      have h2 : z < min w c := lt_min (hlt.trans_le hdw) hzc
      exact absurd h1 (not_le.mpr h2)

end VaughtConjecture.Label

end

-- VaughtConjecture.Label.FieldLadder
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Label.BlockReading
-- import VaughtConjecture.Label.StepWitness

/-!
# The grade-one field ladder and reflection of the bottom label

Roadmap, Layer 3 ((R3) and (R4), the recognition of admitted states in a growth carrier).

A **field ladder** of height `H` is a table of grade-one rows on rungs `0, …, H - 1` and on
shadows (one per stored field).  The row of the rung `i` reads the codes
`Label.ladderSource (i + 1) j` of the ranks `j`; its **diagonal** `ladderSource t t` (`t ≥ 2`) lies
in the same block as the code `ladderSource t (t - 1)` of the preceding rank, one finite step
above it (`Label.ladderSource_diag`).  Every code is self-visible at the grade `1`
(`Label.isSelfVisible_ladderSource`), and the code of the rank `0` is `⊥`.

**Reflection of the bottom label.**  The zero set of a witness is closed under visibility
replacement, so locality at the rung `i` carries `⊥` from the rung `i - 1` to the rung `i`
(`Label.eq_bot_of_ladder_predecessor`).  Hence in every labelling local at the rungs, a positive top
rung makes every rung positive (`Label.ladder_ne_bot`), and the chart of the top rung (its witness)
is positive at every positive rank (`Label.ladder_chart_ne_bot`): it reflects `⊥` on the codes, so
a shadow read below the top rung is `⊥` exactly when its rank is `0`
(`Label.ladder_shadow_eq_bot_iff`).  A stored field of rank `0` is a field labelled `⊥`; so the
chart of the top rung reflects `⊥` on the stored fields.

**The table** (`Label.ladderRow`, `Label.LadderLawful`): the row of a cell reads the codes, at its
ceiling, of the ceilings of all cells.  Its rows are lawful on it (`Label.ladderLawful_row`), every
positive table read at the ceilings is lawful on it (`Label.ladderLawful_image`, through the chart
`Label.ladderChart` of `Label.transformsTo_ladderSource`), and every lawful labelling with a
positive top rung is read by the chart of its top rung with `⊥` exactly at the ceiling `0`
(`Label.LadderLawful.reflects`).  With several members (the cut `Label.rankCut` of their rank
vectors caps the indices, `Label.ladderIndex`), every lawful labelling is `⊥` or the chart image of
the table of the member with the largest top rung, `⊥` exactly at its index `0`
(`Label.LadderLawful.exists_shape`).

## References

The witnesses and visibility replacement are [Kni26, Definitions 2.2.3 and 2.3.9].
-/

universe u

namespace VaughtConjecture.Label

open Ordinal

/-- The **code of the rank `i`** in the row of a rung of ceiling `t`: `⊥` at the rank `0`; at the
diagonal `i ≥ t ≥ 2` the block `t - 1` at the finite part `3`; otherwise the block `min i t` at the
finite part `2`. -/
noncomputable def ladderSource (t i : ℕ) : Label.{u} :=
  if min i t = 0 then ⊥
  else if 2 ≤ t ∧ t ≤ i then ((ω * ((t - 1 : ℕ) : Ordinal.{u}) + ((3 : ℕ) : Ordinal.{u}) :
    Ordinal.{u}) : Label.{u})
  else ((ω * ((min i t : ℕ) : Ordinal.{u}) + ((2 : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})

theorem isSuccPrelimit_omega0_mul' (b : Ordinal.{u}) : Order.IsSuccPrelimit (ω * b) :=
  isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right ω b)

@[simp] theorem ladderSource_zero (t : ℕ) : ladderSource.{u} t 0 = ⊥ := by
  simp [ladderSource]

theorem ladderSource_eq_bot_iff (t i : ℕ) : ladderSource.{u} t i = ⊥ ↔ min i t = 0 := by
  unfold ladderSource
  split_ifs with h0 h1
  · simp [h0]
  · simp only [h0, iff_false]; exact WithBot.coe_ne_bot
  · simp only [h0, iff_false]; exact WithBot.coe_ne_bot

/-- Every code is self-visible at the grade `1`. -/
theorem isSelfVisible_ladderSource (t i : ℕ) : IsSelfVisible 1 (ladderSource.{u} t i) := by
  unfold ladderSource
  split_ifs
  · exact isSelfVisible_bot _
  · exact (isSelfVisible_coe_add_natCast_iff (isSuccPrelimit_omega0_mul' _)).mpr (by omega)
  · exact (isSelfVisible_coe_add_natCast_iff (isSuccPrelimit_omega0_mul' _)).mpr (by omega)

/-- **The diagonal lies one finite step above the preceding rank, in its block.** -/
theorem ladderSource_diag {t : ℕ} (ht : 2 ≤ t) :
    ladderSource.{u} t t = visibilityReplace 3 3 (ladderSource t (t - 1)) := by
  have h1 : min (t - 1) t = t - 1 := min_eq_left (Nat.sub_le t 1)
  have h2 : ¬ min (t - 1) t = 0 := by omega
  have h3 : ¬ (2 ≤ t ∧ t ≤ t - 1) := by omega
  have h4 : ¬ min t t = 0 := by omega
  have h5 : 2 ≤ t ∧ t ≤ t := ⟨ht, le_rfl⟩
  unfold ladderSource
  rw [ite_eq_right h4, ite_eq_left h5, ite_eq_right h2, ite_eq_right h3, h1,
    visibilityReplace_coe_add_natCast (isSuccPrelimit_omega0_mul' _) (by omega : 2 < 3)]

/-- The zero set of a witness is closed under visibility replacement. -/
theorem IsWitness.eq_bot_visibilityReplace {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hw : IsWitness g σ) {x : Label.{u}} (hx : σ x = ⊥) {k i : ℕ} (hi : i ≤ k) :
    σ (visibilityReplace k i x) = ⊥ := by
  rw [hw.visibilityReplace_comm x k (hx ▸ bot_le) i hi, hx, visibilityReplace_bot]

/-- **The predecessor step**: under locality at a rung `c` of ceiling `t ≥ 2`, whose row reads the
diagonal at `c` and the preceding rank at `d`, if `d` is `⊥` then so is `c`. -/
theorem eq_bot_of_ladder_predecessor {D : Type*} {row q : D → Label.{u}} {c d : D} {t : ℕ}
    (ht : 2 ≤ t) (hloc : TransformsTo (fun _ ↦ 1) row (fun v ↦ min (q v) (q c)))
    (hrc : row c = ladderSource t t) (hrd : row d = ladderSource t (t - 1)) (hd : q d = ⊥) :
    q c = ⊥ := by
  obtain ⟨g, σ, hw, hq⟩ := hloc
  have hqd := hq d
  have hqc := hq c
  simp only [hd, min_eq_left bot_le, min_self] at hqd hqc
  rw [hrd] at hqd
  rw [hqc, hrc]
  rcases min_eq_bot.mp hqd.symm with h | h
  · rw [ladderSource_diag ht, hw.eq_bot_visibilityReplace h (le_refl 3)]
    exact min_eq_left bot_le
  · rw [h, min_eq_right bot_le]

/-- **A positive top rung makes every rung positive**: in a labelling local at every rung `r i`
(`i < H`), whose row reads the diagonal at `r i` and the preceding rank at `r (i - 1)`. -/
theorem ladder_ne_bot {D : Type*} (row : D → D → Label.{u}) (q : D → Label.{u}) (r : ℕ → D)
    {H : ℕ} (hloc : ∀ i < H, TransformsTo (fun _ ↦ 1) (row (r i)) (fun v ↦ min (q v) (q (r i))))
    (hdiag : ∀ i < H, row (r i) (r i) = ladderSource (i + 1) (i + 1))
    (hpred : ∀ i < H, 0 < i → row (r i) (r (i - 1)) = ladderSource (i + 1) i)
    (htop : q (r (H - 1)) ≠ ⊥) : ∀ i < H, q (r i) ≠ ⊥ := by
  intro i hi h0
  have key : ∀ m, i + m < H → q (r (i + m)) = ⊥ := by
    intro m
    induction m with
    | zero => intro _; simpa using h0
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have h1 := hdiag (i + (m + 1)) hm
      have h2 := hpred (i + (m + 1)) hm (by omega)
      have hsub : i + (m + 1) - 1 = i + m := by omega
      rw [hsub] at h2
      have h3 : ladderSource (i + (m + 1) + 1) (i + (m + 1)) =
          ladderSource (i + (m + 1) + 1) (i + (m + 1) + 1 - 1) := by
        congr 1
      exact eq_bot_of_ladder_predecessor (t := i + (m + 1) + 1) (by omega)
        (hloc _ hm) h1 (h2.trans h3) hprev
  apply htop
  have := key (H - 1 - i) (by omega)
  rwa [show i + (H - 1 - i) = H - 1 by omega] at this

/-- **The chart of the top rung reflects `⊥` on the codes of the positive ranks**: if the top rung
`r (H - 1)` is positive and its chart `(g, σ)` reads every rung `r j` (below the top rung) through
the codes `ladderSource H (j + 1)`, then `σ` is positive at each of them. -/
theorem ladder_chart_ne_bot {D : Type*} (row : D → D → Label.{u}) (q : D → Label.{u})
    (r : ℕ → D) {H : ℕ}
    (hloc : ∀ i < H, TransformsTo (fun _ ↦ 1) (row (r i)) (fun v ↦ min (q v) (q (r i))))
    (hdiag : ∀ i < H, row (r i) (r i) = ladderSource (i + 1) (i + 1))
    (hpred : ∀ i < H, 0 < i → row (r i) (r (i - 1)) = ladderSource (i + 1) i)
    (htop : q (r (H - 1)) ≠ ⊥) {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hchart : ∀ v, min (q v) (q (r (H - 1))) = min (σ (row (r (H - 1)) v)) (g 1))
    (hleaf : ∀ j < H, row (r (H - 1)) (r j) = ladderSource H (j + 1)) :
    ∀ j < H, σ (ladderSource H (j + 1)) ≠ ⊥ ∧ g 1 ≠ ⊥ := by
  intro j hj
  have hpos := ladder_ne_bot row q r hloc hdiag hpred htop j hj
  have h := hchart (r j)
  rw [hleaf j hj] at h
  have hne : min (q (r j)) (q (r (H - 1))) ≠ ⊥ := by
    intro h0
    rcases min_eq_bot.mp h0 with h' | h'
    · exact hpos h'
    · exact htop h'
  rw [h] at hne
  exact ⟨fun h0 ↦ hne (by rw [h0, min_eq_left bot_le]),
    fun h0 ↦ hne (by rw [h0, min_eq_right bot_le])⟩

/-- **Reflection of `⊥` on the stored fields**: with a positive top rung, a shadow `s` read by the
chart of the top rung through the code of its rank `k ≤ H` is `⊥` below the top rung exactly when
its rank is `0`. -/
theorem ladder_shadow_eq_bot_iff {D : Type*} (row : D → D → Label.{u}) (q : D → Label.{u})
    (r : ℕ → D) {H : ℕ}
    (hloc : ∀ i < H, TransformsTo (fun _ ↦ 1) (row (r i)) (fun v ↦ min (q v) (q (r i))))
    (hdiag : ∀ i < H, row (r i) (r i) = ladderSource (i + 1) (i + 1))
    (hpred : ∀ i < H, 0 < i → row (r i) (r (i - 1)) = ladderSource (i + 1) i)
    (htop : q (r (H - 1)) ≠ ⊥) {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hw : IsWitness g σ)
    (hchart : ∀ v, min (q v) (q (r (H - 1))) = min (σ (row (r (H - 1)) v)) (g 1))
    (hleaf : ∀ j < H, row (r (H - 1)) (r j) = ladderSource H (j + 1))
    {s : D} {k : ℕ} (hk : k ≤ H) (hs : row (r (H - 1)) s = ladderSource H k) :
    min (q s) (q (r (H - 1))) = ⊥ ↔ k = 0 := by
  rw [hchart, hs]
  constructor
  · intro h0
    by_contra hk0
    obtain ⟨h1, h2⟩ := ladder_chart_ne_bot row q r hloc hdiag hpred htop hchart hleaf (k - 1)
      (by omega)
    rw [show k - 1 + 1 = k by omega] at h1
    rcases min_eq_bot.mp h0 with h | h
    · exact h1 h
    · exact h2 h
  · rintro rfl
    rw [ladderSource_zero, hw.map_bot, min_eq_left bot_le]

/-! ### The order of the codes -/

theorem ladderSource_block_lt {a b : ℕ} (h : a < b) (r s : ℕ) :
    ω * (a : Ordinal.{u}) + (r : Ordinal.{u}) < ω * (b : Ordinal.{u}) + (s : Ordinal.{u}) := by
  calc ω * (a : Ordinal.{u}) + (r : Ordinal.{u}) < ω * (a : Ordinal.{u}) + ω :=
        (add_lt_add_iff_left _).mpr (natCast_lt_omega0 r)
    _ = ω * ((a : Ordinal.{u}) + 1) := by rw [mul_add, mul_one]
    _ ≤ ω * (b : Ordinal.{u}) := mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt h) _
    _ ≤ ω * (b : Ordinal.{u}) + (s : Ordinal.{u}) := le_self_add

/-- The codes depend on the rank only up to the ceiling. -/
theorem ladderSource_min (t i : ℕ) : ladderSource.{u} t (min i t) = ladderSource t i := by
  simp only [ladderSource, min_assoc, min_self, le_min_iff, le_refl, and_true]

/-- **The codes of the positive ranks up to the ceiling increase strictly.** -/
theorem ladderSource_lt {t m m' : ℕ} (h1 : 1 ≤ m) (hmm : m < m') (hm' : m' ≤ t) :
    ladderSource.{u} t m < ladderSource t m' := by
  have hm0 : ¬ min m t = 0 := by omega
  have hm'0 : ¬ min m' t = 0 := by omega
  have hnd : ¬ (2 ≤ t ∧ t ≤ m) := by omega
  have hmin : min m t = m := min_eq_left (by omega)
  have hmin' : min m' t = m' := min_eq_left hm'
  unfold ladderSource
  rw [ite_eq_right hm0, ite_eq_right hm'0, ite_eq_right hnd, hmin, hmin']
  split_ifs with hd
  · rw [Label.coe_lt_coe_iff]
    rcases Nat.lt_or_ge m (t - 1) with hlt | hge
    · exact ladderSource_block_lt hlt 2 3
    · have : m = t - 1 := by omega
      subst this
      exact (add_lt_add_iff_left _).mpr (by exact_mod_cast (by omega : 2 < 3))
  · rw [Label.coe_lt_coe_iff]
    exact ladderSource_block_lt hmm 2 2

/-- **The order of the codes**: for a positive rank `m ≤ t`, the code of `m` is at most the code
of `i` exactly when `m ≤ min i t`. -/
theorem ladderSource_le_iff {t m : ℕ} (h1 : 1 ≤ m) (hmt : m ≤ t) (i : ℕ) :
    ladderSource.{u} t m ≤ ladderSource t i ↔ m ≤ min i t := by
  rw [← ladderSource_min t i]
  set i' := min i t with hi'
  have hi't : i' ≤ t := min_le_right _ _
  rcases Nat.lt_trichotomy m i' with h | h | h
  · exact ⟨fun _ ↦ h.le, fun _ ↦ (ladderSource_lt h1 h hi't).le⟩
  · subst h; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · refine ⟨fun hle ↦ ?_, fun hle ↦ absurd hle (not_le.mpr h)⟩
    rcases Nat.eq_zero_or_pos i' with h0 | hpos
    · rw [h0, ladderSource_zero, le_bot_iff, ladderSource_eq_bot_iff] at hle
      omega
    · exact absurd hle (not_le.mpr (ladderSource_lt hpos h hmt))

/-- The codes are monotone in the rank. -/
theorem monotone_ladderSource (t : ℕ) : Monotone (ladderSource.{u} t) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos (min i t) with h0 | hpos
  · rw [(ladderSource_eq_bot_iff t i).mpr h0]; exact bot_le
  · rw [← ladderSource_min t i]
    exact (ladderSource_le_iff hpos (min_le_right _ _) j).mpr (min_le_min_right _ hij)

/-- Every code is self-visible at the grade `2`. -/
theorem isSelfVisible_two_ladderSource (t i : ℕ) : IsSelfVisible 2 (ladderSource.{u} t i) := by
  unfold ladderSource
  split_ifs
  · exact isSelfVisible_bot _
  · exact (isSelfVisible_coe_add_natCast_iff (isSuccPrelimit_omega0_mul' _)).mpr (by omega)
  · exact (isSelfVisible_coe_add_natCast_iff (isSuccPrelimit_omega0_mul' _)).mpr (by omega)

/-- A positive code is at least `ω`. -/
theorem omega0_le_ladderSource {t i : ℕ} (h : min i t ≠ 0) :
    ((ω : Ordinal.{u}) : Label.{u}) ≤ ladderSource t i := by
  unfold ladderSource
  rw [ite_eq_right h]
  split_ifs with hd
  · rw [Label.coe_le_coe_iff]
    calc (ω : Ordinal.{u}) = ω * ((1 : ℕ) : Ordinal.{u}) := by simp
      _ ≤ ω * ((t - 1 : ℕ) : Ordinal.{u}) := mul_le_mul_right (by exact_mod_cast (by omega)) _
      _ ≤ _ := le_self_add
  · rw [Label.coe_le_coe_iff]
    calc (ω : Ordinal.{u}) = ω * ((1 : ℕ) : Ordinal.{u}) := by simp
      _ ≤ ω * ((min i t : ℕ) : Ordinal.{u}) :=
          mul_le_mul_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) _
      _ ≤ _ := le_self_add

/-! ### The chart of a positive table -/

/-- The number of positive ranks up to `t` whose code is at most `x`. -/
noncomputable def ladderCount (t : ℕ) (x : Label.{u}) : ℕ :=
  ((Finset.range t).filter fun m ↦ ladderSource.{u} t (m + 1) ≤ x).card

theorem ladderCount_le (t : ℕ) (x : Label.{u}) : ladderCount t x ≤ t :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem monotone_ladderCount (t : ℕ) : Monotone (ladderCount.{u} t) := fun _ _ hxy ↦
  Finset.card_le_card fun m hm ↦ by
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.trans hxy⟩

/-- The count at a code is its rank up to the ceiling. -/
theorem ladderCount_ladderSource (t i : ℕ) : ladderCount t (ladderSource.{u} t i) = min i t := by
  have h : ((Finset.range t).filter fun m ↦ ladderSource.{u} t (m + 1) ≤ ladderSource t i) =
      Finset.range (min i t) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hmt, hle⟩
      have := (ladderSource_le_iff (by omega) (by omega) i).mp hle
      omega
    · intro hm
      refine ⟨by omega, (ladderSource_le_iff (by omega) (by omega) i).mpr (by omega)⟩
  rw [ladderCount, h, Finset.card_range]

/-- The count is unchanged by visibility replacement at a threshold at most `1`. -/
theorem ladderCount_visibilityReplace {k i : ℕ} (hk : k ≤ 1) (hi : i ≤ k) (t : ℕ)
    (x : Label.{u}) : ladderCount t (visibilityReplace k i x) = ladderCount t x := by
  unfold ladderCount
  congr 1
  exact Finset.filter_congr fun m _ ↦
    (isSelfVisible_two_ladderSource t (m + 1)).le_visibilityReplace_iff hk hi x

/-- Visibility replacement keeps a label below `ω` exactly when it was below. -/
theorem visibilityReplace_lt_omega0_iff (k i : ℕ) (x : Label.{u}) :
    visibilityReplace k i x < ((ω : Ordinal.{u}) : Label.{u}) ↔
      x < ((ω : Ordinal.{u}) : Label.{u}) := by
  induction x using recBotCoeTop with
  | bot => simp
  | top => simp
  | coe o =>
    rw [visibilityReplace_coe, coe_lt_coe_iff, coe_lt_coe_iff]
    exact Ordinal.visibilityReplace_lt_iff isSuccLimit_omega0.isSuccPrelimit k i

/-- **The chart of a positive table** `f` at the ceiling `t`: `⊥` below `ω`, and above it `f` at
the number of codes below, at least `1`. -/
noncomputable def ladderChart (t : ℕ) (f : ℕ → Label.{u}) (x : Label.{u}) : Label.{u} :=
  if x < ((ω : Ordinal.{u}) : Label.{u}) then ⊥ else f (max 1 (ladderCount t x))

/-- **A positive table is the image of the codes under a witness** at the grade `1`: for `f`
monotone, `⊥` at `0`, self-visible at `1` and positive at the ranks `1, …, t`, the codes of any
ranks `a` transform to the table `f` at those ranks capped at `t`. -/
theorem transformsTo_ladderSource {D : Type*} (a : D → ℕ) {t : ℕ} (ht : 1 ≤ t)
    {f : ℕ → Label.{u}} (hf : Monotone f) (h0 : f 0 = ⊥) (hv : ∀ i, IsSelfVisible 1 (f i))
    (hp : ∀ i, 0 < i → i ≤ t → f i ≠ ⊥) :
    TransformsTo (fun _ ↦ 1) (fun d ↦ ladderSource t (a d)) (fun d ↦ f (min (a d) t)) := by
  have hpos (x : Label.{u}) : f (max 1 (ladderCount t x)) ≠ ⊥ :=
    hp _ (by omega) (max_le ht (ladderCount_le t x))
  have hzero (x : Label.{u}) : ladderChart t f x = ⊥ ↔ x < ((ω : Ordinal.{u}) : Label.{u}) := by
    unfold ladderChart
    split_ifs with hx
    · exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (hpos x), fun h ↦ absurd h hx⟩
  refine ⟨stepSuppressor 1, ladderChart t f, ⟨(IsWitness.id_step 1).antitone,
    (IsWitness.id_step 1).isSelfVisible, by simp [ladderChart], fun x y hxy ↦ ?_,
    fun x k hg i hi ↦ ?_⟩, fun d ↦ ?_⟩
  · unfold ladderChart
    by_cases hx : x < ((ω : Ordinal.{u}) : Label.{u})
    · rw [ite_eq_left hx]; exact bot_le
    · have hy : ¬ y < ((ω : Ordinal.{u}) : Label.{u}) := fun hy ↦ hx (lt_of_le_of_lt hxy hy)
      rw [ite_eq_right hx, ite_eq_right hy]
      exact hf (max_le_max le_rfl (monotone_ladderCount t hxy))
  · by_cases hk : k ≤ 1
    · have hlt := visibilityReplace_lt_omega0_iff k i x
      unfold ladderChart
      by_cases hx : x < ((ω : Ordinal.{u}) : Label.{u})
      · rw [ite_eq_left (hlt.mpr hx), ite_eq_left hx, visibilityReplace_bot]
      · rw [ite_eq_right (mt hlt.mp hx), ite_eq_right hx, ladderCount_visibilityReplace hk hi,
          ((hv _).mono hk).visibilityReplace_eq]
    · rw [stepSuppressor_of_lt (by omega), le_bot_iff] at hg
      have hx := (hzero x).mp hg
      rw [hg, visibilityReplace_bot, hzero]
      exact (visibilityReplace_lt_omega0_iff k i x).mpr hx
  · simp only [stepSuppressor_of_le le_rfl, min_top_right]
    by_cases h : min (a d) t = 0
    · rw [h, h0, (ladderSource_eq_bot_iff t (a d)).mpr h]
      exact ((hzero ⊥).mpr (WithBot.bot_lt_coe _)).symm
    · unfold ladderChart
      rw [ite_eq_right (not_lt.mpr (omega0_le_ladderSource h)), ladderCount_ladderSource,
        max_eq_right (Nat.one_le_iff_ne_zero.mpr h)]

/-! ### Agreement of rank vectors -/

section Cut

variable {X : Type*}

/-- Two rank vectors **agree up to `k`**: equal at every field capped at `k`. -/
def RankAgree (a b : X → ℕ) (k : ℕ) : Prop := ∀ d, min (a d) k = min (b d) k

theorem RankAgree.mono {a b : X → ℕ} {k l : ℕ} (h : RankAgree a b k) (hl : l ≤ k) :
    RankAgree a b l := fun d ↦ by
  have hh := congrArg (fun z ↦ min z l) (h d)
  simpa only [min_assoc, min_eq_right hl] using hh

open Classical in
/-- The **cut** of two rank vectors at the height `H`: the largest `k ≤ H` up to which they
agree. -/
noncomputable def rankCut (H : ℕ) (a b : X → ℕ) : ℕ :=
  ((Finset.range (H + 1)).filter (RankAgree a b)).sup id

theorem rankCut_le (H : ℕ) (a b : X → ℕ) : rankCut H a b ≤ H := by
  classical
  refine Finset.sup_le fun k hk ↦ ?_
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

theorem le_rankCut {H k : ℕ} {a b : X → ℕ} (hk : k ≤ H) (h : RankAgree a b k) :
    k ≤ rankCut H a b := by
  classical
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), h⟩)

theorem rankAgree_rankCut (H : ℕ) (a b : X → ℕ) : RankAgree a b (rankCut H a b) := by
  classical
  have hn : ((Finset.range (H + 1)).filter (RankAgree a b)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨by simp, fun _ ↦ by simp⟩⟩
  obtain ⟨k, hk, he⟩ := Finset.sup_mem_of_nonempty (f := id) hn
  have ha := (Finset.mem_filter.mp hk).2
  change k = rankCut H a b at he
  exact he ▸ ha

theorem rankCut_symm (H : ℕ) (a b : X → ℕ) : rankCut H a b = rankCut H b a :=
  le_antisymm (le_rankCut (rankCut_le H a b) fun d ↦ (rankAgree_rankCut H a b d).symm)
    (le_rankCut (rankCut_le H b a) fun d ↦ (rankAgree_rankCut H b a d).symm)

theorem rankCut_self (H : ℕ) (a : X → ℕ) : rankCut H a a = H :=
  le_antisymm (rankCut_le H a a) (le_rankCut le_rfl fun _ ↦ rfl)

theorem rankCut_triangle (H : ℕ) (a b c : X → ℕ) :
    min (rankCut H a b) (rankCut H b c) ≤ rankCut H a c :=
  le_rankCut ((min_le_left _ _).trans (rankCut_le H a b)) fun d ↦
    ((rankAgree_rankCut H a b).mono (min_le_left _ _) d).trans
      ((rankAgree_rankCut H b c).mono (min_le_right _ _) d)

/-- The cut seen from two vectors agrees capped at their own cut. -/
theorem rankCut_cross (H : ℕ) (a b c : X → ℕ) :
    min (rankCut H a c) (rankCut H a b) = min (rankCut H b c) (rankCut H a b) := by
  have h1 := rankCut_triangle H a b c
  have h2 := rankCut_triangle H b a c
  rw [rankCut_symm H b a] at h2
  omega

end Cut

/-! ### The ladder table -/

section Table

variable {Q X D : Type*} (H : ℕ) (prof : Q → X → ℕ) (parent : D → Q) (ceil : D → ℕ)

/-- The **index** of a cell `v` for the member `a`: its ceiling, capped at the cut of the rank
vectors of `a` and of the parent of `v`. -/
noncomputable def ladderIndex (a : Q) (v : D) : ℕ :=
  min (rankCut H (prof a) (prof (parent v))) (ceil v)

/-- The **row** of a cell `c` of the ladder table: the codes, at the ceiling of `c`, of the
indices of the cells for the parent of `c`.  A rung `i` has ceiling `i + 1`; a shadow of a field
has the rank of the field in its parent. -/
noncomputable def ladderRow (c v : D) : Label.{u} :=
  ladderSource (ceil c) (ladderIndex H prof parent ceil (parent c) v)

/-- A labelling of the ladder table **lawful at the grade `1`**: self-visible at `1`, and local at
every cell with respect to its row. -/
def LadderLawful (q : D → Label.{u}) : Prop :=
  (∀ v, IsSelfVisible 1 (q v)) ∧
    ∀ c, TransformsTo (fun _ ↦ 1) (ladderRow.{u} H prof parent ceil c) fun v ↦ min (q v) (q c)

variable {H prof parent ceil}

theorem ladderIndex_le (a : Q) (v : D) : ladderIndex H prof parent ceil a v ≤ H :=
  (min_le_left _ _).trans (rankCut_le _ _ _)

/-- The indices for two members agree capped at the cut of their rank vectors. -/
theorem ladderIndex_agree (a b : Q) (v : D) :
    min (ladderIndex H prof parent ceil a v) (rankCut H (prof a) (prof b)) =
      min (ladderIndex H prof parent ceil b v) (rankCut H (prof a) (prof b)) := by
  unfold ladderIndex
  have h := rankCut_cross H (prof a) (prof b) (prof (parent v))
  calc min (min (rankCut H (prof a) (prof (parent v))) (ceil v)) (rankCut H (prof a) (prof b))
      = min (min (rankCut H (prof a) (prof (parent v))) (rankCut H (prof a) (prof b)))
          (ceil v) := by ac_rfl
    _ = min (min (rankCut H (prof b) (prof (parent v))) (rankCut H (prof a) (prof b)))
          (ceil v) := by rw [h]
    _ = _ := by ac_rfl

/-- At its own parent a cell's index is its ceiling. -/
theorem ladderIndex_parent (hceil : ∀ v, ceil v ≤ H) (v : D) :
    ladderIndex H prof parent ceil (parent v) v = ceil v := by
  rw [ladderIndex, rankCut_self, min_eq_right (hceil v)]

/-- **Rendering**: a positive table `f` read at the indices of a member `a` is lawful on the
ladder table. -/
theorem ladderLawful_image (a : Q) {f : ℕ → Label.{u}}
    (hf : Monotone f) (h0 : f 0 = ⊥) (hv : ∀ i, IsSelfVisible 1 (f i))
    (hp : ∀ i, 0 < i → i ≤ H → f i ≠ ⊥) :
    LadderLawful H prof parent ceil fun v ↦ f (ladderIndex H prof parent ceil a v) := by
  refine ⟨fun v ↦ hv _, fun c ↦ ?_⟩
  set e := ladderIndex H prof parent ceil a c with he
  have hec : e ≤ ceil c := min_le_right _ _
  have hecut : e ≤ rankCut H (prof a) (prof (parent c)) := min_le_left _ _
  have hmin (v : D) : min (ladderIndex H prof parent ceil a v) e =
      min (ladderIndex H prof parent ceil (parent c) v) e := by
    rw [← min_eq_right hecut, ← min_assoc, ladderIndex_agree a (parent c) v, min_assoc]
  have hfun : (fun v ↦ min (f (ladderIndex H prof parent ceil a v)) (f e)) =
      fun v ↦ f (min (min (ladderIndex H prof parent ceil (parent c) v) (ceil c)) e) := by
    funext v
    rw [← hf.map_min, hmin, min_assoc, min_eq_right hec]
  rw [hfun]
  by_cases he0 : e = 0
  · have hz : (fun v ↦ f (min (min (ladderIndex H prof parent ceil (parent c) v) (ceil c)) e)) =
        fun _ ↦ (⊥ : Label.{u}) := by funext v; rw [he0, Nat.min_zero, h0]
    rw [hz]
    exact TransformsTo.bot _ _
  · exact transformsTo_ladderSource (ladderIndex H prof parent ceil (parent c)) (t := ceil c)
      (by omega) (f := fun i ↦ f (min i e)) (fun _ _ h ↦ hf (min_le_min_right _ h)) (by simp [h0])
      (fun _ ↦ hv _) fun i hi _ ↦ hp _ (by omega) ((min_le_right _ _).trans (ladderIndex_le a c))

/-- **Every row of the ladder table is lawful on the table**: the rows are consistent. -/
theorem ladderLawful_row (c : D) :
    LadderLawful.{u} H prof parent ceil (ladderRow H prof parent ceil c) := by
  by_cases hc : ceil c = 0
  · have he : ladderRow.{u} H prof parent ceil c = fun _ ↦ ⊥ := by
      funext v
      rw [ladderRow, (ladderSource_eq_bot_iff _ _).mpr (by rw [hc]; exact Nat.min_zero _)]
    rw [he]
    refine ⟨fun _ ↦ isSelfVisible_bot _, fun _ ↦ ?_⟩
    simp only [min_self]
    exact TransformsTo.bot _ _
  · exact ladderLawful_image (parent c) (monotone_ladderSource _) (ladderSource_zero _)
      (isSelfVisible_ladderSource _) fun i hi _ h0 ↦ by
        rw [ladderSource_eq_bot_iff] at h0
        omega

/-- **Reflection of `⊥` by the chart of a top rung.**  Let a member `a` have rungs `r i`
(`i < H`, `H ≥ 1`) of ceiling `i + 1`.  In every labelling lawful on the ladder table with a
positive top rung `r (H - 1)`, the chart `(g, σ)` of the top rung reads every cell `v` (below the
top rung) through the code of its index for `a`, and `v` is `⊥` below the top rung exactly when
that index is `0`. -/
theorem LadderLawful.reflects (hH : 0 < H) (hceil : ∀ v, ceil v ≤ H) (a : Q) (r : ℕ → D)
    (hpr : ∀ i < H, parent (r i) = a) (hr : ∀ i < H, ceil (r i) = i + 1) {q : D → Label.{u}}
    (hq : LadderLawful H prof parent ceil q) (htop : q (r (H - 1)) ≠ ⊥) :
    ∃ (g : ℕ → Label.{u}) (σ : Label.{u} → Label.{u}), IsWitness g σ ∧
      (∀ v, min (q v) (q (r (H - 1))) =
        min (σ (ladderSource H (ladderIndex H prof parent ceil a v))) (g 1)) ∧
      ∀ v, min (q v) (q (r (H - 1))) = ⊥ ↔ ladderIndex H prof parent ceil a v = 0 := by
  obtain ⟨g, σ, hw, hch⟩ := hq.2 (r (H - 1))
  have htopc : ceil (r (H - 1)) = H := by rw [hr _ (by omega)]; omega
  have hidx (i : ℕ) (hi : i < H) : ladderIndex H prof parent ceil a (r i) = i + 1 := by
    rw [← hpr i hi, ladderIndex_parent hceil, hr i hi]
  have hrow (v : D) : ladderRow.{u} H prof parent ceil (r (H - 1)) v =
      ladderSource H (ladderIndex H prof parent ceil a v) := by
    rw [ladderRow, htopc, hpr _ (by omega)]
  have hchart (v : D) : min (q v) (q (r (H - 1))) =
      min (σ (ladderRow H prof parent ceil (r (H - 1)) v)) (g 1) := hch v
  refine ⟨g, σ, hw, fun v ↦ (hchart v).trans (by rw [hrow]), fun v ↦ ?_⟩
  exact ladder_shadow_eq_bot_iff (ladderRow H prof parent ceil) q r (fun i _ ↦ hq.2 (r i))
    (fun i hi ↦ by rw [ladderRow, hr i hi, hpr i hi, hidx i hi])
    (fun i hi hi0 ↦ by
      rw [ladderRow, hr i hi, hpr i hi, hidx (i - 1) (by omega)]
      congr 1; omega)
    htop hw hchart (fun j hj ↦ by rw [hrow, hidx j hj]) (ladderIndex_le a v) (hrow v)

/-- **Every cell lies below the top rung of its parent** in a lawful labelling: the row of a cell
reads the top rung of its parent as itself. -/
theorem LadderLawful.le_top (hceil : ∀ v, ceil v ≤ H) (top : Q → D)
    (hpt : ∀ a, parent (top a) = a) (htc : ∀ a, ceil (top a) = H) {q : D → Label.{u}}
    (hq : LadderLawful H prof parent ceil q) (c : D) : q c ≤ q (top (parent c)) := by
  obtain ⟨g, σ, -, hr⟩ := hq.2 c
  have he : ladderRow.{u} H prof parent ceil c (top (parent c)) =
      ladderRow H prof parent ceil c c := by
    rw [ladderRow, ladderRow, ladderIndex_parent hceil, ladderIndex, hpt, rankCut_self, htc,
      min_self, ← ladderSource_min (ceil c) H, min_eq_right (hceil c)]
  have h1 := hr (top (parent c))
  have h2 := hr c
  simp only [min_self] at h2
  rw [he, ← h2] at h1
  exact min_eq_right_iff.mp h1

/-- **Recognition on the ladder table**: every labelling lawful on the table is `⊥`, or for the
member `a` with the largest top rung it is the image, under the chart `(g, σ)` of that top rung, of
the codes of the indices for `a`, with `⊥` exactly at the index `0`.  The members have rungs
`r a i` of ceiling `i + 1` (`i < H`, `H ≥ 1`). -/
theorem LadderLawful.exists_shape [Finite Q] [Nonempty Q] (hH : 0 < H)
    (hceil : ∀ v, ceil v ≤ H) (r : Q → ℕ → D) (hpr : ∀ a, ∀ i < H, parent (r a i) = a)
    (hr : ∀ a, ∀ i < H, ceil (r a i) = i + 1) {q : D → Label.{u}}
    (hq : LadderLawful H prof parent ceil q) :
    (∀ v, q v = ⊥) ∨ ∃ (a : Q) (g : ℕ → Label.{u}) (σ : Label.{u} → Label.{u}),
      IsWitness g σ ∧
      (∀ v, q v = min (σ (ladderSource H (ladderIndex H prof parent ceil a v))) (g 1)) ∧
      ∀ v, q v = ⊥ ↔ ladderIndex H prof parent ceil a v = 0 := by
  have := Fintype.ofFinite Q
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a : Q ↦ q (r a (H - 1)))
    Finset.univ_nonempty
  have hdom (v : D) : q v ≤ q (r a (H - 1)) :=
    (hq.le_top hceil (fun b ↦ r b (H - 1)) (fun b ↦ hpr b _ (by omega))
      (fun b ↦ by rw [hr b _ (by omega)]; omega) v).trans (ha (parent v) (Finset.mem_univ _))
  by_cases htop : q (r a (H - 1)) = ⊥
  · exact Or.inl fun v ↦ le_bot_iff.mp (htop ▸ hdom v)
  obtain ⟨g, σ, hw, hch, hbot⟩ := hq.reflects hH hceil a (r a) (hpr a) (hr a) htop
  refine Or.inr ⟨a, g, σ, hw, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [← hch v, min_eq_left (hdom v)]
  · rw [← hbot v, min_eq_left (hdom v)]

end Table

end VaughtConjecture.Label

end

-- VaughtConjecture.Extension.LadderBase
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FieldLayer
-- import VaughtConjecture.Label.FieldLadder

/-!
# The padded grade-one base: a scheme carrying the field ladder

Roadmap, Layer 3 ((R3) and (R4), the first layer of the recognizing growth carrier).

Let `S` be a scheme on `n` points with no cell above `(univ, 1)` (no cell of full scope), `Q` a
finite family of **members**, each with a rank vector `prof a : Fin S.card → ℕ` on all the cells of
`S` (the **complete table**: every cell, every grade), bounded by a height `H ≥ 1`.  The
**ladder base** (`Scheme.ladderBase`) appends to `S`, at `(univ, 1)`, the ladder points of
`Label.FieldLadder`: for each member `a`, the rungs `(a, i)` (`i < H`, ceiling `i + 1`) and the
shadows `(a, d)` of all cells `d` of `S` (ceiling `prof a d`). The row of a ladder point `c` of
member `a` reads the code (`Label.ladderSource`), at the ceiling of `c`, of the **base index** of
`a` (`Scheme.baseIndex`): at a ladder point its index `Label.ladderIndex` (the ceiling capped at
the cut of the rank vectors), at an old cell `d` of grade one the reader's own rank `prof a d`.
Base indices for two members agree capped at the cut of their rank vectors
(`Scheme.baseIndex_agree`, from `Label.rankAgree_rankCut` and `Label.ladderIndex_agree`).

## Main statements

* `Scheme.isLawful_baseRow`, `Scheme.isConsistent_ladderBase`: **consistency** — every row of a
  ladder point is lawful, given the **rank tables are lawful at grade one**
  (`Scheme.RankTablesLawful`: for each member, every positive table read at the member's ranks on
  the cells of grade one, `⊥` above, is lawful on `S`).
* `Scheme.isWellFormed_ladderBase`, `Scheme.isCoded_ladderBase`.
* `Scheme.isLawfulBelow_ladderBase_iff`, `Scheme.cappedLift_ladderBase_iff`: **off `(univ, 1)` the
  base is `S`**: lawfulness and capped lifts below pairs not above `(univ, 1)`, in particular from
  and between the original faces, are those of `S`.
* `Scheme.ladderLawful_of_isLawful`, `Scheme.ladderBase_exists_shape`: **recognition on the
  ladder** — every lawful section of the base, read on the ladder points, is lawful on the ladder
  table (`Label.LadderLawful`), hence is `⊥` there or the chart image of the table of the member
  with the largest top rung, `⊥` exactly at its index `0` (`Label.LadderLawful.exists_shape`).

## References

Witnesses and visibility replacement are [Kni26, Definitions 2.2.3 and 2.3.9].
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} (S : Scheme.{u} n) (Q : Type) [Fintype Q] (H : ℕ)

/-- The **ladder points**: for each member, the rungs and the shadows of all cells of `S`. -/
abbrev LadderPt : Type := Q × (Fin H ⊕ Fin S.card)

/-- The number of ladder points. -/
noncomputable abbrev ladderCard : ℕ := Fintype.card (LadderPt S Q H)

/-- The enumeration of the ladder points. -/
noncomputable def ladderEquiv : LadderPt S Q H ≃ Fin (ladderCard S Q H) := Fintype.equivFin _

variable {S Q} (prof : Q → Fin S.card → ℕ)

/-- The **ceiling** of a ladder point: `i + 1` at the rung `i`, the rank of the cell at a
shadow. -/
def ladderCeil {H : ℕ} (p : LadderPt S Q H) : ℕ :=
  Sum.elim (fun i : Fin H ↦ i.1 + 1) (fun d ↦ prof p.1 d) p.2

/-- The **base index** of the member `a` at a cell of the base: its rank at an old cell, the
ladder index at a ladder point. -/
noncomputable def baseIndex (a : Q) : Fin (S.card + ladderCard S Q H) → ℕ :=
  Fin.append (fun d ↦ prof a d)
    fun j ↦ ladderIndex H prof Prod.fst (ladderCeil prof) a ((ladderEquiv S Q H).symm j)

/-- The **row of a ladder point** of the base: the codes, at its ceiling, of the base indices of
its member, `⊥` at the old cells of grade other than one. -/
noncomputable def baseRow (i : Fin (ladderCard S Q H)) (t : Fin (S.card + ladderCard S Q H)) :
    Label.{u} :=
  Fin.append (fun d ↦ if S.toCellScheme.grade d = 1 then
      ladderSource (ladderCeil prof ((ladderEquiv S Q H).symm i))
        (baseIndex H prof ((ladderEquiv S Q H).symm i).1 (Fin.castAdd _ d)) else ⊥)
    (fun j ↦ ladderSource (ladderCeil prof ((ladderEquiv S Q H).symm i))
      (baseIndex H prof ((ladderEquiv S Q H).symm i).1 (Fin.natAdd _ j))) t

variable (S) in
/-- The scheme has no cell of full scope at grade one or above. -/
abbrev NoFullOne : Prop := ∀ d, ¬ ((univ : Finset (Fin n)), 1) ≤ S.toCellScheme.gradedIndex d

/-- **The ladder base**: `S` with the ladder points at `(univ, 1)`. -/
noncomputable abbrev ladderBase (hS : S.NoFullOne) : Scheme.{u} n :=
  S.appendFullCells 1 (ladderCard S Q H) (baseRow H prof) hS

/-! ### The base index -/

variable {H}

@[simp] theorem baseIndex_castAdd (a : Q) (d : Fin S.card) :
    baseIndex H prof a (Fin.castAdd _ d) = prof a d := Fin.append_left _ _ d

@[simp] theorem baseIndex_natAdd (a : Q) (j : Fin (ladderCard S Q H)) :
    baseIndex H prof a (Fin.natAdd _ j) =
      ladderIndex H prof Prod.fst (ladderCeil prof) a ((ladderEquiv S Q H).symm j) :=
  Fin.append_right _ _ j

variable {prof}

omit [Fintype Q] in
theorem ladderCeil_le (hprof : ∀ a d, prof a d ≤ H) (p : LadderPt S Q H) :
    ladderCeil prof p ≤ H := by
  rcases p with ⟨a, i | d⟩
  · exact i.isLt
  · exact hprof a d

theorem baseIndex_le (hprof : ∀ a d, prof a d ≤ H) (a : Q) (t : Fin (S.card + ladderCard S Q H)) :
    baseIndex H prof a t ≤ H := by
  induction t using Fin.addCases with
  | left d => rw [baseIndex_castAdd]; exact hprof a d
  | right j => rw [baseIndex_natAdd]; exact ladderIndex_le a _

/-- **Base indices of two members agree capped at the cut of their rank vectors.** -/
theorem baseIndex_agree (a b : Q) (t : Fin (S.card + ladderCard S Q H)) :
    min (baseIndex H prof a t) (rankCut H (prof a) (prof b)) =
      min (baseIndex H prof b t) (rankCut H (prof a) (prof b)) := by
  induction t using Fin.addCases with
  | left d => rw [baseIndex_castAdd, baseIndex_castAdd]; exact rankAgree_rankCut H _ _ d
  | right j => rw [baseIndex_natAdd, baseIndex_natAdd]; exact ladderIndex_agree a b _

/-- At its own ladder point a member's base index is the ceiling. -/
theorem baseIndex_self (hprof : ∀ a d, prof a d ≤ H) (p : LadderPt S Q H) :
    baseIndex H prof p.1 (Fin.natAdd _ (ladderEquiv S Q H p)) = ladderCeil prof p := by
  rw [baseIndex_natAdd, Equiv.symm_apply_apply]
  exact ladderIndex_parent (ladderCeil_le hprof) p

/-- A cell below `(univ, 1)` has grade one. -/
theorem grade_eq_one_of_mem_below {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    {t : Fin (S.card + ladderCard S Q H)}
    (ht : t ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1)) :
    (ladderBase H prof hS).toCellScheme.grade t = 1 := by
  have h1 : (ladderBase H prof hS).toCellScheme.grade t ≤ 1 := ht.2
  have h2 : 0 < (ladderBase H prof hS).toCellScheme.grade t := by
    induction t using Fin.addCases with
    | left d =>
      rw [appendFullCellsScheme_grade_castAdd]
      exact hwf.isWellFormed.grade_pos d
    | right j => rw [appendFullCellsScheme_grade_natAdd]; omega
  omega

/-- On the cells below `(univ, 1)` the row of a ladder point is the code of the base index. -/
theorem baseRow_of_mem {hS : S.NoFullOne} (hwf : S.IsWellFormed) (i : Fin (ladderCard S Q H))
    {t : Fin (S.card + ladderCard S Q H)}
    (ht : t ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1)) :
    baseRow H prof i t = ladderSource (ladderCeil prof ((ladderEquiv S Q H).symm i))
      (baseIndex H prof ((ladderEquiv S Q H).symm i).1 t) := by
  have hg := grade_eq_one_of_mem_below hwf ht
  induction t using Fin.addCases with
  | left d =>
    rw [appendFullCellsScheme_grade_castAdd] at hg
    unfold baseRow
    rw [Fin.append_left, ite_eq_left hg]
  | right j => unfold baseRow; rw [Fin.append_right]

/-! ### Consistency -/

variable (S H prof) in
/-- **The rank tables are lawful at grade one**: for each member, every positive table `f`
(monotone, `⊥` at `0`, self-visible at grade one, positive at `1, …, H`) read at the member's ranks
on the cells of grade one, `⊥` above, is a lawful section of `S`. -/
def RankTablesLawful : Prop :=
  ∀ (a : Q) (f : ℕ → Label.{u}), Monotone f → f 0 = ⊥ → (∀ i, IsSelfVisible 1 (f i)) →
    (∀ i, 0 < i → i ≤ H → f i ≠ ⊥) →
    S.rows.IsLawful fun d ↦ if S.toCellScheme.grade d = 1 then f (prof a d) else ⊥

/-- **The row of every ladder point is a lawful section of the base**, given lawful rank
tables. -/
theorem isLawful_baseRow {hS : S.NoFullOne} (hwf : S.IsWellFormed) (hH : 0 < H)
    (hprof : ∀ a d, prof a d ≤ H) (hrank : RankTablesLawful S H prof)
    (i : Fin (ladderCard S Q H)) : (ladderBase H prof hS).rows.IsLawful (baseRow H prof i) := by
  classical
  set c := (ladderEquiv S Q H).symm i with hc
  set a := c.1 with ha
  set tc := ladderCeil prof c with htc
  -- the positive table of the row
  by_cases htc0 : tc = 0
  · -- the zero row
    have hz : baseRow H prof i = fun _ ↦ ⊥ := by
      funext t
      unfold baseRow
      induction t using Fin.addCases with
      | left d =>
        rw [Fin.append_left]
        split_ifs
        · rw [← hc, ← htc, htc0, (ladderSource_eq_bot_iff _ _).mpr (Nat.min_zero _)]
        · rfl
      | right j =>
        rw [Fin.append_right, ← hc, ← htc, htc0, (ladderSource_eq_bot_iff _ _).mpr (Nat.min_zero _)]
    rw [hz]
    exact CellScheme.Rows.isLawful_const_bot
  have hpos (k : ℕ) (hk : 0 < k) (_ : k ≤ H) : ladderSource.{u} tc k ≠ ⊥ := fun h0 ↦ by
    rw [ladderSource_eq_bot_iff] at h0; omega
  refine isLawful_appendFullCells ?_ (fun j ↦ by
      unfold baseRow; rw [Fin.append_right]; exact isSelfVisible_ladderSource _ _)
    (fun i' ↦ ?_) (fun s hs ↦ ?_)
  · -- on the old cells: a rank table
    have h := hrank a (ladderSource tc) (monotone_ladderSource _) (ladderSource_zero _)
      (isSelfVisible_ladderSource _) hpos
    convert h using 1
    funext d
    simp only [Function.comp_apply]
    unfold baseRow
    rw [Fin.append_left, baseIndex_castAdd]
  · -- locality at the ladder point `i'`
    set c' := (ladderEquiv S Q H).symm i' with hc'
    set e := baseIndex H prof a (Fin.natAdd _ i') with he
    have hec : e ≤ ladderCeil prof c' := by
      rw [he, baseIndex_natAdd]; exact min_le_right _ _
    have hecut : e ≤ rankCut H (prof a) (prof c'.1) := by
      rw [he, baseIndex_natAdd]; exact min_le_left _ _
    have hmem (t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i'))) :
        t.1 ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
      refine ⟨subset_univ _, ?_⟩
      have h2 := t.2.2
      simp only [appendFullCellsScheme_gradedIndex_natAdd] at h2
      exact h2
    have hgr (t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i'))) :
        (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1 :=
      grade_eq_one_of_mem_below hwf (hmem t)
    have hown : Fin.natAdd S.card i' ∈
        (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
      rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd]
    have htarget : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          min (baseRow H prof i t) (baseRow H prof i (Fin.natAdd _ i'))) =
        fun t ↦ ladderSource tc (min (min (baseIndex H prof c'.1 t.1) (ladderCeil prof c')) e) := by
      funext t
      rw [baseRow_of_mem hwf i (hmem t), baseRow_of_mem hwf i hown, ← hc, ← htc, ← ha, ← he,
        ← (monotone_ladderSource tc).map_min, min_assoc, min_eq_right hec,
        ← min_eq_right hecut, ← min_assoc, baseIndex_agree a c'.1 t.1, min_assoc]
    have hsource : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          baseRow H prof i' t.1) =
        fun t ↦ ladderSource (ladderCeil prof c') (baseIndex H prof c'.1 t.1) := by
      funext t
      exact baseRow_of_mem hwf i' (hmem t)
    have hgrade : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t) = fun _ ↦ 1 :=
      funext hgr
    rw [hsource, htarget, hgrade]
    by_cases he0 : e = 0
    · have hz : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
          ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
            ladderSource.{u} tc (min (min (baseIndex H prof c'.1 t.1) (ladderCeil prof c')) e)) =
          fun _ ↦ ⊥ := by
        funext t; rw [he0, Nat.min_zero, ladderSource_zero]
      rw [hz]
      exact TransformsTo.bot _ _
    · exact transformsTo_ladderSource (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
          ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
            baseIndex H prof c'.1 t.1) (by omega)
        (f := fun k ↦ ladderSource tc (min k e))
        (fun _ _ h ↦ monotone_ladderSource tc (min_le_min_right _ h))
        (by simp) (fun _ ↦ isSelfVisible_ladderSource _ _)
        fun k hk _ ↦ hpos _ (by omega) ((min_le_right _ _).trans
          (hecut.trans (rankCut_le H _ _)))
  · -- availability: the top rung of the member dominates
    have hHl : H - 1 < H := by omega
    refine ⟨ladderEquiv S Q H (a, Sum.inl ⟨H - 1, hHl⟩), ?_⟩
    have hs' : s ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) :=
      ⟨subset_univ _, hs.le⟩
    have htop : Fin.natAdd S.card (ladderEquiv S Q H (a, Sum.inl ⟨H - 1, hHl⟩)) ∈
        (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
      rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd]
    rw [baseRow_of_mem hwf i hs', baseRow_of_mem hwf i htop, ← hc, ← htc, ← ha,
      baseIndex_self hprof (a, Sum.inl ⟨H - 1, hHl⟩)]
    exact monotone_ladderSource tc ((baseIndex_le hprof a s).trans (by
      simp only [ladderCeil, Sum.elim_inl]; omega))

/-- **The ladder base is consistent**, given a consistent `S` and lawful rank tables. -/
theorem isConsistent_ladderBase {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (hcons : S.rows.IsConsistent) (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H)
    (hrank : RankTablesLawful S H prof) : (ladderBase H prof hS).rows.IsConsistent :=
  isConsistent_appendFullCells hcons fun i ↦ isLawful_baseRow hwf hH hprof hrank i

/-- **The ladder base is well formed**, on at least one point. -/
theorem isWellFormed_ladderBase {hS : S.NoFullOne} (hwf : S.IsWellFormed) (hn : 1 ≤ n) :
    (ladderBase H prof hS).IsWellFormed :=
  isWellFormed_appendFullCells hwf (by omega) hn

/-- The codes of the ladder lie below `ω ^ 2`. -/
theorem _root_.VaughtConjecture.Label.ladderSource_lt_omega0_sq (t i : ℕ) :
    ladderSource.{u} t i < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) := by
  rw [Label.lt_omega0_sq_iff]
  unfold ladderSource
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩

/-- **The ladder base is coded**, given a coded `S`: the rows of the ladder points are codes of the
ladder or `⊥`. -/
theorem isCoded_ladderBase {hS : S.NoFullOne} (hc : S.IsCoded) :
    (ladderBase H prof hS).IsCoded := by
  refine isCoded_appendFullCells hc fun i t ↦ ?_
  induction t using Fin.addCases with
  | left d =>
    unfold baseRow
    rw [Fin.append_left]
    split_ifs
    · exact ladderSource_lt_omega0_sq _ _
    · exact WithBot.bot_lt_coe _
  | right j =>
    unfold baseRow
    rw [Fin.append_right]
    exact ladderSource_lt_omega0_sq _ _

/-! ### Off the full face the base is `S` -/

/-- **Lawfulness below a pair not above `(univ, 1)`** in the base is lawfulness in `S`. -/
theorem isLawfulBelow_ladderBase_iff {hS : S.NoFullOne} {X : Finset (Fin n) × ℕ}
    (hX : ¬ ((univ : Finset (Fin n)), 1) ≤ X) {v : Fin (S.card + ladderCard S Q H) → Label.{u}} :
    (ladderBase H prof hS).rows.IsLawfulBelow X (fun d ↦ v d) ↔
      S.rows.IsLawfulBelow X (fun d ↦ v (Fin.castAdd _ d)) :=
  isLawfulBelow_appendFullCells_iff hX

/-- **Capped lifts below a pair not above `(univ, 1)`** in the base are those of `S`: in
particular the lifts from and between the original faces. -/
theorem cappedLift_ladderBase_iff {hS : S.NoFullOne} {X Y : Finset (Fin n) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin n)), 1) ≤ Y) :
    (ladderBase H prof hS).rows.CappedLift hXY ↔ S.rows.CappedLift hXY := by
  have h : S.toCellScheme.IsSourcePrefix (ladderBase H prof hS).toCellScheme (Fin.castAdd _) Y :=
    ⟨isLowerEmbedding_castAdd (S := S) 1 (ladderCard S Q H) (baseRow H prof) hS,
      appendFullCellsScheme_scope_castAdd S 1 _,
      fun d hd ↦ ⟨⟨d, lt_card_of_mem_below hY hd⟩, rfl⟩⟩
  rw [← h.cappedLift_iff hXY le_rfl, comap_rows_castAdd]

/-! ### Recognition on the ladder -/

/-- **A lawful section of the base is lawful on the ladder table**: read on the ladder points, it
is self-visible at grade one and local at every ladder point for its row
(`Label.LadderLawful`). -/
theorem ladderLawful_of_isLawful {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    {v : Fin (S.card + ladderCard S Q H) → Label.{u}}
    (hv : (ladderBase H prof hS).rows.IsLawful v) :
    LadderLawful H prof Prod.fst (ladderCeil prof)
      fun p ↦ v (Fin.natAdd _ (ladderEquiv S Q H p)) := by
  have hmemp (p : LadderPt S Q H) : Fin.natAdd S.card (ladderEquiv S Q H p) ∈
      (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
    rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd]
  refine ⟨fun p ↦ ?_, fun c ↦ ?_⟩
  · have h := hv.orderly (Fin.natAdd S.card (ladderEquiv S Q H p))
    rwa [appendFullCellsScheme_grade_natAdd] at h
  · have hloc := hv.locality (Fin.natAdd S.card (ladderEquiv S Q H c))
    have hb (p : LadderPt S Q H) : Fin.natAdd S.card (ladderEquiv S Q H p) ∈
        (ladderBase H prof hS).toCellScheme.below
          ((ladderBase H prof hS).toCellScheme.gradedIndex
            (Fin.natAdd S.card (ladderEquiv S Q H c))) := by
      rw [appendFullCellsScheme_gradedIndex_natAdd]; exact hmemp p
    have h := hloc.reindex fun p ↦ ⟨_, hb p⟩
    convert h using 1
    · funext p
      simp only [Function.comp_apply, appendFullCellsScheme_grade_natAdd]
    · funext p
      have h1 := appendFullCells_row_natAdd (S := S) (k := 1) (M := ladderCard S Q H)
        (r := baseRow H prof) (h := hS) (ladderEquiv S Q H c) ⟨_, hb p⟩
      change _ = (ladderBase H prof hS).rows.row _ ⟨_, hb p⟩
      rw [h1, baseRow_of_mem hwf _ (hmemp p), Equiv.symm_apply_apply, baseIndex_natAdd,
        Equiv.symm_apply_apply]
      rfl
    · rfl

/-- **Recognition on the ladder of the base**: every lawful section of the base is `⊥` on the
ladder points, or there, for the member with the largest top rung, the chart image of that member's
table, `⊥` exactly at its index `0` (`Label.LadderLawful.exists_shape`). -/
theorem ladderBase_exists_shape [Nonempty Q] {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H)
    {v : Fin (S.card + ladderCard S Q H) → Label.{u}}
    (hv : (ladderBase H prof hS).rows.IsLawful v) :
    (∀ p, v (Fin.natAdd _ (ladderEquiv S Q H p)) = ⊥) ∨
      ∃ (a : Q) (g : ℕ → Label.{u}) (σ : Label.{u} → Label.{u}), IsWitness g σ ∧
        (∀ p, v (Fin.natAdd _ (ladderEquiv S Q H p)) =
          min (σ (ladderSource H (ladderIndex H prof Prod.fst (ladderCeil prof) a p))) (g 1)) ∧
        ∀ p, v (Fin.natAdd _ (ladderEquiv S Q H p)) = ⊥ ↔
          ladderIndex H prof Prod.fst (ladderCeil prof) a p = 0 :=
  (ladderLawful_of_isLawful hwf hv).exists_shape hH (ladderCeil_le hprof)
    (fun a i ↦ (a, Sum.inl ⟨min i (H - 1), by omega⟩)) (fun _ _ _ ↦ rfl)
    fun _ i hi ↦ by simp only [ladderCeil, Sum.elim_inl]; omega
open Finset Label
variable {n : ℕ} {S : Scheme.{u} n}
variable {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin S.card → ℕ}

/-- **A ladder point reads an old cell of grade one** through the code, at its ceiling, of the rank
of the cell for its member. -/
theorem rowAt_ladderBase_old {hS : S.NoFullOne} (hwf : S.IsWellFormed) (p : LadderPt S Q H)
    {e : Fin S.card} (he : S.toCellScheme.grade e = 1) :
    (ladderBase H prof hS).rowAt (Fin.natAdd _ (ladderEquiv S Q H p)) (Fin.castAdd _ e) =
      ladderSource (ladderCeil prof p) (prof p.1 e) := by
  have hq : (Fin.castAdd _ e : Fin (S.card + ladderCard S Q H)) ∈
      (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
    change (S.appendFullCellsScheme 1 _).gradedIndex _ ≤ _
    rw [appendFullCellsScheme_gradedIndex_castAdd]
    exact ⟨subset_univ _, he.le⟩
  have hmem : (Fin.castAdd _ e : Fin (S.card + ladderCard S Q H)) ∈
      (ladderBase H prof hS).toCellScheme.below
        ((ladderBase H prof hS).toCellScheme.gradedIndex
          (Fin.natAdd S.card (ladderEquiv S Q H p))) := by
    change (S.appendFullCellsScheme 1 _).gradedIndex _ ≤ (S.appendFullCellsScheme 1 _).gradedIndex _
    rw [appendFullCellsScheme_gradedIndex_natAdd]
    exact hq
  rw [rowAt_of_mem hmem]
  have h1 := appendFullCells_row_natAdd (S := S) (k := 1) (M := ladderCard S Q H)
    (r := baseRow H prof) (h := hS) (ladderEquiv S Q H p) ⟨_, hmem⟩
  rw [h1, baseRow_of_mem hwf _ hq, Equiv.symm_apply_apply, baseIndex_castAdd]

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Label.GradeOneInterpolation
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Label.Transform

/-!
# Transformations at the grade one by order interpolation

Roadmap, Layer 3 ((R3) and (R4), the grade-one base of the recognizing growth carrier).

At the constant grade `1`, the targets of a transformation from a labelling `p` of a finite family
are described by order alone.

* **The order of a target** (`Label.TransformsTo.le_of_le_visibilityReplace`): if `p` transforms to
  `q` over the grade `1` and `q` is self-visible at `1`, then `q e ≤ q d` whenever
  `p e ≤ visibilityReplace 1 1 (p d)`.
* **Order interpolation** (`Label.transformsTo_one_of_order`): conversely, a labelling `r`
  self-visible at `1`, monotone in this sense along `p`, and with the zero set of a target `q` of
  `p`, is a target of `p`.  The witness is the step suppressor at `1` and the shifter that is `⊥`
  on the zero region of the witness of `q` (a down-set closed under every visibility replacement)
  and above it the largest value of `r` at the cells whose source lies below the replacement at
  `1` of the argument, at least the least positive value of `r`.

Consequently every monotone image of a target, with the same zero set and self-visible at `1`, is
a target (`Label.TransformsTo.comp_one`).

## References

Witnesses and visibility replacement are [Kni26, Definitions 2.2.3 and 2.3.9].
-/

universe u

namespace VaughtConjecture.Label

open Finset

/-- Every label is self-visible at the threshold `0`. -/
theorem isSelfVisible_threshold_zero (x : Label.{u}) : IsSelfVisible 0 x := by
  induction x using recBotCoeTop with
  | bot => rfl
  | coe o => exact isSelfVisible_coe.mpr (by simp)
  | top => rfl

/-- **The order of a target at the grade one**: if `p` transforms to `q` over the grade `1` and `q`
is self-visible at `1`, then `q e ≤ q d` whenever `p e ≤ visibilityReplace 1 1 (p d)`. -/
theorem TransformsTo.le_of_le_visibilityReplace {D : Type*} {p q : D → Label.{u}}
    (h : TransformsTo (fun _ ↦ 1) p q) (hq : ∀ d, IsSelfVisible 1 (q d)) {d e : D}
    (hed : p e ≤ visibilityReplace 1 1 (p d)) : q e ≤ q d := by
  obtain ⟨g, σ, hw, heq⟩ := h
  rw [heq e, heq d]
  rcases le_total (σ (p d)) (g 1) with hle | hle
  · have hc := hw.visibilityReplace_comm (p d) 1 hle 1 le_rfl
    have h1 : min (σ (p e)) (g 1) ≤ min (visibilityReplace 1 1 (σ (p d))) (g 1) :=
      min_le_min_right _ (hc ▸ hw.monotone hed)
    rw [← visibilityReplace_min_of_isSelfVisible le_rfl (hw.isSelfVisible 1), ← heq d,
      (hq d).visibilityReplace_eq, heq d] at h1
    exact h1
  · rw [min_eq_right hle]
    exact min_le_right _ _

/-- The zero region of a witness at the grade one is closed under every visibility
replacement. -/
theorem IsWitness.min_visibilityReplace_eq_bot {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hw : IsWitness g σ) {x : Label.{u}} (hx : min (σ x) (g 1) = ⊥) {k i : ℕ} (hi : i ≤ k) :
    min (σ (visibilityReplace k i x)) (g 1) = ⊥ := by
  rcases min_eq_bot.mp hx with h | h
  · rw [hw.visibilityReplace_comm x k (h ▸ bot_le) i hi, h, visibilityReplace_bot,
      min_eq_left bot_le]
  · rw [h, min_bot_right]

/-- **Order interpolation at the grade one.**  Let `p` transform to `q` over the grade `1`.  A
labelling `r` of the finite family, self-visible at `1`, with `r e ≤ r d` whenever
`p e ≤ visibilityReplace 1 1 (p d)`, and `⊥` exactly where `q` is, is a target of `p`. -/
theorem transformsTo_one_of_order {D : Type*} [Finite D] {p q r : D → Label.{u}}
    (hq : TransformsTo (fun _ ↦ 1) p q) (hr : ∀ d, IsSelfVisible 1 (r d))
    (hord : ∀ d e, p e ≤ visibilityReplace 1 1 (p d) → r e ≤ r d)
    (hbot : ∀ d, r d = ⊥ ↔ q d = ⊥) : TransformsTo (fun _ ↦ 1) p r := by
  classical
  have := Fintype.ofFinite D
  obtain ⟨g, σ, hw, heq⟩ := hq
  -- the zero region, the least positive value, and the interpolating shifter
  set Z : Label.{u} → Prop := fun x ↦ min (σ x) (g 1) = ⊥ with hZ
  set m : Label.{u} := (univ.filter fun e ↦ r e ≠ ⊥).inf r with hm
  set τ : Label.{u} → Label.{u} := fun x ↦ if Z x then ⊥ else
    max ((univ.filter fun e ↦ p e ≤ visibilityReplace 1 1 x).sup r) m with hτ
  have hZdown {x y : Label.{u}} (hxy : x ≤ y) (hy : Z y) : Z x :=
    le_bot_iff.mp (hy ▸ min_le_min_right _ (hw.monotone hxy))
  have hm0 : m ≠ ⊥ := by
    refine Finset.inf_induction (p := fun y ↦ y ≠ ⊥) (by simp) (fun a ha b hb ↦ ?_) ?_
    · rcases min_choice a b with h | h <;> rw [h] <;> assumption
    · intro e he; exact (mem_filter.mp he).2
  have hmv : IsSelfVisible 1 m :=
    Finset.inf_induction (p := IsSelfVisible 1) (isSelfVisible_top _)
      (fun _ ha _ hb ↦ ha.min hb) fun e _ ↦ hr e
  have hτv (x : Label.{u}) : IsSelfVisible 1 (τ x) := by
    simp only [hτ]
    split_ifs
    · exact isSelfVisible_bot _
    · refine IsSelfVisible.max ?_ hmv
      exact Finset.sup_induction (p := IsSelfVisible 1) (isSelfVisible_bot _)
        (fun _ ha _ hb ↦ ha.max hb) fun e _ ↦ hr e
  have hτ0 (x : Label.{u}) (hx : ¬ Z x) : τ x ≠ ⊥ := by
    simp only [hτ, hx, ↓reduceIte]
    exact fun h ↦ hm0 (le_bot_iff.mp (h ▸ le_max_right _ _))
  -- the replacements at thresholds `k ≤ 1` keep the zero region and the replacement at `1`
  have hZiff {k i : ℕ} (hk : k ≤ 1) (hi : i ≤ k) (x : Label.{u}) :
      Z (visibilityReplace k i x) ↔ Z x :=
    ⟨hZdown (le_visibilityReplace (by omega) x), fun h ↦ hw.min_visibilityReplace_eq_bot h hi⟩
  have hvv {k i : ℕ} (hk : k ≤ 1) (hi : i ≤ k) (x : Label.{u}) :
      visibilityReplace 1 1 (visibilityReplace k i x) = visibilityReplace 1 1 x := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [(isSelfVisible_threshold_zero x).visibilityReplace_eq]
    · exact visibilityReplace_self_visibilityReplace hi x
  refine ⟨stepSuppressor 1, τ, ⟨(IsWitness.id_step 1).antitone,
    (IsWitness.id_step 1).isSelfVisible, ?_, fun x y hxy ↦ ?_, fun x k hg i hi ↦ ?_⟩, fun d ↦ ?_⟩
  · -- `⊥` lies in the zero region
    simp only [hτ, hZ, hw.map_bot, min_eq_left bot_le, ↓reduceIte]
  · -- monotone
    by_cases hx : Z x
    · simp only [hτ, hx, ↓reduceIte]; exact bot_le
    have hy : ¬ Z y := fun hy ↦ hx (hZdown hxy hy)
    simp only [hτ, hx, hy, ↓reduceIte]
    refine max_le_max_right _ (Finset.sup_mono fun e he ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact he.trans (monotone_visibilityReplace le_rfl hxy)
  · -- commutation with visibility replacement
    by_cases hk : k ≤ 1
    · rw [((hτv x).mono hk).visibilityReplace_eq]
      simp only [hτ, hZiff hk hi, hvv hk hi]
    · rw [stepSuppressor_of_lt (by omega), le_bot_iff] at hg
      have hx : Z x := by_contra fun hx ↦ hτ0 x hx hg
      have hx' : Z (visibilityReplace k i x) := hw.min_visibilityReplace_eq_bot hx hi
      rw [hg, visibilityReplace_bot]
      simp only [hτ, hx', ↓reduceIte]
  · -- the values at the cells
    rw [stepSuppressor_of_le le_rfl, min_top_right]
    by_cases hd : r d = ⊥
    · have hz : Z (p d) := by rw [hZ]; simp only; rw [← heq d]; exact (hbot d).mp hd
      simp only [hτ, hz, ↓reduceIte, hd]
    · have hz : ¬ Z (p d) := by rw [hZ]; simp only; rw [← heq d]; exact fun h ↦ hd ((hbot d).mpr h)
      simp only [hτ, hz, ↓reduceIte]
      refine le_antisymm (le_max_of_le_left ?_) (max_le (Finset.sup_le fun e he ↦ ?_) ?_)
      · exact Finset.le_sup (f := r) (mem_filter.mpr ⟨mem_univ _,
          le_visibilityReplace (by omega) _⟩)
      · exact hord d e (mem_filter.mp he).2
      · exact Finset.inf_le (mem_filter.mpr ⟨mem_univ _, hd⟩)

/-- **Monotone images of a target at the grade one**: if `p` transforms to `q` over the grade `1`,
`q` is self-visible at `1`, and `θ` is monotone, self-visible at `1` on the values of `q`, and `⊥`
exactly at `⊥` there, then `p` transforms to `θ ∘ q`. -/
theorem TransformsTo.comp_one {D : Type*} [Finite D] {p q : D → Label.{u}}
    (h : TransformsTo (fun _ ↦ 1) p q) (hq : ∀ d, IsSelfVisible 1 (q d))
    {θ : Label.{u} → Label.{u}} (hθ : Monotone θ) (hθv : ∀ d, IsSelfVisible 1 (θ (q d)))
    (hθb : ∀ d, θ (q d) = ⊥ ↔ q d = ⊥) : TransformsTo (fun _ ↦ 1) p (fun d ↦ θ (q d)) :=
  transformsTo_one_of_order h hθv (fun _ _ hed ↦ hθ (h.le_of_le_visibilityReplace hq hed)) hθb

end VaughtConjecture.Label

end

-- VaughtConjecture.Extension.LadderRanks
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderBase
-- import VaughtConjecture.Label.GradeOneInterpolation

/-!
# Rank vectors of lawful states and their tables

Roadmap, Layer 3 ((R3) and (R4), the members of the padded grade-one base).

The **value rank** of a label `x` in a labelling `R` of a finite family (`Label.valueRank`) is the
number of distinct values of `R` other than `⊥` at most `x`; the **rank vector** of `R` reads it at
the values of `R` (`Label.rankVector`).  The value rank is monotone, `0` at `⊥`, positive at every
value of `R` other than `⊥`, and at most the size of the family.

**The rank tables of a lawful state are lawful** (`Scheme.isLawful_rankTable`): for a lawful
section `R` of a well-formed scheme and a positive table `f` (monotone, `⊥` at `0`, self-visible
at `1`, positive at the ranks `1, …, H` with the ranks at most `H`), the labelling that reads `f`
at the rank of `R` on the cells of grade one and is `⊥` above is lawful.  Locality at a cell of
grade one is order interpolation (`Label.TransformsTo.comp_one`): the target is the image of the
target of `R` under the monotone map `f ∘ valueRank R`, with the same zero set.  Hence the
compatibility hypothesis of the ladder base holds for members given by rank vectors of lawful states
(`Scheme.rankTablesLawful_rankVector`), and the base on such members is consistent
(`Scheme.isConsistent_ladderBase_rankVector`).

## References

Lawful sections are [Kni26, Definition 2.5.4]; witnesses are [Kni26, Definition 2.3.9].
-/

universe u

namespace VaughtConjecture

open Finset

namespace Label

variable {ι : Type*} [Fintype ι] (R : ι → Label.{u})

/-- The **rank vector** of `R`: the value rank of `R` (`Label.valueRank`) at each of its values. -/
noncomputable def rankVector (d : ι) : ℕ := valueRank R (R d)

variable {R}

@[simp] theorem valueRank_bot : valueRank R ⊥ = 0 := by
  classical
  simp only [valueRank, card_eq_zero, filter_eq_empty_iff]
  exact fun y _ h ↦ h.1 (le_bot_iff.mp h.2)

theorem rankVector_le (d : ι) : rankVector R d ≤ Fintype.card ι := valueRank_le_card _ _

/-- The rank of a value of `R` is `0` exactly when the value is `⊥`. -/
theorem rankVector_eq_zero_iff (d : ι) : rankVector R d = 0 ↔ R d = ⊥ := by
  classical
  refine ⟨fun h ↦ by_contra fun hd ↦ ?_, fun h ↦ by rw [rankVector, h, valueRank_bot]⟩
  have hmem : R d ∈ (univ.image R).filter fun y ↦ y ≠ ⊥ ∧ y ≤ R d :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), hd, le_rfl⟩
  rw [rankVector, valueRank, card_eq_zero] at h
  rw [h] at hmem
  exact absurd hmem (notMem_empty _)

/-- The rank vector is monotone along the values. -/
theorem rankVector_le_rankVector {d e : ι} (h : R d ≤ R e) : rankVector R d ≤ rankVector R e :=
  monotone_valueRank R h

end Label

namespace Scheme

open Label

variable {n : ℕ} {S : Scheme.{u} n}

/-- **The rank tables of a lawful state are lawful**: for a lawful section `R` of a well-formed
scheme and a positive table `f` at ranks at most `H`, the labelling reading `f` at the ranks of
`R` on the cells of grade one, `⊥` above, is a lawful section. -/
theorem isLawful_rankTable (hwf : S.IsWellFormed) {R : Fin S.card → Label.{u}}
    (hR : S.rows.IsLawful R) {H : ℕ} (hH : ∀ d, rankVector R d ≤ H) {f : ℕ → Label.{u}}
    (hf : Monotone f) (h0 : f 0 = ⊥) (hv : ∀ i, IsSelfVisible 1 (f i))
    (hp : ∀ i, 0 < i → i ≤ H → f i ≠ ⊥) :
    S.rows.IsLawful fun d ↦ if S.toCellScheme.grade d = 1 then f (rankVector R d) else ⊥ := by
  have hfb (d : Fin S.card) : f (rankVector R d) = ⊥ ↔ R d = ⊥ := by
    rw [← rankVector_eq_zero_iff (R := R)]
    refine ⟨fun h ↦ by_contra fun h' ↦ hp _ (Nat.pos_of_ne_zero h') (hH d) h, fun h ↦ ?_⟩
    rw [h, h0]
  refine ⟨fun d ↦ ?_, fun s ↦ ?_, fun s t hst hg ↦ ?_⟩
  · -- order
    split_ifs with hd
    · rw [hd]; exact hv _
    · exact isSelfVisible_bot _
  · -- locality
    by_cases hs : S.toCellScheme.grade s = 1
    swap
    · have hz : (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦
          min ((fun d ↦ if S.toCellScheme.grade d = 1 then f (rankVector R d) else ⊥) d.1)
            (if S.toCellScheme.grade s = 1 then f (rankVector R s) else ⊥)) = fun _ ↦ ⊥ := by
        funext d; rw [ite_eq_right hs, min_bot_right]
      rw [hz]
      exact TransformsTo.bot _ _
    have hg1 (d : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
        S.toCellScheme.grade d = 1 := by
      have h1 : S.toCellScheme.grade d ≤ 1 := hs ▸ d.2.2
      have h2 := hwf.isWellFormed.grade_pos d.1
      omega
    have hloc := hR.locality s
    have hgr : (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦
        S.toCellScheme.grade d) = fun _ ↦ 1 := funext hg1
    rw [hgr] at hloc ⊢
    have hvis (d : Fin S.card) (hd : S.toCellScheme.grade d = 1) : IsSelfVisible 1 (R d) :=
      hd ▸ hR.orderly d
    have hqv (d : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
        IsSelfVisible 1 (min (R d) (R s)) := (hvis _ (hg1 d)).min (hvis _ hs)
    have hmin (d : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
        f (valueRank R (min (R d) (R s))) = min (f (rankVector R d)) (f (rankVector R s)) := by
      rw [(monotone_valueRank R).map_min, hf.map_min]; rfl
    have h := hloc.comp_one hqv (θ := fun y ↦ f (valueRank R y)) (hf.comp (monotone_valueRank R))
      (fun d ↦ by rw [hmin]; exact (hv _).min (hv _)) fun d ↦ by
        rcases min_choice (R d) (R s) with h | h <;> rw [h]
        · exact hfb d
        · exact hfb s
    convert h using 2 with d
    rw [hmin, ite_eq_left (hg1 d), ite_eq_left hs]
  · -- availability
    by_cases ht : S.toCellScheme.grade t = 1
    · obtain ⟨u, hu, hle⟩ := hR.availability s t hst hg
      have hgu : S.toCellScheme.grade u = 1 := (congrArg Prod.snd hu).trans ht
      refine ⟨u, hu, ?_⟩
      simp only [ite_eq_left (hg.trans ht), ite_eq_left hgu]
      exact hf (rankVector_le_rankVector hle)
    · refine ⟨t, rfl, ?_⟩
      simp only [ite_eq_right (hg ▸ ht : ¬ S.toCellScheme.grade s = 1)]
      exact bot_le

/-- **The rank tables of lawful states are lawful at grade one**: members whose rank vectors are
those of lawful sections of a well-formed scheme, with ranks at most `H`, satisfy the
compatibility hypothesis of the ladder base. -/
theorem rankTablesLawful_rankVector {Q : Type} (hwf : S.IsWellFormed)
    {R : Q → Fin S.card → Label.{u}}
    (hR : ∀ a, S.rows.IsLawful (R a)) {H : ℕ} (hH : ∀ a d, rankVector (R a) d ≤ H) :
    RankTablesLawful S H fun a ↦ rankVector (R a) :=
  fun a _ hf h0 hv hp ↦ isLawful_rankTable hwf (hR a) (hH a) hf h0 hv hp

/-- **The ladder base over rank vectors of lawful states is consistent**, at a height at least the
number of cells. -/
theorem isConsistent_ladderBase_rankVector {Q : Type} [Fintype Q] (hS : S.NoFullOne)
    (hwf : S.IsWellFormed) (hcons : S.rows.IsConsistent) {R : Q → Fin S.card → Label.{u}}
    (hR : ∀ a, S.rows.IsLawful (R a)) {H : ℕ} (hH : 0 < H) (hcard : S.card ≤ H) :
    (ladderBase H (fun a ↦ rankVector (R a)) hS).rows.IsConsistent := by
  have hle (a : Q) (d : Fin S.card) : rankVector (R a) d ≤ H :=
    (rankVector_le d).trans (by simpa using hcard)
  exact isConsistent_ladderBase hwf hcons hH hle (rankTablesLawful_rankVector hwf hR hle)

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Extension.LadderMembers
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderRanks

/-!
# The members of the ladder base: dense rank vectors with lawful tables

Roadmap, Layer 3 ((R3) and (R4), the members of the padded grade-one base).

A rank vector `w` on the cells of `S` has **lawful tables** (`Scheme.HasLawfulTables`) when every
positive table read at `w` on the cells of grade one, `⊥` above, is lawful on `S`; it is
**dense** (`Scheme.IsDenseRanks`) when every positive rank below a realized rank is realized.  The
**rank members** (`Scheme.RankMember`) are the dense rank vectors with values at most `H` and lawful
tables; they form a finite family, and the rank tables of the base over them are lawful by
definition (`Scheme.rankTablesLawful_rankMember`).

**Lawful tables from order** (`Scheme.hasLawfulTables_of_order`): by order interpolation at the
grade one (`Label.transformsTo_one_of_order`), a rank vector has lawful tables when, at every cell
`s` of grade one, its minimum with the rank of `s` is monotone along the row of `s` (in the sense of
`Label.TransformsTo.le_of_le_visibilityReplace`), its zero set at grade one is that of a lawful
section, and availability holds for its ranks at grade one.

## References

Lawful sections are [Kni26, Definition 2.5.4]; witnesses are [Kni26, Definition 2.3.9].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Label

/-- The codes of the ladder reflect the order of the ranks up to the ceiling. -/
theorem ladderSource_le_ladderSource_iff {H i j : ℕ} (hi : i ≤ H) (hj : j ≤ H) :
    ladderSource.{u} H i ≤ ladderSource H j ↔ i ≤ j := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · rw [ladderSource_le_iff hpos hi, min_eq_left hj]

variable {ι : Type*} [Fintype ι] {Z : ι → Label.{u}}

/-- On the values of `Z`, the value rank reflects the order. -/
theorem le_of_valueRank_le {d e : ι} (h : valueRank Z (Z e) ≤ valueRank Z (Z d)) :
    Z e ≤ Z d := by
  by_contra hlt
  exact absurd h (not_le.mpr (valueRank_lt_valueRank (ne_bot_of_gt (not_le.mp hlt))
    (not_le.mp hlt)))

/-- The value rank is at most the number of values other than `⊥`. -/
theorem valueRank_le_card_values (x : Label.{u}) :
    valueRank Z x ≤ #((univ.image Z).filter (· ≠ ⊥)) :=
  card_le_card fun y hy ↦ by
    simp only [mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.1⟩

/-- **Every positive rank up to the number of values is the rank of a value.** -/
theorem exists_valueRank_eq {i : ℕ} (hi : 0 < i)
    (hiV : i ≤ #((univ.image Z).filter (· ≠ ⊥))) : ∃ e, Z e ≠ ⊥ ∧ valueRank Z (Z e) = i := by
  classical
  set V := (univ.image Z).filter (· ≠ ⊥) with hV
  have hmemV {x : Label.{u}} (hx : x ∈ V) : ∃ e, Z e = x ∧ Z e ≠ ⊥ := by
    obtain ⟨hx1, hx0⟩ := mem_filter.mp hx
    obtain ⟨e, -, rfl⟩ := mem_image.mp hx1
    exact ⟨e, rfl, hx0⟩
  have hinj : Set.InjOn (valueRank Z) V := by
    intro x hx y hy hxy
    obtain ⟨e, rfl, he0⟩ := hmemV hx
    obtain ⟨d, rfl, hd0⟩ := hmemV hy
    rcases lt_trichotomy (Z e) (Z d) with h | h | h
    · exact absurd hxy (valueRank_lt_valueRank hd0 h).ne
    · exact h
    · exact absurd hxy.symm (valueRank_lt_valueRank he0 h).ne
  have hsub : V.image (valueRank Z) ⊆ Icc 1 #V := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    obtain ⟨e, rfl, he0⟩ := hmemV hx
    refine mem_Icc.mpr ⟨?_, valueRank_le_card_values _⟩
    exact card_pos.mpr ⟨Z e, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), he0, le_rfl⟩⟩
  have heq : V.image (valueRank Z) = Icc 1 #V :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, Nat.card_Icc]; omega)
  have hmem : i ∈ V.image (valueRank Z) := heq ▸ mem_Icc.mpr ⟨hi, hiV⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hmem
  obtain ⟨e, rfl, he0⟩ := hmemV hx
  exact ⟨e, he0, rfl⟩

open Classical in
/-- The **value table** of `Z`: at the rank `i`, the largest value of `Z` of rank at most `i`. -/
noncomputable def valueTable (Z : ι → Label.{u}) (i : ℕ) : Label.{u} :=
  (univ.filter fun e ↦ valueRank Z (Z e) ≤ i).sup Z

theorem monotone_valueTable : Monotone (valueTable Z) := by
  classical
  intro i j hij
  exact sup_mono fun e he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.trans hij⟩

/-- The value table reads every value at its rank. -/
theorem valueTable_valueRank (d : ι) : valueTable Z (valueRank Z (Z d)) = Z d := by
  classical
  exact le_antisymm (Finset.sup_le fun e he ↦ le_of_valueRank_le (mem_filter.mp he).2)
    (Finset.le_sup (f := Z) (mem_filter.mpr ⟨mem_univ _, le_rfl⟩))

theorem valueTable_zero : valueTable Z 0 = ⊥ := by
  classical
  refine (Finset.sup_eq_bot_iff _ _).mpr fun e he ↦ ?_
  have h0 : valueRank Z (Z e) = 0 := Nat.le_zero.mp (mem_filter.mp he).2
  exact (rankVector_eq_zero_iff (R := Z) e).mp h0

theorem isSelfVisible_valueTable (hZ : ∀ e, IsSelfVisible 1 (Z e)) (i : ℕ) :
    IsSelfVisible 1 (valueTable Z i) := by
  classical
  exact Finset.sup_induction (p := IsSelfVisible 1) (isSelfVisible_bot _)
    (fun _ ha _ hb ↦ ha.max hb) fun e _ ↦ hZ e

end Label

namespace Scheme

variable {n : ℕ} (S : Scheme.{u} n) (H : ℕ)

/-- A rank vector is **dense**: every positive rank below a realized rank is realized. -/
def IsDenseRanks (w : Fin S.card → ℕ) : Prop :=
  ∀ i, 0 < i → ∀ d, i ≤ w d → ∃ e, w e = i

/-- A rank vector has **lawful tables**: every positive table read at it on the cells of grade
one, `⊥` above, is lawful on `S`. -/
def HasLawfulTables (w : Fin S.card → ℕ) : Prop :=
  ∀ f : ℕ → Label.{u}, Monotone f → f 0 = ⊥ → (∀ i, IsSelfVisible 1 (f i)) →
    (∀ i, 0 < i → i ≤ H → f i ≠ ⊥) →
    S.rows.IsLawful fun d ↦ if S.toCellScheme.grade d = 1 then f (w d) else ⊥

/-- The **rank members**: dense rank vectors with values at most `H` and lawful tables. -/
def RankMember : Type :=
  {w : Fin S.card → Fin (H + 1) //
    IsDenseRanks S (fun d ↦ (w d : ℕ)) ∧ HasLawfulTables.{u} S H fun d ↦ (w d : ℕ)}

instance : Finite (RankMember S H) := by unfold RankMember; infer_instance

noncomputable instance : Fintype (RankMember S H) := Fintype.ofFinite _

instance : Nonempty (RankMember S H) :=
  ⟨⟨fun _ ↦ 0, fun i hi d hd ↦ absurd hd (by simp; omega), fun f _ h0 _ _ ↦ by
    simp only [Fin.val_zero, h0, ite_self]
    exact CellScheme.Rows.isLawful_const_bot⟩⟩

/-- The rank vector of a rank member. -/
def rankProf : RankMember S H → Fin S.card → ℕ := fun a d ↦ a.1 d

theorem rankProf_le (a : RankMember S H) (d : Fin S.card) : rankProf S H a d ≤ H :=
  Nat.lt_succ_iff.mp (a.1 d).isLt

/-- **The rank tables of the rank members are lawful**, by definition. -/
theorem rankTablesLawful_rankMember : RankTablesLawful S H (rankProf.{u} S H) :=
  fun a f hf h0 hv hp ↦ a.2.2 f hf h0 hv hp

variable {S H}

/-- **Lawful sections at grade one are monotone along the rows**: for a lawful section `Z` of a
well-formed scheme and a cell `s` of grade one, `min (Z e) (Z s) ≤ min (Z d) (Z s)` whenever the
row of `s` reads `e` at most as the replacement at `1` of its reading of `d`. -/
theorem min_le_min_of_isLawful (hwf : S.IsWellFormed) {Z : Fin S.card → Label.{u}}
    (hZ : S.rows.IsLawful Z) {s : Fin S.card} (hs : S.toCellScheme.grade s = 1)
    {d e : S.toCellScheme.below (S.toCellScheme.gradedIndex s)}
    (h : S.rows.row s e ≤ visibilityReplace 1 1 (S.rows.row s d)) :
    min (Z e) (Z s) ≤ min (Z d) (Z s) := by
  have hg1 (x : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
      S.toCellScheme.grade x = 1 := by
    have h1 : S.toCellScheme.grade x ≤ 1 := hs ▸ x.2.2
    have h2 := hwf.isWellFormed.grade_pos x.1
    omega
  have hloc := hZ.locality s
  have hgr : (fun x : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦
      S.toCellScheme.grade x) = fun _ ↦ 1 := funext hg1
  rw [hgr] at hloc
  exact hloc.le_of_le_visibilityReplace
    (fun x ↦ ((hg1 x) ▸ hZ.orderly x.1).min (hs ▸ hZ.orderly s)) h

/-- **Lawful tables from order.**  A rank vector `w` with values at most `H` at grade one has
lawful tables when, at every cell `s` of grade one, `min (w ·) (w s)` is monotone along the row of
`s`, `w` is `0` at grade one exactly where a lawful section `Y` is `⊥`, and availability holds for
`w` at grade one. -/
theorem hasLawfulTables_of_order (hwf : S.IsWellFormed) {w : Fin S.card → ℕ}
    (hwH : ∀ d, S.toCellScheme.grade d = 1 → w d ≤ H) {Y : Fin S.card → Label.{u}}
    (hY : S.rows.IsLawful Y)
    (hzero : ∀ d, S.toCellScheme.grade d = 1 → (w d = 0 ↔ Y d = ⊥))
    (hord : ∀ s, S.toCellScheme.grade s = 1 →
      ∀ d e : S.toCellScheme.below (S.toCellScheme.gradedIndex s),
        S.rows.row s e ≤ visibilityReplace 1 1 (S.rows.row s d) →
          min (w e) (w s) ≤ min (w d) (w s))
    (havail : ∀ s t, S.toCellScheme.grade s = 1 → S.toCellScheme.grade t = 1 →
      S.toCellScheme.scope s ⊆ S.toCellScheme.scope t →
        ∃ u, S.toCellScheme.gradedIndex u = S.toCellScheme.gradedIndex t ∧ w s ≤ w u) :
    HasLawfulTables.{u} S H w := by
  intro f hf h0 hv hp
  have hf0 (i : ℕ) (hi : i ≤ H) : f i = ⊥ ↔ i = 0 :=
    ⟨fun h ↦ by_contra fun h' ↦ hp i (Nat.pos_of_ne_zero h') hi h, fun h ↦ h ▸ h0⟩
  refine ⟨fun d ↦ ?_, fun s ↦ ?_, fun s t hst hg ↦ ?_⟩
  · split_ifs with hd
    · rw [hd]; exact hv _
    · exact isSelfVisible_bot _
  · by_cases hs : S.toCellScheme.grade s = 1
    swap
    · have hz : (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦
          min ((fun d ↦ if S.toCellScheme.grade d = 1 then f (w d) else ⊥) d.1)
            (if S.toCellScheme.grade s = 1 then f (w s) else ⊥)) = fun _ ↦ ⊥ := by
        funext d; rw [ite_eq_right hs, min_bot_right]
      rw [hz]
      exact TransformsTo.bot _ _
    have hg1 (x : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
        S.toCellScheme.grade x = 1 := by
      have h1 : S.toCellScheme.grade x ≤ 1 := hs ▸ x.2.2
      have h2 := hwf.isWellFormed.grade_pos x.1
      omega
    have hloc := hY.locality s
    have hgr : (fun x : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦
        S.toCellScheme.grade x) = fun _ ↦ 1 := funext hg1
    rw [hgr] at hloc ⊢
    have h := transformsTo_one_of_order hloc
      (r := fun x : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦ f (min (w x) (w s)))
      (fun _ ↦ hv _) (fun d e hed ↦ hf (hord s hs d e hed)) fun x ↦ by
        rw [hf0 _ ((min_le_right _ _).trans (hwH s hs)), min_eq_bot, Nat.min_eq_zero_iff,
          hzero _ (hg1 x), hzero _ hs]
    convert h using 2 with x
    rw [ite_eq_left (hg1 x), ite_eq_left hs, hf.map_min]
  · by_cases ht : S.toCellScheme.grade t = 1
    · obtain ⟨u, hu, hle⟩ := havail s t (hg.trans ht) ht hst
      have hgu : S.toCellScheme.grade u = 1 := (congrArg Prod.snd hu).trans ht
      refine ⟨u, hu, ?_⟩
      simp only [ite_eq_left (hg.trans ht), ite_eq_left hgu]
      exact hf hle
    · refine ⟨t, rfl, ?_⟩
      simp only [ite_eq_right (hg ▸ ht : ¬ S.toCellScheme.grade s = 1)]
      exact bot_le

/-- The values other than `⊥` of a labelling of the cells are at most as many as the cells. -/
theorem card_values_le (Z : Fin S.card → Label.{u}) :
    #((univ.image Z).filter (· ≠ ⊥)) ≤ S.card :=
  (card_filter_le _ _).trans (card_image_le.trans (by simp))

/-- **Gluing at the cut `0`**: the rank vector of a lawful section at grade one is a rank member,
and its value table, made positive, reads the section. -/
theorem exists_rankMember_of_isLawful (hwf : S.IsWellFormed) (hcard : S.card ≤ H)
    {Y : Fin S.card → Label.{u}}
    (hYl : S.rows.IsLawful fun d ↦ if S.toCellScheme.grade d = 1 then Y d else ⊥) :
    ∃ (a : RankMember S H) (F' : ℕ → Label.{u}), Monotone F' ∧ F' 0 = ⊥ ∧
      (∀ i, IsSelfVisible 1 (F' i)) ∧ (∀ i, 0 < i → i ≤ H → F' i ≠ ⊥) ∧
      ∀ d, S.toCellScheme.grade d = 1 → F' (rankProf S H a d) = Y d := by
  classical
  set Yt : Fin S.card → Label.{u} := fun d ↦ if S.toCellScheme.grade d = 1 then Y d else ⊥
    with hYt
  have hYtv (d : Fin S.card) : IsSelfVisible 1 (Yt d) := by
    by_cases hd : S.toCellScheme.grade d = 1
    · have h := hYl.orderly d
      rw [hd] at h
      exact h
    · simp only [hYt, hd, ite_false]
      exact isSelfVisible_bot _
  have hwH (d : Fin S.card) : rankVector Yt d ≤ H := (rankVector_le d).trans (by simpa using hcard)
  let a : RankMember S H := ⟨fun d ↦ ⟨rankVector Yt d, Nat.lt_succ_of_le (hwH d)⟩,
    fun i hi d hd ↦ by
      obtain ⟨e, -, he⟩ := exists_valueRank_eq (Z := Yt) hi
        ((show i ≤ valueRank Yt (Yt d) from hd).trans (valueRank_le_card_values _))
      exact ⟨e, he⟩,
    fun f hf h0 hv hp ↦ isLawful_rankTable hwf hYl hwH hf h0 hv hp⟩
  set m : Label.{u} := (univ.filter fun e ↦ Yt e ≠ ⊥).inf Yt with hm
  have hm0 : m ≠ ⊥ := by
    refine Finset.inf_induction (p := fun y ↦ y ≠ ⊥) (by simp) (fun x hx y hy ↦ ?_) ?_
    · rcases min_choice x y with h | h <;> rw [h] <;> assumption
    · intro e he; exact (mem_filter.mp he).2
  have hmv : IsSelfVisible 1 m :=
    Finset.inf_induction (p := IsSelfVisible 1) (isSelfVisible_top _)
      (fun _ ha _ hb ↦ ha.min hb) fun e _ ↦ hYtv e
  refine ⟨a, fun i ↦ if i = 0 then ⊥ else max (valueTable Yt i) m, fun i i' hii' ↦ ?_,
    by simp, fun i ↦ ?_, fun i hi _ ↦ ?_, fun d hd ↦ ?_⟩
  · by_cases hi : i = 0
    · simp only [hi, ite_true]; exact bot_le
    · simp only [hi, ite_false, show i' ≠ 0 by omega]
      exact max_le_max (monotone_valueTable hii') le_rfl
  · dsimp only
    split_ifs
    · exact isSelfVisible_bot _
    · exact (isSelfVisible_valueTable hYtv i).max hmv
  · simp only [show i ≠ 0 by omega, ite_false]
    exact fun h ↦ hm0 (le_bot_iff.mp (h ▸ le_max_right _ _))
  · change (if rankVector Yt d = 0 then ⊥ else max (valueTable Yt (rankVector Yt d)) m) = Y d
    have hYd : Yt d = Y d := by simp only [hYt, hd, ite_true]
    by_cases h0 : rankVector Yt d = 0
    · rw [ite_eq_left h0, ← hYd, (rankVector_eq_zero_iff d).mp h0]
    · have hmd : m ≤ Yt d := Finset.inf_le (mem_filter.mpr
        ⟨mem_univ _, fun h ↦ h0 ((rankVector_eq_zero_iff d).mpr h)⟩)
      rw [ite_eq_right h0, rankVector, valueTable_valueRank, max_eq_left hmd, hYd]

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Extension.LadderRendering
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderBase

/-!
# Rendered tables on the ladder base

Roadmap, Layer 3 ((R3) and (R4), the lift into the full face of grade one of the ladder base).

The **rendering** of a positive table `f` for a member `a` of the ladder base
(`Scheme.render`) reads `f` at the base indices of `a` on the cells of grade one (the old cells of
grade one, at the ranks of `a`, and the ladder points, at their indices for `a`) and is `⊥` above.

* **Rendered tables are lawful** (`Scheme.isLawful_render`): if the table of `a` read by `f` is
  lawful on `S` at grade one, its rendering is a lawful section of the base.  Locality at a ladder
  point is the table lemma of the ladder (`Label.transformsTo_ladderSource`) after capping at the
  index of the point, through the agreement of base indices below the cut
  (`Scheme.baseIndex_agree`); availability is witnessed by the top rung of `a`.
* **Prefix agreement gives capped agreement** (`Scheme.min_render_eq_of_prefix`): if the rank
  vectors of `a` and `b` agree capped at `k`, the tables `f` and `F` agree below `k` and both reach
  the cap `c` at `k`, then the renderings agree capped at `c` at every cell.

## References

Witnesses and visibility replacement are [Kni26, Definitions 2.2.3 and 2.3.9].
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin S.card → ℕ}

variable (S H prof) in
/-- The **rendering** of the table `f` for the member `a`: `f` at the base indices of `a` on the
cells of grade one, `⊥` above. -/
noncomputable def render (a : Q) (f : ℕ → Label.{u}) (t : Fin (S.card + ladderCard S Q H)) :
    Label.{u} :=
  if (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1 then f (baseIndex H prof a t)
  else ⊥

@[simp] theorem render_castAdd (a : Q) (f : ℕ → Label.{u}) (d : Fin S.card) :
    render S H prof a f (Fin.castAdd _ d) =
      if S.toCellScheme.grade d = 1 then f (prof a d) else ⊥ := by
  rw [render, appendFullCellsScheme_grade_castAdd, baseIndex_castAdd]

@[simp] theorem render_natAdd (a : Q) (f : ℕ → Label.{u}) (j : Fin (ladderCard S Q H)) :
    render S H prof a f (Fin.natAdd _ j) = f (baseIndex H prof a (Fin.natAdd _ j)) := by
  rw [render, appendFullCellsScheme_grade_natAdd, ite_eq_left rfl]

/-- **Rendered tables are lawful sections of the base**: for a positive table `f` (monotone, `⊥`
at `0`, self-visible at `1`, positive at `1, …, H`) whose table at the ranks of `a` is lawful on
`S` at grade one, the rendering of `f` for `a` is lawful. -/
theorem isLawful_render {hS : S.NoFullOne} (hwf : S.IsWellFormed) (hH : 0 < H)
    (hprof : ∀ a d, prof a d ≤ H) (a : Q) {f : ℕ → Label.{u}} (hf : Monotone f) (h0 : f 0 = ⊥)
    (hv : ∀ i, IsSelfVisible 1 (f i)) (hp : ∀ i, 0 < i → i ≤ H → f i ≠ ⊥)
    (hold : S.rows.IsLawful fun d ↦ if S.toCellScheme.grade d = 1 then f (prof a d) else ⊥) :
    (ladderBase H prof hS).rows.IsLawful (render S H prof a f) := by
  classical
  refine isLawful_appendFullCells ?_ (fun j ↦ by rw [render_natAdd]; exact hv _)
    (fun i' ↦ ?_) (fun s hs ↦ ?_)
  · -- on the old cells: the table of `a`
    convert hold using 1
    funext d
    simp only [Function.comp_apply, render_castAdd]
  · -- locality at the ladder point `i'`
    set c' := (ladderEquiv S Q H).symm i' with hc'
    set e := baseIndex H prof a (Fin.natAdd _ i') with he
    have hec : e ≤ ladderCeil prof c' := by
      rw [he, baseIndex_natAdd]; exact min_le_right _ _
    have hecut : e ≤ rankCut H (prof a) (prof c'.1) := by
      rw [he, baseIndex_natAdd]; exact min_le_left _ _
    have hmem (t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i'))) :
        t.1 ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
      refine ⟨subset_univ _, ?_⟩
      have h2 := t.2.2
      simp only [appendFullCellsScheme_gradedIndex_natAdd] at h2
      exact h2
    have hgr (t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i'))) :
        (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1 :=
      grade_eq_one_of_mem_below hwf (hmem t)
    have htarget : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          min (render S H prof a f t) (render S H prof a f (Fin.natAdd _ i'))) =
        fun t ↦ f (min (min (baseIndex H prof c'.1 t.1) (ladderCeil prof c')) e) := by
      funext t
      rw [render, ite_eq_left (hgr t), render_natAdd, ← he, ← hf.map_min, min_assoc,
        min_eq_right hec, ← min_eq_right hecut, ← min_assoc, baseIndex_agree a c'.1 t.1,
        min_assoc]
    have hsource : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          baseRow H prof i' t.1) =
        fun t ↦ ladderSource (ladderCeil prof c') (baseIndex H prof c'.1 t.1) := by
      funext t
      exact baseRow_of_mem hwf i' (hmem t)
    have hgrade : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t) = fun _ ↦ 1 :=
      funext hgr
    rw [hsource, htarget, hgrade]
    by_cases he0 : e = 0
    · have hz : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
          ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
            f (min (min (baseIndex H prof c'.1 t.1) (ladderCeil prof c')) e)) =
          fun _ ↦ ⊥ := by
        funext t; rw [he0, Nat.min_zero, h0]
      rw [hz]
      exact TransformsTo.bot _ _
    · exact transformsTo_ladderSource (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
          ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
            baseIndex H prof c'.1 t.1) (by omega)
        (f := fun k ↦ f (min k e)) (fun _ _ h ↦ hf (min_le_min_right _ h)) (by simp [h0])
        (fun _ ↦ hv _) fun k hk _ ↦ hp _ (by omega) ((min_le_right _ _).trans
          (hecut.trans (rankCut_le H _ _)))
  · -- availability: the top rung of `a` dominates
    have hHl : H - 1 < H := by omega
    refine ⟨ladderEquiv S Q H (a, Sum.inl ⟨H - 1, hHl⟩), ?_⟩
    rw [render, ite_eq_left hs, render_natAdd, baseIndex_self hprof (a, Sum.inl ⟨H - 1, hHl⟩)]
    exact hf ((baseIndex_le hprof a s).trans (by simp only [ladderCeil, Sum.elim_inl]; omega))

/-- **Prefix agreement gives capped agreement of renderings**: if the rank vectors of `a` and `b`
agree capped at `k ≤ H`, the tables `f` and `F` agree below `k`, and both
are at least `c` at `k`, then the renderings of `f` for `a` and of `F` for `b` agree capped at
`c`. -/
theorem min_render_eq_of_prefix {a b : Q} {k : ℕ} (hkH : k ≤ H)
    (hab : ∀ d, min (prof a d) k = min (prof b d) k) {f F : ℕ → Label.{u}} {c : Label.{u}}
    (hf : Monotone f) (hF : Monotone F) (hlow : ∀ i < k, f i = F i)
    (hfk : c ≤ f k) (hFk : c ≤ F k) (t : Fin (S.card + ladderCard S Q H)) :
    min (render S H prof a f t) c = min (render S H prof b F t) c := by
  -- the base indices of `a` and `b` agree capped at `k`
  have hidx : min (baseIndex H prof a t) k = min (baseIndex H prof b t) k := by
    have h' := congrArg (fun z ↦ min z k) (baseIndex_agree (H := H) (prof := prof) a b t)
    simp only [min_assoc, min_eq_right (le_rankCut hkH hab)] at h'
    exact h'
  unfold render
  split_ifs with ht
  · by_cases hlt : baseIndex H prof a t < k
    · have hb : baseIndex H prof b t = baseIndex H prof a t := by omega
      rw [hb, hlow _ hlt]
    · have hb : k ≤ baseIndex H prof b t := by omega
      rw [min_eq_right (hfk.trans (hf (not_lt.mp hlt))), min_eq_right (hFk.trans (hF hb))]
  · rfl

/-! ### Lawful sections of the base are rendered tables at grade one -/

/-- A cell of the base of graded index `(univ, 1)` is a ladder point. -/
theorem exists_eq_ladder_of_gradedIndex (hS : S.NoFullOne)
    {t : Fin (S.card + ladderCard S Q H)}
    (ht : (S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex t =
      ((univ : Finset (Fin n)), 1)) :
    ∃ p, t = Fin.natAdd _ (ladderEquiv S Q H p) := by
  induction t using Fin.addCases with
  | left d =>
    rw [appendFullCellsScheme_gradedIndex_castAdd] at ht
    exact absurd ht.ge (hS d)
  | right j => exact ⟨(ladderEquiv S Q H).symm j, by rw [Equiv.apply_symm_apply]⟩

/-- **Every lawful section of the base is a rendered table at grade one**: it is `⊥` at every cell
of grade one, or for the member `b` with the largest top rung it reads a positive table `F` at the
base indices of `b` at every cell of grade one, the old cells included.  The table is the chart of
the top rung of `b` on the codes; availability puts every cell of grade one below that top
rung. -/
theorem exists_render_of_isLawful [Nonempty Q] {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H) {v : Fin (S.card + ladderCard S Q H) → Label.{u}}
    (hv : (ladderBase H prof hS).rows.IsLawful v) :
    (∀ t, (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1 → v t = ⊥) ∨
      ∃ (b : Q) (F : ℕ → Label.{u}), Monotone F ∧ F 0 = ⊥ ∧ (∀ i, IsSelfVisible 1 (F i)) ∧
        (∀ i, 0 < i → i ≤ H → F i ≠ ⊥) ∧
        ∀ t, (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1 →
          v t = F (baseIndex H prof b t) := by
  classical
  have hHl : H - 1 < H := by omega
  set top : Q → Fin (S.card + ladderCard S Q H) := fun b ↦
    Fin.natAdd _ (ladderEquiv S Q H (b, Sum.inl ⟨H - 1, hHl⟩)) with htop
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b ↦ v (top b))
    Finset.univ_nonempty
  have hL := ladderLawful_of_isLawful hwf hv
  -- every cell of grade one lies below the top rung of `b`
  have hlad (p : LadderPt S Q H) : v (Fin.natAdd _ (ladderEquiv S Q H p)) ≤ v (top b) :=
    (hL.le_top (ladderCeil_le hprof) (fun a ↦ (a, Sum.inl ⟨H - 1, hHl⟩)) (fun _ ↦ rfl)
      (fun _ ↦ by simp only [ladderCeil, Sum.elim_inl]; omega) p).trans (hb _ (mem_univ _))
  have hgtop : (S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (top b) =
      ((univ : Finset (Fin n)), 1) := appendFullCellsScheme_gradedIndex_natAdd _ _ _ _
  have hdom (t : Fin (S.card + ladderCard S Q H))
      (ht : (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1) : v t ≤ v (top b) := by
    obtain ⟨u, hu, hle⟩ := hv.availability t (top b)
      (by rw [show (S.appendFullCellsScheme 1 (ladderCard S Q H)).scope (top b) = univ from
        congrArg Prod.fst hgtop]; exact subset_univ _)
      (by rw [ht, show (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade (top b) = 1 from
        congrArg Prod.snd hgtop])
    obtain ⟨p, rfl⟩ := exists_eq_ladder_of_gradedIndex hS (hu.trans hgtop)
    exact hle.trans (hlad p)
  by_cases h0 : v (top b) = ⊥
  · exact Or.inl fun t ht ↦ le_bot_iff.mp (h0 ▸ hdom t ht)
  right
  obtain ⟨g, σ, hw, heq⟩ := hv.locality (top b)
  set F : ℕ → Label.{u} := fun i ↦ min (σ (ladderSource H i)) (g 1) with hF
  have hmemb (t : Fin (S.card + ladderCard S Q H))
      (ht : (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1) :
      t ∈ (ladderBase H prof hS).toCellScheme.below
        ((ladderBase H prof hS).toCellScheme.gradedIndex (top b)) := by
    change _ ≤ (S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (top b)
    rw [hgtop]
    exact ⟨subset_univ _, ht.le⟩
  have hval (t : Fin (S.card + ladderCard S Q H))
      (ht : (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1) :
      v t = F (baseIndex H prof b t) := by
    have h := heq ⟨t, hmemb t ht⟩
    simp only at h
    rw [min_eq_left (hdom t ht)] at h
    have hrow := appendFullCells_row_natAdd (S := S) (k := 1) (M := ladderCard S Q H)
      (r := baseRow H prof) (h := hS) (ladderEquiv S Q H (b, Sum.inl ⟨H - 1, hHl⟩))
      ⟨t, hmemb t ht⟩
    have ht1 : t ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) :=
      ⟨subset_univ _, ht.le⟩
    rw [baseRow_of_mem hwf _ ht1, Equiv.symm_apply_apply] at hrow
    have hc : ladderCeil prof ((b, Sum.inl ⟨H - 1, hHl⟩) : LadderPt S Q H) = H := by
      simp only [ladderCeil, Sum.elim_inl]; omega
    rw [hc] at hrow
    rw [h, hF]
    simp only
    rw [← hrow]
    exact congrArg _ (congrArg g ht)
  -- the rungs of `b`
  have hrung (j : ℕ) (hj : j < H) :
      v (Fin.natAdd _ (ladderEquiv S Q H (b, Sum.inl ⟨j, hj⟩))) = F (j + 1) := by
    have hs := baseIndex_self hprof (b, Sum.inl ⟨j, hj⟩)
    simp only [ladderCeil, Sum.elim_inl] at hs
    rw [hval _ (appendFullCellsScheme_grade_natAdd _ _ _ _), hs]
  have hFmin (i : ℕ) : F (min i H) = F i := by
    simp only [hF, ladderSource_min]
  -- the rungs of `b` are positive
  obtain ⟨-, -, -, -, hrefl⟩ : ∃ (g' : ℕ → Label.{u}) (σ' : Label.{u} → Label.{u}),
      IsWitness g' σ' ∧ _ ∧ _ := hL.reflects hH (ladderCeil_le hprof) b
      (fun i ↦ (b, Sum.inl ⟨min i (H - 1), by omega⟩)) (fun _ _ ↦ rfl)
      (fun i hi ↦ by simp only [ladderCeil, Sum.elim_inl]; omega) (by
        have hfin : (⟨min (H - 1) (H - 1), by omega⟩ : Fin H) = ⟨H - 1, hHl⟩ :=
          Fin.ext (min_self _)
        simp only [hfin]
        exact h0)
  refine ⟨b, F, fun i j hij ↦ min_le_min_right _ (hw.monotone (monotone_ladderSource H hij)),
    by simp only [hF, ladderSource_zero, hw.map_bot, min_eq_left bot_le], fun i ↦ ?_,
    fun i hi hiH ↦ ?_, hval⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [hF, ladderSource_zero, hw.map_bot, min_eq_left bot_le]
      exact isSelfVisible_bot _
    · have hm : min i H - 1 < H := by omega
      rw [← hFmin, show min i H = min i H - 1 + 1 by omega, ← hrung _ hm]
      have h := hv.orderly (Fin.natAdd S.card (ladderEquiv S Q H (b, Sum.inl ⟨_, hm⟩)))
      rwa [appendFullCellsScheme_grade_natAdd] at h
  · have hm : i - 1 < H := by omega
    rw [show i = i - 1 + 1 by omega, ← hrung _ hm]
    intro hz
    have h := (hrefl (b, Sum.inl ⟨i - 1, hm⟩)).not.mpr (by
      have hp := ladderIndex_parent (H := H) (prof := prof) (parent := Prod.fst)
        (ladderCeil_le hprof) ((b, Sum.inl ⟨i - 1, hm⟩) : LadderPt S Q H)
      simp only [ladderCeil, Sum.elim_inl] at hp
      rw [hp]; omega)
    exact h (by simp only [hz, min_eq_left bot_le])

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.LadderLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderRendering

/-!
# The lift into the full face of grade one of the ladder base

Roadmap, Layer 3 ((R3) and (R4), legality of the padded grade-one base at the ladder).

Let `X ≤ (univ, 1)` be a pair below the full face of grade one and not above it.  The cells of the
ladder base below `X` are old cells of grade one; below `(univ, 1)` lie the old cells of grade one
and all the ladder points.  **The base lifts capped from `X` to `(univ, 1)`**
(`Scheme.cappedLift_ladderBase_one`) when `S` does and the members are closed under **gluing of
rank vectors** (`Scheme.RankGlue`):

* a lawful section `v` of the base below `(univ, 1)` is, at grade one, `⊥` or the rendering of a
  positive table `F` for a member `b` (`Scheme.exists_render_of_isLawful`);
* the lift of `S` gives the old cells of grade one a labelling `Y`, lawful, agreeing with `v`
  capped at the cap `c`, and equal to the prescription below `X`;
* at the cap `⊥` gluing at the cut `0` gives a member and a table reading `Y`; at a positive cap,
  if `F` stays below `c` up to the height, `v` itself is the lift; otherwise at the first rank `k`
  where `F` reaches `c`, gluing gives a member `a` agreeing with `b` capped at `k` and a table
  equal to `F` before `k`, reaching `c` at `k`, reading `Y`.  Its rendering is lawful
  (`Scheme.isLawful_render`) and agrees with that of `F` for `b`, hence with `v`, capped at `c`
  (`Scheme.min_render_eq_of_prefix`).

Gluing is a closure property of the members; the rank members (dense rank vectors with lawful
tables) glue (`Scheme.rankGlue_rankMember`).

## References

Bountifulness is [Kni26, Definition 2.5.14].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace CellScheme.Rows

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {X Y : Finset α × ℕ}

/-- **Capped lifts from labellings of all cells**: it suffices to extend labellings of all cells,
lawful below `X` and `Y` and agreeing capped at `c` below `X`. -/
theorem cappedLift_of_forall_full (h : X ≤ Y)
    (H : ∀ c : Label.{u}, IsSelfVisible Y.2 c → ∀ w v : ι → Label.{u},
      R.IsLawfulBelow X (fun e ↦ w e) → R.IsLawfulBelow Y (fun e ↦ v e) →
      (∀ e ∈ D.below X, min (v e) c = min (w e) c) →
      ∃ r : ι → Label.{u}, R.IsLawfulBelow Y (fun e ↦ r e) ∧
        (∀ e ∈ D.below Y, min (r e) c = min (v e) c) ∧ ∀ e ∈ D.below X, r e = w e) :
    R.CappedLift h := by
  refine (cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨r, hr, hrc, hrp⟩ := H c hc (extendBot X p) (extendBot Y q)
    (isLawfulBelow_extendBot.mpr hp) (isLawfulBelow_extendBot.mpr hq) fun e he ↦ by
      rw [extendBot_of_mem _ he, extendBot_of_mem _ (D.below_mono h he)]
      exact hpq ⟨e, he⟩
  exact ⟨fun e ↦ r e, hr, fun e ↦ by rw [hrc e e.2, extendBot_of_mem _ e.2],
    fun e ↦ (hrp e.1 e.2).trans (extendBot_of_mem p e.2)⟩

end CellScheme.Rows

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin S.card → ℕ}

/-- **The old cells of a lawful section of the base form a lawful section of `S`.** -/
theorem isLawful_castAdd_of_isLawful {hS : S.NoFullOne}
    {v : Fin (S.card + ladderCard S Q H) → Label.{u}}
    (hv : (ladderBase H prof hS).rows.IsLawful v) :
    S.rows.IsLawful fun d ↦ v (Fin.castAdd _ d) := by
  have h := hv.comap (isLowerEmbedding_castAdd (S := S) 1 (ladderCard S Q H) (baseRow H prof) hS)
  rw [comap_rows_castAdd] at h
  exact h

variable (S H prof) in
/-- **Gluing of rank vectors**: for a member `b` with a positive table `F`, a cut `k ≤ H` before
which `F` is below a cap `c` self-visible at `1` and at which it is at least `c`, and a labelling
`Y` of the cells, lawful on `S` at grade one (`⊥` above) and agreeing with the table of `b`
capped at `c` at grade one, some member `a` agrees with `b` capped at `k` and has a positive table
`F'`, equal to `F` before `k` and at least `c` at `k`, that reads `Y` at the ranks of `a` at grade
one. -/
def RankGlue : Prop :=
  ∀ (b : Q) (F : ℕ → Label.{u}) (k : ℕ) (c : Label.{u}) (Y : Fin S.card → Label.{u}),
    Monotone F → F 0 = ⊥ → (∀ i, IsSelfVisible 1 (F i)) → (∀ i, 0 < i → i ≤ H → F i ≠ ⊥) →
    k ≤ H → (∀ i < k, F i < c) → c ≤ F k → IsSelfVisible 1 c →
    S.rows.IsLawful (fun d ↦ if S.toCellScheme.grade d = 1 then Y d else ⊥) →
    (∀ d, S.toCellScheme.grade d = 1 → min (Y d) c = min (F (prof b d)) c) →
    ∃ (a : Q) (F' : ℕ → Label.{u}), Monotone F' ∧ F' 0 = ⊥ ∧ (∀ i, IsSelfVisible 1 (F' i)) ∧
      (∀ i, 0 < i → i ≤ H → F' i ≠ ⊥) ∧ (∀ d, min (prof a d) k = min (prof b d) k) ∧
      (∀ i < k, F' i = F i) ∧ c ≤ F' k ∧
      ∀ d, S.toCellScheme.grade d = 1 → F' (prof a d) = Y d

/-- **The lift into the full face of grade one**: for `X ≤ (univ, 1)` not above `(univ, 1)`, the
ladder base lifts capped from `X` to `(univ, 1)` when `S` does and the members glue. -/
theorem cappedLift_ladderBase_one [Nonempty Q] {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H) (hglue : RankGlue S H prof)
    {X : Finset (Fin n) × ℕ} (hXU : X ≤ ((univ : Finset (Fin n)), 1))
    (hX : ¬ ((univ : Finset (Fin n)), 1) ≤ X) (hold : S.rows.CappedLift hXU) :
    (ladderBase H prof hS).rows.CappedLift hXU := by
  classical
  refine CellScheme.Rows.cappedLift_of_forall_full hXU fun c hc w v hw hv hwv ↦ ?_
  have hc1 : IsSelfVisible 1 c := hc
  -- the cells below the full face of grade one are the cells of grade one
  have hgpos (t : Fin (S.card + ladderCard S Q H)) :
      0 < (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t := by
    induction t using Fin.addCases with
    | left d => rw [appendFullCellsScheme_grade_castAdd]; exact hwf.isWellFormed.grade_pos d
    | right j => rw [appendFullCellsScheme_grade_natAdd]; omega
  have hU (t : Fin (S.card + ladderCard S Q H)) :
      t ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) ↔
        (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1 :=
    ⟨fun ht ↦ grade_eq_one_of_mem_below hwf ht, fun ht ↦ ⟨subset_univ _, ht.le⟩⟩
  have hSU (d : Fin S.card) : d ∈ S.toCellScheme.below ((univ : Finset (Fin n)), 1) ↔
      S.toCellScheme.grade d = 1 :=
    ⟨fun hd ↦ by
      have h1 := hwf.isWellFormed.grade_pos d
      have h2 : S.toCellScheme.grade d ≤ 1 := hd.2
      omega,
      fun hd ↦ ⟨subset_univ _, hd.le⟩⟩
  -- the cells below `X` are old cells of grade one
  have hXold (e : Fin (S.card + ladderCard S Q H))
      (he : e ∈ (ladderBase H prof hS).toCellScheme.below X) :
      ∃ d, e = Fin.castAdd _ d ∧ d ∈ S.toCellScheme.below X ∧
        S.toCellScheme.grade d = 1 := by
    rw [← image_castAdd_below (r := baseRow H prof) (h := hS) hX] at he
    obtain ⟨d, hd, rfl⟩ := he
    exact ⟨d, rfl, hd, (hSU d).mp (S.toCellScheme.below_mono hXU hd)⟩
  -- the section `v`, made `⊥` above grade one, is lawful on the base
  set v0 : Fin (S.card + ladderCard S Q H) → Label.{u} := fun t ↦
    if (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1 then v t else ⊥ with hv0
  have hv0l : (ladderBase H prof hS).rows.IsLawful v0 := by
    have h := isLawful_splice_bot (S := ladderBase H prof hS) (k := 1) hv
    convert h using 1
    funext t
    simp only [hv0, CellScheme.splice]
    by_cases ht : (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1
    · rw [ite_eq_left ht, ite_eq_left ht.le]
    · rw [ite_eq_right ht, ite_eq_right (by have := hgpos t; omega)]
  -- the lift of `S`
  have hwold : S.rows.IsLawfulBelow X fun d ↦ w (Fin.castAdd _ d) :=
    (isLawfulBelow_ladderBase_iff hX).mp hw
  have hvold : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1)
      fun d ↦ v (Fin.castAdd _ d) := by
    have h := (isLawful_castAdd_of_isLawful hv0l).isLawfulBelow ((univ : Finset (Fin n)), 1)
    convert h using 1
    funext d
    simp only [hv0, appendFullCellsScheme_grade_castAdd, ite_eq_left ((hSU d).mp d.2)]
  obtain ⟨q', hq', hq'c, hq'w⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists hXU).mp hold c hc
    (fun d ↦ w (Fin.castAdd _ d)) (fun d ↦ v (Fin.castAdd _ d)) hwold hvold
    fun d ↦ by
      have h := hwv (Fin.castAdd _ d) (by
        rw [← image_castAdd_below (r := baseRow H prof) (h := hS) hX]
        exact ⟨d, d.2, rfl⟩)
      exact h
  set Y : Fin S.card → Label.{u} := CellScheme.Rows.extendBot _ q' with hY
  have hYl : S.rows.IsLawful fun d ↦ if S.toCellScheme.grade d = 1 then Y d else ⊥ := by
    have h := isLawful_splice_bot (S := S) (k := 1)
      (CellScheme.Rows.isLawfulBelow_extendBot.mpr hq')
    convert h using 1
    funext d
    simp only [CellScheme.splice]
    by_cases hd : S.toCellScheme.grade d = 1
    · rw [ite_eq_left hd, ite_eq_left hd.le]
    · rw [ite_eq_right hd, ite_eq_right (by have := hwf.isWellFormed.grade_pos d; omega)]
  have hYv (d : Fin S.card) (hd : S.toCellScheme.grade d = 1) :
      min (Y d) c = min (v (Fin.castAdd _ d)) c := by
    rw [hY, CellScheme.Rows.extendBot_of_mem _ ((hSU d).mpr hd)]
    exact hq'c ⟨d, (hSU d).mpr hd⟩
  have hYw (d : Fin S.card) (hd : d ∈ S.toCellScheme.below X) : Y d = w (Fin.castAdd _ d) := by
    rw [hY, CellScheme.Rows.extendBot_of_mem _ (S.toCellScheme.below_mono hXU hd)]
    exact hq'w ⟨d, hd⟩
  -- the rendering of a glued table is the lift
  have hfinish (a : Q) (F' : ℕ → Label.{u}) (hF' : Monotone F') (hF'0 : F' 0 = ⊥)
      (hF'v : ∀ i, IsSelfVisible 1 (F' i)) (hF'p : ∀ i, 0 < i → i ≤ H → F' i ≠ ⊥)
      (hF'Y : ∀ d, S.toCellScheme.grade d = 1 → F' (prof a d) = Y d)
      (hcap : ∀ e ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1),
        min (render S H prof a F' e) c = min (v e) c) :
      ∃ r : Fin (S.card + ladderCard S Q H) → Label.{u},
        (ladderBase H prof hS).rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) (fun e ↦ r e) ∧
        (∀ e ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1),
          min (r e) c = min (v e) c) ∧
        ∀ e ∈ (ladderBase H prof hS).toCellScheme.below X, r e = w e := by
    refine ⟨render S H prof a F',
      (isLawful_render hwf hH hprof a hF' hF'0 hF'v hF'p ?_).isLawfulBelow _,
      hcap, fun e he ↦ ?_⟩
    · convert hYl using 1
      funext d
      by_cases hd : S.toCellScheme.grade d = 1
      · rw [ite_eq_left hd, ite_eq_left hd, hF'Y d hd]
      · rw [ite_eq_right hd, ite_eq_right hd]
    · obtain ⟨d, rfl, hdX, hd1⟩ := hXold e he
      rw [render_castAdd, ite_eq_left hd1, hF'Y d hd1, hYw d hdX]
  by_cases hcb : c = ⊥
  · -- the cap `⊥`: gluing at the cut `0`
    obtain ⟨b⟩ := ‹Nonempty Q›
    obtain ⟨a, F', hF', hF'0, hF'v, hF'p, -, -, -, hF'Y⟩ := hglue b (ladderSource H) 0 c Y
      (monotone_ladderSource H) (ladderSource_zero H) (isSelfVisible_ladderSource H)
      (fun i hi hiH h0 ↦ by rw [ladderSource_eq_bot_iff] at h0; omega) (Nat.zero_le _)
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (hcb ▸ bot_le) hc1 hYl
      (fun d _ ↦ by rw [hcb, min_bot_right, min_bot_right])
    exact hfinish a F' hF' hF'0 hF'v hF'p hF'Y fun e _ ↦ by rw [hcb, min_bot_right, min_bot_right]
  -- a positive cap: the shape of `v`
  rcases exists_render_of_isLawful hwf hH hprof hv0l with hzero | ⟨b, F, hF, hF0, hFv, hFp, hFv0⟩
  · -- `v` is `⊥` at grade one: it is the lift
    refine ⟨v, hv, fun _ _ ↦ rfl, fun e he ↦ ?_⟩
    obtain ⟨d, rfl, -, hd1⟩ := hXold e he
    have hg : (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade (Fin.castAdd _ d) = 1 :=
      by
      rw [appendFullCellsScheme_grade_castAdd]; exact hd1
    have h0 : v (Fin.castAdd _ d) = ⊥ := by
      have := hzero _ hg
      simpa only [hv0, ite_eq_left hg] using this
    have h := hwv _ he
    rw [h0, min_eq_left bot_le] at h
    rcases min_eq_bot.mp h.symm with h' | h'
    · rw [h0, h']
    · exact absurd h' hcb
  have hvF (t : Fin (S.card + ladderCard S Q H))
      (ht : (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1) :
      v t = F (baseIndex H prof b t) := by
    have := hFv0 t ht
    simpa only [hv0, ite_eq_left ht] using this
  by_cases hreach : ∃ i, i ≤ H ∧ c ≤ F i
  swap
  · -- `F` stays below the cap: `v` is the lift
    push Not at hreach
    refine ⟨v, hv, fun _ _ ↦ rfl, fun e he ↦ ?_⟩
    obtain ⟨d, rfl, -, hd1⟩ := hXold e he
    have hg : (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade (Fin.castAdd _ d) = 1 :=
      by
      rw [appendFullCellsScheme_grade_castAdd]; exact hd1
    have hlt : v (Fin.castAdd _ d) < c := by
      rw [hvF _ hg]; exact hreach _ (baseIndex_le hprof b _)
    have h := hwv _ he
    rw [min_eq_left hlt.le] at h
    rcases le_total (w (Fin.castAdd _ d)) c with hle | hle
    · rw [min_eq_left hle] at h; exact h
    · rw [min_eq_right hle] at h; exact absurd h hlt.ne
  -- the first rank where `F` reaches the cap
  set k := Nat.find hreach with hk
  obtain ⟨hkH, hck⟩ := Nat.find_spec hreach
  have hlow (i : ℕ) (hi : i < k) : F i < c := by
    have := Nat.find_min hreach hi
    push Not at this
    exact this (by omega)
  obtain ⟨a, F', hF', hF'0, hF'v, hF'p, hab, hF'low, hF'k, hF'Y⟩ := hglue b F k c Y hF hF0 hFv hFp
    hkH hlow hck hc1 hYl fun d hd ↦ by
      rw [hYv d hd, hvF _ (by rw [appendFullCellsScheme_grade_castAdd]; exact hd),
        baseIndex_castAdd]
  refine hfinish a F' hF' hF'0 hF'v hF'p hF'Y fun e he ↦ ?_
  have he1 := (hU e).mp he
  rw [min_render_eq_of_prefix hkH hab hF' hF hF'low hF'k hck e, hvF e he1, render, ite_eq_left he1]

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Extension.LadderGlue
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderMembers
-- import VaughtConjecture.Extension.LadderLift

/-!
# Gluing of rank members

Roadmap, Layer 3 ((R3) and (R4), legality of the padded grade-one base at the ladder).

**The rank members glue** (`Scheme.rankGlue_rankMember`), at a height at least the number of cells.
Let `b` be a rank member with a positive table `F`, `k ≤ H` the first rank where `F` reaches a
cap `c`, and `Y` a lawful labelling at grade one agreeing with the table of `b` capped at `c`.
At the cut `0` the rank vector of `Y` is a member (`Scheme.exists_rankMember_of_isLawful`).  At a
positive cut the cells split into the **low** ones (rank of `b` below `k`), where `Y` is the table
of `b`, and the **high** ones, where `Y` is at least `c`.  The glued vector keeps the ranks of `b`
on the low cells, ranks the high cells of grade one by their values of `Y` from `k` on, and gives
the other high cells the rank `k`:

* it is at most the number of cells (the low ranks `1, …, k - 1` are realized by low cells, by
  density of `b`, and the high values by high cells) and dense;
* its tables are lawful (`Scheme.hasLawfulTables_of_order`): at a low cell its minimum with the
  rank of the cell is that of `b`; at a high cell the order along the row comes from that of `b`
  (read through the codes of the ladder, which reflect the order of ranks) on low cells and from
  that of `Y` on high cells, and a high cell is never read below a low one since `Y` separates
  them at `c`;
* the table equal to `F` before `k` and above it `c` or the value table of `Y` on the high cells
  reads `Y` at the glued ranks.

Hence the ladder base over the rank members is consistent
(`Scheme.isConsistent_ladderBase_rankMember`) and lifts capped into the full face of grade one
from every pair below it from which `S` does (`Scheme.cappedLift_ladderBase_rankMember`); the rank
vector of every lawful state is a rank member (`Scheme.RankMember.ofLawful`).

## References

Lawful sections are [Kni26, Definition 2.5.4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {H : ℕ}

/-- **The rank members glue**, at a height at least the number of cells. -/
theorem rankGlue_rankMember (hwf : S.IsWellFormed) (hcard : S.card ≤ H) :
    RankGlue S H (rankProf.{u} S H) := by
  classical
  intro b F k c Y hF hF0 hFv hFp hkH hlow hck hc hYl hYb
  by_cases hk0 : k = 0
  · -- the cut `0`
    subst hk0
    have hc0 : c = ⊥ := le_bot_iff.mp (hF0 ▸ hck)
    obtain ⟨a, F', hF', hF'0, hF'v, hF'p, hF'Y⟩ := exists_rankMember_of_isLawful hwf hcard hYl
    exact ⟨a, F', hF', hF'0, hF'v, hF'p, fun _ ↦ by simp, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      hc0 ▸ bot_le, hF'Y⟩
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hcb : ⊥ < c := hF0 ▸ hlow 0 hk1
  set bv : Fin S.card → ℕ := rankProf S H b with hbv
  have hbH (d : Fin S.card) : bv d ≤ H := rankProf_le S H b d
  have hFb (i : ℕ) (hi : i ≤ H) : F i = ⊥ ↔ i = 0 :=
    ⟨fun h ↦ by_contra fun h' ↦ hFp i (Nat.pos_of_ne_zero h') hi h, fun h ↦ h ▸ hF0⟩
  -- the values of `Y` at grade one
  have hYv (d : Fin S.card) (hd : S.toCellScheme.grade d = 1) : IsSelfVisible 1 (Y d) := by
    have h := hYl.orderly d
    simp only [hd, ite_true] at h
    exact h
  have hYlow (d : Fin S.card) (hd : S.toCellScheme.grade d = 1) (hb : bv d < k) :
      Y d = F (bv d) := by
    have h := hYb d hd
    rw [min_eq_left (hlow _ hb).le] at h
    rcases le_total (Y d) c with h' | h'
    · rwa [min_eq_left h'] at h
    · rw [min_eq_right h'] at h
      exact absurd h.symm (hlow _ hb).ne
  have hYhigh (d : Fin S.card) (hd : S.toCellScheme.grade d = 1) (hb : k ≤ bv d) : c ≤ Y d := by
    have h := hYb d hd
    rw [min_eq_right (hck.trans (hF hb))] at h
    exact min_eq_right_iff.mp h
  -- the high values and their ranks
  set Yh : Fin S.card → Label.{u} := fun e ↦
    if S.toCellScheme.grade e = 1 ∧ k ≤ bv e then Y e else ⊥ with hYh
  have hYhe (e : Fin S.card) (he : S.toCellScheme.grade e = 1) (hb : k ≤ bv e) : Yh e = Y e := by
    simp only [hYh, he, hb, and_self, ite_true]
  have hYh0 (e : Fin S.card) (he : Yh e ≠ ⊥) : S.toCellScheme.grade e = 1 ∧ k ≤ bv e := by
    by_contra h
    simp only [hYh, ite_eq_right h, ne_eq, not_true_eq_false] at he
  have hYhv (e : Fin S.card) : IsSelfVisible 1 (Yh e) := by
    by_cases he : S.toCellScheme.grade e = 1 ∧ k ≤ bv e
    · rw [hYhe e he.1 he.2]; exact hYv e he.1
    · simp only [hYh, ite_eq_right he]; exact isSelfVisible_bot _
  set j : Fin S.card → ℕ := fun d ↦ valueRank Yh (Y d) with hj
  -- the glued vector
  set wv : Fin S.card → ℕ := fun d ↦
    if bv d < k then bv d else if S.toCellScheme.grade d = 1 then k - 1 + j d else k with hwv
  have hwlow (d : Fin S.card) (hb : bv d < k) : wv d = bv d := by simp only [hwv, hb, ite_true]
  have hwhigh1 (d : Fin S.card) (hd : S.toCellScheme.grade d = 1) (hb : k ≤ bv d) :
      wv d = k - 1 + j d := by
    simp only [hwv, not_lt.mpr hb, hd, ite_true, ite_false]
  have hwhigh (d : Fin S.card) (hb : k ≤ bv d) : k ≤ wv d := by
    simp only [hwv, not_lt.mpr hb, ite_false]
    split_ifs with hd
    · have : 1 ≤ j d := by
        rw [hj]; simp only
        rw [← hYhe d hd hb]
        exact Nat.pos_of_ne_zero fun h0 ↦ (hcb.trans_le (hYhigh d hd hb)).ne'
          ((rankVector_eq_zero_iff (R := Yh) d).mp h0 ▸ (hYhe d hd hb).symm)
      omega
    · exact le_rfl
  -- the bound
  have hjle (d : Fin S.card) : j d ≤ #((univ.image Yh).filter (· ≠ ⊥)) :=
    valueRank_le_card_values _
  have hcount (d : Fin S.card) (hb : k ≤ bv d) :
      k - 1 + #((univ.image Yh).filter (· ≠ ⊥)) ≤ S.card := by
    set A := univ.filter fun e ↦ 0 < bv e ∧ bv e < k with hA
    set B := univ.filter fun e ↦ S.toCellScheme.grade e = 1 ∧ k ≤ bv e with hB
    have hAk : k - 1 ≤ #A := by
      have hsub : Icc 1 (k - 1) ⊆ A.image bv := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
        obtain ⟨e, he⟩ := b.2.1 i hi1 d (by change i ≤ bv d; omega)
        have he' : bv e = i := he
        refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, he'⟩
        rw [he']
        omega
      calc k - 1 = #(Icc 1 (k - 1)) := by simp
        _ ≤ #(A.image bv) := card_le_card hsub
        _ ≤ #A := card_image_le
    have hBV : #((univ.image Yh).filter (· ≠ ⊥)) ≤ #B := by
      refine (card_le_card fun x hx ↦ ?_).trans (card_image_le (s := B) (f := Y))
      obtain ⟨hx1, hx0⟩ := mem_filter.mp hx
      obtain ⟨e, -, rfl⟩ := mem_image.mp hx1
      obtain ⟨he1, he2⟩ := hYh0 e hx0
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he1, he2⟩, (hYhe e he1 he2).symm⟩
    have hdisj : Disjoint A B := disjoint_filter.mpr fun e _ h1 h2 ↦ by omega
    have hAB : #A + #B ≤ S.card := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans (by simp)
    omega
  have hwvH (d : Fin S.card) : wv d ≤ H := by
    by_cases hb : bv d < k
    · rw [hwlow d hb]; exact hbH d
    · by_cases hd : S.toCellScheme.grade d = 1
      · rw [hwhigh1 d hd (not_lt.mp hb)]
        have := hcount d (not_lt.mp hb)
        have := hjle d
        omega
      · simp only [hwv, hb, hd, ite_false]; exact hkH
  -- density
  have hdense : IsDenseRanks S wv := by
    intro i hi d hd
    by_cases hik : i < k
    · have hbd : i ≤ bv d := by
        by_cases hb : bv d < k
        · rw [hwlow d hb] at hd; exact hd
        · omega
      obtain ⟨e, he⟩ := b.2.1 i hi d hbd
      have he' : bv e = i := he
      exact ⟨e, by rw [hwlow e (he' ▸ hik), he']⟩
    · have hb : k ≤ bv d := by
        by_contra hb
        rw [hwlow d (not_le.mp hb)] at hd
        omega
      by_cases hd1 : S.toCellScheme.grade d = 1
      · rw [hwhigh1 d hd1 hb] at hd
        obtain ⟨e, he0, he⟩ := exists_valueRank_eq (Z := Yh) (i := i - (k - 1)) (by omega)
          ((show i - (k - 1) ≤ j d by omega).trans (hjle d))
        obtain ⟨he1, he2⟩ := hYh0 e he0
        refine ⟨e, ?_⟩
        rw [hwhigh1 e he1 he2]
        have hje : j e = i - (k - 1) := by
          rw [hj]
          simp only
          rw [← hYhe e he1 he2]
          exact he
        omega
      · have hwd : wv d = k := by simp only [hwv, not_lt.mpr hb, hd1, ite_false]
        exact ⟨d, by omega⟩
  -- the cells below a cell of grade one have grade one
  have hg1 (s : Fin S.card) (hs : S.toCellScheme.grade s = 1)
      (x : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
      S.toCellScheme.grade x = 1 := by
    have h1 : S.toCellScheme.grade x ≤ 1 := hs ▸ x.2.2
    have h2 := hwf.isWellFormed.grade_pos x.1
    omega
  -- the order and availability of `b`, read through the codes of the ladder
  have hTb := b.2.2 (ladderSource H) (monotone_ladderSource H) (ladderSource_zero H)
    (isSelfVisible_ladderSource H) fun i hi _ h0 ↦ by
      rw [ladderSource_eq_bot_iff] at h0; omega
  have hbord (s : Fin S.card) (hs : S.toCellScheme.grade s = 1)
      (d e : S.toCellScheme.below (S.toCellScheme.gradedIndex s))
      (h : S.rows.row s e ≤ visibilityReplace 1 1 (S.rows.row s d)) :
      min (bv e) (bv s) ≤ min (bv d) (bv s) := by
    have h1 := min_le_min_of_isLawful hwf hTb hs h
    change min (if S.toCellScheme.grade e = 1 then ladderSource H (bv e) else ⊥)
        (if S.toCellScheme.grade s = 1 then ladderSource H (bv s) else ⊥) ≤
      min (if S.toCellScheme.grade d = 1 then ladderSource H (bv d) else ⊥)
        (if S.toCellScheme.grade s = 1 then ladderSource H (bv s) else ⊥) at h1
    rw [ite_eq_left (hg1 s hs e), ite_eq_left (hg1 s hs d), ite_eq_left hs,
      ← (monotone_ladderSource H).map_min, ← (monotone_ladderSource H).map_min] at h1
    exact (ladderSource_le_ladderSource_iff ((min_le_left _ _).trans (hbH _))
      ((min_le_left _ _).trans (hbH _))).mp h1
  have hbav (s t : Fin S.card) (hs : S.toCellScheme.grade s = 1)
      (ht : S.toCellScheme.grade t = 1) (hst : S.toCellScheme.scope s ⊆ S.toCellScheme.scope t) :
      ∃ u, S.toCellScheme.gradedIndex u = S.toCellScheme.gradedIndex t ∧ bv s ≤ bv u := by
    obtain ⟨u, hu, hle⟩ := hTb.availability s t hst (hs.trans ht.symm)
    have hgu : S.toCellScheme.grade u = 1 := (congrArg Prod.snd hu).trans ht
    refine ⟨u, hu, ?_⟩
    change (if S.toCellScheme.grade s = 1 then ladderSource H (bv s) else ⊥) ≤
      (if S.toCellScheme.grade u = 1 then ladderSource H (bv u) else ⊥) at hle
    rw [ite_eq_left hs, ite_eq_left hgu] at hle
    exact (ladderSource_le_ladderSource_iff (hbH s) (hbH u)).mp hle
  -- the order and availability of `Y`
  have hYord (s : Fin S.card) (hs : S.toCellScheme.grade s = 1)
      (d e : S.toCellScheme.below (S.toCellScheme.gradedIndex s))
      (h : S.rows.row s e ≤ visibilityReplace 1 1 (S.rows.row s d)) :
      min (Y e) (Y s) ≤ min (Y d) (Y s) := by
    have h1 := min_le_min_of_isLawful hwf hYl hs h
    simp only [hg1 s hs e, hg1 s hs d, hs, ite_true] at h1
    exact h1
  have hYav (s t : Fin S.card) (hs : S.toCellScheme.grade s = 1)
      (ht : S.toCellScheme.grade t = 1) (hst : S.toCellScheme.scope s ⊆ S.toCellScheme.scope t) :
      ∃ u, S.toCellScheme.gradedIndex u = S.toCellScheme.gradedIndex t ∧
        S.toCellScheme.grade u = 1 ∧ Y s ≤ Y u := by
    obtain ⟨u, hu, hle⟩ := hYl.availability s t hst (hs.trans ht.symm)
    have hgu : S.toCellScheme.grade u = 1 := (congrArg Prod.snd hu).trans ht
    simp only [hs, hgu, ite_true] at hle
    exact ⟨u, hu, hgu, hle⟩
  -- the glued vector has lawful tables
  have htab : HasLawfulTables.{u} S H wv := by
    refine hasLawfulTables_of_order hwf (fun d _ ↦ hwvH d) hYl (fun d hd ↦ ?_)
      (fun s hs d e h ↦ ?_) (fun s t hs ht hst ↦ ?_)
    · rw [ite_eq_left hd]
      by_cases hb : bv d < k
      · rw [hwlow d hb, hYlow d hd hb, hFb _ (hbH d)]
      · have := hwhigh d (not_lt.mp hb)
        refine ⟨fun h ↦ by omega, fun h ↦ absurd h ?_⟩
        exact (hcb.trans_le (hYhigh d hd (not_lt.mp hb))).ne'
    · have hb := hbord s hs d e h
      have hy := hYord s hs d e h
      have hd1 := hg1 s hs d
      have he1 := hg1 s hs e
      by_cases hsl : bv s < k
      · have key (x : Fin S.card) : min (wv x) (wv s) = min (bv x) (bv s) := by
          rw [hwlow s hsl]
          by_cases hxl : bv x < k
          · rw [hwlow x hxl]
          · have := hwhigh x (not_lt.mp hxl)
            omega
        rw [key, key]
        exact hb
      · have hsh := not_lt.mp hsl
        have hws : k ≤ wv s := hwhigh s hsh
        by_cases hdl : bv d < k
        · rw [hwlow d hdl, min_eq_left (by omega : bv d ≤ wv s)]
          by_cases hel : bv e < k
          · rw [hwlow e hel, min_eq_left (by omega : bv e ≤ wv s)]
            omega
          · exfalso
            have h1 : c ≤ min (Y e) (Y s) := le_min (hYhigh e he1 (not_lt.mp hel))
              (hYhigh s hs hsh)
            have h2 : min (Y d) (Y s) < c :=
              (min_le_left _ _).trans_lt (by rw [hYlow d hd1 hdl]; exact hlow _ hdl)
            exact absurd (h1.trans hy) (not_le.mpr h2)
        · have hdh := not_lt.mp hdl
          by_cases hel : bv e < k
          · rw [hwlow e hel]
            have := hwhigh d hdh
            omega
          · have heh := not_lt.mp hel
            rw [hwhigh1 e he1 heh, hwhigh1 d hd1 hdh, hwhigh1 s hs hsh]
            have hj' : min (j e) (j s) ≤ min (j d) (j s) := by
              simp only [hj]
              rw [← (monotone_valueRank Yh).map_min, ← (monotone_valueRank Yh).map_min]
              exact monotone_valueRank Yh hy
            omega
    · by_cases hsl : bv s < k
      · obtain ⟨u, hu, hle⟩ := hbav s t hs ht hst
        refine ⟨u, hu, ?_⟩
        rw [hwlow s hsl]
        by_cases hul : bv u < k
        · rw [hwlow u hul]; exact hle
        · have := hwhigh u (not_lt.mp hul)
          omega
      · obtain ⟨u, hu, hgu, hle⟩ := hYav s t hs ht hst
        have hsh := not_lt.mp hsl
        have huh : k ≤ bv u := by
          by_contra hul
          have hYu := hYlow u hgu (not_le.mp hul)
          exact absurd ((hYhigh s hs hsh).trans hle) (not_le.mpr (hYu ▸ hlow _ (not_le.mp hul)))
        refine ⟨u, hu, ?_⟩
        rw [hwhigh1 s hs hsh, hwhigh1 u hgu huh]
        have : j s ≤ j u := monotone_valueRank Yh hle
        omega
  -- the member and its table
  let a : RankMember S H := ⟨fun d ↦ ⟨wv d, Nat.lt_succ_of_le (hwvH d)⟩, hdense, htab⟩
  refine ⟨a, fun i ↦ if i < k then F i else max c (valueTable Yh (i - (k - 1))),
    fun i i' hii' ↦ ?_, ?_, fun i ↦ ?_, fun i hi hiH ↦ ?_, fun d ↦ ?_, fun i hi ↦ ?_, ?_,
    fun d hd ↦ ?_⟩
  · dsimp only
    by_cases hi' : i' < k
    · rw [ite_eq_left hi', ite_eq_left (by omega)]
      exact hF hii'
    · by_cases hi : i < k
      · rw [ite_eq_left hi, ite_eq_right hi']
        exact (hlow i hi).le.trans (le_max_left _ _)
      · rw [ite_eq_right hi, ite_eq_right hi']
        exact max_le_max le_rfl (monotone_valueTable (by omega))
  · dsimp only
    rw [ite_eq_left (by omega)]
    exact hF0
  · dsimp only
    split_ifs
    · exact hFv i
    · exact hc.max (isSelfVisible_valueTable hYhv _)
  · dsimp only
    split_ifs with hik
    · exact hFp i hi hiH
    · exact fun h ↦ hcb.ne' (le_bot_iff.mp (h ▸ le_max_left _ _))
  · change min (wv d) k = min (bv d) k
    by_cases hb : bv d < k
    · rw [hwlow d hb]
    · have := hwhigh d (not_lt.mp hb)
      omega
  · dsimp only
    rw [ite_eq_left hi]
  · dsimp only
    rw [ite_eq_right (lt_irrefl k)]
    exact le_max_left _ _
  · change (if wv d < k then F (wv d) else max c (valueTable Yh (wv d - (k - 1)))) = Y d
    by_cases hb : bv d < k
    · rw [hwlow d hb, ite_eq_left hb, hYlow d hd hb]
    · have hbh := not_lt.mp hb
      have hk' := hwhigh d hbh
      rw [hwhigh1 d hd hbh] at hk' ⊢
      rw [ite_eq_right (by omega), show k - 1 + j d - (k - 1) = j d by omega]
      simp only [hj]
      rw [← hYhe d hd hbh, valueTable_valueRank, hYhe d hd hbh, max_eq_right (hYhigh d hd hbh)]

/-- **The rank vector of a lawful state is a rank member**, at a height at least the number of
cells. -/
noncomputable def RankMember.ofLawful (hwf : S.IsWellFormed) (hcard : S.card ≤ H)
    {R : Fin S.card → Label.{u}} (hR : S.rows.IsLawful R) : RankMember S H :=
  ⟨fun d ↦ ⟨rankVector R d, Nat.lt_succ_of_le ((rankVector_le d).trans (by simpa using hcard))⟩,
    fun i hi d hd ↦ by
      obtain ⟨e, -, he⟩ := exists_valueRank_eq (Z := R) hi
        ((show i ≤ valueRank R (R d) from hd).trans (valueRank_le_card_values _))
      exact ⟨e, he⟩,
    fun _ hf h0 hv hp ↦ isLawful_rankTable hwf hR
      (fun d ↦ (rankVector_le d).trans (by simpa using hcard)) hf h0 hv hp⟩

theorem rankProf_ofLawful (hwf : S.IsWellFormed) (hcard : S.card ≤ H)
    {R : Fin S.card → Label.{u}} (hR : S.rows.IsLawful R) (d : Fin S.card) :
    rankProf S H (RankMember.ofLawful hwf hcard hR) d = rankVector R d := rfl

/-! ### The padded grade-one base over the rank members -/

/-- **The ladder base over the rank members is consistent.** -/
theorem isConsistent_ladderBase_rankMember {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (hcons : S.rows.IsConsistent) (hH : 0 < H) :
    (ladderBase H (rankProf.{u} S H) hS).rows.IsConsistent :=
  isConsistent_ladderBase hwf hcons hH (rankProf_le S H) (rankTablesLawful_rankMember S H)

/-- **The lift into the full face of grade one over the rank members**: for `X ≤ (univ, 1)` not
above `(univ, 1)`, the ladder base over the rank members lifts capped from `X` to `(univ, 1)`
whenever `S` does, at a height at least the number of cells. -/
theorem cappedLift_ladderBase_rankMember {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (hH : 0 < H) (hcard : S.card ≤ H) {X : Finset (Fin n) × ℕ}
    (hXU : X ≤ ((univ : Finset (Fin n)), 1)) (hX : ¬ ((univ : Finset (Fin n)), 1) ≤ X)
    (hold : S.rows.CappedLift hXU) :
    (ladderBase H (rankProf.{u} S H) hS).rows.CappedLift hXU :=
  cappedLift_ladderBase_one hwf hH (rankProf_le S H) (rankGlue_rankMember hwf hcard) hXU hX hold

/-- **The lift into the full face of grade one through two faces**: if the cells of `S` of grade
one lie below `U` or below `V` (two pairs below `(univ, 1)`), those below both lie below `O`, and
`S` lifts capped from `I` to `U` and from `O` to `V`, then the ladder base over the rank members
lifts capped from `I` to `(univ, 1)` (`CellScheme.Rows.cappedLift_of_union`).  For the attachment
of a donor to a context along a root, `U` and `V` are the context and donor faces at grade one and
`O` the root. -/
theorem cappedLift_ladderBase_rankMember_of_union {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (hH : 0 < H) (hcard : S.card ≤ H) {I U V O : Finset (Fin n) × ℕ}
    (hIU : I ≤ U) (hOU : O ≤ U) (hOV : O ≤ V) (hUY : U ≤ ((univ : Finset (Fin n)), 1))
    (hVY : V ≤ ((univ : Finset (Fin n)), 1)) (hI : ¬ ((univ : Finset (Fin n)), 1) ≤ I)
    (hcover : ∀ d ∈ S.toCellScheme.below ((univ : Finset (Fin n)), 1),
      d ∈ S.toCellScheme.below U ∨ d ∈ S.toCellScheme.below V)
    (hinter : ∀ d ∈ S.toCellScheme.below U, d ∈ S.toCellScheme.below V →
      d ∈ S.toCellScheme.below O)
    (hleft : S.rows.CappedLift hIU) (hright : S.rows.CappedLift hOV) :
    (ladderBase H (rankProf.{u} S H) hS).rows.CappedLift (hIU.trans hUY) :=
  cappedLift_ladderBase_rankMember hwf hH hcard _ hI
    (CellScheme.Rows.cappedLift_of_union hIU hOU hOV hUY hVY hcover hinter hleft hright)

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Extension.LadderSeedBase
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderGlue

/-!
# The padded grade-one base of a seed

Roadmap, Layer 3 ((R3) and (R4), the attachment scheme and the padded grade-one base of the
recognizing growth carrier).

The **attachment scheme** of the growth carrier is the amalgam of a seed (`Seed`, two legal
coatom types with a common face, [Kni26, Definition 4.3.1]): over the growth seed
(`StageType.exists_growthSeed`) its first coatom type is the context `t'` and its face along the
root followed by the new point is the donor `d`, literally.  It has no cell of full scope, its rows
are consistent and coded, and its rows are bountiful [Kni26, Lemma 4.3.2]: in particular it lifts
capped from every graded face into the full face of grade one, where it has no cell.

**The padded grade-one base of a seed** (`Seed.ladderBase`) is the ladder base of the amalgam over
the rank members (`Scheme.RankMember`) at a height `H` at least the number of cells.  It is
consistent, well formed and coded, and **lifts capped between graded faces `X ≤ Y` whenever `Y`
is not of full scope or is the full face of grade one** (`Seed.cappedLift_ladderBase`): below a pair
not of full scope the base is the amalgam (`Scheme.cappedLift_ladderBase_iff`), and into the full
face of grade one the lift is that of the amalgam followed by gluing of rank members
(`Scheme.cappedLift_ladderBase_rankMember`).  The pairs of full scope at grades `2` and above are
those of the layers above the base.

## References

The amalgam of two coatom domains and its bountifulness are [Kni26, Definition 4.3.1 and
Lemma 4.3.2].
-/

universe u

namespace VaughtConjecture

open Finset

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m) (H : ℕ)

/-- The amalgam of a seed has no cell above the full face of grade one. -/
theorem noFullOne : I.amalgam.toScheme.NoFullOne := fun d ↦ I.not_univ_le 1 d

/-- **The padded grade-one base of a seed**: the ladder base of its amalgam over the rank members
at the height `H`. -/
noncomputable abbrev ladderBase : Scheme.{u} (m + 2) :=
  Scheme.ladderBase H (Scheme.rankProf.{u} I.amalgam.toScheme H) I.noFullOne

/-- The padded grade-one base of a seed is consistent. -/
theorem isConsistent_ladderBase (hH : 0 < H) : (I.ladderBase H).rows.IsConsistent :=
  Scheme.isConsistent_ladderBase_rankMember I.amalgam.isWellFormed I.isConsistent hH

/-- The padded grade-one base of a seed is well formed. -/
theorem isWellFormed_ladderBase : (I.ladderBase H).IsWellFormed :=
  Scheme.isWellFormed_ladderBase I.amalgam.isWellFormed (by omega)

/-- The padded grade-one base of a seed is coded. -/
theorem isCoded_ladderBase : (I.ladderBase H).IsCoded :=
  Scheme.isCoded_ladderBase I.amalgam.isCoded

/-- **The padded grade-one base of a seed lifts capped** between graded faces `X ≤ Y` when `Y` is
not of full scope or is the full face of grade one, at a height at least the number of cells of
the amalgam. -/
theorem cappedLift_ladderBase (hH : 0 < H) (hcard : I.amalgam.card ≤ H)
    {X Y : Finset (Fin (m + 2)) × ℕ} (hX : X ∈ I.amalgam.toCellScheme.gradedFaces)
    (hY : Y ∈ I.amalgam.toCellScheme.gradedFaces) (h : X ≤ Y)
    (hY1 : Y.1 ≠ univ ∨ Y = ((univ : Finset (Fin (m + 2))), 1)) :
    (I.ladderBase H).rows.CappedLift h := by
  rcases hY1 with hY1 | rfl
  · have hYu : ¬ ((univ : Finset (Fin (m + 2))), 1) ≤ Y := fun hle ↦
      hY1 (eq_univ_of_forall fun x ↦ hle.1 (mem_univ x))
    exact (Scheme.cappedLift_ladderBase_iff h hYu).mpr (I.isBountiful hX hY h)
  · by_cases hXu : X.1 = univ
    · exact CellScheme.Rows.cappedLift_of_fst_eq h hXu
    · have hXn : ¬ ((univ : Finset (Fin (m + 2))), 1) ≤ X := fun hle ↦
        hXu (eq_univ_of_forall fun x ↦ hle.1 (mem_univ x))
      exact Scheme.cappedLift_ladderBase_rankMember I.amalgam.isWellFormed hH hcard h hXn
        (I.isBountiful hX hY h)

end Seed

end VaughtConjecture

end

-- VaughtConjecture.Extension.LadderStates
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderSeedBase

/-!
# Complete states on the padded grade-one base

Roadmap, Layer 3 ((R3) and (R4), the controller rows of the recognizing growth carrier).

A **complete state** is a lawful section `R` of the amalgam of a seed: all cells, all grades.  Its
**positive table** (`Label.posTable R`) is `⊥` at `0` and above it the value table of `R`, at least
`1`: it is monotone, self-visible at `1` when `R` is, positive at every
positive rank, and reads `R` at its rank vector (`Label.posTable_rankVector`).

**The extension of a state to the base** (`Seed.stateExt`): `R` on the cells of the amalgam, and on
the ladder its positive table at the base indices of its rank member (`Scheme.RankMember.ofLawful`).
It is a lawful section of the padded grade-one base (`Seed.isLawful_stateExt`), by the general
**extension lemma** (`Scheme.isLawful_ladderExtend`): a labelling of the base, lawful on the old
cells and reading a positive table at the base indices of a member at every cell of grade one, is
lawful.  On the ladder the extension reads the rungs of the member of `R` as the table
(`Seed.stateExt_rung`), and its top rung dominates every value of `R` (`Seed.le_stateExt_top`).

## References

Lawful sections are [Kni26, Definition 2.5.4]; witnesses are [Kni26, Definition 2.3.9].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Label

variable {ι : Type*} [Fintype ι] {Z : ι → Label.{u}}

/-- A label self-visible at `1` other than `⊥` is at least `1`. -/
theorem one_le_of_isSelfVisible {x : Label.{u}} (hx : IsSelfVisible 1 x) (h0 : x ≠ ⊥) :
    (1 : Label.{u}) ≤ x := by
  induction x using recBotCoeTop with
  | bot => exact absurd rfl h0
  | coe o =>
    have h1 : (1 : Ordinal.{u}) ≤ o % Ordinal.omega0 := by exact_mod_cast isSelfVisible_coe.mp hx
    have h2 : (1 : Ordinal.{u}) ≤ o := h1.trans (Ordinal.mod_le _ _)
    exact_mod_cast h2
  | top => exact le_top

/-- The **positive table** of `Z`: `⊥` at `0`, and at a positive rank the value table of `Z`, at
least `1`. -/
noncomputable def posTable (Z : ι → Label.{u}) (i : ℕ) : Label.{u} :=
  if i = 0 then ⊥ else max (valueTable Z i) 1

theorem posTable_zero : posTable Z 0 = ⊥ := by simp [posTable]

theorem monotone_posTable : Monotone (posTable Z) := by
  intro i i' hii'
  by_cases hi : i = 0
  · simp only [posTable, hi, ite_true]; exact bot_le
  · simp only [posTable, hi, ite_false, show i' ≠ 0 by omega]
    exact max_le_max (monotone_valueTable hii') le_rfl

theorem posTable_ne_bot {i : ℕ} (hi : i ≠ 0) : posTable Z i ≠ ⊥ := by
  simp only [posTable, hi, ite_false]
  exact fun h ↦ absurd (le_bot_iff.mp ((le_max_right _ _).trans h.le))
    (WithBot.coe_ne_bot (a := (1 : WithTop Ordinal.{u})))

theorem isSelfVisible_posTable (hZ : ∀ e, IsSelfVisible 1 (Z e)) (i : ℕ) :
    IsSelfVisible 1 (posTable Z i) := by
  unfold posTable
  split_ifs
  · exact isSelfVisible_bot _
  · exact (isSelfVisible_valueTable hZ i).max (isSelfVisible_one.mpr le_rfl)

/-- **The positive table reads `Z` at its rank vector**, for `Z` self-visible at `1`. -/
theorem posTable_rankVector (hZ : ∀ e, IsSelfVisible 1 (Z e)) (d : ι) :
    posTable Z (rankVector Z d) = Z d := by
  by_cases h0 : rankVector Z d = 0
  · rw [h0, posTable_zero, (rankVector_eq_zero_iff d).mp h0]
  · have hZd : Z d ≠ ⊥ := fun h ↦ h0 ((rankVector_eq_zero_iff d).mpr h)
    simp only [posTable, h0, ite_false]
    rw [rankVector, valueTable_valueRank, max_eq_left (one_le_of_isSelfVisible (hZ d) hZd)]

/-- Every value of `Z` lies below the positive table at any rank at least its rank. -/
theorem le_posTable (hZ : ∀ e, IsSelfVisible 1 (Z e)) {d : ι} {i : ℕ}
    (hi : rankVector Z d ≤ i) : Z d ≤ posTable Z i :=
  (posTable_rankVector hZ d).symm.le.trans (monotone_posTable hi)

/-- The positive table takes the values `⊥`, `1` and the values of `Z`. -/
theorem posTable_eq (i : ℕ) : posTable Z i = ⊥ ∨ posTable Z i = 1 ∨ ∃ e, posTable Z i = Z e := by
  classical
  unfold posTable
  split_ifs
  · exact .inl rfl
  · rcases max_choice (valueTable Z i) 1 with h | h <;> rw [h]
    · by_cases hne : (univ.filter fun e ↦ valueRank Z (Z e) ≤ i).Nonempty
      · obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup _ hne Z
        exact .inr (.inr ⟨e, he⟩)
      · rw [not_nonempty_iff_eq_empty] at hne
        exact .inl (by rw [valueTable, hne, sup_empty])
    · exact .inr (.inl rfl)

end Label

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin S.card → ℕ}

/-- **The extension lemma**: a labelling `v` of the ladder base, lawful on the old cells, reading a
positive table `f` at the base indices of a member `a` at every cell of grade one, is lawful. -/
theorem isLawful_ladderExtend {hS : S.NoFullOne} (hwf : S.IsWellFormed) (hH : 0 < H)
    (hprof : ∀ a d, prof a d ≤ H) (a : Q) {f : ℕ → Label.{u}} (hf : Monotone f) (h0 : f 0 = ⊥)
    (hv : ∀ i, IsSelfVisible 1 (f i)) (hp : ∀ i, 0 < i → i ≤ H → f i ≠ ⊥)
    {v : Fin (S.card + ladderCard S Q H) → Label.{u}}
    (hold : S.rows.IsLawful fun d ↦ v (Fin.castAdd _ d))
    (hgr : ∀ t, (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t = 1 →
      v t = f (baseIndex H prof a t)) :
    (ladderBase H prof hS).rows.IsLawful v := by
  classical
  have hgr1 (t : Fin (S.card + ladderCard S Q H))
      (ht : t ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1)) :
      v t = f (baseIndex H prof a t) := hgr t (grade_eq_one_of_mem_below hwf ht)
  refine isLawful_appendFullCells hold (fun j ↦ by
      rw [hgr _ (appendFullCellsScheme_grade_natAdd _ _ _ _)]; exact hv _)
    (fun i' ↦ ?_) (fun s hs ↦ ?_)
  · -- locality at the ladder point `i'`
    set c' := (ladderEquiv S Q H).symm i' with hc'
    set e := baseIndex H prof a (Fin.natAdd _ i') with he
    have hec : e ≤ ladderCeil prof c' := by
      rw [he, baseIndex_natAdd]; exact min_le_right _ _
    have hecut : e ≤ rankCut H (prof a) (prof c'.1) := by
      rw [he, baseIndex_natAdd]; exact min_le_left _ _
    have hmem (t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i'))) :
        t.1 ∈ (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
      refine ⟨subset_univ _, ?_⟩
      have h2 := t.2.2
      simp only [appendFullCellsScheme_gradedIndex_natAdd] at h2
      exact h2
    have hown : Fin.natAdd S.card i' ∈
        (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
      rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd]
    have htarget : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          min (v t) (v (Fin.natAdd _ i'))) =
        fun t ↦ f (min (min (baseIndex H prof c'.1 t.1) (ladderCeil prof c')) e) := by
      funext t
      rw [hgr1 _ (hmem t), hgr1 _ hown, ← he, ← hf.map_min, min_assoc,
        min_eq_right hec, ← min_eq_right hecut, ← min_assoc, baseIndex_agree a c'.1 t.1,
        min_assoc]
    have hsource : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          baseRow H prof i' t.1) =
        fun t ↦ ladderSource (ladderCeil prof c') (baseIndex H prof c'.1 t.1) := by
      funext t
      exact baseRow_of_mem hwf i' (hmem t)
    have hgrade : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
        ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
          (S.appendFullCellsScheme 1 (ladderCard S Q H)).grade t) = fun _ ↦ 1 :=
      funext fun t ↦ grade_eq_one_of_mem_below hwf (hmem t)
    rw [hsource, htarget, hgrade]
    by_cases he0 : e = 0
    · have hz : (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
          ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
            f (min (min (baseIndex H prof c'.1 t.1) (ladderCeil prof c')) e)) =
          fun _ ↦ ⊥ := by
        funext t; rw [he0, Nat.min_zero, h0]
      rw [hz]
      exact TransformsTo.bot _ _
    · exact transformsTo_ladderSource (fun t : (S.appendFullCellsScheme 1 (ladderCard S Q H)).below
          ((S.appendFullCellsScheme 1 (ladderCard S Q H)).gradedIndex (Fin.natAdd _ i')) ↦
            baseIndex H prof c'.1 t.1) (by omega)
        (f := fun k ↦ f (min k e)) (fun _ _ h ↦ hf (min_le_min_right _ h)) (by simp [h0])
        (fun _ ↦ hv _) fun k hk _ ↦ hp _ (by omega) ((min_le_right _ _).trans
          (hecut.trans (rankCut_le H _ _)))
  · -- availability: the top rung of `a` dominates
    have hHl : H - 1 < H := by omega
    refine ⟨ladderEquiv S Q H (a, Sum.inl ⟨H - 1, hHl⟩), ?_⟩
    rw [hgr s hs, hgr _ (appendFullCellsScheme_grade_natAdd _ _ _ _),
      baseIndex_self hprof (a, Sum.inl ⟨H - 1, hHl⟩)]
    exact hf ((baseIndex_le hprof a s).trans (by simp only [ladderCeil, Sum.elim_inl]; omega))

end Scheme

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin S.card → ℕ}

/-- **A ladder point reads another** through the code, at its ceiling, of the base index of its
member. -/
theorem rowAt_ladderBase_ladder {hS : S.NoFullOne} (hwf : S.IsWellFormed)
    (p q : LadderPt S Q H) :
    (ladderBase H prof hS).rowAt (Fin.natAdd _ (ladderEquiv S Q H p))
      (Fin.natAdd _ (ladderEquiv S Q H q)) =
    ladderSource (ladderCeil prof p)
      (baseIndex H prof p.1 (Fin.natAdd _ (ladderEquiv S Q H q))) := by
  have hq : Fin.natAdd S.card (ladderEquiv S Q H q) ∈
      (ladderBase H prof hS).toCellScheme.below ((univ : Finset (Fin n)), 1) := by
    rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd]
  have hmem : Fin.natAdd S.card (ladderEquiv S Q H q) ∈
      (ladderBase H prof hS).toCellScheme.below
        ((ladderBase H prof hS).toCellScheme.gradedIndex
          (Fin.natAdd S.card (ladderEquiv S Q H p))) := by
    change (S.appendFullCellsScheme 1 _).gradedIndex _ ≤ (S.appendFullCellsScheme 1 _).gradedIndex _
    rw [appendFullCellsScheme_gradedIndex_natAdd, appendFullCellsScheme_gradedIndex_natAdd]
  rw [rowAt_of_mem hmem]
  have h1 := appendFullCells_row_natAdd (S := S) (k := 1) (M := ladderCard S Q H)
    (r := baseRow H prof) (h := hS) (ladderEquiv S Q H p) ⟨_, hmem⟩
  rw [h1, baseRow_of_mem hwf _ hq, Equiv.symm_apply_apply]

end Scheme

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m) (H : ℕ)

/-- The values of a lawful state are self-visible at `1`. -/
theorem isSelfVisible_one_of_isLawful {R : Fin I.amalgam.card → Label.{u}}
    (hR : I.amalgam.rows.IsLawful R) (d : Fin I.amalgam.card) : IsSelfVisible 1 (R d) :=
  (hR.orderly d).mono (I.amalgam.isWellFormed.isWellFormed.grade_pos d)

open Classical in
/-- **The extension of a state to the base**: `R` on the cells of the amalgam, and on the ladder
the positive table of `R` at the base indices of its rank member; `⊥` for a state that is not
lawful or a height below the number of cells. -/
noncomputable def stateExt (R : Fin I.amalgam.card → Label.{u}) :
    Fin (I.ladderBase H).card → Label.{u} :=
  if h : I.amalgam.rows.IsLawful R ∧ I.amalgam.card ≤ H then
    Fin.append R fun j ↦ posTable R (Scheme.baseIndex H (Scheme.rankProf I.amalgam.toScheme H)
      (Scheme.RankMember.ofLawful I.amalgam.isWellFormed h.2 h.1) (Fin.natAdd _ j))
  else fun _ ↦ ⊥

variable {I H}

theorem stateExt_of_isLawful {R : Fin I.amalgam.card → Label.{u}}
    (hR : I.amalgam.rows.IsLawful R) (hcard : I.amalgam.card ≤ H) :
    I.stateExt H R = Fin.append R fun j ↦ posTable R (Scheme.baseIndex H
      (Scheme.rankProf I.amalgam.toScheme H)
        (Scheme.RankMember.ofLawful I.amalgam.isWellFormed hcard hR) (Fin.natAdd _ j)) := by
  unfold stateExt
  rw [dite_eq_left ⟨hR, hcard⟩]

/-- **The extension reads the state on the amalgam.** -/
theorem stateExt_castAdd {R : Fin I.amalgam.card → Label.{u}} (hR : I.amalgam.rows.IsLawful R)
    (hcard : I.amalgam.card ≤ H) (d : Fin I.amalgam.card) :
    I.stateExt H R (Fin.castAdd _ d) = R d := by
  rw [stateExt_of_isLawful hR hcard, Fin.append_left]

/-- **At grade one the extension reads the positive table of the state at the base indices of
its rank member.** -/
theorem stateExt_of_grade_one {R : Fin I.amalgam.card → Label.{u}}
    (hR : I.amalgam.rows.IsLawful R) (hcard : I.amalgam.card ≤ H)
    (t : Fin (I.ladderBase H).card)
    (ht : (I.amalgam.toScheme.appendFullCellsScheme 1
      (Scheme.ladderCard I.amalgam.toScheme (Scheme.RankMember I.amalgam.toScheme H) H)).grade t
        = 1) :
    I.stateExt H R t = posTable R (Scheme.baseIndex H (Scheme.rankProf I.amalgam.toScheme H)
      (Scheme.RankMember.ofLawful I.amalgam.isWellFormed hcard hR) t) := by
  rw [stateExt_of_isLawful hR hcard]
  induction t using Fin.addCases with
  | left d =>
    rw [Fin.append_left, Scheme.baseIndex_castAdd, Scheme.rankProf_ofLawful,
      posTable_rankVector (I.isSelfVisible_one_of_isLawful hR)]
  | right j => rw [Fin.append_right]

/-- **The extension of a lawful state is a lawful section of the base.** -/
theorem isLawful_stateExt {R : Fin I.amalgam.card → Label.{u}} (hR : I.amalgam.rows.IsLawful R)
    (hH : 0 < H) (hcard : I.amalgam.card ≤ H) : (I.ladderBase H).rows.IsLawful (I.stateExt H R) :=
  Scheme.isLawful_ladderExtend I.amalgam.isWellFormed hH (Scheme.rankProf_le _ H)
    (Scheme.RankMember.ofLawful I.amalgam.isWellFormed hcard hR) monotone_posTable posTable_zero
    (isSelfVisible_posTable (I.isSelfVisible_one_of_isLawful hR))
    (fun _ hi _ ↦ posTable_ne_bot (by omega))
    (by
      convert hR using 1
      funext d
      exact stateExt_castAdd hR hcard d)
    (stateExt_of_grade_one hR hcard)

end Seed

end VaughtConjecture

end

-- VaughtConjecture.Extension.CatalogueLayer
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FieldLayer

/-!
# A layer of full-scope cells over an arbitrary catalogue

Roadmap, Layer 3 (the controller layers of the growth and LOW constructions).

Let `S` be a scheme on `n` points with no cell above `(univ, k)`, `F` a finite type of **fields**
with a map `read : Fin S.card → F` from the cells of `S`, `G` a finite set of labels, and `C` a
finite **catalogue** of labellings of the fields.  The **catalogue layer**
(`Scheme.catalogueLayer S k read G C hS`) appends to `S` one cell of scope `univ` and grade `k`
for each entry `a` of `C`, whose row (`Scheme.layerRow`) reads `a ∘ read` on the old cells and,
at the new cell of an entry `b`, the agreement height of `a` and `b` in `G`.  This is the field
row of `VaughtConjecture.Extension.FieldLayer` over any catalogue and any fields: the cells of `S`
(`read` the identity) for the activation layer of the growth construction, and the cells of `S`
with a cutoff (`read = Sum.inl`) for the LOW layer.

## Main statements

* `Scheme.isLawful_layerRow`, `Scheme.isConsistent_catalogueLayer`: the row of an entry lawful on
  the old cells, bounded by the largest member of `G`, is a lawful section of the layer; so the
  layer is consistent when every entry is.
* `Scheme.isWellFormed_catalogueLayer`, `Scheme.isCoded_catalogueLayer`: well formed, and coded
  when the entries and `G` lie below `ω ^ 2`.
* `Scheme.exists_gradedIndex_eq_catalogueLayer`: completeness at `(univ, k)` for a nonempty
  catalogue.
* `Scheme.exists_eq_natAdd_of_gradedIndex_catalogueLayer`: the cells at `(univ, k)` are exactly
  the new cells; `Scheme.rowAt_catalogueLayer_castAdd`: a new cell reads its entry at the old
  cells of grade at most `k`.

## References

Agreement heights and field rows are those of the coatom extension construction [Kni26, §4.4].
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} (S : Scheme.{u} n) (k : ℕ) {F : Type*} (read : Fin S.card → F)
  (G : Finset Label.{u}) (C : Finset (F → Label.{u}))

/-- The entry of the `i`-th new cell. -/
noncomputable def layerEntry (i : Fin C.card) : F → Label.{u} :=
  (C.equivFin.symm i).1

variable {C} in
theorem layerEntry_mem (i : Fin C.card) : layerEntry C i ∈ C := (C.equivFin.symm i).2

variable {C} in
theorem exists_layerEntry_eq {a : F → Label.{u}} (ha : a ∈ C) : ∃ i, layerEntry C i = a :=
  ⟨C.equivFin ⟨a, ha⟩, by simp [layerEntry]⟩

variable [Fintype F]

/-- The **layer row** of an entry `a`: `a ∘ read` on the old cells, and on the new cell of an
entry `b` the agreement height of `a` and `b` in `G`. -/
noncomputable def layerRow (a : F → Label.{u}) : Fin (S.card + C.card) → Label.{u} :=
  Fin.append (fun d ↦ a (read d)) fun j ↦ agreementHeight G a (layerEntry C j)

variable {S read G C}

@[simp] theorem layerRow_castAdd (a : F → Label.{u}) (d : Fin S.card) :
    layerRow S read G C a (Fin.castAdd _ d) = a (read d) :=
  Fin.append_left _ _ d

@[simp] theorem layerRow_natAdd (a : F → Label.{u}) (j : Fin C.card) :
    layerRow S read G C a (Fin.natAdd _ j) = agreementHeight G a (layerEntry C j) :=
  Fin.append_right _ _ j

variable (S read G C) in
/-- **The catalogue layer**: `S` with one cell of scope `univ` and grade `k` for each entry of
`C`, whose row is the layer row of the entry. -/
noncomputable abbrev catalogueLayer
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n :=
  S.appendFullCells k C.card (fun i ↦ layerRow S read G C (layerEntry C i)) hS

variable {k} {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **Two layer rows agree capped at the agreement height of their entries.** -/
theorem min_layerRow_agreementHeight (hG : ⊥ ∈ G) (a b : F → Label.{u})
    (x : Fin (S.card + C.card)) :
    min (layerRow S read G C a x) (agreementHeight G a b) =
      min (layerRow S read G C b x) (agreementHeight G a b) := by
  induction x using Fin.addCases with
  | left d =>
    rw [layerRow_castAdd, layerRow_castAdd]
    exact (agreementHeight_spec hG a b).2 _
  | right j =>
    rw [layerRow_natAdd, layerRow_natAdd]
    exact agreementHeight_tri hG a b _

/-- **The layer row of an entry is a lawful section of the layer**, for an entry `a` of `C` with
`a ∘ read` lawful on the old cells, when `⊥ ∈ G`, the members of `G` are self-visible at `k`, and
some member `y` of `G` lies above every member of `G` and every value of `a`. -/
theorem isLawful_layerRow (hG : ⊥ ∈ G) (hvis : ∀ x ∈ G, IsSelfVisible k x) {y : Label.{u}}
    (hy : y ∈ G) (hmax : ∀ x ∈ G, x ≤ y) {a : F → Label.{u}} (ha : a ∈ C)
    (hlaw : S.rows.IsLawful fun d ↦ a (read d)) (hay : ∀ f, a f ≤ y) :
    (S.catalogueLayer k read G C hS).rows.IsLawful (layerRow S read G C a) := by
  refine isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) fun s _ ↦ ?_
  · convert hlaw using 1
    exact funext fun d ↦ layerRow_castAdd a d
  · rw [layerRow_natAdd]
    exact hvis _ (agreementHeight_spec hG _ _).1
  · have hc := hvis _ (agreementHeight_spec hG a (layerEntry C i)).1
    convert (TransformsTo.refl (fun t : (S.appendFullCellsScheme k C.card).below
      ((S.appendFullCellsScheme k C.card).gradedIndex (Fin.natAdd S.card i)) ↦
        (S.appendFullCellsScheme k C.card).grade t)
          fun t ↦ layerRow S read G C (layerEntry C i) t.1)
      |>.min_const (K := k) (fun t ↦ t.2.2.trans (appendFullCellsScheme_grade_natAdd S k _ i).le)
        hc using 1
    funext t
    rw [layerRow_natAdd]
    exact min_layerRow_agreementHeight hG a _ t.1
  · obtain ⟨i, hi⟩ := exists_layerEntry_eq ha
    refine ⟨i, ?_⟩
    rw [layerRow_natAdd, hi, agreementHeight_self hy hmax]
    induction s using Fin.addCases with
    | left d => rw [layerRow_castAdd]; exact hay _
    | right j => rw [layerRow_natAdd]; exact hmax _ (agreementHeight_spec hG _ _).1

/-- **The catalogue layer is consistent**, under the hypotheses of `Scheme.isLawful_layerRow` for
every entry of `C`. -/
theorem isConsistent_catalogueLayer (hcons : S.rows.IsConsistent) (hG : ⊥ ∈ G)
    (hvis : ∀ x ∈ G, IsSelfVisible k x) {y : Label.{u}} (hy : y ∈ G) (hmax : ∀ x ∈ G, x ≤ y)
    (hC : ∀ a ∈ C, S.rows.IsLawful (fun d ↦ a (read d)) ∧ ∀ f, a f ≤ y) :
    (S.catalogueLayer k read G C hS).rows.IsConsistent :=
  isConsistent_appendFullCells hcons fun i ↦ isLawful_layerRow hG hvis hy hmax
    (layerEntry_mem i) (hC _ (layerEntry_mem i)).1 (hC _ (layerEntry_mem i)).2

/-- **The catalogue layer is well formed** when `(univ, k)` is a graded face. -/
theorem isWellFormed_catalogueLayer (hwf : S.IsWellFormed) (hk0 : 0 < k) (hkn : k ≤ n) :
    (S.catalogueLayer k read G C hS).IsWellFormed :=
  isWellFormed_appendFullCells hwf hk0 hkn

/-- **The catalogue layer is coded** when the entries and `G` lie below `ω ^ 2`. -/
theorem isCoded_catalogueLayer (hc : S.IsCoded) (hG : ⊥ ∈ G)
    (hGω : ∀ x ∈ G, x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hCω : ∀ a ∈ C, ∀ f, a f < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})) :
    (S.catalogueLayer k read G C hS).IsCoded :=
  isCoded_appendFullCells hc fun i x ↦ by
    induction x using Fin.addCases with
    | left d => rw [layerRow_castAdd]; exact hCω _ (layerEntry_mem i) _
    | right j => rw [layerRow_natAdd]; exact hGω _ (agreementHeight_spec hG _ _).1

/-- **Completeness at the layer**: for a nonempty catalogue, `(univ, k)` is the graded index of a
new cell. -/
theorem exists_gradedIndex_eq_catalogueLayer (hC : C.Nonempty) :
    ∃ s, (S.catalogueLayer k read G C hS).toCellScheme.gradedIndex s = (univ, k) := by
  obtain ⟨a, ha⟩ := hC
  obtain ⟨i, -⟩ := exists_layerEntry_eq ha
  exact ⟨Fin.natAdd S.card i, appendFullCellsScheme_gradedIndex_natAdd S k _ i⟩

/-- **The cells at `(univ, k)` are the new cells.** -/
theorem exists_eq_natAdd_of_gradedIndex_catalogueLayer {s : Fin (S.card + C.card)}
    (hs : (S.catalogueLayer k read G C hS).toCellScheme.gradedIndex s = (univ, k)) :
    ∃ i, s = Fin.natAdd S.card i := by
  induction s using Fin.addCases with
  | left d =>
    exact absurd (by rw [appendFullCellsScheme_gradedIndex_castAdd] at hs; rw [hs]) (hS d)
  | right i => exact ⟨i, rfl⟩

/-- **A new cell reads its entry** at every old cell of grade at most `k`. -/
theorem rowAt_catalogueLayer_castAdd (i : Fin C.card) {d : Fin S.card}
    (hd : S.toCellScheme.grade d ≤ k) :
    (S.catalogueLayer k read G C hS).rowAt (Fin.natAdd S.card i) (Fin.castAdd C.card d) =
      layerEntry C i (read d) := by
  have hmem : Fin.castAdd C.card d ∈ (S.catalogueLayer k read G C hS).toCellScheme.below
      ((S.catalogueLayer k read G C hS).toCellScheme.gradedIndex (Fin.natAdd S.card i)) := by
    rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd,
      appendFullCellsScheme_gradedIndex_castAdd, CellScheme.gradedIndex_le_iff]
    exact ⟨subset_univ _, hd⟩
  rw [rowAt_of_mem hmem, appendFullCells_row_natAdd_eq]
  exact layerRow_castAdd _ d

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.LayerTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CatalogueLayer

/-!
# A tower of catalogue layers carrying written states

Roadmap, Layer 3 ((R3) and (R4), the one-scope full layers of the recognizing growth carrier).

A **layer tower** at height `k` (`Scheme.LayerTower`) is a scheme with every cell of grade at most
`k + 1` or of scope other than the ground set, together with a **writing** `v` of states (elements
of an arbitrary type) as labellings of its cells.  Its **next layer**
(`Scheme.LayerTower.next`) appends at the grade `k + 2` the catalogue layer
(`Scheme.catalogueLayer`) whose entries are the writings of a finite set `C` of states, read on all
the old cells, with agreement heights in a finite set `G` of labels; the writing of a state in the
next layer is the layer row of its old writing.  **The tower** (`Scheme.layerTower`) iterates this
from a base at height `0`, with catalogues `C (k + 2)` and label sets `G (k + 2)` at the grade
`k + 2`.

* **Laws** (`Scheme.isWellFormed_layerTower`, `Scheme.layerTower_lawful`,
  `Scheme.isCoded_layerTower`): well formed up to the number of points; consistent, with the
  writing of every state of the catalogue at the next grade lawful and bounded, when the catalogues
  decrease, the label sets contain `⊥`, are self-visible at their grade, have increasing tops
  bounding them, and the base writes the states of the first catalogue lawfully below the first
  top; coded when everything lies below `ω ^ 2`.
* **Completeness** (`Scheme.exists_gradedIndex_layerTower`): with nonempty catalogues, every graded
  face of the base kind, or of full scope and grade between `2` and `k + 1`, is the graded index of
  a cell.
* **The old cells** (`Scheme.layerTower_embed`, `Scheme.layerTower_v_embed`,
  `Scheme.rowAt_layerTower_embed`): the cells of the base embed in every height, keeping their
  writings and their rows.
* **The controllers** (`Scheme.exists_layerTower_controller`): every cell of full scope at the grade
  `k + 2` of the tower at height `k + 1` is the cell of a state `R` of `C (k + 2)` whose row reads,
  at every old cell of grade at most `k + 2`, the writing of `R`.

## References

Agreement heights and field rows are those of the coatom extension construction [Kni26, §4.4].
-/

universe u v

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} {σ : Type v}

/-- A **layer tower** at height `k`: a scheme with every cell of grade at most `k + 1` or of scope
other than the ground set, and a writing of states as labellings of its cells. -/
structure LayerTower (n : ℕ) (σ : Type v) (k : ℕ) where
  /-- The scheme. -/
  S : Scheme.{u} n
  /-- The writing of the states. -/
  v : σ → Fin S.card → Label.{u}
  /-- Every cell has grade at most `k + 1` or scope other than the ground set. -/
  inv : ∀ d, S.toCellScheme.grade d ≤ k + 1 ∨ S.toCellScheme.scope d ≠ univ

namespace LayerTower

variable {k : ℕ} (T : LayerTower.{u} n σ k)

/-- No cell of a layer tower at height `k` lies above `(univ, k + 2)`. -/
theorem not_le (d : Fin T.S.card) :
    ¬ ((univ : Finset (Fin n)), k + 2) ≤ T.S.toCellScheme.gradedIndex d := fun h ↦ by
  rcases T.inv d with hd | hd
  · have := h.2; change k + 2 ≤ T.S.toCellScheme.grade d at this; omega
  · exact hd (univ_subset_iff.mp h.1)

open Classical in
/-- The **entries** of the next layer: the writings of the states of `C`. -/
noncomputable def entries (C : Finset σ) : Finset (Fin T.S.card → Label.{u}) := C.image T.v

/-- **The next layer**: the catalogue layer at the grade `k + 2` of the writings of the states of
`C`, with agreement heights in `G`; a state is written by the layer row of its writing. -/
noncomputable def next (C : Finset σ) (G : Finset Label.{u}) : LayerTower.{u} n σ (k + 1) where
  S := T.S.catalogueLayer (k + 2) (fun d ↦ d) G (T.entries C) T.not_le
  v R := layerRow T.S (fun d ↦ d) G (T.entries C) (T.v R)
  inv d := by
    induction d using Fin.addCases with
    | left d =>
      rw [appendFullCellsScheme_grade_castAdd, appendFullCellsScheme_scope_castAdd]
      exact (T.inv d).imp_left fun h ↦ h.trans (Nat.le_succ _)
    | right i => exact .inl (appendFullCellsScheme_grade_natAdd _ _ _ i).le

end LayerTower

/-- **The tower** of catalogue layers over a base, with catalogues `C (k + 2)` and label sets
`G (k + 2)` at the grade `k + 2`. -/
noncomputable def layerTower (B : LayerTower.{u} n σ 0) (C : ℕ → Finset σ)
    (G : ℕ → Finset Label.{u}) : (k : ℕ) → LayerTower.{u} n σ k
  | 0 => B
  | k + 1 => (layerTower B C G k).next (C (k + 2)) (G (k + 2))

variable (B : LayerTower.{u} n σ 0) (C : ℕ → Finset σ) (G : ℕ → Finset Label.{u})

@[simp] theorem layerTower_zero : layerTower B C G 0 = B := rfl

theorem layerTower_succ (k : ℕ) :
    layerTower B C G (k + 1) = (layerTower B C G k).next (C (k + 2)) (G (k + 2)) := rfl

/-! ### Laws -/

variable {B C G}

/-- **The tower is well formed** up to the number of points. -/
theorem isWellFormed_layerTower (hB : B.S.IsWellFormed) :
    ∀ k, k + 1 ≤ n → (layerTower B C G k).S.IsWellFormed
  | 0, _ => hB
  | k + 1, hk => by
    rw [layerTower_succ]
    exact isWellFormed_catalogueLayer (hS := (layerTower B C G k).not_le)
      (isWellFormed_layerTower hB k (by omega)) (by omega) hk

/-- **The tower is consistent, and writes the states of the next catalogue lawfully**, bounded by
the top of the next label set. -/
theorem layerTower_lawful (hCdec : ∀ k, C (k + 3) ⊆ C (k + 2)) (hG0 : ∀ k, ⊥ ∈ G (k + 2))
    (hGv : ∀ k, ∀ x ∈ G (k + 2), IsSelfVisible (k + 2) x) {y : ℕ → Label.{u}}
    (hy : ∀ k, y (k + 2) ∈ G (k + 2)) (hymax : ∀ k, ∀ x ∈ G (k + 2), x ≤ y (k + 2))
    (hymono : ∀ k, y (k + 2) ≤ y (k + 3)) (hBcons : B.S.rows.IsConsistent)
    (hBC : ∀ R ∈ C 2, B.S.rows.IsLawful (B.v R) ∧ ∀ x, B.v R x ≤ y 2) :
    ∀ k, (layerTower B C G k).S.rows.IsConsistent ∧ ∀ R ∈ C (k + 2),
      (layerTower B C G k).S.rows.IsLawful ((layerTower B C G k).v R) ∧
        ∀ x, (layerTower B C G k).v R x ≤ y (k + 2)
  | 0 => ⟨hBcons, hBC⟩
  | k + 1 => by
    obtain ⟨hcons, hlaw⟩ := layerTower_lawful hCdec hG0 hGv hy hymax hymono hBcons hBC k
    set T := layerTower B C G k with hT
    have hent : ∀ a ∈ T.entries (C (k + 2)), T.S.rows.IsLawful (fun d ↦ a d) ∧
        ∀ f, a f ≤ y (k + 2) := by
      intro a ha
      classical
      obtain ⟨R, hR, rfl⟩ := mem_image.mp ha
      exact hlaw R hR
    rw [layerTower_succ]
    refine ⟨isConsistent_catalogueLayer (hS := T.not_le) hcons (hG0 k) (hGv k) (hy k) (hymax k)
      hent,
      fun R hR ↦ ⟨?_, fun x ↦ ?_⟩⟩
    · classical
      have hR' := hCdec k hR
      exact isLawful_layerRow (hS := T.not_le) (hG0 k) (hGv k) (hy k) (hymax k)
        (mem_image_of_mem T.v hR') (hlaw R hR').1 (hlaw R hR').2
    · change layerRow T.S (fun d ↦ d) (G (k + 2)) (T.entries (C (k + 2))) (T.v R) x ≤
        y (k + 1 + 2)
      induction x using Fin.addCases with
      | left d =>
        rw [layerRow_castAdd]
        exact ((hlaw R (hCdec k hR)).2 d).trans (hymono k)
      | right j =>
        rw [layerRow_natAdd]
        exact (hymax k _ (agreementHeight_spec (hG0 k) _ _).1).trans (hymono k)

/-- **The tower is coded** when the base, its writing of the first catalogue and the label sets
lie below `ω ^ 2`. -/
theorem isCoded_layerTower (hCdec : ∀ k, C (k + 3) ⊆ C (k + 2)) (hG0 : ∀ k, ⊥ ∈ G (k + 2))
    (hGω : ∀ k, ∀ x ∈ G (k + 2), x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hBc : B.S.IsCoded)
    (hBω : ∀ R ∈ C 2, ∀ x, B.v R x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})) :
    ∀ k, (layerTower B C G k).S.IsCoded ∧ ∀ R ∈ C (k + 2), ∀ x,
      (layerTower B C G k).v R x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})
  | 0 => ⟨hBc, hBω⟩
  | k + 1 => by
    obtain ⟨hc, hω⟩ := isCoded_layerTower hCdec hG0 hGω hBc hBω k
    set T := layerTower B C G k with hT
    rw [layerTower_succ]
    refine ⟨isCoded_catalogueLayer (hS := T.not_le) hc (hG0 k) (hGω k) fun a ha f ↦ ?_,
      fun R hR x ↦ ?_⟩
    · classical
      obtain ⟨R, hR, rfl⟩ := mem_image.mp ha
      exact hω R hR f
    · change layerRow T.S (fun d ↦ d) (G (k + 2)) (T.entries (C (k + 2))) (T.v R) x < _
      induction x using Fin.addCases with
      | left d => rw [layerRow_castAdd]; exact hω R (hCdec k hR) d
      | right j => rw [layerRow_natAdd]; exact hGω k _ (agreementHeight_spec (hG0 k) _ _).1

/-- **Completeness of the tower**: with nonempty catalogues, every graded face that the base
completes, and every graded face of full scope at a grade between `2` and `k + 1`, is the graded
index of a cell. -/
theorem exists_gradedIndex_layerTower
    (hBcomp : ∀ X ∈ B.S.toCellScheme.gradedFaces, (X.2 ≤ 1 ∨ X.1 ≠ univ) →
      ∃ d, B.S.toCellScheme.gradedIndex d = X)
    (hne : ∀ k, (C (k + 2)).Nonempty) :
    ∀ k, ∀ X ∈ (layerTower B C G k).S.toCellScheme.gradedFaces, (X.2 ≤ k + 1 ∨ X.1 ≠ univ) →
      ∃ d, (layerTower B C G k).S.toCellScheme.gradedIndex d = X
  | 0 => hBcomp
  | k + 1 => by
    intro X hX hX2
    set T := layerTower B C G k with hT
    rw [layerTower_succ] at hX ⊢
    by_cases hlow : X.2 ≤ k + 1 ∨ X.1 ≠ univ
    · obtain ⟨d, hd⟩ := exists_gradedIndex_layerTower hBcomp hne k X hX hlow
      refine ⟨Fin.castAdd _ d, ?_⟩
      change (T.S.appendFullCellsScheme (k + 2) (T.entries (C (k + 2))).card).gradedIndex
        (Fin.castAdd _ d) = X
      rw [appendFullCellsScheme_gradedIndex_castAdd]
      exact hd
    · push Not at hlow
      have hX2' : X.2 = k + 2 := by
        rcases hX2 with h | h
        · omega
        · exact absurd hlow.2 h
      classical
      obtain ⟨R, hR⟩ := hne k
      obtain ⟨d, hd⟩ := exists_gradedIndex_eq_catalogueLayer (S := T.S) (k := k + 2)
        (read := fun d ↦ d) (G := G (k + 2)) (hS := T.not_le) ⟨_, mem_image_of_mem T.v hR⟩
      exact ⟨d, hd.trans (Prod.ext hlow.2.symm hX2'.symm)⟩

/-! ### The old cells -/

/-- The cells of the base in the tower at height `k`. -/
noncomputable def layerTowerEmb : (k : ℕ) → Fin B.S.card → Fin (layerTower B C G k).S.card
  | 0 => fun t ↦ t
  | k + 1 => fun t ↦ Fin.castAdd _ (layerTowerEmb k t)

/-- The cells of the base keep their graded indices in the tower. -/
theorem gradedIndex_layerTowerEmb (t : Fin B.S.card) :
    ∀ k, (layerTower B C G k).S.toCellScheme.gradedIndex
      (layerTowerEmb (B := B) (C := C) (G := G) k t) = B.S.toCellScheme.gradedIndex t
  | 0 => rfl
  | k + 1 => by
    change ((layerTower B C G k).S.appendFullCellsScheme (k + 2)
      ((layerTower B C G k).entries (C (k + 2))).card).gradedIndex
        (Fin.castAdd _ (layerTowerEmb k t)) = _
    rw [appendFullCellsScheme_gradedIndex_castAdd]
    exact gradedIndex_layerTowerEmb t k

/-- **The tower keeps the writing at the cells of the base.** -/
theorem layerTower_v_emb (R : σ) (t : Fin B.S.card) :
    ∀ k, (layerTower B C G k).v R (layerTowerEmb (B := B) (C := C) (G := G) k t) = B.v R t
  | 0 => rfl
  | k + 1 => by
    change layerRow (layerTower B C G k).S (fun d ↦ d) (G (k + 2))
      ((layerTower B C G k).entries (C (k + 2))) ((layerTower B C G k).v R)
        (Fin.castAdd _ (layerTowerEmb k t)) = _
    rw [layerRow_castAdd]
    exact layerTower_v_emb R t k

/-- **The controllers.**  At every height `K ≥ k + 1`, every cell of full scope at the grade
`k + 2` is a cell of a state `R` of `C (k + 2)` whose row reads, at every cell of the base of
grade at most `k + 2`, the writing of `R` in the base. -/
theorem exists_layerTower_controller (k : ℕ) :
    ∀ K, k + 1 ≤ K → ∀ u : Fin (layerTower B C G K).S.card,
      (layerTower B C G K).S.toCellScheme.gradedIndex u = ((univ : Finset (Fin n)), k + 2) →
      ∃ R ∈ C (k + 2), ∀ t : Fin B.S.card, B.S.toCellScheme.grade t ≤ k + 2 →
        (layerTower B C G K).S.rowAt u (layerTowerEmb K t) = B.v R t := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro u hu
    set T := layerTower B C G k with hT
    classical
    obtain ⟨i, rfl⟩ := exists_eq_natAdd_of_gradedIndex_catalogueLayer (S := T.S) (k := k + 2)
      (read := fun d ↦ d) (G := G (k + 2)) (C := T.entries (C (k + 2))) (hS := T.not_le) hu
    obtain ⟨R, hR, hRe⟩ := mem_image.mp (layerEntry_mem (C := T.entries (C (k + 2))) i)
    refine ⟨R, hR, fun t ht ↦ ?_⟩
    have hgt : T.S.toCellScheme.grade (layerTowerEmb k t) ≤ k + 2 := by
      have := congrArg Prod.snd (gradedIndex_layerTowerEmb (B := B) (C := C) (G := G) t k)
      change T.S.toCellScheme.grade (layerTowerEmb k t) = B.S.toCellScheme.grade t at this
      omega
    change (T.S.catalogueLayer (k + 2) (fun d ↦ d) (G (k + 2)) (T.entries (C (k + 2)))
      T.not_le).rowAt (Fin.natAdd _ i) (Fin.castAdd _ (layerTowerEmb k t)) = _
    rw [rowAt_catalogueLayer_castAdd i hgt, ← hRe]
    exact layerTower_v_emb R t k
  | succ K hK ih =>
    intro u hu
    set T := layerTower B C G K with hT
    have hu' : ∃ u', u = Fin.castAdd _ u' := by
      induction u using Fin.addCases with
      | left u' => exact ⟨u', rfl⟩
      | right i =>
        exfalso
        have h := congrArg Prod.snd hu
        change (T.S.appendFullCellsScheme (K + 2) _).grade (Fin.natAdd _ i) = k + 2 at h
        rw [appendFullCellsScheme_grade_natAdd] at h
        omega
    obtain ⟨u', rfl⟩ := hu'
    have hu'' : T.S.toCellScheme.gradedIndex u' = ((univ : Finset (Fin n)), k + 2) := by
      have h := hu
      change (T.S.appendFullCellsScheme (K + 2) _).gradedIndex (Fin.castAdd _ u') = _ at h
      rwa [appendFullCellsScheme_gradedIndex_castAdd] at h
    obtain ⟨R, hR, hrow⟩ := ih u' hu''
    refine ⟨R, hR, fun t ht ↦ ?_⟩
    change (T.S.catalogueLayer (K + 2) (fun d ↦ d) (G (K + 2)) (T.entries (C (K + 2)))
      T.not_le).rowAt (Fin.castAdd _ u') (Fin.castAdd _ (layerTowerEmb K t)) = _
    rw [rowAt_appendFullCells_castAdd]
    exact hrow t ht

/-! ### The base inside the tower -/

theorem strictMono_layerTowerEmb :
    ∀ k, StrictMono (layerTowerEmb (B := B) (C := C) (G := G) k)
  | 0 => strictMono_id
  | k + 1 => (Fin.castAddOrderEmb _).strictMono.comp (strictMono_layerTowerEmb k)

/-- **The base is a lower embedding into the tower.** -/
theorem isLowerEmbedding_layerTowerEmb : ∀ k,
    B.S.toCellScheme.IsLowerEmbedding (layerTower B C G k).S.toCellScheme
      (layerTowerEmb (B := B) (C := C) (G := G) k)
  | 0 => CellScheme.IsLowerEmbedding.of_equiv (Equiv.refl _) fun _ ↦ rfl
  | k + 1 => (isLowerEmbedding_castAdd (S := (layerTower B C G k).S) (k + 2)
      ((layerTower B C G k).entries (C (k + 2))).card
      (fun i ↦ layerRow (layerTower B C G k).S (fun d ↦ d) (G (k + 2))
        ((layerTower B C G k).entries (C (k + 2))) (layerEntry _ i))
      (layerTower B C G k).not_le).comp (isLowerEmbedding_layerTowerEmb k)

/-- **The rows of the tower pull back to those of the base.** -/
theorem comap_rows_layerTowerEmb : ∀ k,
    (layerTower B C G k).S.rows.comap (isLowerEmbedding_layerTowerEmb (C := C) (G := G) k) =
      B.S.rows
  | 0 => rfl
  | k + 1 => by
    have h1 := comap_rows_castAdd (S := (layerTower B C G k).S) (k := k + 2)
      (M := ((layerTower B C G k).entries (C (k + 2))).card)
      (r := fun i ↦ layerRow (layerTower B C G k).S (fun d ↦ d) (G (k + 2))
        ((layerTower B C G k).entries (C (k + 2))) (layerEntry _ i))
      (h := (layerTower B C G k).not_le)
    exact (congrArg (fun R ↦ CellScheme.Rows.comap R
      (isLowerEmbedding_layerTowerEmb (C := C) (G := G) k)) h1).trans
      (comap_rows_layerTowerEmb k)

/-- The base keeps its scopes in the tower. -/
theorem scope_layerTowerEmb (t : Fin B.S.card) (k : ℕ) :
    (layerTower B C G k).S.toCellScheme.scope (layerTowerEmb (B := B) (C := C) (G := G) k t) =
      B.S.toCellScheme.scope t :=
  congrArg Prod.fst (gradedIndex_layerTowerEmb t k)

/-- **The faces of the tower are those of the base.** -/
theorem faces_layerTower : ∀ k,
    (layerTower B C G k).S.toCellScheme.faces = B.S.toCellScheme.faces
  | 0 => rfl
  | k + 1 => faces_layerTower k

/-- **The ground set of the tower is that of the base.** -/
theorem ground_layerTower : ∀ k,
    (layerTower B C G k).S.toCellScheme.ground = B.S.toCellScheme.ground
  | 0 => rfl
  | k + 1 => ground_layerTower k

/-- **Every cell of the tower of scope other than the ground set is a cell of the base.** -/
theorem mem_range_layerTowerEmb : ∀ k (z : Fin (layerTower B C G k).S.card),
    (layerTower B C G k).S.toCellScheme.scope z ≠ univ →
      z ∈ Set.range (layerTowerEmb (B := B) (C := C) (G := G) k)
  | 0, z, _ => ⟨z, rfl⟩
  | k + 1, z, hz => by
    induction z using Fin.addCases with
    | left z =>
      have hz' : (layerTower B C G k).S.toCellScheme.scope z ≠ univ := by
        change ((layerTower B C G k).S.appendFullCellsScheme (k + 2) _).scope
          (Fin.castAdd _ z) ≠ univ at hz
        rwa [appendFullCellsScheme_scope_castAdd] at hz
      obtain ⟨t, rfl⟩ := mem_range_layerTowerEmb k z hz'
      exact ⟨t, rfl⟩
    | right i =>
      exfalso
      change ((layerTower B C G k).S.appendFullCellsScheme (k + 2) _).scope
        (Fin.natAdd _ i) ≠ univ at hz
      exact hz (appendFullCellsScheme_scope_natAdd _ _ _ i)

/-- **Every cell of the tower of grade at most `1` is a cell of the base.** -/
theorem mem_range_layerTowerEmb_of_grade : ∀ k (z : Fin (layerTower B C G k).S.card),
    (layerTower B C G k).S.toCellScheme.grade z ≤ 1 →
      z ∈ Set.range (layerTowerEmb (B := B) (C := C) (G := G) k)
  | 0, z, _ => ⟨z, rfl⟩
  | k + 1, z, hz => by
    induction z using Fin.addCases with
    | left z =>
      have hz' : (layerTower B C G k).S.toCellScheme.grade z ≤ 1 := by
        change ((layerTower B C G k).S.appendFullCellsScheme (k + 2) _).grade
          (Fin.castAdd _ z) ≤ 1 at hz
        rwa [appendFullCellsScheme_grade_castAdd] at hz
      obtain ⟨t, rfl⟩ := mem_range_layerTowerEmb_of_grade k z hz'
      exact ⟨t, rfl⟩
    | right i =>
      exfalso
      change ((layerTower B C G k).S.appendFullCellsScheme (k + 2) _).grade
        (Fin.natAdd _ i) ≤ 1 at hz
      rw [appendFullCellsScheme_grade_natAdd] at hz
      omega

/-- **The tower reads the base as the base does.** -/
theorem rowAt_layerTowerEmb (z x : Fin B.S.card) : ∀ k,
    (layerTower B C G k).S.rowAt (layerTowerEmb (B := B) (C := C) (G := G) k z)
      (layerTowerEmb k x) = B.S.rowAt z x
  | 0 => rfl
  | k + 1 => by
    change ((layerTower B C G k).S.catalogueLayer (k + 2) (fun d ↦ d) (G (k + 2))
      ((layerTower B C G k).entries (C (k + 2))) (layerTower B C G k).not_le).rowAt
        (Fin.castAdd _ (layerTowerEmb k z)) (Fin.castAdd _ (layerTowerEmb k x)) = _
    rw [rowAt_appendFullCells_castAdd]
    exact rowAt_layerTowerEmb z x k

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.BaseLadderTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderStates
-- import VaughtConjecture.Extension.LayerTower

/-!
# The ladder tower over any base scheme

Roadmap, Layer 3 ((R3) and (R4), the one-scope full layers of the recognizing growth carrier).

The ladder tower of `VaughtConjecture.Extension.SeedLadderTower`, over any **ladder base data**
(`Scheme.LadderBaseData`: a scheme with no cell of full scope at grade one or above, well formed,
consistent and coded) in place of the amalgam of a seed.  The intended base is the attachment of a
donor to a context (`Seed.attachmentType`), whose mixed faces carry no cell (the copies of the
cells of full scope are installed there afterwards).

* `Scheme.LadderBaseData.stateExt`, `isLawful_stateExt`: the extension of a lawful state to the
  padded grade-one base by its positive table on the ladder.
* `towerBase`, `towerCat`, `ladderTower`; `isWellFormed_ladderTower`, `ladderTower_lawful`,
  `isCoded_ladderTower`, `exists_gradedIndex_ladderTower` (completeness at the full faces and at
  the faces the base completes), `grade_lt_ladderTower`.
* `exists_controller_ladderTower`, `ladderController_clauses`: every cell of full scope at a grade
  `k + 2` reads a catalogue state on the base cells and its positive table on the ladder.

## References

Agreement heights and field rows are those of the coatom extension construction [Kni26, §4.4].
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label

open Classical in
/-- **The height set at the grade `k`**: the grid of block bound `B'` at `k` and the values of `Γ`
self-visible at `k`.  An agreement height can then stop at a value of a state, not only at a
point of the grid. -/
noncomputable def heightSet (Γ : Finset Label.{u}) (B' k : ℕ) : Finset Label.{u} :=
  grid k B' ∪ Γ.filter (IsSelfVisible k)

theorem mem_heightSet {Γ : Finset Label.{u}} {B' k : ℕ} {x : Label.{u}} :
    x ∈ heightSet Γ B' k ↔ x ∈ grid k B' ∨ (x ∈ Γ ∧ IsSelfVisible k x) := by
  classical
  simp only [heightSet, mem_union, mem_filter]

theorem bot_mem_heightSet (Γ : Finset Label.{u}) (B' k : ℕ) : (⊥ : Label.{u}) ∈ heightSet Γ B' k :=
  mem_heightSet.mpr (.inl (bot_mem_grid _ _))

theorem gridPoint_mem_heightSet (Γ : Finset Label.{u}) {B' k : ℕ} :
    gridPoint.{u} k B' ∈ heightSet Γ B' k :=
  mem_heightSet.mpr (.inl (gridPoint_mem_grid le_rfl))

theorem isSelfVisible_of_mem_heightSet {Γ : Finset Label.{u}} {B' k : ℕ} {x : Label.{u}}
    (hx : x ∈ heightSet Γ B' k) : IsSelfVisible k x :=
  (mem_heightSet.mp hx).elim isSelfVisible_of_mem_grid fun h ↦ h.2

/-- The values of `Γ` lie below the grid point `ω * B' + 2`, so every height at a grade `k ≥ 2`
lies below the top `gridPoint k B'`. -/
theorem le_gridPoint_of_mem_heightSet {Γ : Finset Label.{u}} {B' k : ℕ}
    (hΓ : ∀ x ∈ Γ, x ≤ gridPoint 2 B') (hk : 2 ≤ k) {x : Label.{u}}
    (hx : x ∈ heightSet Γ B' k) : x ≤ gridPoint k B' :=
  (mem_heightSet.mp hx).elim le_gridPoint_of_mem_grid fun h ↦ (hΓ x h.1).trans
    (gridPoint_le_gridPoint_iff_lex.mpr (.inr ⟨rfl, hk⟩))

theorem lt_omega0_sq_of_mem_heightSet {Γ : Finset Label.{u}} {B' k : ℕ}
    (hΓω : ∀ x ∈ Γ, x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})) {x : Label.{u}}
    (hx : x ∈ heightSet Γ B' k) : x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) :=
  (mem_heightSet.mp hx).elim lt_omega0_sq_of_mem_grid fun h ↦ hΓω x h.1

/-- The top of the height set at a grade `k ≥ 2` is the grid point `ω * B' + k`. -/
theorem sup_heightSet {Γ : Finset Label.{u}} {B' k : ℕ} (hΓ : ∀ x ∈ Γ, x ≤ gridPoint 2 B')
    (hk : 2 ≤ k) : (heightSet Γ B' k).sup id = (gridPoint k B' : Label.{u}) :=
  le_antisymm (Finset.sup_le fun _ hx ↦ le_gridPoint_of_mem_heightSet hΓ hk hx)
    (Finset.le_sup (f := id) (gridPoint_mem_heightSet Γ))

/-- **Height sets over the grid of block bound `B'`** (from the grade `2` on): each contains `⊥`
and the grid point, consists of labels self-visible at its grade, and lies at most the grid point.
The agreement heights of the ladder tower range over such height sets. -/
structure IsHeights (G : ℕ → Finset Label.{u}) (B' : ℕ) : Prop where
  bot_mem : ∀ k, ⊥ ∈ G (k + 2)
  isSelfVisible : ∀ k, ∀ x ∈ G (k + 2), IsSelfVisible (k + 2) x
  gridPoint_mem : ∀ k, gridPoint (k + 2) B' ∈ G (k + 2)
  le_gridPoint : ∀ k, ∀ x ∈ G (k + 2), x ≤ gridPoint (k + 2) B'

/-- **The grid is a height set** (the agreement heights of the grid alone). -/
theorem isHeights_grid (B' : ℕ) : IsHeights (fun k ↦ grid.{u} k B') B' where
  bot_mem _ := bot_mem_grid _ _
  isSelfVisible _ _ hx := isSelfVisible_of_mem_grid hx
  gridPoint_mem _ := gridPoint_mem_grid le_rfl
  le_gridPoint _ _ hx := le_gridPoint_of_mem_grid hx

/-- **The height set is a height set** for values `Γ` at most the grid point at `2`. -/
theorem isHeights_heightSet {Γ : Finset Label.{u}} {B' : ℕ} (hΓ : ∀ x ∈ Γ, x ≤ gridPoint 2 B') :
    IsHeights (fun k ↦ heightSet Γ B' k) B' where
  bot_mem _ := bot_mem_heightSet _ _ _
  isSelfVisible _ _ hx := isSelfVisible_of_mem_heightSet hx
  gridPoint_mem _ := gridPoint_mem_heightSet Γ
  le_gridPoint _ _ hx := le_gridPoint_of_mem_heightSet hΓ (by omega) hx

/-- **Ladder base data**: a scheme with no cell of full scope at grade one or above, well formed,
consistent and coded. -/
structure LadderBaseData (n : ℕ) where
  /-- The base scheme. -/
  S : Scheme.{u} n
  /-- No cell of full scope at grade one or above. -/
  noFull : S.NoFullOne
  /-- Well formed. -/
  wf : S.IsWellFormed
  /-- Consistent rows. -/
  cons : S.rows.IsConsistent
  /-- Coded rows. -/
  coded : S.IsCoded

namespace LadderBaseData

variable {n : ℕ} (B : LadderBaseData.{u} n) (H : ℕ)

/-- The padded grade-one base over the rank members. -/
noncomputable abbrev ladderBase : Scheme.{u} n :=
  Scheme.ladderBase H (rankProf B.S H) B.noFull

theorem scope_ne_univ (d : Fin B.S.card) : B.S.toCellScheme.scope d ≠ univ := fun h ↦
  B.noFull d ⟨h ▸ subset_rfl, B.wf.isWellFormed.grade_pos d⟩

theorem isWellFormed_ladderBase (hn : 1 ≤ n) : (B.ladderBase H).IsWellFormed :=
  Scheme.isWellFormed_ladderBase B.wf hn

theorem isConsistent_ladderBase (hH : 0 < H) : (B.ladderBase H).rows.IsConsistent :=
  isConsistent_ladderBase_rankMember B.wf B.cons hH

theorem isCoded_ladderBase : (B.ladderBase H).IsCoded :=
  Scheme.isCoded_ladderBase B.coded



/-- The values of a lawful state are self-visible at `1`. -/
theorem isSelfVisible_one_of_isLawful {R : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawful R) (d : Fin B.S.card) : IsSelfVisible 1 (R d) :=
  (hR.orderly d).mono (B.wf.isWellFormed.grade_pos d)

open Classical in
/-- **The extension of a state to the base**: `R` on the cells of the base, and on the ladder
the positive table of `R` at the base indices of its rank member; `⊥` for a state that is not
lawful or a height below the number of cells. -/
noncomputable def stateExt (R : Fin B.S.card → Label.{u}) :
    Fin (B.ladderBase H).card → Label.{u} :=
  if h : B.S.rows.IsLawful R ∧ B.S.card ≤ H then
    Fin.append R fun j ↦ posTable R (baseIndex H (rankProf B.S H)
      (RankMember.ofLawful B.wf h.2 h.1) (Fin.natAdd _ j))
  else fun _ ↦ ⊥

variable {B H}

theorem stateExt_of_isLawful {R : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawful R) (hcard : B.S.card ≤ H) :
    B.stateExt H R = Fin.append R fun j ↦ posTable R (baseIndex H
      (rankProf B.S H)
        (RankMember.ofLawful B.wf hcard hR) (Fin.natAdd _ j)) := by
  unfold stateExt
  rw [dite_eq_left ⟨hR, hcard⟩]

/-- **The extension reads the state on the base.** -/
theorem stateExt_castAdd {R : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R)
    (hcard : B.S.card ≤ H) (d : Fin B.S.card) :
    B.stateExt H R (Fin.castAdd _ d) = R d := by
  rw [stateExt_of_isLawful hR hcard, Fin.append_left]

/-- **At grade one the extension reads the positive table of the state at the base indices of
its rank member.** -/
theorem stateExt_of_grade_one {R : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawful R) (hcard : B.S.card ≤ H)
    (t : Fin (B.ladderBase H).card)
    (ht : (B.S.appendFullCellsScheme 1
      (ladderCard B.S (RankMember B.S H) H)).grade t
        = 1) :
    B.stateExt H R t = posTable R (baseIndex H (rankProf B.S H)
      (RankMember.ofLawful B.wf hcard hR) t) := by
  rw [stateExt_of_isLawful hR hcard]
  induction t using Fin.addCases with
  | left d =>
    rw [Fin.append_left, baseIndex_castAdd, rankProf_ofLawful,
      posTable_rankVector (B.isSelfVisible_one_of_isLawful hR)]
  | right j => rw [Fin.append_right]

/-- **The extension of a lawful state is a lawful section of the base.** -/
theorem isLawful_stateExt {R : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R)
    (hH : 0 < H) (hcard : B.S.card ≤ H) : (B.ladderBase H).rows.IsLawful (B.stateExt H R) :=
  isLawful_ladderExtend B.wf hH (rankProf_le _ H)
    (RankMember.ofLawful B.wf hcard hR) monotone_posTable posTable_zero
    (isSelfVisible_posTable (B.isSelfVisible_one_of_isLawful hR))
    (fun _ hi _ ↦ posTable_ne_bot (by omega))
    (by
      convert hR using 1
      funext d
      exact stateExt_castAdd hR hcard d)
    (stateExt_of_grade_one hR hcard)



variable {n : ℕ} (B : LadderBaseData.{u} n) (H : ℕ)

/-- The **base of the ladder tower**: the padded grade-one base, writing states by their
extension. -/
noncomputable def towerBase :
    LayerTower.{u} n (Fin B.S.card → Label.{u}) 0 where
  S := B.ladderBase H
  v := B.stateExt H
  inv d := by
    induction d using Fin.addCases with
    | left d =>
      rw [appendFullCellsScheme_scope_castAdd]
      exact .inr (B.scope_ne_univ d)
    | right j => exact .inl (appendFullCellsScheme_grade_natAdd _ _ _ j).le

open Classical in
/-- The **catalogue** of the ladder tower at the grade `k`: the lawful states of the base with
values in `Γ` satisfying `A k`. -/
noncomputable def towerCat (Γ : Finset Label.{u})
    (A : ℕ → (Fin B.S.card → Label.{u}) → Prop) (k : ℕ) :
    Finset (Fin B.S.card → Label.{u}) :=
  (Fintype.piFinset fun _ ↦ Γ).filter fun R ↦ B.S.rows.IsLawful R ∧ A k R

variable {B} in
theorem mem_towerCat {Γ : Finset Label.{u}} {A : ℕ → (Fin B.S.card → Label.{u}) → Prop}
    {k : ℕ} {R : Fin B.S.card → Label.{u}} :
    R ∈ B.towerCat Γ A k ↔ (∀ d, R d ∈ Γ) ∧ B.S.rows.IsLawful R ∧ A k R := by
  classical
  simp only [towerCat, mem_filter, Fintype.mem_piFinset]

/-- **The ladder tower** , with values of the states in `Γ`, predicates `A`, and agreement
heights in the height sets `G` (by default `Scheme.heightSet`: the grid of block bound `B'` and the
values of `Γ` self-visible at the grade; the grid alone, `fun k ↦ grid k B'`, is the tower of the
agreement heights in the grid). -/
noncomputable abbrev ladderTower (Γ : Finset Label.{u})
    (A : ℕ → (Fin B.S.card → Label.{u}) → Prop) (B' : ℕ) (k : ℕ)
    (G : ℕ → Finset Label.{u} := fun j ↦ heightSet Γ B' j) :
    LayerTower.{u} n (Fin B.S.card → Label.{u}) k :=
  layerTower (B.towerBase H) (B.towerCat Γ A) G k

/-! ### Values of the written states -/

variable {B H}

/-- The values of the extension of a lawful state are `⊥`, `1`, or values of the state. -/
theorem stateExt_eq {R : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R)
    (hcard : B.S.card ≤ H) (x : Fin (B.ladderBase H).card) :
    B.stateExt H R x = ⊥ ∨ B.stateExt H R x = 1 ∨ ∃ d, B.stateExt H R x = R d := by
  rw [stateExt_of_isLawful hR hcard]
  induction x using Fin.addCases with
  | left d => exact .inr (.inr ⟨d, Fin.append_left _ _ d⟩)
  | right j => rw [Fin.append_right]; exact posTable_eq _

theorem one_le_gridPoint_two (B' : ℕ) : (1 : Label.{u}) ≤ gridPoint 2 B' := by
  have h : (1 : Label.{u}) = gridPoint 1 0 := by simp [gridPoint]
  rw [h, gridPoint_le_gridPoint_iff_lex]
  omega

/-! ### Laws -/

variable {Γ : Finset Label.{u}} {A : ℕ → (Fin B.S.card → Label.{u}) → Prop} {B' : ℕ}
  {G : ℕ → Finset Label.{u}}

/-- **The ladder tower is well formed** up to the height `m`. -/
theorem isWellFormed_ladderTower {k : ℕ} (hk : k + 1 ≤ n) :
    (B.ladderTower H Γ A B' k G).S.IsWellFormed :=
  isWellFormed_layerTower (B.isWellFormed_ladderBase H (by omega)) k hk

/-- The catalogues of the ladder tower decrease when the predicates do. -/
theorem towerCat_succ_subset (hA : ∀ k R, A (k + 3) R → A (k + 2) R) (k : ℕ) :
    B.towerCat Γ A (k + 3) ⊆ B.towerCat Γ A (k + 2) := fun R hR ↦ by
  obtain ⟨h1, h2, h3⟩ := mem_towerCat.mp hR
  exact mem_towerCat.mpr ⟨h1, h2, hA k R h3⟩

/-- The base writes the states of the first catalogue lawfully, below the top of the grid at the
grade `2`. -/
theorem towerBase_lawful (hH : 0 < H) (hcard : B.S.card ≤ H)
    (hΓ : ∀ x ∈ Γ, x ≤ gridPoint 2 B') (R : Fin B.S.card → Label.{u})
    (hR : R ∈ B.towerCat Γ A 2) :
    (B.towerBase H).S.rows.IsLawful ((B.towerBase H).v R) ∧
      ∀ x, (B.towerBase H).v R x ≤ gridPoint 2 B' := by
  obtain ⟨hRΓ, hRl, -⟩ := mem_towerCat.mp hR
  change (B.ladderBase H).rows.IsLawful (B.stateExt H R) ∧ ∀ x, B.stateExt H R x ≤ _
  refine ⟨isLawful_stateExt hRl hH hcard, fun x ↦ ?_⟩
  rcases stateExt_eq hRl hcard x with h | h | ⟨d, h⟩ <;> rw [h]
  · exact bot_le
  · exact one_le_gridPoint_two B'
  · exact hΓ _ (hRΓ d)

/-- The base writes the states of the first catalogue below `ω ^ 2`. -/
theorem towerBase_lt (hcard : B.S.card ≤ H)
    (hΓω : ∀ x ∈ Γ, x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (R : Fin B.S.card → Label.{u}) (hR : R ∈ B.towerCat Γ A 2)
    (x : Fin (B.towerBase H).S.card) :
    (B.towerBase H).v R x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) := by
  obtain ⟨hRΓ, hRl, -⟩ := mem_towerCat.mp hR
  change B.stateExt H R x < _
  rcases stateExt_eq hRl hcard x with h | h | ⟨d, h⟩ <;> rw [h]
  · exact WithBot.bot_lt_coe _
  · exact_mod_cast natCast_label_lt_omega0_sq 1
  · exact hΓω _ (hRΓ d)

/-- **The ladder tower is consistent, and writes every state of the next catalogue lawfully**,
for agreement heights in height sets over the grid (`Scheme.IsHeights`). -/
theorem ladderTower_lawful_of_isHeights (hH : 0 < H) (hcard : B.S.card ≤ H)
    (hΓ : ∀ x ∈ Γ, x ≤ gridPoint 2 B') (hG : IsHeights G B')
    (hA : ∀ k R, A (k + 3) R → A (k + 2) R) (k : ℕ) :
    (B.ladderTower H Γ A B' k G).S.rows.IsConsistent ∧ ∀ R ∈ B.towerCat Γ A (k + 2),
      (B.ladderTower H Γ A B' k G).S.rows.IsLawful ((B.ladderTower H Γ A B' k G).v R) ∧
        ∀ x, (B.ladderTower H Γ A B' k G).v R x ≤ gridPoint (k + 2) B' :=
  layerTower_lawful (B := B.towerBase H) (C := B.towerCat Γ A)
    (G := G) (y := fun k ↦ gridPoint k B') (towerCat_succ_subset hA)
    hG.bot_mem hG.isSelfVisible hG.gridPoint_mem hG.le_gridPoint
    (fun k ↦ gridPoint_le_gridPoint_iff_lex.mpr (.inr ⟨rfl, by omega⟩))
    (B.isConsistent_ladderBase H hH) (towerBase_lawful hH hcard hΓ) k

/-- **The ladder tower is consistent, and writes every state of the next catalogue lawfully.** -/
theorem ladderTower_lawful (hH : 0 < H) (hcard : B.S.card ≤ H)
    (hΓ : ∀ x ∈ Γ, x ≤ gridPoint 2 B') (hA : ∀ k R, A (k + 3) R → A (k + 2) R) (k : ℕ) :
    (B.ladderTower H Γ A B' k).S.rows.IsConsistent ∧ ∀ R ∈ B.towerCat Γ A (k + 2),
      (B.ladderTower H Γ A B' k).S.rows.IsLawful ((B.ladderTower H Γ A B' k).v R) ∧
        ∀ x, (B.ladderTower H Γ A B' k).v R x ≤ gridPoint (k + 2) B' :=
  ladderTower_lawful_of_isHeights hH hcard hΓ (isHeights_heightSet hΓ) hA k

/-- **The ladder tower is coded** when its height sets and `Γ` lie below `ω ^ 2`. -/
theorem isCoded_ladderTower_of_lt (hcard : B.S.card ≤ H)
    (hΓω : ∀ x ∈ Γ, x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hG0 : ∀ k, ⊥ ∈ G (k + 2))
    (hGω : ∀ k, ∀ x ∈ G (k + 2), x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hA : ∀ k R, A (k + 3) R → A (k + 2) R) (k : ℕ) :
    (B.ladderTower H Γ A B' k G).S.IsCoded :=
  (isCoded_layerTower (B := B.towerBase H) (C := B.towerCat Γ A)
    (G := G) (towerCat_succ_subset hA) hG0 hGω (B.isCoded_ladderBase H)
    (towerBase_lt hcard hΓω) k).1

/-- **The ladder tower is coded** when `Γ` lies below `ω ^ 2`. -/
theorem isCoded_ladderTower (hcard : B.S.card ≤ H)
    (hΓω : ∀ x ∈ Γ, x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hA : ∀ k R, A (k + 3) R → A (k + 2) R) (k : ℕ) :
    (B.ladderTower H Γ A B' k).S.IsCoded :=
  isCoded_ladderTower_of_lt hcard hΓω (fun _ ↦ bot_mem_heightSet _ _ _)
    (fun _ _ hx ↦ lt_omega0_sq_of_mem_heightSet hΓω hx) hA k

/-- **Completeness of the ladder tower** at the height `K`, for nonempty catalogues: every graded
face of full scope at a grade at most `K + 1`, and every graded face of proper scope that the base
completes, is the graded index of a cell. -/
theorem exists_gradedIndex_ladderTower (hH : 0 < H) (hne : ∀ k, (B.towerCat Γ A (k + 2)).Nonempty)
    (hBcomp : ∀ X ∈ B.S.toCellScheme.gradedFaces, X.1 ≠ univ →
      ∃ d, B.S.toCellScheme.gradedIndex d = X)
    (K : ℕ) {X : Finset (Fin n) × ℕ}
    (hX : X ∈ (B.ladderTower H Γ A B' K G).S.toCellScheme.gradedFaces) (hX2 : X.2 ≤ K + 1) :
    ∃ d, (B.ladderTower H Γ A B' K G).S.toCellScheme.gradedIndex d = X := by
  refine exists_gradedIndex_layerTower (B := B.towerBase H) (G := G)
    (fun X hX hX1 ↦ ?_) hne K X hX (.inl hX2)
  by_cases hXu : X.1 = univ
  · have hX1' : X.2 ≤ 1 := hX1.resolve_right (not_not.mpr hXu)
    have hX0 : 0 < X.2 := hX.2.1
    obtain ⟨a⟩ := (inferInstance : Nonempty (RankMember B.S H))
    refine ⟨Fin.natAdd _ (ladderEquiv _ _ H (a, Sum.inl ⟨0, hH⟩)), ?_⟩
    change (B.S.appendFullCellsScheme 1 _).gradedIndex (Fin.natAdd _ _) = X
    rw [appendFullCellsScheme_gradedIndex_natAdd]
    exact Prod.ext hXu.symm (by omega)
  · obtain ⟨d, hd⟩ := hBcomp X hX hXu
    refine ⟨Fin.castAdd _ d, ?_⟩
    change (B.S.appendFullCellsScheme 1 _).gradedIndex (Fin.castAdd _ d) = X
    rw [appendFullCellsScheme_gradedIndex_castAdd]
    exact hd

/-- **Every cell of the ladder tower at a height `K` with `K + 1 < n` has grade below `n`.** -/
theorem grade_lt_ladderTower {K : ℕ} (hK : K + 1 < n)
    (d : Fin (B.ladderTower H Γ A B' K G).S.card) :
    (B.ladderTower H Γ A B' K G).S.toCellScheme.grade d < n := by
  rcases (B.ladderTower H Γ A B' K G).inv d with h | h
  · omega
  · have hlt : #((B.ladderTower H Γ A B' K G).S.toCellScheme.scope d) < n := by
      simpa using card_lt_card (ssubset_univ_iff.mpr h)
    exact ((B.isWellFormed_ladderTower (k := K) (by omega)).isWellFormed.grade_le_card d).trans_lt
      hlt

/-! ### The controllers -/

/-- The cells of the base in the ladder tower at the height `K`. -/
noncomputable abbrev towerEmb (K : ℕ) :
    Fin (B.ladderBase H).card → Fin (B.ladderTower H Γ A B' K G).S.card :=
  layerTowerEmb (B := B.towerBase H) (C := B.towerCat Γ A) (G := G) K

/-- **Every cell of full scope of the ladder tower is a ladder controller by construction**: at
every height `K ≥ k + 1`, a cell of full scope at the grade `k + 2` is the cell of a state `R` of
the catalogue at `k + 2` whose row reads `R` at every cell of the base of grade at most `k + 2`
and the positive table of `R`, at the base indices of its rank member, at every ladder point. -/
theorem exists_controller_ladderTower (hcard : B.S.card ≤ H) (k K : ℕ) (hK : k + 1 ≤ K)
    (u : Fin (B.ladderTower H Γ A B' K G).S.card)
    (hu : (B.ladderTower H Γ A B' K G).S.toCellScheme.gradedIndex u =
      ((univ : Finset (Fin n)), k + 2)) :
    ∃ R ∈ B.towerCat Γ A (k + 2), ∃ hR : B.S.rows.IsLawful R,
      (∀ d : Fin B.S.card, B.S.toCellScheme.grade d ≤ k + 2 →
        (B.ladderTower H Γ A B' K G).S.rowAt u (B.towerEmb K (Fin.castAdd _ d)) = R d) ∧
      ∀ p, (B.ladderTower H Γ A B' K G).S.rowAt u
          (B.towerEmb K (Fin.natAdd _ (ladderEquiv _ _ H p))) =
        posTable R (baseIndex H (rankProf B.S H)
          (RankMember.ofLawful B.wf hcard hR)
          (Fin.natAdd _ (ladderEquiv _ _ H p))) := by
  obtain ⟨R, hRC, hrow⟩ := exists_layerTower_controller (B := B.towerBase H)
    (C := B.towerCat Γ A) (G := G) k K hK u hu
  have hRl := (mem_towerCat.mp hRC).2.1
  refine ⟨R, hRC, hRl, fun d hd ↦ ?_, fun p ↦ ?_⟩
  · have h := hrow (Fin.castAdd _ d) (by
      change (B.S.appendFullCellsScheme 1 _).grade (Fin.castAdd _ d) ≤ k + 2
      rw [appendFullCellsScheme_grade_castAdd]; exact hd)
    exact h.trans (stateExt_castAdd hRl hcard d)
  · have h := hrow (Fin.natAdd _ (ladderEquiv _ _ H p)) (by
      change (B.S.appendFullCellsScheme 1 _).grade (Fin.natAdd _ _) ≤ k + 2
      rw [appendFullCellsScheme_grade_natAdd]; omega)
    exact h.trans
      (stateExt_of_grade_one hRl hcard _ (appendFullCellsScheme_grade_natAdd _ _ _ _))

/-- **The ladder-controller clauses** for the cell of a state `R`: its rungs are read as the
positive table, the top rung at least every value of `R`, and every positive value of `R` is a
value of the table at a rung. -/
theorem ladderController_clauses (hH : 0 < H) (hcard : B.S.card ≤ H)
    {R : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R) :
    (∀ i (hi : i < H), baseIndex H (rankProf B.S H)
        (RankMember.ofLawful B.wf hcard hR)
        (Fin.natAdd _ (ladderEquiv _ _ H
          (RankMember.ofLawful B.wf hcard hR, Sum.inl ⟨i, hi⟩))) =
        i + 1) ∧
      (∀ d, R d ≤ posTable R H) ∧
      ∀ d, R d ≠ ⊥ → ∃ i < H, R d = posTable R (i + 1) := by
  have hv := B.isSelfVisible_one_of_isLawful hR
  have hrk (d : Fin B.S.card) : rankVector R d ≤ H :=
    (rankVector_le d).trans (by simpa using hcard)
  refine ⟨fun i hi ↦ ?_, fun d ↦ le_posTable hv (hrk d), fun d hd ↦ ?_⟩
  · have h := baseIndex_self (rankProf_le _ H)
      ((RankMember.ofLawful B.wf hcard hR, Sum.inl ⟨i, hi⟩) :
        LadderPt B.S (RankMember B.S H) H)
    simpa [ladderCeil] using h
  · have h0 : rankVector R d ≠ 0 := fun h ↦ hd ((rankVector_eq_zero_iff d).mp h)
    refine ⟨rankVector R d - 1, by have := hrk d; omega, ?_⟩
    rw [show rankVector R d - 1 + 1 = rankVector R d by omega, posTable_rankVector hv]

/-! ### The cells of the base scheme in the tower -/

/-- The cells of the base scheme in the ladder tower at the height `K`. -/
noncomputable def baseCellEmb (K : ℕ) : Fin B.S.card → Fin (B.ladderTower H Γ A B' K G).S.card :=
  fun d ↦ B.towerEmb K (Fin.castAdd _ d)

theorem strictMono_baseCellEmb (K : ℕ) :
    StrictMono (B.baseCellEmb (H := H) (Γ := Γ) (A := A) (B' := B') (G := G) K) :=
  (strictMono_layerTowerEmb (B := B.towerBase H) (C := B.towerCat Γ A)
    (G := G) K).comp (Fin.castAddOrderEmb _).strictMono

/-- **The base scheme is a lower embedding into the ladder tower.** -/
theorem isLowerEmbedding_baseCellEmb (K : ℕ) :
    B.S.toCellScheme.IsLowerEmbedding (B.ladderTower H Γ A B' K G).S.toCellScheme
      (B.baseCellEmb K) :=
  (isLowerEmbedding_layerTowerEmb (B := B.towerBase H) (C := B.towerCat Γ A)
    (G := G) K).comp (isLowerEmbedding_castAdd (S := B.S) 1 _ _ B.noFull)

/-- The cells of the base scheme keep their graded indices in the tower. -/
theorem gradedIndex_baseCellEmb (K : ℕ) (d : Fin B.S.card) :
    (B.ladderTower H Γ A B' K G).S.toCellScheme.gradedIndex (B.baseCellEmb K d) =
      B.S.toCellScheme.gradedIndex d :=
  (gradedIndex_layerTowerEmb (B := B.towerBase H) (C := B.towerCat Γ A)
    (G := G) _ K).trans (appendFullCellsScheme_gradedIndex_castAdd _ _ _ d)

theorem scope_baseCellEmb (K : ℕ) (d : Fin B.S.card) :
    (B.ladderTower H Γ A B' K G).S.toCellScheme.scope (B.baseCellEmb K d) =
      B.S.toCellScheme.scope d :=
  congrArg Prod.fst (B.gradedIndex_baseCellEmb K d)

/-- The rows of the tower pull back to those of the base scheme. -/
theorem comap_rows_baseCellEmb (K : ℕ) :
    (B.ladderTower H Γ A B' K G).S.rows.comap (B.isLowerEmbedding_baseCellEmb K) = B.S.rows :=
  (congrArg (fun R ↦ CellScheme.Rows.comap R (isLowerEmbedding_castAdd (S := B.S) 1 _ _ B.noFull))
    (comap_rows_layerTowerEmb (B := B.towerBase H) (C := B.towerCat Γ A)
      (G := G) K)).trans (comap_rows_castAdd (S := B.S))

/-- The tower reads the cells of the base scheme as the base scheme does. -/
theorem rowAt_baseCellEmb (K : ℕ) (z x : Fin B.S.card) :
    (B.ladderTower H Γ A B' K G).S.rowAt (B.baseCellEmb K z) (B.baseCellEmb K x) = B.S.rowAt z x :=
  (rowAt_layerTowerEmb (B := B.towerBase H) (C := B.towerCat Γ A) (G := G)
    _ _ K).trans (rowAt_appendFullCells_castAdd (h := B.noFull) _ _)

/-- **Every cell of the tower of proper scope is a cell of the base scheme.** -/
theorem mem_range_baseCellEmb (K : ℕ) (z : Fin (B.ladderTower H Γ A B' K G).S.card)
    (hz : (B.ladderTower H Γ A B' K G).S.toCellScheme.scope z ≠ univ) :
    z ∈ Set.range (B.baseCellEmb K) := by
  obtain ⟨t, rfl⟩ := mem_range_layerTowerEmb (B := B.towerBase H) (C := B.towerCat Γ A)
    (G := G) K z hz
  have hz' := hz
  change (layerTower (B.towerBase H) (B.towerCat Γ A) G
    K).S.toCellScheme.scope (layerTowerEmb K t) ≠ univ at hz'
  rw [scope_layerTowerEmb] at hz'
  induction t using Fin.addCases with
  | left d => exact ⟨d, rfl⟩
  | right j =>
    exfalso
    change (B.S.appendFullCellsScheme 1 _).scope (Fin.natAdd _ j) ≠ univ at hz'
    exact hz' (appendFullCellsScheme_scope_natAdd _ _ _ j)

/-- The faces of the tower are those of the base scheme. -/
theorem faces_ladderTower (K : ℕ) :
    (B.ladderTower H Γ A B' K G).S.toCellScheme.faces = B.S.toCellScheme.faces :=
  faces_layerTower (B := B.towerBase H) (C := B.towerCat Γ A) (G := G) K

/-- The ground set of the tower is that of the base scheme. -/
theorem ground_ladderTower (K : ℕ) :
    (B.ladderTower H Γ A B' K G).S.toCellScheme.ground = B.S.toCellScheme.ground :=
  ground_layerTower (B := B.towerBase H) (C := B.towerCat Γ A) (G := G) K

/-- **Completeness of the ladder tower at the full faces**, whatever the base completes: for
nonempty catalogues, the tower at the height `K` has a cell of full scope at every grade from `1`
to `K + 1`. -/
theorem exists_gradedIndex_univ_ladderTower (hH : 0 < H)
    (hne : ∀ k, (B.towerCat Γ A (k + 2)).Nonempty) :
    ∀ K j, 1 ≤ j → j ≤ K + 1 → ∃ d, (B.ladderTower H Γ A B' K G).S.toCellScheme.gradedIndex d =
      ((univ : Finset (Fin n)), j)
  | 0, j, hj1, hj => by
    obtain ⟨a⟩ := (inferInstance : Nonempty (RankMember B.S H))
    refine ⟨Fin.natAdd _ (ladderEquiv _ _ H (a, Sum.inl ⟨0, hH⟩)), ?_⟩
    change (B.S.appendFullCellsScheme 1 _).gradedIndex (Fin.natAdd _ _) = _
    rw [appendFullCellsScheme_gradedIndex_natAdd]
    exact Prod.ext rfl (by simp only; omega)
  | K + 1, j, hj1, hj => by
    set T := B.ladderTower H Γ A B' K G with hT
    by_cases hjK : j ≤ K + 1
    · obtain ⟨d, hd⟩ := exists_gradedIndex_univ_ladderTower hH hne K j hj1 hjK
      refine ⟨Fin.castAdd _ d, ?_⟩
      change (T.S.appendFullCellsScheme (K + 2)
        (T.entries (B.towerCat Γ A (K + 2))).card).gradedIndex (Fin.castAdd _ d) = _
      rw [appendFullCellsScheme_gradedIndex_castAdd]
      exact hd
    · classical
      obtain ⟨R, hR⟩ := hne K
      obtain ⟨d, hd⟩ := exists_gradedIndex_eq_catalogueLayer (S := T.S) (k := K + 2)
        (read := fun d ↦ d) (G := grid (K + 2) B') (hS := T.not_le) ⟨_, mem_image_of_mem T.v hR⟩
      exact ⟨d, hd.trans (Prod.ext rfl (by simp only; omega))⟩

end LadderBaseData

end VaughtConjecture.Scheme

end
