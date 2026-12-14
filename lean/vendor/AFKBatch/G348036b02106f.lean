-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.G2021fa9b6b506
import VaughtConjecture.Label.BlockCompress
import AFKBatch.G145c172bfe096
import AFKBatch.Gf4ea621f161c7
import AFKBatch.Gc07a484e1bf61
import InfinitaryLogic.Scott.AtomicDiagram
import Mathlib.Data.Fin.VecNotation
import InfinitaryLogic.Karp.CountableCorollary
import VaughtConjecture.Geometry.ConvexGeometry
import Mathlib.Data.Fintype.Order
import Mathlib.Data.ENat.Lattice
import VaughtConjecture.Scheme.Row
import Mathlib.Tactic.FinCases
import VaughtConjecture.Label.StepWitness


-- VaughtConjecture.MainTheorem.ReplicatedGradeRankMember
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.BaseLadderTower
-- import VaughtConjecture.Label.BlockCompress

/-!
# Rank members of states lawful only at the grade one

Roadmap, Layer 3 ((R3) and (R4), the base of the ladder tower for the values per grade).

The extension `stateExt` of a state to the padded base reads the positive table of the state at
the base indices of its rank member, built by `Scheme.RankMember.ofLawful` from a lawful state.  A
rank member asks dense ranks and **lawful tables**: every positive table read at the ranks on the
cells of grade one, `⊥` above, is lawful.  The tables read only the cells of grade one: their
lawfulness needs the state lawful **below `(univ, 1)`** only
(`Scheme.isLawful_rankTable_of_isLawfulBelow_one`).  So a state lawful below a pair of any grade at
least `1`, such as the orbit code at the grade `k` of a lawful state
(`CellScheme.Rows.IsLawfulBelow.orbitCode`), has a rank member
(`Scheme.RankMember.ofLawfulBelowOne`), equal to that of `Scheme.RankMember.ofLawful` on lawful
states (`Scheme.RankMember.ofLawfulBelowOne_eq_ofLawful`).  The extension with this member
(`Scheme.LadderBaseData.stateExtOf`) is the state on the base cells and the positive table at the
base indices of the member on the ladder; on lawful states it is `stateExt`
(`Scheme.LadderBaseData.stateExtOf_eq_stateExt`).

Tested at the three-point seed with an apex: at the grade `2` the orbit code of a lawful state
has a rank member there, where it is not lawful (`ApexInstance.exists_rankMember_orbitCode_two`).

The lawfulness of the extension below `(univ, k)` from the lawfulness of the state below
`(univ, k)` is not proved here (`Scheme.isLawful_ladderExtend` asks the state lawful on the base).

**The catalogues per grade increase** (`Label.gridPoint_mem_codeGrid_not_mem`): a value of the
code grid at `k + 3` need not lie in the code grid at `k + 2`.  The lawfulness of the layer tower
(`Scheme.layerTower_lawful`) passes from the states of the catalogue at `k + 2`, written lawfully at
the height `k`, to those at `k + 3` through the inclusion `C (k + 3) ⊆ C (k + 2)`; with the
catalogues per grade that step has no replacement here.

## References

Lawful sections are [Kni26, Definition 2.5.4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType

namespace Label

/-- **The values per grade increase with the grade**: the grid point `k + 3` of the block `0` is a
value of the code grid at `k + 3` and not of the code grid at `k + 2` (it is self-visible at
`k + 3`, while the code grid at `k + 2` is short at `k + 2`).  So the catalogues with values in the
code grid at the grade are not nested downward, as the lawfulness of the layer tower
(`Scheme.layerTower_lawful`, through `Scheme.LadderBaseData.towerCat_succ_subset`) asks. -/
theorem gridPoint_mem_codeGrid_not_mem (k B : ℕ) :
    gridPoint.{u} (k + 3) 0 ∈ codeGrid (k + 3) B ∧
      gridPoint.{u} (k + 3) 0 ∉ codeGrid (k + 2) B := by
  refine ⟨mem_codeGrid.mpr (.inr ⟨0, Nat.zero_le _, k + 3, le_rfl, rfl⟩), fun hx ↦ ?_⟩
  have hs := isShort_of_mem_codeGrid hx
  have hv : IsSelfVisible (k + 3) (gridPoint.{u} (k + 3) 0) :=
    isSelfVisible_coe_add (Label.isSuccPrelimit_omega0_mul _) le_rfl
  rw [gridPoint, isShort_coe] at hs
  rw [gridPoint, isSelfVisible_coe] at hv
  have : ((k + 3 : ℕ) : Ordinal.{u}) ≤ ((k + 2 : ℕ) : Ordinal.{u}) := hv.trans hs
  exact absurd (by exact_mod_cast this) (show ¬ k + 3 ≤ k + 2 by omega)

end Label

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n}

/-- **A state lawful below `(univ, k)`, truncated to `⊥` above the grade `k`, is lawful**: the
cells above `k` read and are read at `⊥`, and below `k` the order, locality and availability are
those below `(univ, k)`. -/
theorem isLawful_truncate {R : Fin S.card → Label.{u}} {k : ℕ}
    (hR : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), k) fun d ↦ R d) :
    S.rows.IsLawful fun d ↦ if S.toCellScheme.grade d ≤ k then R d else ⊥ := by
  classical
  obtain ⟨hord, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hR
  have hmem (d : Fin S.card) (hd : S.toCellScheme.grade d ≤ k) :
      d ∈ S.toCellScheme.below ((univ : Finset (Fin n)), k) := by
    rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff]; exact ⟨subset_univ _, hd⟩
  refine ⟨fun d ↦ ?_, fun s ↦ ?_, fun s t hst hg ↦ ?_⟩
  · split_ifs with hd
    · exact hord d (hmem d hd)
    · exact isSelfVisible_bot _
  · by_cases hs : S.toCellScheme.grade s ≤ k
    · have hle (d : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
          S.toCellScheme.grade d ≤ k := (d.2.2 : S.toCellScheme.grade d ≤ _).trans hs
      have e : (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦
          min ((fun d ↦ if S.toCellScheme.grade d ≤ k then R d else ⊥) d.1)
            (if S.toCellScheme.grade s ≤ k then R s else ⊥)) =
          fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦ min (R d) (R s) := by
        funext d; beta_reduce; rw [ite_eq_left (hle d), ite_eq_left hs]
      rw [e]
      exact hloc s (hmem s hs)
    · have e : (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦
          min ((fun d ↦ if S.toCellScheme.grade d ≤ k then R d else ⊥) d.1)
            (if S.toCellScheme.grade s ≤ k then R s else ⊥)) = fun _ ↦ ⊥ := by
        funext d; rw [ite_eq_right hs, min_bot_right]
      rw [e]
      exact TransformsTo.bot _ _
  · by_cases ht : S.toCellScheme.grade t ≤ k
    · obtain ⟨u, hu, hle⟩ := havail s t (hmem t ht) hst hg
      have hgu : S.toCellScheme.grade u ≤ k := (congrArg Prod.snd hu).trans_le ht
      refine ⟨u, hu, ?_⟩
      simp only [ite_eq_left (hg.trans_le ht), ite_eq_left hgu]
      exact hle
    · refine ⟨t, rfl, ?_⟩
      simp only [ite_eq_right (hg ▸ ht : ¬ S.toCellScheme.grade s ≤ k)]
      exact bot_le

/-- **The rank tables of a state lawful below `(univ, 1)` are lawful**: the tables read the cells
of grade one only, where the state's order, locality and availability are those below
`(univ, 1)`. -/
theorem isLawful_rankTable_of_isLawfulBelow_one (hwf : S.IsWellFormed) {R : Fin S.card → Label.{u}}
    (hR : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ R d) {H : ℕ}
    (hH : ∀ d, rankVector R d ≤ H) {f : ℕ → Label.{u}}
    (hf : Monotone f) (h0 : f 0 = ⊥) (hv : ∀ i, IsSelfVisible 1 (f i))
    (hp : ∀ i, 0 < i → i ≤ H → f i ≠ ⊥) :
    S.rows.IsLawful fun d ↦ if S.toCellScheme.grade d = 1 then f (rankVector R d) else ⊥ := by
  obtain ⟨hord, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hR
  have hmem (d : Fin S.card) (hd : S.toCellScheme.grade d = 1) :
      d ∈ S.toCellScheme.below ((univ : Finset (Fin n)), 1) := by
    rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff]
    exact ⟨subset_univ _, hd.le⟩
  have hfb (d : Fin S.card) : f (rankVector R d) = ⊥ ↔ R d = ⊥ := by
    rw [← rankVector_eq_zero_iff (R := R)]
    refine ⟨fun h ↦ by_contra fun h' ↦ hp _ (Nat.pos_of_ne_zero h') (hH d) h, fun h ↦ ?_⟩
    rw [h, h0]
  refine ⟨fun d ↦ ?_, fun s ↦ ?_, fun s t hst hg ↦ ?_⟩
  · split_ifs with hd
    · rw [hd]; exact hv _
    · exact isSelfVisible_bot _
  · by_cases hs : S.toCellScheme.grade s = 1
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
    have hl := hloc s (hmem s hs)
    have hgr : (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦
        S.toCellScheme.grade d) = fun _ ↦ 1 := funext hg1
    rw [hgr] at hl ⊢
    have hvis (d : Fin S.card) (hd : S.toCellScheme.grade d = 1) : IsSelfVisible 1 (R d) :=
      hd ▸ hord d (hmem d hd)
    have hqv (d : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
        IsSelfVisible 1 (min (R d) (R s)) := (hvis _ (hg1 d)).min (hvis _ hs)
    have hmin (d : S.toCellScheme.below (S.toCellScheme.gradedIndex s)) :
        f (valueRank R (min (R d) (R s))) = min (f (rankVector R d)) (f (rankVector R s)) := by
      rw [(monotone_valueRank R).map_min, hf.map_min]; rfl
    have h := hl.comp_one hqv (θ := fun y ↦ f (valueRank R y)) (hf.comp (monotone_valueRank R))
      (fun d ↦ by rw [hmin]; exact (hv _).min (hv _)) fun d ↦ by
        rcases min_choice (R d) (R s) with h | h <;> rw [h]
        · exact hfb d
        · exact hfb s
    convert h using 2 with d
    rw [hmin, ite_eq_left (hg1 d), ite_eq_left hs]
  · by_cases ht : S.toCellScheme.grade t = 1
    · obtain ⟨u, hu, hle⟩ := havail s t (hmem t ht) hst hg
      have hgu : S.toCellScheme.grade u = 1 := (congrArg Prod.snd hu).trans ht
      refine ⟨u, hu, ?_⟩
      simp only [ite_eq_left (hg.trans ht), ite_eq_left hgu]
      exact hf (rankVector_le_rankVector hle)
    · refine ⟨t, rfl, ?_⟩
      simp only [ite_eq_right (hg ▸ ht : ¬ S.toCellScheme.grade s = 1)]
      exact bot_le

/-- **The rank member of a state lawful below `(univ, 1)`**: its rank vector, with dense ranks and
lawful tables (`Scheme.isLawful_rankTable_of_isLawfulBelow_one`). -/
noncomputable def RankMember.ofLawfulBelowOne {H : ℕ} (hwf : S.IsWellFormed) (hcard : S.card ≤ H)
    {R : Fin S.card → Label.{u}}
    (hR : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ R d) : RankMember S H :=
  ⟨fun d ↦ ⟨rankVector R d, Nat.lt_succ_of_le ((rankVector_le d).trans (by simpa using hcard))⟩,
    fun i hi d hd ↦ by
      obtain ⟨e, -, he⟩ := exists_valueRank_eq (Z := R) hi
        ((show i ≤ valueRank R (R d) from hd).trans (valueRank_le_card_values _))
      exact ⟨e, he⟩,
    fun _ hf h0 hv hp ↦ isLawful_rankTable_of_isLawfulBelow_one hwf hR
      (fun d ↦ (rankVector_le d).trans (by simpa using hcard)) hf h0 hv hp⟩

/-- **The translation**: on a lawful state the rank member from the grade one is that of
`Scheme.RankMember.ofLawful`. -/
theorem RankMember.ofLawfulBelowOne_eq_ofLawful {H : ℕ} (hwf : S.IsWellFormed)
    (hcard : S.card ≤ H) {R : Fin S.card → Label.{u}} (hR : S.rows.IsLawful R) :
    RankMember.ofLawfulBelowOne hwf hcard (hR.isLawfulBelow _) = RankMember.ofLawful hwf hcard hR :=
  rfl

end Scheme

namespace Scheme.LadderBaseData

variable {n : ℕ} {B : LadderBaseData.{u} n} {H : ℕ}

/-- **The extension of a state with a given rank member**: the state on the base cells, the
positive table of the state at the base indices of the member on the ladder. -/
noncomputable def stateExtOf (R : Fin B.S.card → Label.{u}) (a : RankMember B.S H) :
    Fin (B.ladderBase H).card → Label.{u} :=
  Fin.append R fun j ↦ posTable R (baseIndex H (rankProf B.S H) a (Fin.natAdd _ j))

/-- **The translation**: on a lawful state, the extension with the rank member from the grade one
is `stateExt`. -/
theorem stateExtOf_eq_stateExt (hcard : B.S.card ≤ H) {R : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawful R) :
    B.stateExtOf R (RankMember.ofLawfulBelowOne B.wf hcard (hR.isLawfulBelow _)) =
      B.stateExt H R := by
  rw [stateExt_of_isLawful hR hcard, RankMember.ofLawfulBelowOne_eq_ofLawful]
  rfl

/-- **The extension with the rank member from the grade one is lawful below the grade `k`**,
for a state lawful below `(univ, k)` (`k ≥ 1`) whose values are self-visible at `1`: it agrees below
`(univ, k)` with the extension of the truncation of the state to the grades at most `k`, a lawful
state, along the same rank member (`Scheme.isLawful_ladderExtend`). -/
theorem isLawfulBelow_stateExtOf (hH : 0 < H) (hcard : B.S.card ≤ H) {k : ℕ} (hk : 1 ≤ k)
    {R : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), k) fun d ↦ R d)
    (hv1 : ∀ e, IsSelfVisible 1 (R e)) :
    (B.ladderBase H).rows.IsLawfulBelow ((univ : Finset (Fin n)), k) fun t ↦
      B.stateExtOf R (RankMember.ofLawfulBelowOne B.wf hcard
        (hR.mono (show ((univ : Finset (Fin n)), 1) ≤ ((univ : Finset (Fin n)), k) from
          ⟨subset_rfl, hk⟩))) t := by
  classical
  set a := RankMember.ofLawfulBelowOne B.wf hcard
    (hR.mono (show ((univ : Finset (Fin n)), 1) ≤ ((univ : Finset (Fin n)), k) from
      ⟨subset_rfl, hk⟩)) with ha
  set T : Fin B.S.card → Label.{u} := fun d ↦ if B.S.toCellScheme.grade d ≤ k then R d else ⊥
    with hT
  set v : Fin (B.ladderBase H).card → Label.{u} :=
    Fin.append T fun j ↦ posTable R (baseIndex H (rankProf B.S H) a (Fin.natAdd _ j)) with hv
  have hlaw : (B.ladderBase H).rows.IsLawful v := by
    refine isLawful_ladderExtend B.wf hH (rankProf_le _ H) a (monotone_posTable)
      posTable_zero (isSelfVisible_posTable hv1) (fun _ hi _ ↦ posTable_ne_bot (by omega))
      ?_ fun t ht ↦ ?_
    · have e : (fun d ↦ v (Fin.castAdd _ d)) = T := funext fun d ↦ Fin.append_left _ _ d
      rw [e]
      exact isLawful_truncate hR
    · induction t using Fin.addCases with
      | left d =>
        rw [appendFullCellsScheme_grade_castAdd] at ht
        change Fin.append T _ (Fin.castAdd _ d) = _
        rw [Fin.append_left, baseIndex_castAdd]
        change (if B.S.toCellScheme.grade d ≤ k then R d else ⊥) = _
        rw [ite_eq_left (ht.trans_le hk)]
        exact (posTable_rankVector hv1 d).symm
      | right j => exact Fin.append_right _ _ j
  have e : (fun t : (B.ladderBase H).toCellScheme.below ((univ : Finset (Fin n)), k) ↦
      B.stateExtOf R a t) =
      fun t : (B.ladderBase H).toCellScheme.below ((univ : Finset (Fin n)), k) ↦ v t := by
    funext t
    obtain ⟨t, htk⟩ := t
    induction t using Fin.addCases with
    | left d =>
      have hd : B.S.toCellScheme.grade d ≤ k := by
        have := htk.2
        change (B.S.appendFullCellsScheme 1 _).grade (Fin.castAdd _ d) ≤ k at this
        rwa [appendFullCellsScheme_grade_castAdd] at this
      change Fin.append R _ (Fin.castAdd _ d) = Fin.append T _ (Fin.castAdd _ d)
      rw [Fin.append_left, Fin.append_left, hT]
      beta_reduce
      rw [ite_eq_left hd]
    | right j =>
      change Fin.append R _ (Fin.natAdd _ j) = Fin.append T _ (Fin.natAdd _ j)
      rw [Fin.append_right, Fin.append_right]
  rw [e]
  exact hlaw.isLawfulBelow _

end Scheme.LadderBaseData

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReplicatedLevelRecovery
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.UpperDecoderAt
-- import VaughtConjecture.MainTheorem.ReplicatedGradeRankMember

/-!
# Recovery of the ladder base through the upper decoder

Roadmap, Layer 3 ((R3) and (R4), the levels of the replicated carrier re-rendered per grade).

A level of grade `k` renders a state `P` through the upper decoder of `P` applied to the row
labelling of its orbit code `orbitCode k P`.  On the ladder base (the cells of the attachment and
the ladder points) the row labelling of a code is its extension with a rank member
(`Scheme.LadderBaseData.stateExtOf`).  **Decoding the ladder base of the code gives the ladder base
of the state** (`Scheme.LadderBaseData.upperDecoderAt_stateExtOf_orbitCode`), ranks included:

* the orbit map is injective and order-reflecting on the values of the state
  (`Label.orbitCode_eq_iff`, `Label.orbitCode_le_iff`), so the code has the value ranks of the state
  (`Label.valueRank_orbitCode`, `Label.rankVector_orbitCode`) and its value table is the orbit map
  of the value table of the state (`Label.valueTable_orbitCode`);
* the rank member read from the grade one of the code is that of the state
  (`Scheme.LadderBaseData.ofLawfulBelowOne_orbitCode`);
* the upper decoder reads the positive table of the code as the positive table of the state, for a
  state with values self-visible at `1` and some value other than `⊥`
  (`Label.upperDecoderAt_posTable_orbitCode`).  For the bottom state the ladder value `1` is read as
  the gap value `ω * B + K` (no cell has a positive code), so a positive value is assumed.

## References

The growth construction is that of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset
open scoped Ordinal

namespace Label

variable {ι : Type*} [Fintype ι] {k : ℕ} {w : ι → Label.{u}}

/-- **The orbit code is injective on the values**: two cells have the same code exactly when they
have the same value. -/
theorem orbitCode_eq_iff {d e : ι} : orbitCode k w d = orbitCode k w e ↔ w d = w e := by
  refine ⟨fun hc ↦ ?_, fun h ↦ by rw [orbitCode_apply, orbitCode_apply, h]⟩
  by_cases hd : w d = ⊥
  · rw [hd]; exact (orbitCode_eq_bot_iff.mp (hc.symm.trans (orbitCode_eq_bot_iff.mpr hd))).symm
  have he : w e ≠ ⊥ := fun h0 ↦
    hd (orbitCode_eq_bot_iff.mp (hc.trans (orbitCode_eq_bot_iff.mpr h0)))
  have hkey : visibilityReplace k k (w d) = visibilityReplace k k (w e) := le_antisymm
    ((visibilityReplace_orbitCode_le_iff he hd).mp (by rw [hc]))
    ((visibilityReplace_orbitCode_le_iff hd he).mp (by rw [hc]))
  by_cases hok : IsOrbitKey k w (w d)
  · have hok' : IsOrbitKey k w (w e) := (isOrbitKey_congr hkey).mp hok
    rw [orbitCode_apply, orbitCode_apply, orbitMap_of_isOrbitKey hok, orbitMap_of_isOrbitKey hok',
      codeBlock_congr hkey] at hc
    have h1 := congrArg (moveToBlock (w d)) hc
    rwa [moveToBlock_moveToBlock, moveToBlock_moveToBlock, moveToBlock_eq_self rfl,
      moveToBlock_eq_self hkey] at h1
  · have hok' : ¬ IsOrbitKey k w (w e) := fun h ↦ hok ((isOrbitKey_congr hkey).mpr h)
    have hvd : IsSelfVisible k (w d) := by_contra fun hn ↦ hok ⟨d, rfl, hn⟩
    have hve : IsSelfVisible k (w e) := by_contra fun hn ↦ hok' ⟨e, rfl, hn⟩
    exact hvd.symm.trans (hkey.trans hve)

/-- **The orbit code reflects the order of the values.** -/
theorem orbitCode_le_iff {d e : ι} : orbitCode k w d ≤ orbitCode k w e ↔ w d ≤ w e := by
  refine ⟨fun h ↦ ?_, fun h ↦ monotone_orbitMap k w h⟩
  by_contra hlt
  have h' := monotone_orbitMap k w (not_le.mp hlt).le
  have heq : orbitCode k w d = orbitCode k w e := le_antisymm h h'
  exact hlt (orbitCode_eq_iff.mp heq).le

/-- **The orbit code keeps the value ranks.** -/
theorem valueRank_orbitCode (d : ι) :
    valueRank (orbitCode k w) (orbitCode k w d) = valueRank w (w d) := by
  classical
  unfold valueRank
  symm
  refine Finset.card_bij (fun y _ ↦ orbitMap k w y) (fun y hy ↦ ?_) (fun y hy y' hy' h ↦ ?_)
    fun z hz ↦ ?_
  · simp only [mem_filter, mem_image, mem_univ, true_and] at hy ⊢
    obtain ⟨⟨e, rfl⟩, h0, hle⟩ := hy
    exact ⟨⟨e, rfl⟩, fun h ↦ h0 (orbitMap_eq_bot_iff.mp h), monotone_orbitMap k w hle⟩
  · simp only [mem_filter, mem_image, mem_univ, true_and] at hy hy'
    obtain ⟨⟨e, rfl⟩, -⟩ := hy
    obtain ⟨⟨e', rfl⟩, -⟩ := hy'
    exact orbitCode_eq_iff.mp h
  · simp only [mem_filter, mem_image, mem_univ, true_and] at hz
    obtain ⟨⟨e, rfl⟩, h0, hle⟩ := hz
    refine ⟨w e, ?_, rfl⟩
    simp only [mem_filter, mem_image, mem_univ, true_and]
    exact ⟨⟨e, rfl⟩, fun h ↦ h0 (orbitCode_eq_bot_iff.mpr h), orbitCode_le_iff.mp hle⟩

/-- **The orbit code keeps the rank vector.** -/
theorem rankVector_orbitCode (d : ι) : rankVector (orbitCode k w) d = rankVector w d :=
  valueRank_orbitCode d

/-- **The value table of the code is the orbit map of the value table of the state.** -/
theorem valueTable_orbitCode (i : ℕ) :
    valueTable (orbitCode k w) i = orbitMap k w (valueTable w i) := by
  classical
  unfold valueTable
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ (monotone_orbitMap k w) orbitMap_bot]
  refine Finset.sup_congr (Finset.filter_congr fun e _ ↦ ?_) fun _ _ ↦ rfl
  rw [valueRank_orbitCode]

/-- A value of a state self-visible at `1` has its code self-visible at `1`, for `1 ≤ k`. -/
theorem isSelfVisible_one_orbitCode (hk : 1 ≤ k) {d : ι} (hd : IsSelfVisible 1 (w d)) :
    IsSelfVisible 1 (orbitCode k w d) :=
  (isWitness_orbitMap k w).isSelfVisible_apply hd (by rw [stepSuppressor_of_le hk]; exact le_top)

/-- **The upper decoder reads the positive table of the code as the positive table of the state**,
at a grade `k ≥ 2`, for a state with values self-visible at `1` and some value other than `⊥`. -/
theorem upperDecoderAt_posTable_orbitCode (hk : 2 ≤ k) {K B : ℕ}
    (hv1 : ∀ d, IsSelfVisible 1 (w d)) (hpos : ∃ d, w d ≠ ⊥) (i : ℕ) :
    upperDecoderAt k K B w (posTable (orbitCode k w) i) = posTable w i := by
  classical
  unfold posTable
  by_cases hi : i = 0
  · simp only [hi, ite_true, upperDecoderAt_bot]
  simp only [hi, ite_false]
  rw [valueTable_orbitCode]
  -- the value table at a positive rank is a positive value of the state
  obtain ⟨d₀, hd₀⟩ := hpos
  have hV : 1 ≤ #((univ.image w).filter (· ≠ ⊥)) :=
    card_pos.mpr ⟨w d₀, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), hd₀⟩⟩
  obtain ⟨e₁, he₁0, he₁⟩ := exists_valueRank_eq (Z := w) Nat.one_pos hV
  have hmem : e₁ ∈ univ.filter fun e ↦ valueRank w (w e) ≤ i :=
    mem_filter.mpr ⟨mem_univ _, by omega⟩
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup _ ⟨e₁, hmem⟩ w
  have hve : valueTable w i = w e := he
  have hle1 : w e₁ ≤ w e := by rw [← hve]; exact Finset.le_sup (f := w) hmem
  have he0 : w e ≠ ⊥ := fun h0 ↦ he₁0 (le_bot_iff.mp (h0 ▸ hle1))
  have h1 : (1 : Label.{u}) ≤ w e := one_le_of_isSelfVisible (hv1 e) he0
  have h1' : (1 : Label.{u}) ≤ orbitCode k w e :=
    one_le_of_isSelfVisible (isSelfVisible_one_orbitCode (by omega) (hv1 e))
      (fun h ↦ he0 (orbitCode_eq_bot_iff.mp h))
  rw [hve, max_eq_left h1, ← orbitCode_apply, max_eq_left h1']
  exact upperDecoderAt_orbitCode e

end Label

namespace Scheme.LadderBaseData

open Label

variable {n : ℕ} {B : LadderBaseData.{u} n} {H : ℕ}

/-- **The rank member of the code is the rank member of the state**: the rank member read from
the grade one depends only on the rank vector, which the orbit code keeps. -/
theorem ofLawfulBelowOne_orbitCode (hcard : B.S.card ≤ H) {k : ℕ} {R : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ R d)
    (hC : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ orbitCode k R d) :
    RankMember.ofLawfulBelowOne B.wf hcard hC = RankMember.ofLawfulBelowOne B.wf hcard hR :=
  Subtype.ext (funext fun d ↦ Fin.ext (Label.rankVector_orbitCode d))

/-- **Decoding the ladder base of the code gives the ladder base of the state**: for a rank
member `a`, at a grade `k ≥ 2`, a state with values self-visible at `1` and some value other than
`⊥`, the upper decoder of the state reads the extension of its orbit code as the extension of the
state, on the cells of the attachment (the code read literally) and on the ladder (the positive
tables, `Label.upperDecoderAt_posTable_orbitCode`). -/
theorem upperDecoderAt_stateExtOf_orbitCode {k K B' : ℕ} (hk : 2 ≤ k)
    {R : Fin B.S.card → Label.{u}} (hv1 : ∀ d, IsSelfVisible 1 (R d)) (hpos : ∃ d, R d ≠ ⊥)
    (a : RankMember B.S H) (t : Fin (B.ladderBase H).card) :
    upperDecoderAt k K B' R (B.stateExtOf (orbitCode k R) a t) = B.stateExtOf R a t := by
  induction t using Fin.addCases with
  | left d =>
    change upperDecoderAt k K B' R (Fin.append _ _ (Fin.castAdd _ d)) = Fin.append _ _ _
    rw [Fin.append_left, Fin.append_left]
    exact upperDecoderAt_orbitCode d
  | right j =>
    change upperDecoderAt k K B' R (Fin.append _ _ (Fin.natAdd _ j)) = Fin.append _ _ _
    rw [Fin.append_right, Fin.append_right]
    exact Label.upperDecoderAt_posTable_orbitCode hk hv1 hpos _

/-- **The ladder base, ranks included, is recovered from the code**: with the rank members read
from the grade one, the upper decoder of the state reads the extension of its code as the
extension of the state. -/
theorem upperDecoderAt_stateExtOf_orbitCode_ofLawfulBelowOne (hcard : B.S.card ≤ H) {k K B' : ℕ}
    (hk : 2 ≤ k) {R : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ R d)
    (hC : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ orbitCode k R d)
    (hv1 : ∀ d, IsSelfVisible 1 (R d)) (hpos : ∃ d, R d ≠ ⊥) (t : Fin (B.ladderBase H).card) :
    upperDecoderAt k K B' R
        (B.stateExtOf (orbitCode k R) (RankMember.ofLawfulBelowOne B.wf hcard hC) t) =
      B.stateExtOf R (RankMember.ofLawfulBelowOne B.wf hcard hR) t := by
  rw [ofLawfulBelowOne_orbitCode hcard hR hC]
  exact upperDecoderAt_stateExtOf_orbitCode hk hv1 hpos _ t

end Scheme.LadderBaseData

end VaughtConjecture

end

-- VaughtConjecture.Extension.HeightSetTie
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.BaseLadderTower

/-!
# Agreement heights stopping at a value of the catalogue

Roadmap, Layer 3 ((R3) and (R4), the agreement heights of the ladder tower).

The agreement heights of the ladder tower over the attachment range over the height set
(`Scheme.heightSet Γ B' k`: the grid at `k` and the values of `Γ` self-visible at `k`).  With the
grid alone two writings agreeing capped at a value `y` of finite part above `k` are separated only
at a grid point below `y`, so a cell whose state breaks a tie of the ambient above the grid points
has its writing value below `y` (the obstruction of an ambient tied inside a block).  With `y` a
height the tie is broken (`Scheme.LadderBaseData.exists_cell_le_v_of_capAgree`).

* **Ranks and tables capped at `y`** (`Label.rankAgree_of_min_eq`, `Label.min_valueTable_eq`,
  `Label.min_posTable_eq`): two labellings agreeing capped at `y ≠ ⊥` agree in rank below
  `lowCount + 1` (one more than the number of their positive values below `y`), their value tables
  agree capped at `y` at every index, and their positive tables agree capped at `y` at indices
  agreeing up to `lowCount + 1`.
* **Agreement heights capped at a height** (`Label.min_agreementHeight_eq_of_mem`): for `y` a
  height, two labellings agreeing capped at `y` have agreement heights with a third agreeing
  capped at `y`.
* **Writings capped at `y`, cell class by cell class**: the cells of the attachment
  (`Scheme.LadderBaseData.min_stateExt_castAdd_eq`) and the ladder cells
  (`Scheme.LadderBaseData.min_stateExt_natAdd_eq`) are generic in `y`; the old cells of a layer
  are carried, and the cells of a new layer need `y` as a height of the layer
  (`Scheme.min_layerRow_eq`).  So two states agreeing capped at `y ≠ ⊥` have writings agreeing
  capped at `y` at every height `K` at whose layers `y` is a height
  (`Scheme.LadderBaseData.min_v_eq_of_mem_heightSet`), in particular for `y ∈ Γ` self-visible at
  `K + 1` (`Scheme.LadderBaseData.min_v_eq_of_capAgree`).
* **The cell above the tie** (`Scheme.exists_layerTower_cell_of_mem_v`,
  `Scheme.LadderBaseData.exists_cell_le_v_of_capAgree`): the cell of a state `R` of the catalogue
  at `k + 2` carries the writing of every `R'` agreeing with `R` capped at `y` (self-visible at
  `k + 2`) at a value at least `y`; it reads `R` on the base, so it separates whatever `R`
  separates.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Label

variable {ι : Type*} [Fintype ι] {Z Z' : ι → Label.{u}} {y : Label.{u}}

/-- The number of positive values of `Z` below `y`. -/
noncomputable def lowCount (Z : ι → Label.{u}) (y : Label.{u}) : ℕ :=
  #((univ.image Z).filter fun w ↦ w ≠ ⊥ ∧ w < y)

omit [Fintype ι] in
theorem eq_of_capAgree_of_lt (hag : ∀ d, min (Z' d) y = min (Z d) y) {d : ι} (h : Z d < y) :
    Z' d = Z d := by
  have e := hag d
  rw [min_eq_left h.le] at e
  rcases le_total (Z' d) y with hle | hle
  · rwa [min_eq_left hle] at e
  · rw [min_eq_right hle] at e; exact absurd e h.ne'

omit [Fintype ι] in
theorem lt_iff_of_capAgree (hag : ∀ d, min (Z' d) y = min (Z d) y) (d : ι) :
    Z' d < y ↔ Z d < y :=
  ⟨fun h ↦ eq_of_capAgree_of_lt (fun d ↦ (hag d).symm) h ▸ h,
    fun h ↦ (eq_of_capAgree_of_lt hag h).symm ▸ h⟩

/-- The positive values below `y` of two labellings agreeing capped at `y` are the same. -/
theorem filter_image_eq (hag : ∀ d, min (Z' d) y = min (Z d) y) {v : Label.{u}}
    (hv : v < y) :
    (univ.image Z').filter (fun w ↦ w ≠ ⊥ ∧ w ≤ v) =
      (univ.image Z).filter fun w ↦ w ≠ ⊥ ∧ w ≤ v := by
  ext w
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, rfl⟩, h0, hw⟩
    have he := eq_of_capAgree_of_lt (fun d ↦ (hag d).symm) (hw.trans_lt hv)
    exact ⟨⟨e, he⟩, h0, hw⟩
  · rintro ⟨⟨e, rfl⟩, h0, hw⟩
    exact ⟨⟨e, eq_of_capAgree_of_lt hag (hw.trans_lt hv)⟩, h0, hw⟩

theorem lowCount_eq (hag : ∀ d, min (Z' d) y = min (Z d) y) : lowCount Z' y = lowCount Z y := by
  unfold lowCount
  congr 1
  ext w
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, rfl⟩, h0, hw⟩
    exact ⟨⟨e, eq_of_capAgree_of_lt (fun d ↦ (hag d).symm) hw⟩, h0, hw⟩
  · rintro ⟨⟨e, rfl⟩, h0, hw⟩
    exact ⟨⟨e, (eq_of_capAgree_of_lt hag hw)⟩, h0, hw⟩

/-- A cell below `y` has the same rank in two labellings agreeing capped at `y`. -/
theorem rankVector_eq_of_lt (hag : ∀ d, min (Z' d) y = min (Z d) y) {d : ι} (h : Z d < y) :
    rankVector Z' d = rankVector Z d := by
  unfold rankVector valueRank
  rw [eq_of_capAgree_of_lt hag h, filter_image_eq hag h]

/-- A cell of value at least `y ≠ ⊥` has rank above the number of positive values below `y`. -/
theorem lowCount_lt_rankVector (hy0 : y ≠ ⊥) {d : ι} (h : y ≤ Z d) :
    lowCount Z y < rankVector Z d := by
  classical
  unfold lowCount rankVector valueRank
  refine card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨hwZ, h0, hwy⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwZ, h0, hwy.le.trans h⟩
  · have := hsub (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ d),
      fun h0 ↦ hy0 (le_bot_iff.mp (h0 ▸ h)), le_rfl⟩)
    exact absurd (mem_filter.mp this).2.2 (not_lt.mpr h)

/-- A cell below `y` has rank at most the number of positive values below `y`. -/
theorem rankVector_le_lowCount {d : ι} (h : Z d < y) : rankVector Z d ≤ lowCount Z y := by
  classical
  unfold lowCount rankVector valueRank
  exact card_le_card fun w hw ↦ by
    obtain ⟨hwZ, h0, hwd⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwZ, h0, hwd.trans_lt h⟩

/-- A cell of least value at least `y ≠ ⊥` has rank exactly one more than the number of positive
values below `y`. -/
theorem rankVector_eq_of_min (hy0 : y ≠ ⊥) {d : ι} (h : y ≤ Z d)
    (hmin : ∀ e, y ≤ Z e → Z d ≤ Z e) : rankVector Z d = lowCount Z y + 1 := by
  classical
  refine le_antisymm ?_ (lowCount_lt_rankVector hy0 h)
  unfold lowCount rankVector valueRank
  refine (card_le_card (show _ ⊆ insert (Z d) ((univ.image Z).filter fun w ↦ w ≠ ⊥ ∧ w < y)
    from fun w hw ↦ ?_)).trans (card_insert_le _ _)
  obtain ⟨hwZ, h0, hwd⟩ := mem_filter.mp hw
  obtain ⟨e, -, rfl⟩ := mem_image.mp hwZ
  rcases lt_or_ge (Z e) y with he | he
  · exact mem_insert_of_mem (mem_filter.mpr ⟨hwZ, h0, he⟩)
  · rw [le_antisymm hwd (hmin e he)]; exact mem_insert_self _ _

/-- **Two labellings agreeing capped at `y ≠ ⊥` agree in rank below one more than the number of
their positive values below `y`.** -/
theorem rankAgree_of_min_eq (hag : ∀ d, min (Z' d) y = min (Z d) y) (hy0 : y ≠ ⊥) :
    RankAgree (rankVector Z') (rankVector Z) (lowCount Z y + 1) := by
  intro d
  rcases lt_or_ge (Z d) y with h | h
  · rw [rankVector_eq_of_lt hag h]
  · have h' : y ≤ Z' d :=
      not_lt.mp fun h' ↦ absurd ((lt_iff_of_capAgree hag d).mp h') (not_lt.mpr h)
    have e1 := lowCount_lt_rankVector hy0 h'
    rw [lowCount_eq hag] at e1
    rw [min_eq_right e1, min_eq_right (lowCount_lt_rankVector hy0 h)]

/-- **Above the rank `lowCount + 1` the value table capped at `y` is constant.** -/
theorem min_valueTable_eq_of_le (hy0 : y ≠ ⊥) {i : ℕ} (hi : lowCount Z y + 1 ≤ i) :
    min (valueTable Z i) y = min (valueTable Z (lowCount Z y + 1)) y := by
  classical
  by_cases hhigh : ∃ e, y ≤ Z e
  · -- a least value at least `y` has rank `lowCount + 1`
    obtain ⟨e, he, hmin⟩ := (univ.filter fun e ↦ y ≤ Z e).exists_min_image Z
      (let ⟨e, he⟩ := hhigh; ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
    have he' := (mem_filter.mp he).2
    have hre := rankVector_eq_of_min hy0 he' fun e' h' ↦ hmin e' (mem_filter.mpr ⟨mem_univ _, h'⟩)
    have hy (j : ℕ) (hj : lowCount Z y + 1 ≤ j) : y ≤ valueTable Z j :=
      he'.trans (Finset.le_sup (f := Z) (mem_filter.mpr ⟨mem_univ _, by
        change rankVector Z e ≤ j; omega⟩))
    rw [min_eq_right (hy i hi), min_eq_right (hy _ le_rfl)]
  · push Not at hhigh
    have hall (j : ℕ) (hj : lowCount Z y ≤ j) :
        valueTable Z j = univ.sup Z := by
      unfold valueTable
      congr 1
      exact filter_true_of_mem fun e _ ↦ (rankVector_le_lowCount (hhigh e)).trans hj
    rw [hall i (by omega), hall _ (by omega)]

/-- The positive table capped at `y ≥ 1` is that of the value table. -/
theorem min_posTable_eq_max (hy1 : (1 : Label.{u}) ≤ y) (i : ℕ) (hi : i ≠ 0) :
    min (posTable Z i) y = max (min (valueTable Z i) y) 1 := by
  unfold posTable
  rw [ite_eq_right hi]
  rcases le_total (valueTable Z i) y with h | h
  · rw [min_eq_left h, min_eq_left (max_le h hy1)]
  · rw [min_eq_right h, min_eq_right (le_max_of_le_left h), max_eq_left hy1]

/-- A least value at least `y ≠ ⊥`, if any, lies in the value table from the index
`lowCount + 1` on. -/
theorem le_valueTable_of_high (hy0 : y ≠ ⊥) {e : ι} (he : y ≤ Z e) {i : ℕ}
    (hi : lowCount Z y + 1 ≤ i) : y ≤ valueTable Z i := by
  classical
  obtain ⟨e', he', hmin⟩ := (univ.filter fun e ↦ y ≤ Z e).exists_min_image Z
    ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have he'' := (mem_filter.mp he').2
  have hre := rankVector_eq_of_min hy0 he'' fun e₁ h₁ ↦ hmin e₁ (mem_filter.mpr ⟨mem_univ _, h₁⟩)
  exact he''.trans (Finset.le_sup (f := Z) (mem_filter.mpr ⟨mem_univ _, by
    change rankVector Z e' ≤ i; omega⟩))

/-- One half of the agreement of the value tables capped at `y`. -/
theorem min_valueTable_le (hag : ∀ d, min (Z' d) y = min (Z d) y) (hy0 : y ≠ ⊥) (i : ℕ) :
    min (valueTable Z' i) y ≤ min (valueTable Z i) y := by
  classical
  by_cases hY : y ≤ valueTable Z i
  · rw [min_eq_right hY]; exact min_le_right _ _
  refine min_le_min_right _ ?_
  unfold valueTable
  refine Finset.sup_le fun e he ↦ ?_
  have hei := (mem_filter.mp he).2
  rcases lt_or_ge (Z e) y with h | h
  · rw [eq_of_capAgree_of_lt hag h]
    refine Finset.le_sup (f := Z) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    change rankVector Z e ≤ i
    rw [← rankVector_eq_of_lt hag h]; exact hei
  · have h' : y ≤ Z' e :=
      not_lt.mp fun h' ↦ absurd ((lt_iff_of_capAgree hag e).mp h') (not_lt.mpr h)
    have hlt := lowCount_lt_rankVector hy0 h'
    rw [lowCount_eq hag] at hlt
    exact absurd (le_valueTable_of_high hy0 h (i := i)
      (by change rankVector Z' e ≤ i at hei; omega)) hY

/-- **The value tables of two labellings agreeing capped at `y ≠ ⊥` agree capped at `y`.** -/
theorem min_valueTable_eq (hag : ∀ d, min (Z' d) y = min (Z d) y) (hy0 : y ≠ ⊥) (i : ℕ) :
    min (valueTable Z' i) y = min (valueTable Z i) y :=
  le_antisymm (min_valueTable_le hag hy0 i) (min_valueTable_le (fun d ↦ (hag d).symm) hy0 i)

/-- The positive table capped at `y` depends on the index only up to `lowCount + 1`. -/
theorem min_posTable_eq_min_index (hy0 : y ≠ ⊥) (hy1 : (1 : Label.{u}) ≤ y) (i : ℕ) :
    min (posTable Z i) y = min (posTable Z (min i (lowCount Z y + 1))) y := by
  rcases le_total i (lowCount Z y + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, min_posTable_eq_max hy1 _ (by omega),
      min_posTable_eq_max hy1 _ (by omega), min_valueTable_eq_of_le hy0 h]

/-- **The positive tables of two labellings agreeing capped at `y ≥ 1` agree capped at `y`** at
indices agreeing capped at `lowCount + 1`. -/
theorem min_posTable_eq (hag : ∀ d, min (Z' d) y = min (Z d) y) (hy1 : (1 : Label.{u}) ≤ y)
    {i i' : ℕ} (hii : min i' (lowCount Z y + 1) = min i (lowCount Z y + 1)) :
    min (posTable Z' i') y = min (posTable Z i) y := by
  have hy0 : y ≠ ⊥ := fun h ↦ by rw [h] at hy1; exact absurd hy1 (by simp)
  rw [min_posTable_eq_min_index hy0 hy1 i', min_posTable_eq_min_index hy0 hy1 i, lowCount_eq hag,
    hii]
  set j := min i (lowCount Z y + 1)
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · rw [h0, posTable_zero, posTable_zero]
  · rw [min_posTable_eq_max hy1 _ hpos.ne', min_posTable_eq_max hy1 _ hpos.ne',
      min_valueTable_eq hag hy0]

omit [Fintype ι] in
/-- Agreement capped at `x ≤ y` transfers along an agreement capped at `y`. -/
theorem capAgree_trans {a a' e : ι → Label.{u}} {x : Label.{u}}
    (hag : ∀ d, min (a' d) y = min (a d) y) (hxy : x ≤ y) (h : ∀ d, min (a' d) x = min (e d) x) :
    ∀ d, min (a d) x = min (e d) x := fun d ↦ by
  have e1 : min (a d) x = min (min (a d) y) x := by rw [min_assoc, min_eq_right hxy]
  have e2 : min (a' d) x = min (min (a' d) y) x := by rw [min_assoc, min_eq_right hxy]
  rw [e1, ← hag, ← e2, h]

/-- **Agreement heights capped at a height `y` of `G`**: two labellings agreeing capped at `y`
have agreement heights with any third labelling agreeing capped at `y`. -/
theorem min_agreementHeight_eq_of_mem {G : Finset Label.{u}} (hG0 : ⊥ ∈ G) (hyG : y ∈ G)
    {a a' : ι → Label.{u}} (hag : ∀ d, min (a' d) y = min (a d) y) (e : ι → Label.{u}) :
    min (agreementHeight G a' e) y = min (agreementHeight G a e) y := by
  have hag' : ∀ d, min (a d) y = min (a' d) y := fun d ↦ (hag d).symm
  obtain ⟨-, h'⟩ := agreementHeight_spec hG0 a' e
  obtain ⟨-, h⟩ := agreementHeight_spec hG0 a e
  -- a height at least `y` on one side gives `y` on the other
  have up {b b' : ι → Label.{u}} (hbb : ∀ d, min (b' d) y = min (b d) y)
      (hb' : ∀ d, min (b' d) (agreementHeight G b' e) = min (e d) (agreementHeight G b' e))
      (hy : y ≤ agreementHeight G b' e) : y ≤ agreementHeight G b e :=
    le_agreementHeight hyG (capAgree_trans hbb le_rfl fun d ↦ by
      have := congrArg (min · y) (hb' d)
      simp only [min_assoc, min_eq_right hy] at this
      exact this)
  rcases le_or_gt y (agreementHeight G a' e) with h1 | h1
  · rw [min_eq_right h1, min_eq_right (up hag h' h1)]
  rcases le_or_gt y (agreementHeight G a e) with h2 | h2
  · exact absurd (up hag' h h2) (not_le.mpr h1)
  rw [min_eq_left h1.le, min_eq_left h2.le]
  exact le_antisymm (le_agreementHeight (agreementHeight_spec hG0 a' e).1
      (capAgree_trans hag h1.le h'))
    (le_agreementHeight (agreementHeight_spec hG0 a e).1 (capAgree_trans hag' h2.le h))

end Label

namespace Scheme

variable {n : ℕ} {σ : Type*} {B : LayerTower.{u} n σ 0} {C : ℕ → Finset σ}
  {G : ℕ → Finset Label.{u}}

/-- **The cell of a state and the writings there**: for a state `R` of `C (k + 2)`, at every
height `K ≥ k + 1` some cell at `(univ, k + 2)` reads the writing of `R` on the base, and every
state is written there as the agreement height of its writing with that of `R` at the height
`k`. -/
theorem exists_layerTower_cell_of_mem_v (k : ℕ) {R : σ} (hR : R ∈ C (k + 2)) :
    ∀ K, k + 1 ≤ K → ∃ u : Fin (layerTower B C G K).S.card,
      (layerTower B C G K).S.toCellScheme.gradedIndex u = ((univ : Finset (Fin n)), k + 2) ∧
      (∀ t : Fin B.S.card, B.S.toCellScheme.grade t ≤ k + 2 →
        (layerTower B C G K).S.rowAt u (layerTowerEmb K t) = B.v R t) ∧
      ∀ R' : σ, (layerTower B C G K).v R' u =
        agreementHeight (G (k + 2)) ((layerTower B C G k).v R') ((layerTower B C G k).v R) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    set T := layerTower B C G k with hT
    classical
    obtain ⟨i, hi⟩ := exists_layerEntry_eq (C := T.entries (C (k + 2)))
      (mem_image_of_mem T.v hR)
    refine ⟨Fin.natAdd _ i, ?_, fun t ht ↦ ?_, fun R' ↦ ?_⟩
    · change (T.S.appendFullCellsScheme (k + 2) _).gradedIndex (Fin.natAdd _ i) = _
      rw [appendFullCellsScheme_gradedIndex_natAdd]
    · have hgt : T.S.toCellScheme.grade (layerTowerEmb k t) ≤ k + 2 := by
        have := congrArg Prod.snd (gradedIndex_layerTowerEmb (B := B) (C := C) (G := G) t k)
        change T.S.toCellScheme.grade (layerTowerEmb k t) = B.S.toCellScheme.grade t at this
        omega
      change (T.S.catalogueLayer (k + 2) (fun d ↦ d) (G (k + 2)) (T.entries (C (k + 2)))
        T.not_le).rowAt (Fin.natAdd _ i) (Fin.castAdd _ (layerTowerEmb k t)) = _
      rw [rowAt_catalogueLayer_castAdd i hgt, hi]
      exact layerTower_v_emb R t k
    · change layerRow T.S (fun d ↦ d) (G (k + 2)) (T.entries (C (k + 2))) (T.v R')
        (Fin.natAdd _ i) = _
      rw [layerRow_natAdd, hi]
  | succ K hK ih =>
    set T := layerTower B C G K with hT
    obtain ⟨u, hu, hrow, hv⟩ := ih
    refine ⟨Fin.castAdd _ u, ?_, fun t ht ↦ ?_, fun R' ↦ ?_⟩
    · change (T.S.appendFullCellsScheme (K + 2) _).gradedIndex (Fin.castAdd _ u) = _
      rw [appendFullCellsScheme_gradedIndex_castAdd]
      exact hu
    · change (T.S.catalogueLayer (K + 2) (fun d ↦ d) (G (K + 2)) (T.entries (C (K + 2)))
        T.not_le).rowAt (Fin.castAdd _ u) (Fin.castAdd _ (layerTowerEmb K t)) = _
      rw [rowAt_appendFullCells_castAdd]
      exact hrow t ht
    · change layerRow T.S (fun d ↦ d) (G (K + 2)) (T.entries (C (K + 2))) (T.v R')
        (Fin.castAdd _ u) = _
      rw [layerRow_castAdd]
      exact hv R'

/-- **Cell class: the cells of a new layer** (uses the cap `y` as a height of the layer): the
writing there is an agreement height in `G`; writings agreeing capped at `y` on the old cells give
agreement heights agreeing capped at `y` when `y ∈ G` (`Label.min_agreementHeight_eq_of_mem`).
**Cell class: the old cells** (generic): the layer row carries the old writing. -/
theorem min_layerRow_eq {n : ℕ} {S : Scheme.{u} n} {G : Finset Label.{u}}
    {E : Finset (Fin S.card → Label.{u})} (hG0 : ⊥ ∈ G) {y : Label.{u}} (hyG : y ∈ G)
    {w w' : Fin S.card → Label.{u}} (hag : ∀ x, min (w' x) y = min (w x) y)
    (x : Fin (S.card + E.card)) :
    min (layerRow S (fun d ↦ d) G E w' x) y = min (layerRow S (fun d ↦ d) G E w x) y := by
  induction x using Fin.addCases with
  | left x => rw [layerRow_castAdd, layerRow_castAdd]; exact hag x
  | right i =>
    rw [layerRow_natAdd, layerRow_natAdd]
    exact min_agreementHeight_eq_of_mem hG0 hyG hag _

end Scheme

namespace Scheme.LadderBaseData

variable {n : ℕ} {B : LadderBaseData.{u} n} {H : ℕ} {Γ : Finset Label.{u}}
  {A : ℕ → (Fin B.S.card → Label.{u}) → Prop} {B' : ℕ}

/-- **Cell class: the cells of the attachment** (generic in the cap `y`): the extension of a
lawful state is the state there, so two states agreeing capped at `y` have extensions agreeing
capped at `y` at these cells. -/
theorem min_stateExt_castAdd_eq (hcard : B.S.card ≤ H) {y : Label.{u}}
    {R R' : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R) (hR' : B.S.rows.IsLawful R')
    (hag : ∀ d, min (R' d) y = min (R d) y) (d : Fin B.S.card) :
    min (B.stateExt H R' (Fin.castAdd _ d)) y = min (B.stateExt H R (Fin.castAdd _ d)) y := by
  rw [stateExt_castAdd hR' hcard, stateExt_castAdd hR hcard]
  exact hag d

/-- **Cell class: the ladder cells** (generic in the cap `y`, for `y ≠ ⊥` self-visible at `1`):
the indices of the two rank members agree up to `lowCount + 1`, through the cut of the two rank
vectors (`Scheme.baseIndex_agree`, `Label.rankAgree_of_min_eq`), and the positive tables agree
capped at `y` there (`Label.min_posTable_eq`).  No height is used. -/
theorem min_stateExt_natAdd_eq (hcard : B.S.card ≤ H) {y : Label.{u}} (hy0 : y ≠ ⊥)
    (hy1 : IsSelfVisible 1 y) {R R' : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R)
    (hR' : B.S.rows.IsLawful R') (hag : ∀ d, min (R' d) y = min (R d) y)
    (j : Fin (ladderCard B.S (RankMember B.S H) H)) :
    min (B.stateExt H R' (Fin.natAdd _ j)) y = min (B.stateExt H R (Fin.natAdd _ j)) y := by
  rw [stateExt_of_isLawful hR hcard, stateExt_of_isLawful hR' hcard, Fin.append_right,
    Fin.append_right]
  set a := RankMember.ofLawful B.wf hcard hR with ha
  set a' := RankMember.ofLawful B.wf hcard hR' with ha'
  set L := lowCount R y with hL
  have hag' : RankAgree (rankProf B.S H a') (rankProf B.S H a) (L + 1) :=
    rankAgree_of_min_eq hag hy0
  have hcut := baseIndex_agree (H := H) (prof := rankProf B.S H) a' a (Fin.natAdd _ j)
  have hle (b : RankMember B.S H) : baseIndex H (rankProf B.S H) b (Fin.natAdd _ j) ≤ H :=
    baseIndex_le (rankProf_le _ H) b _
  refine min_posTable_eq hag (one_le_of_isSelfVisible hy1 hy0) ?_
  rcases le_or_gt (L + 1) H with hLH | hLH
  · have hc : L + 1 ≤ rankCut H (rankProf B.S H a') (rankProf B.S H a) := le_rankCut hLH hag'
    have e := congrArg (min · (L + 1)) hcut
    simp only [min_assoc, min_eq_right hc] at e
    exact e
  · have hc : H ≤ rankCut H (rankProf B.S H a') (rankProf B.S H a) :=
      le_rankCut le_rfl (hag'.mono hLH.le)
    rw [min_eq_left ((hle a').trans hc), min_eq_left ((hle a).trans hc)] at hcut
    rw [hcut]

/-- **The extensions of two states agreeing capped at `y` agree capped at `y`** on the padded base:
the cells of the attachment (`min_stateExt_castAdd_eq`) and the ladder cells
(`min_stateExt_natAdd_eq`). -/
theorem min_stateExt_eq (hcard : B.S.card ≤ H) {y : Label.{u}} (hy0 : y ≠ ⊥)
    (hy1 : IsSelfVisible 1 y) {R R' : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R)
    (hR' : B.S.rows.IsLawful R') (hag : ∀ d, min (R' d) y = min (R d) y)
    (t : Fin (B.ladderBase H).card) :
    min (B.stateExt H R' t) y = min (B.stateExt H R t) y := by
  induction t using Fin.addCases with
  | left d => exact min_stateExt_castAdd_eq hcard hR hR' hag d
  | right j => exact min_stateExt_natAdd_eq hcard hy0 hy1 hR hR' hag j

/-- **The writings of two states agreeing capped at `y` agree capped at `y`** at every height `K`
at whose layers `y` is a height (`Scheme.heightSet Γ B' (K' + 2)` for `K' < K`): on the padded
base by `min_stateExt_eq` (generic in `y`), and on every layer by `Scheme.min_layerRow_eq` (the
one step using `y` as a height). -/
theorem min_v_eq_of_mem_heightSet (hcard : B.S.card ≤ H) {y : Label.{u}} (hy0 : y ≠ ⊥)
    (hy1 : IsSelfVisible 1 y) {R R' : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R)
    (hR' : B.S.rows.IsLawful R') (hag : ∀ d, min (R' d) y = min (R d) y) :
    ∀ K, (∀ K' < K, y ∈ heightSet Γ B' (K' + 2)) → ∀ x,
      min ((B.ladderTower H Γ A B' K).v R' x) y = min ((B.ladderTower H Γ A B' K).v R x) y
  | 0, _, x => min_stateExt_eq hcard hy0 hy1 hR hR' hag x
  | K + 1, hyH, x => by
    have ih := min_v_eq_of_mem_heightSet hcard hy0 hy1 hR hR' hag K
      fun K' hK' ↦ hyH K' (by omega)
    exact Scheme.min_layerRow_eq (bot_mem_heightSet _ _ _) (hyH K (by omega)) ih x

/-- **The writings of two states agreeing capped at a value `y` of `Γ` agree capped at `y`** at
every height `K` with `y` self-visible at `K + 1`: `y` is then a height of every layer
(`min_v_eq_of_mem_heightSet`). -/
theorem min_v_eq_of_capAgree (hcard : B.S.card ≤ H) {y : Label.{u}} (hyΓ : y ∈ Γ) (hy0 : y ≠ ⊥)
    {R R' : Fin B.S.card → Label.{u}} (hR : B.S.rows.IsLawful R) (hR' : B.S.rows.IsLawful R')
    (hag : ∀ d, min (R' d) y = min (R d) y) (K : ℕ) (hy : IsSelfVisible (K + 1) y) (x) :
    min ((B.ladderTower H Γ A B' K).v R' x) y = min ((B.ladderTower H Γ A B' K).v R x) y :=
  min_v_eq_of_mem_heightSet hcard hy0 (hy.mono (by omega)) hR hR' hag K
    (fun K' hK' ↦ mem_heightSet.mpr (.inr ⟨hyΓ, hy.mono (by omega)⟩)) x

/-- **The tie is broken by the height set** (tower form): for a state `R` of the catalogue at
`k + 2` and a lawful state `R'` agreeing with it capped at a value `y ≠ ⊥` of `Γ` self-visible at
`k + 2`, at every height `K ≥ k + 1` some cell at `(univ, k + 2)` reads `R` on the base and the
ladder, and the writing of `R'` there is at least `y`: `y` is a height at the grade `k + 2`, and
the writings of `R'` and `R` agree capped at `y` below (`min_v_eq_of_capAgree`).  With heights in
the grid alone, `y` (of finite part above `k + 2`) is not a height. -/
theorem exists_cell_le_v_of_capAgree (hcard : B.S.card ≤ H) {k K : ℕ} (hK : k + 1 ≤ K)
    {y : Label.{u}} (hyΓ : y ∈ Γ) (hy0 : y ≠ ⊥) (hyv : IsSelfVisible (k + 2) y)
    {R R' : Fin B.S.card → Label.{u}} (hRC : R ∈ B.towerCat Γ A (k + 2))
    (hR' : B.S.rows.IsLawful R') (hag : ∀ d, min (R' d) y = min (R d) y) :
    ∃ (u : Fin (B.ladderTower H Γ A B' K).S.card) (hR : B.S.rows.IsLawful R),
      (B.ladderTower H Γ A B' K).S.toCellScheme.gradedIndex u =
        ((univ : Finset (Fin n)), k + 2) ∧
      (∀ d : Fin B.S.card, B.S.toCellScheme.grade d ≤ k + 2 →
        (B.ladderTower H Γ A B' K).S.rowAt u (B.towerEmb K (Fin.castAdd _ d)) = R d) ∧
      (∀ p, (B.ladderTower H Γ A B' K).S.rowAt u
          (B.towerEmb K (Fin.natAdd _ (ladderEquiv _ _ H p))) =
        posTable R (baseIndex H (rankProf B.S H)
          (RankMember.ofLawful B.wf hcard hR)
          (Fin.natAdd _ (ladderEquiv _ _ H p)))) ∧
      y ≤ (B.ladderTower H Γ A B' K).v R' u := by
  have hRl := (mem_towerCat.mp hRC).2.1
  obtain ⟨u, hu, hrow, hv⟩ := Scheme.exists_layerTower_cell_of_mem_v (B := B.towerBase H)
    (C := B.towerCat Γ A) (G := fun k ↦ heightSet Γ B' k) k hRC K hK
  refine ⟨u, hRl, hu, fun d hd ↦ ?_, fun p ↦ ?_, ?_⟩
  · have h := hrow (Fin.castAdd _ d) (by
      change (B.S.appendFullCellsScheme 1 _).grade (Fin.castAdd _ d) ≤ k + 2
      rw [appendFullCellsScheme_grade_castAdd]; exact hd)
    exact h.trans (stateExt_castAdd hRl hcard d)
  · have h := hrow (Fin.natAdd _ (ladderEquiv _ _ H p)) (by
      change (B.S.appendFullCellsScheme 1 _).grade (Fin.natAdd _ _) ≤ k + 2
      rw [appendFullCellsScheme_grade_natAdd]; omega)
    exact h.trans
      (stateExt_of_grade_one hRl hcard _ (appendFullCellsScheme_grade_natAdd _ _ _ _))
  · rw [hv R']
    exact le_agreementHeight (mem_heightSet.mpr (.inr ⟨hyΓ, hyv⟩))
      (min_v_eq_of_capAgree hcard hyΓ hy0 hRl hR' hag k (hyv.mono (by omega)))

end Scheme.LadderBaseData

end VaughtConjecture

end

-- VaughtConjecture.Extension.LowerRestriction
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Stage.Legal

/-!
# A scheme restricted to a lower set of its cells

Roadmap, Layer 3 ((R3) and (R4), the attachment under the replicated carrier).

For a scheme `S` and a **lower set** `L` of its cells (every cell below a cell of `L` is in `L`),
the **restriction** (`Scheme.restrictLower S L hL`) has the cells of `L` in their order, with
their scopes, grades and rows, and the ground set and faces of `S`.  The inclusion of the cells is a
lower embedding keeping scopes along which the rows pull back (`Scheme.isLowerEmbedding_lowerEmb`);
well-formedness, coding and consistency pass to the restriction
(`Scheme.isWellFormed_restrictLower`, `Scheme.isCoded_restrictLower`,
`Scheme.isConsistent_restrictLower`).

The intended instance is the **attachment** of a donor to a context: the cells of the amalgam of a
seed whose scope lies in the context face or in the donor face, with the plan of the amalgam; its
mixed faces carry no cell, and receive the copies of the cells of full scope.

## References

Lawful sections and consistency are [Kni26, Definitions 2.5.4 and 2.5.12].
-/

universe u

namespace VaughtConjecture.Scheme

open Finset

variable {n : ℕ} (S : Scheme.{u} n) (L : Finset (Fin S.card))
  (hL : ∀ c ∈ L, ∀ d, S.toCellScheme.gradedIndex d ≤ S.toCellScheme.gradedIndex c → d ∈ L)

/-- The enumeration in increasing order of the cells of `L`. -/
noncomputable def lowerEmb : Fin #L ↪o Fin S.card := L.orderEmbOfFin rfl

include hL in
/-- **The inclusion of a lower set is a lower embedding.** -/
theorem isLowerEmbedding_lowerEmb :
    (S.toCellScheme.reindex (S.lowerEmb L)).IsLowerEmbedding S.toCellScheme (S.lowerEmb L) where
  injective := (S.lowerEmb L).injective
  grade_eq _ := rfl
  le_iff _ _ := Iff.rfl
  mem_range t d hd := by
    have hdL := hL _ (L.orderEmbOfFin_mem rfl t) d hd
    have h := (L.range_orderEmbOfFin rfl).symm ▸ (Finset.mem_coe.mpr hdL)
    exact h

/-- **The restriction of a scheme to a lower set of its cells.** -/
noncomputable def restrictLower : Scheme.{u} n where
  card := #L
  toCellScheme := S.toCellScheme.reindex (S.lowerEmb L)
  rows := S.rows.comap (S.isLowerEmbedding_lowerEmb L hL)

theorem restrictLower_scope (i : Fin (S.restrictLower L hL).card) :
    (S.restrictLower L hL).toCellScheme.scope i = S.toCellScheme.scope (S.lowerEmb L i) := rfl

theorem restrictLower_grade (i : Fin (S.restrictLower L hL).card) :
    (S.restrictLower L hL).toCellScheme.grade i = S.toCellScheme.grade (S.lowerEmb L i) := rfl

theorem restrictLower_faces :
    (S.restrictLower L hL).toCellScheme.faces = S.toCellScheme.faces := rfl

variable {S L hL}

theorem isWellFormed_restrictLower (hS : S.IsWellFormed) :
    (S.restrictLower L hL).IsWellFormed :=
  ⟨hS.ground_eq, hS.isWellFormed.reindex _⟩

theorem isCoded_restrictLower (hS : S.IsCoded) : (S.restrictLower L hL).IsCoded :=
  fun _ _ ↦ hS _ _

theorem isConsistent_restrictLower (hS : S.rows.IsConsistent) :
    (S.restrictLower L hL).rows.IsConsistent :=
  hS.comap (S.isLowerEmbedding_lowerEmb L hL)

/-- A lawful section of `S` restricts to a lawful section of the restriction. -/
theorem isLawful_restrictLower {v : Fin S.card → Label.{u}} (hv : S.rows.IsLawful v) :
    (S.restrictLower L hL).rows.IsLawful (v ∘ S.lowerEmb L) :=
  hv.comap (S.isLowerEmbedding_lowerEmb L hL)

open Finset Label CellScheme

/-- **A labelling lawful below every cell is lawful**: if every cell lies below `X`, lawfulness
below `X` is lawfulness. -/
theorem _root_.VaughtConjecture.CellScheme.Rows.isLawful_of_isLawfulBelow {ι β : Type*}
    {D : CellScheme ι β} {R : D.Rows.{u}} {X : Finset β × ℕ} {w : ι → Label.{u}}
    (hall : ∀ d, d ∈ D.below X) (hw : R.IsLawfulBelow X fun d ↦ w d) : R.IsLawful w := by
  obtain ⟨ho, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hw
  exact ⟨fun d ↦ ho d (hall d), fun s ↦ hl s (hall s), fun s t hst hg ↦ ha s t (hall t) hst hg⟩

/-- **A legal stage type has a cell of full scope at every grade** from `1` to the number of
points. -/
theorem _root_.VaughtConjecture.StageType.exists_gradedIndex_univ_of_isLegal
    {α : Ordinal.{u}} {n : ℕ} {t : StageType.{u} α n} (ht : t.IsLegal) {k : ℕ} (hk : 0 < k)
    (hkn : k ≤ n) :
    ∃ x : Fin t.card, t.toCellScheme.gradedIndex x = ((univ : Finset (Fin n)), k) :=
  ht.isComplete _ ⟨t.isWellFormed.univ_mem_faces, hk, by
    rw [card_univ, Fintype.card_fin]; exact hkn⟩

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.SeedAttachment
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.LadderBase
-- import VaughtConjecture.Extension.LowerRestriction

/-!
# The attachment of a donor to a context, inside a seed

Roadmap, Layer 3 ((R3) and (R4), the base of the replicated carrier).

For a seed `I` and a root `g` of the context inside its first coatom, the **attachment**
(`Seed.attachment I g`) is the restriction of the amalgam to its cells whose scope lies in the
context face or in the donor face (the root followed by the new point): the cells of the context
and the new cells of the donor, with the plan of the amalgam.  Its mixed faces carry no cell; they
receive the copies of the cells of full scope in the replicated carrier.

* It is well formed, coded and consistent, and no cell has full scope
  (`Seed.isWellFormed_attachment`, `Seed.isCoded_attachment`, `Seed.isConsistent_attachment`,
  `Seed.noFullOne_attachment`).
* Its faces along the context and along the donor face are those of the amalgam, literally
  (`Seed.comap_left_attachment`, `Seed.comap_donor_attachment`).

## References

The amalgam is [Kni26, Definition 4.3.1].
-/

universe u

namespace VaughtConjecture

open Finset StageType

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} (I : Seed.{u} α m) (g : Fin n ↪ Fin m)

open Classical in
/-- The cells of the amalgam whose scope lies in the context face or in the donor face. -/
noncomputable def attachmentCells : Finset (Fin I.amalgam.card) :=
  univ.filter fun c ↦
    I.amalgam.toCellScheme.scope c ⊆ univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∨
      I.amalgam.toCellScheme.scope c ⊆ univ.map (extendByLast (g.trans Fin.castSuccEmb))

theorem mem_attachmentCells {c : Fin I.amalgam.card} :
    c ∈ I.attachmentCells g ↔
      I.amalgam.toCellScheme.scope c ⊆ univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∨
        I.amalgam.toCellScheme.scope c ⊆ univ.map (extendByLast (g.trans Fin.castSuccEmb)) := by
  classical
  simp only [attachmentCells, mem_filter, mem_univ, true_and]

theorem attachmentCells_lower (c : Fin I.amalgam.card) (hc : c ∈ I.attachmentCells g)
    (d : Fin I.amalgam.card)
    (hd : I.amalgam.toCellScheme.gradedIndex d ≤ I.amalgam.toCellScheme.gradedIndex c) :
    d ∈ I.attachmentCells g := by
  rw [mem_attachmentCells] at hc ⊢
  exact hc.imp (fun h ↦ hd.1.trans h) fun h ↦ hd.1.trans h

/-- **The attachment**: the amalgam restricted to its cells whose scope lies in the context face
or in the donor face. -/
noncomputable abbrev attachment : Scheme.{u} (m + 2) :=
  I.amalgam.toScheme.restrictLower (I.attachmentCells g) (I.attachmentCells_lower g)

theorem isWellFormed_attachment : (I.attachment g).IsWellFormed :=
  Scheme.isWellFormed_restrictLower I.amalgam.isWellFormed

theorem isCoded_attachment : (I.attachment g).IsCoded :=
  Scheme.isCoded_restrictLower I.amalgam.isCoded

theorem isConsistent_attachment : (I.attachment g).rows.IsConsistent :=
  Scheme.isConsistent_restrictLower I.isConsistent

/-- **No cell of the attachment has full scope.** -/
theorem noFullOne_attachment : (I.attachment g).NoFullOne := fun _ h ↦
  I.scope_ne_univ _ (univ_subset_iff.mp h.1)

/-- The face of the attachment along a proper face whose visible cells are attachment cells is
that of the amalgam. -/
theorem comap_attachment {k : ℕ} (f : Fin k ↪ Fin (m + 2))
    (hf : ∀ c : Fin I.amalgam.card,
      (I.amalgam.toCellScheme.scope c : Set (Fin (m + 2))) ⊆ Set.range f →
        c ∈ I.attachmentCells g) :
    (I.attachment g).comap f = I.amalgam.toScheme.comap f :=
  (Scheme.comap_eq_of_strictMono f (S := I.attachment g) (T := I.amalgam.toScheme)
    (φ := I.amalgam.toScheme.lowerEmb (I.attachmentCells g))
    (I.amalgam.toScheme.lowerEmb (I.attachmentCells g)).strictMono
    (Scheme.isLowerEmbedding_lowerEmb _ _ (I.attachmentCells_lower g)) (fun _ ↦ rfl) rfl rfl rfl
    fun z hz ↦ by
      have hzL := hf z hz
      have h := ((I.attachmentCells g).range_orderEmbOfFin rfl).symm ▸ (mem_coe.mpr hzL)
      exact h).symm

/-- **The context face of the attachment is that of the amalgam.** -/
theorem comap_left_attachment :
    (I.attachment g).comap Fin.castSuccEmb = I.amalgam.toScheme.comap Fin.castSuccEmb :=
  I.comap_attachment g _ fun c hc ↦ (I.mem_attachmentCells g).mpr (.inl fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hc (mem_coe.mpr hx)
    exact mem_map_of_mem _ (mem_univ y))

/-- **The donor face of the attachment is that of the amalgam.** -/
theorem comap_donor_attachment :
    (I.attachment g).comap (extendByLast (g.trans Fin.castSuccEmb)) =
      I.amalgam.toScheme.comap (extendByLast (g.trans Fin.castSuccEmb)) :=
  I.comap_attachment g _ fun c hc ↦ (I.mem_attachmentCells g).mpr (.inr fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hc (mem_coe.mpr hx)
    exact mem_map_of_mem _ (mem_univ y))

/-! ### The attachment as a stage type -/

/-- **The attachment as a stage type**: the labels of the amalgam on its cells. -/
noncomputable def attachmentType : StageType.{u} α (m + 2) where
  toScheme := I.attachment g
  label c := I.amalgam.label (I.amalgam.toScheme.lowerEmb (I.attachmentCells g) c)
  isWellFormed := I.isWellFormed_attachment g
  isCoded := I.isCoded_attachment g
  isLawful := Scheme.isLawful_restrictLower I.amalgam.isLawful
  atStage _ := I.amalgam.atStage _

/-- The faces of the attachment along a proper face whose visible cells are attachment cells are
those of the amalgam, labels included. -/
theorem restrictFace_attachmentType {k : ℕ} (f : Fin k ↪ Fin (m + 2))
    (hf : ∀ c : Fin I.amalgam.card,
      (I.amalgam.toCellScheme.scope c : Set (Fin (m + 2))) ⊆ Set.range f →
        c ∈ I.attachmentCells g) :
    restrictFace f (I.attachmentType g) = restrictFace f I.amalgam :=
  Eq.symm <| StageType.restrictFace_eq_of_strictMono f (s := I.attachmentType g) (t := I.amalgam)
    (φ := I.amalgam.toScheme.lowerEmb (I.attachmentCells g))
    (I.amalgam.toScheme.lowerEmb (I.attachmentCells g)).strictMono
    (Scheme.isLowerEmbedding_lowerEmb _ _ (I.attachmentCells_lower g)) (fun _ ↦ rfl) rfl rfl rfl
    (fun _ ↦ rfl) fun z hz ↦ by
      have hzL := hf z hz
      have h := ((I.attachmentCells g).range_orderEmbOfFin rfl).symm ▸ (mem_coe.mpr hzL)
      exact h

/-- **The context face of the attachment is the first coatom type.** -/
theorem restrictFace_left_attachmentType :
    restrictFace Fin.castSuccEmb (I.attachmentType g) = some I.left :=
  (I.restrictFace_attachmentType g _ fun c hc ↦ (I.mem_attachmentCells g).mpr (.inl fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hc (mem_coe.mpr hx)
    exact mem_map_of_mem _ (mem_univ y))).trans I.restrictFace_left

/-- **The donor face of the attachment is the donor.** -/
theorem restrictFace_donor_attachmentType {d : StageType.{u} α (n + 1)}
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d) :
    restrictFace (extendByLast (g.trans Fin.castSuccEmb)) (I.attachmentType g) = some d :=
  (I.restrictFace_attachmentType g _ fun c hc ↦ (I.mem_attachmentCells g).mpr (.inr fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hc (mem_coe.mpr hx)
    exact mem_map_of_mem _ (mem_univ y))).trans hd

/-- **The attachment is covered by its context and donor faces.** -/
theorem attachment_cover (c : Fin (I.attachmentType g).card) :
    c ∈ (I.attachmentType g).toScheme.visibleCells Fin.castSuccEmb ∨
      c ∈ (I.attachmentType g).toScheme.visibleCells (extendByLast (g.trans Fin.castSuccEmb)) := by
  have hc := (I.mem_attachmentCells g).mp
    ((I.attachmentCells g).orderEmbOfFin_mem rfl c)
  rcases hc with h | h
  · left
    refine Scheme.mem_visibleCells.mpr fun x hx ↦ ?_
    obtain ⟨y, -, rfl⟩ := mem_map.mp (h (mem_coe.mp hx))
    exact ⟨y, rfl⟩
  · right
    refine Scheme.mem_visibleCells.mpr fun x hx ↦ ?_
    obtain ⟨y, -, rfl⟩ := mem_map.mp (h (mem_coe.mp hx))
    exact ⟨y, rfl⟩

end Seed

namespace Seed

open Finset Label CellScheme StageType

variable {m n : ℕ} {g : Fin n ↪ Fin m}

/-- The context face does not lie in the donor face: it contains the point `m`. -/
theorem not_map_castSuccEmb_subset_donor :
    ¬ univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ⊆
      univ.map (extendByLast (g.trans Fin.castSuccEmb)) := by
  intro hsub
  obtain ⟨y, -, hy⟩ := mem_map.mp (hsub (mem_map_of_mem _ (mem_univ (Fin.last m))))
  induction y using Fin.lastCases with
  | last =>
    rw [extendByLast_last] at hy
    exact (Fin.castSucc_lt_last (Fin.last m)).ne' hy
  | cast i =>
    rw [extendByLast_castSucc, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
      Fin.castSuccEmb_apply] at hy
    exact (Fin.castSucc_lt_last (g i)).ne (Fin.castSucc_injective _ hy)

variable (g) in
/-- **For an onto root the donor face is the second coatom** (the points other than `m`). -/
theorem donorFace_eq_coatom_of_surjective (hg : Function.Surjective g) :
    univ.map (extendByLast (g.trans Fin.castSuccEmb)) = univ.erase (Fin.castSucc (Fin.last m)) := by
  rw [← Coatom.univ_map_right, Coatom.right, univ_map_extendByLast, univ_map_extendByLast,
    ← map_map, map_univ_of_surjective hg]

/-- The **context coatom**: the points other than the last. -/
abbrev ctxCoatom (m : ℕ) : Finset (Fin (m + 2)) := univ.erase (Fin.last (m + 1))

theorem ctxCoatom_le (j : ℕ) :
    ((ctxCoatom m, j) : Finset (Fin (m + 2)) × ℕ) ≤ ((univ : Finset (Fin (m + 2))), j) :=
  ⟨erase_subset _ _, le_rfl⟩

/-- The context coatom is the image of the first points. -/
theorem map_castSuccEmb_eq_ctxCoatom :
    univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) = ctxCoatom m :=
  Coatom.univ_map_left

end Seed

namespace StageType

open Finset Label CellScheme
variable {α : Ordinal.{u}} {n : ℕ}

/-- **The root lift of a legal donor at a grade `K`**, with a cap self-visible at `K`. -/
theorem IsLegal.exists_rootLift_le {d : StageType.{u} α (n + 1)} (hd : d.IsLegal) (hn : 0 < n)
    {p : StageType.{u} α n}
    (hdp : VaughtConjecture.StageType.restrictFace Fin.castSuccEmb d = some p)
    {v : Fin d.card → Label.{u}} (hv : d.rows.IsLawful v) {ρ : Fin p.card → Label.{u}}
    (hρ : p.rows.IsLawful ρ) {K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n + 1)
    (hρK : ∀ i, K < p.toCellScheme.grade i → ρ i = ⊥) {γ : Label.{u}} (hγ : IsSelfVisible K γ)
    (hag : ∀ i, p.toCellScheme.grade i ≤ K → min (ρ i) γ = min (v (d.faceCell hdp i)) γ) :
    ∃ v' : Fin d.card → Label.{u}, d.rows.IsLawful v' ∧ (∀ i, v' (d.faceCell hdp i) = ρ i) ∧
      (∀ j, K < d.toCellScheme.grade j → v' j = ⊥) ∧
      ∀ j, d.toCellScheme.grade j ≤ K → min (v' j) γ = min (v j) γ := by
  classical
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff d _).mp hdp
  set K' := min K n with hK'
  set X : Finset (Fin (n + 1)) × ℕ := (univ.map Fin.castSuccEmb, K')
  set Y : Finset (Fin (n + 1)) × ℕ := ((univ : Finset (Fin (n + 1))), K)
  have hXY : X ≤ Y := ⟨subset_univ _, min_le_left _ _⟩
  have hφ := d.toScheme.isLowerEmbedding_comap Fin.castSuccEmb
  have himg : d.toScheme.cellMap Fin.castSuccEmb ''
      (d.toScheme.comap Fin.castSuccEmb).toCellScheme.below
        ((univ : Finset (Fin n)), K') = d.toCellScheme.below X := by
    rw [Scheme.image_cellMap_below]
    rfl
  let r : d.toCellScheme.below X → Label.{u} := fun x ↦ ρ ((hφ.belowEquiv himg).symm x).1
  have hr : d.rows.IsLawfulBelow X r := by
    rw [← CellScheme.Rows.isLawfulBelow_comap_iff hφ himg]
    have h1 : (d.rows.comap hφ).IsLawfulBelow ((univ : Finset (Fin n)), K') fun x ↦ ρ x.1 :=
      hρ.isLawfulBelow _
    convert h1 using 1
    funext x
    simp [r]
  have hsymm (i : Fin (d.comap Fin.castSuccEmb hf).card)
      (hi : i ∈ (d.toScheme.comap Fin.castSuccEmb).toCellScheme.below ((univ : Finset (Fin n)), K'))
      (hm : d.toScheme.cellMap Fin.castSuccEmb i ∈ d.toCellScheme.below X) :
      ((hφ.belowEquiv himg).symm ⟨_, hm⟩).1 = i := by
    have : (hφ.belowEquiv himg) ⟨i, hi⟩ = ⟨_, hm⟩ := Subtype.ext rfl
    rw [← this, Equiv.symm_apply_apply]
  have hmemX (i : Fin (d.comap Fin.castSuccEmb hf).card)
      (hi : i ∈ (d.toScheme.comap Fin.castSuccEmb).toCellScheme.below
        ((univ : Finset (Fin n)), K')) :
      d.toScheme.cellMap Fin.castSuccEmb i ∈ d.toCellScheme.below X := by
    rw [← himg]
    exact ⟨i, hi, rfl⟩
  have hlift : d.rows.CappedLift hXY :=
    hd.isBountiful.cappedLift ⟨hf, lt_min (by omega) hn,
      by rw [card_map, card_univ, Fintype.card_fin]; exact min_le_right _ _⟩
      ⟨d.univ_mem_faces, (by omega : 0 < K), by rw [card_univ, Fintype.card_fin]; exact hKn⟩ hXY
  obtain ⟨q', hq', hq'cap, hq'r⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists hXY).mp
    hlift γ hγ r (fun x ↦ v x) hr (hv.isLawfulBelow _) (fun x ↦ by
      obtain ⟨x, hx⟩ := x
      have hx' := hx
      rw [← himg] at hx'
      obtain ⟨i, hi, rfl⟩ := hx'
      simp only [r]
      rw [hsymm i hi (hmemX i hi), hag i (hi.2.trans (min_le_left _ _))]
      rfl)
  let w : Fin d.card → Label.{u} := fun j ↦
    if h : d.toCellScheme.grade j ≤ K then q' ⟨j, ⟨subset_univ _, h⟩⟩ else ⊥
  have hw_le (j : Fin d.card) (h : d.toCellScheme.grade j ≤ K) :
      w j = q' ⟨j, ⟨subset_univ _, h⟩⟩ := by simp only [w, h, dite_true]
  have hw_lt (j : Fin d.card) (h : K < d.toCellScheme.grade j) : w j = ⊥ := by
    simp only [w, not_le.mpr h, dite_false]
  have hwY : (fun t : d.toCellScheme.below Y ↦ w t) = q' := funext fun t ↦ hw_le t.1 t.2.2
  have hwl : d.rows.IsLawfulBelow Y fun t ↦ w t := by rw [hwY]; exact hq'
  have hext := CellScheme.Rows.isLawfulBelow_extendAbove (K := n + 1) hwl
  have hext' : d.rows.IsLawfulBelow ((univ : Finset (Fin (n + 1))), n + 1) fun j ↦ w j := by
    refine (CellScheme.Rows.isLawfulBelow_congr (w := fun j ↦ if d.toCellScheme.grade j ≤ K
      then w j else ⊥) fun j _ ↦ ?_).mp hext
    by_cases h : d.toCellScheme.grade j ≤ K
    · exact ite_eq_left h
    · rw [ite_eq_right h, hw_lt j (not_le.mp h)]
  have hwL : d.rows.IsLawful w :=
    CellScheme.Rows.isLawful_of_isLawfulBelow (fun j ↦ by exact ⟨subset_univ _, d.grade_le j⟩)
      hext'
  refine ⟨w, hwL, fun i ↦ ?_, hw_lt, fun j hj ↦ ?_⟩
  · have hgi : (d.comap Fin.castSuccEmb hf).toCellScheme.grade i ≤ n :=
      (d.comap Fin.castSuccEmb hf).grade_le i
    have hgc : d.toCellScheme.grade (d.toScheme.cellMap Fin.castSuccEmb i) =
        (d.comap Fin.castSuccEmb hf).toCellScheme.grade i := rfl
    by_cases hik : (d.comap Fin.castSuccEmb hf).toCellScheme.grade i ≤ K
    · have hi : i ∈ (d.toScheme.comap Fin.castSuccEmb).toCellScheme.below
          ((univ : Finset (Fin n)), K') := ⟨subset_univ _, le_min hik hgi⟩
      change w (d.toScheme.cellMap Fin.castSuccEmb i) = ρ i
      rw [hw_le _ (hgc ▸ hik)]
      have h1 := hq'r ⟨_, hmemX i hi⟩
      simp only [r] at h1
      rw [hsymm i hi (hmemX i hi)] at h1
      exact h1
    · change w (d.toScheme.cellMap Fin.castSuccEmb i) = ρ i
      rw [hw_lt _ (hgc ▸ not_le.mp hik), hρK i (not_le.mp hik)]
  · rw [hw_le j hj]
    exact hq'cap ⟨j, ⟨subset_univ _, hj⟩⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Extension.AttachmentLadderTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.BaseLadderTower
-- import VaughtConjecture.Extension.SeedAttachment

/-!
# The ladder tower over the attachment

Roadmap, Layer 3 ((R3) and (R4), the base of the replicated carrier).

The attachment of a donor to a context inside a seed (`Seed.attachmentType`) is ladder base data
(`Seed.attachmentBase`): no cell of full scope, well formed, consistent and coded.  The ladder
tower over it (`Scheme.LadderBaseData.ladderTower`) has all the laws of
`VaughtConjecture.Extension.BaseLadderTower`; it is complete at the full faces and at the faces of
the context and the donor, and its mixed faces carry no cell: they receive the copies of its cells
of full scope (`CellScheme.Mirror`).

## References

The amalgam is [Kni26, Definition 4.3.1].
-/

universe u

namespace VaughtConjecture

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} (I : Seed.{u} α m) (g : Fin n ↪ Fin m)

/-- **The attachment as ladder base data.** -/
noncomputable def attachmentBase : Scheme.LadderBaseData.{u} (m + 2) where
  S := (I.attachmentType g).toScheme
  noFull := I.noFullOne_attachment g
  wf := I.isWellFormed_attachment g
  cons := I.isConsistent_attachment g
  coded := I.isCoded_attachment g

@[simp] theorem attachmentBase_S : (I.attachmentBase g).S = (I.attachmentType g).toScheme := rfl

end Seed

end VaughtConjecture

end

-- VaughtConjecture.Extension.CellMirror
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Gluing

/-!
# Mirrored cells: copies of cells at smaller scopes, reading the rows of their originals

Roadmap, Layer 3 ((R3) and (R4), the replication of the full-scope cells into the mixed faces).

A **mirroring** of a cell scheme `D` (`CellScheme.Mirror`) is a family of cells `κ`, each with an
**original** cell of `D` and its own scope inside the scope of the original, of the grade of the
original, such that a cell below another has its original below the other's original.  The
**mirrored cell scheme** (`CellScheme.Mirror.cells`) has these cells, scopes and grades (and the
ground and faces of `D`); the **mirrored rows** (`CellScheme.Mirror.rows`) read, at every cell, the
row of its original at the originals of the cells below.  So a copy of a cell of full scope at a
smaller face reads the row of its original, and an old cell (its own original, same scope) keeps its
row.

* **Pullback of lawful labellings** (`CellScheme.Mirror.isLawfulBelow_comp`,
  `CellScheme.Mirror.isLawful_comp`): a labelling lawful below `X` for the rows of `D`, read
  through the originals, is lawful below every pair `Y` whose cells have originals below `X`,
  provided the mirroring is **saturated** at the cells below `Y`: for every cell `t` and every cell
  `u₀` of `D` of the graded index of the original of `t`, some cell of the mirroring with original
  `u₀` has the scope of `t` (`CellScheme.Mirror.Saturated`) — a copy of every cell of the same
  graded index at the face of every copy.
* **Consistency** (`CellScheme.Mirror.isConsistent_rows`): mirrored rows of consistent rows are
  consistent, for a saturated mirroring.

## References

Lawful sections and consistency are [Kni26, Definitions 2.5.4 and 2.5.12].
-/

universe u

namespace VaughtConjecture.CellScheme

open Label

variable {ι κ α : Type*} (D : CellScheme ι α)

/-- A **mirroring** of `D` by the cells `κ`: an original cell of `D` for each cell, a scope inside
the scope of the original, such that a cell below another (for the new scopes and the grades of the
originals) has its original below the other's original. -/
structure Mirror (κ : Type*) where
  /-- The original of a cell. -/
  orig : κ → ι
  /-- The scope of a cell. -/
  scope : κ → Finset α
  /-- The scope of a cell lies in that of its original. -/
  scope_subset : ∀ k, scope k ⊆ D.scope (orig k)
  /-- A cell below another has its original below the other's original. -/
  le_orig : ∀ k t, (scope t, D.grade (orig t)) ≤ (scope k, D.grade (orig k)) →
    D.gradedIndex (orig t) ≤ D.gradedIndex (orig k)

namespace Mirror

variable {D} (M : D.Mirror κ)

/-- The **mirrored cell scheme**: the cells of the mirroring with their scopes and the grades of
their originals; the ground and faces of `D`. -/
def cells : CellScheme κ α where
  ground := D.ground
  faces := D.faces
  scope := M.scope
  grade k := D.grade (M.orig k)

@[simp] theorem cells_scope (k : κ) : M.cells.scope k = M.scope k := rfl

@[simp] theorem cells_grade (k : κ) : M.cells.grade k = D.grade (M.orig k) := rfl

theorem cells_gradedIndex (k : κ) : M.cells.gradedIndex k = (M.scope k, D.grade (M.orig k)) :=
  rfl

/-- A cell below a pair has its original below the original of any cell of that graded index. -/
theorem orig_mem_below {k t : κ} (ht : t ∈ M.cells.below (M.cells.gradedIndex k)) :
    M.orig t ∈ D.below (D.gradedIndex (M.orig k)) :=
  M.le_orig k t ht

/-- The **mirrored rows**: every cell reads the row of its original at the originals of the cells
below it. -/
def rows (R : D.Rows.{u}) : M.cells.Rows.{u} where
  row k t := R.row (M.orig k) ⟨M.orig t, M.orig_mem_below t.2⟩

@[simp] theorem rows_row (R : D.Rows.{u}) (k : κ) (t : M.cells.below (M.cells.gradedIndex k)) :
    (M.rows R).row k t = R.row (M.orig k) ⟨M.orig t, M.orig_mem_below t.2⟩ := rfl

/-- The mirroring is **saturated** below `Y`: for every cell `t` below `Y` and every cell `u₀` of
`D` of the graded index of the original of `t`, some cell with original `u₀` has the scope of
`t`. -/
def Saturated (Y : Finset α × ℕ) : Prop :=
  ∀ t ∈ M.cells.below Y, ∀ u₀, D.gradedIndex u₀ = D.gradedIndex (M.orig t) →
    ∃ u, M.orig u = u₀ ∧ M.scope u = M.scope t

/-- **Pullback of a labelling lawful below a pair**: a labelling `w` of the cells of `D` lawful
below `X`, read through the originals, is lawful below `Y`, when every cell below `Y` has its
original below `X` and the mirroring is saturated below `Y`. -/
theorem isLawfulBelow_comp {R : D.Rows.{u}} {X : Finset α × ℕ} {w : ι → Label.{u}}
    (hw : R.IsLawfulBelow X fun d ↦ w d) {Y : Finset α × ℕ}
    (hXY : ∀ t ∈ M.cells.below Y, M.orig t ∈ D.below X) (hsat : M.Saturated Y) :
    (M.rows R).IsLawfulBelow Y fun t ↦ w (M.orig t) := by
  obtain ⟨ho, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hw
  refine (Rows.isLawfulBelow_iff_forall (w := fun t ↦ w (M.orig t))).mpr
    ⟨?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · intro t ht
    exact ho (M.orig t) (hXY t ht)
  · have h := (hl (M.orig s) (hXY s hs)).reindex
      fun t : M.cells.below (M.cells.gradedIndex s) ↦
        (⟨M.orig t, M.orig_mem_below t.2⟩ : D.below (D.gradedIndex (M.orig s)))
    exact h
  · have hle : D.gradedIndex (M.orig s) ≤ D.gradedIndex (M.orig t) :=
      M.le_orig t s ⟨hst, hg.le⟩
    obtain ⟨u₀, hu₀, hle₀⟩ := ha (M.orig s) (M.orig t) (hXY t ht) hle.1 hg
    obtain ⟨u, rfl, hus⟩ := hsat t ht u₀ hu₀
    refine ⟨u, ?_, hle₀⟩
    have hg' : D.grade (M.orig u) = D.grade (M.orig t) := congrArg Prod.snd hu₀
    rw [cells_gradedIndex, cells_gradedIndex, hus, hg']

/-- **Pullback of a lawful section**: a lawful section of `D`, read through the originals, is a
lawful section of the mirrored rows, for a mirroring saturated everywhere. -/
theorem isLawful_comp {R : D.Rows.{u}} {w : ι → Label.{u}} (hw : R.IsLawful w)
    (hsat : ∀ Y, M.Saturated Y) : (M.rows R).IsLawful fun t ↦ w (M.orig t) where
  orderly t := hw.orderly (M.orig t)
  locality s := (hw.locality (M.orig s)).reindex
    fun t : M.cells.below (M.cells.gradedIndex s) ↦
      (⟨M.orig t, M.orig_mem_below t.2⟩ : D.below (D.gradedIndex (M.orig s)))
  availability s t hst hg := by
    have hle : D.gradedIndex (M.orig s) ≤ D.gradedIndex (M.orig t) :=
      M.le_orig t s ⟨hst, hg.le⟩
    obtain ⟨u₀, hu₀, hle₀⟩ := hw.availability (M.orig s) (M.orig t) hle.1 hg
    obtain ⟨u, rfl, hus⟩ := hsat (M.cells.gradedIndex t) t (M.cells.mem_below_gradedIndex t) u₀ hu₀
    refine ⟨u, ?_, hle₀⟩
    have hg' : D.grade (M.orig u) = D.grade (M.orig t) := congrArg Prod.snd hu₀
    rw [cells_gradedIndex, cells_gradedIndex, hus, hg']

/-- **Mirrored rows of consistent rows are consistent**, for a mirroring saturated everywhere. -/
theorem isConsistent_rows {R : D.Rows.{u}} (hR : R.IsConsistent) (hsat : ∀ Y, M.Saturated Y) :
    (M.rows R).IsConsistent := by
  intro k
  classical
  have hw := hR (M.orig k)
  have hw' : R.IsLawfulBelow (D.gradedIndex (M.orig k))
      (fun d ↦ Rows.extendBot (D.gradedIndex (M.orig k)) (R.row (M.orig k)) d) := by
    rwa [Rows.isLawfulBelow_extendBot]
  have h := M.isLawfulBelow_comp hw' (Y := M.cells.gradedIndex k)
    (fun t ht ↦ M.orig_mem_below ht) (hsat _)
  convert h using 1
  funext t
  rw [Rows.extendBot_of_mem _ (M.orig_mem_below t.2)]
  rfl

end Mirror

end VaughtConjecture.CellScheme

end

-- VaughtConjecture.Extension.MirrorScheme
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CellMirror
-- import VaughtConjecture.Stage.Scheme

/-!
# The replicated scheme: copies of the full-scope cells at the mixed faces

Roadmap, Layer 3 ((R3) and (R4), the replication of the full-scope cells into the mixed faces).

For a scheme `T` on `n` points and a finite set `𝒰` of faces (the **mixed faces**) no one of
which lies inside the scope of a cell of proper scope, the **replicated scheme**
(`Scheme.mirror hmix`) has the cells of `T`, in their order, followed by one **copy** of each
cell `f` of full scope at each mixed face `U` with `grade f ≤ |U|`: of scope `U`, of the grade of
`f`, reading the row of `f` (`CellScheme.Mirror`).  Every cell reads the row of its original at the
originals of the cells below it; the old cells keep their rows.

* **Laws** (`Scheme.isWellFormed_mirror`, `Scheme.isCoded_mirror`, `Scheme.isConsistent_mirror`):
  the replicated scheme is well formed (the mixed faces being faces), coded and consistent when `T`
  is; consistency is that of the mirrored rows, the mirroring being saturated (a copy of every cell
  of full scope of the same grade at the face of every copy).
* **Completeness at the mixed faces** (`Scheme.exists_gradedIndex_mirror`): if `T` has a cell of
  full scope at the grade `j ≤ |U|`, the mixed face `U` has a copy at the grade `j`.
* **The old cells** (`Scheme.gradedIndex_mirror_castAdd`, `Scheme.rowAt_mirror_castAdd`): an old
  cell keeps its graded index, and old cells read old cells as in `T`; the copies have proper
  scope (`Scheme.scope_mirror_natAdd`), so the cells of full scope are the old ones.

## References

Lawful sections and consistency are [Kni26, Definitions 2.5.4 and 2.5.12].
-/

universe u

namespace VaughtConjecture.Scheme

open Finset

variable {n : ℕ} (T : Scheme.{u} n) (𝒰 : Finset (Finset (Fin n)))

/-- The **copies**: a mixed face and a cell of full scope of grade at most its size. -/
abbrev CopyIdx : Type :=
  {p : Finset (Fin n) × Fin T.card //
    p.1 ∈ 𝒰 ∧ T.toCellScheme.scope p.2 = univ ∧ T.toCellScheme.grade p.2 ≤ #p.1}

noncomputable instance : Fintype (T.CopyIdx 𝒰) := Fintype.ofFinite _

/-- The number of copies. -/
noncomputable abbrev copyCount : ℕ := Fintype.card (T.CopyIdx 𝒰)

/-- The enumeration of the copies. -/
noncomputable def copyEquiv : T.CopyIdx 𝒰 ≃ Fin (T.copyCount 𝒰) := Fintype.equivFin _

/-- The original of a cell of the replicated scheme. -/
noncomputable def mirrorOrig : Fin (T.card + T.copyCount 𝒰) → Fin T.card :=
  Fin.append id fun j ↦ ((T.copyEquiv 𝒰).symm j).1.2

/-- The scope of a cell of the replicated scheme. -/
noncomputable def mirrorScope : Fin (T.card + T.copyCount 𝒰) → Finset (Fin n) :=
  Fin.append T.toCellScheme.scope fun j ↦ ((T.copyEquiv 𝒰).symm j).1.1

@[simp] theorem mirrorOrig_castAdd (c : Fin T.card) :
    T.mirrorOrig 𝒰 (Fin.castAdd _ c) = c := Fin.append_left _ _ c

@[simp] theorem mirrorOrig_natAdd (j : Fin (T.copyCount 𝒰)) :
    T.mirrorOrig 𝒰 (Fin.natAdd _ j) = ((T.copyEquiv 𝒰).symm j).1.2 := Fin.append_right _ _ j

@[simp] theorem mirrorScope_castAdd (c : Fin T.card) :
    T.mirrorScope 𝒰 (Fin.castAdd _ c) = T.toCellScheme.scope c := Fin.append_left _ _ c

@[simp] theorem mirrorScope_natAdd (j : Fin (T.copyCount 𝒰)) :
    T.mirrorScope 𝒰 (Fin.natAdd _ j) = ((T.copyEquiv 𝒰).symm j).1.1 := Fin.append_right _ _ j

variable {T 𝒰}

/-- **The mirroring of `T` by its copies**, when no mixed face lies inside the scope of a cell of
proper scope. -/
noncomputable def mirrorData
    (hmix : ∀ c, T.toCellScheme.scope c ≠ univ → ∀ U ∈ 𝒰, ¬ U ⊆ T.toCellScheme.scope c) :
    T.toCellScheme.Mirror (Fin (T.card + T.copyCount 𝒰)) where
  orig := T.mirrorOrig 𝒰
  scope := T.mirrorScope 𝒰
  scope_subset k := by
    induction k using Fin.addCases with
    | left c => rw [mirrorScope_castAdd, mirrorOrig_castAdd]
    | right j =>
      rw [mirrorScope_natAdd, mirrorOrig_natAdd, ((T.copyEquiv 𝒰).symm j).2.2.1]
      exact subset_univ _
  le_orig k t h := by
    obtain ⟨hs, hg⟩ := h
    simp only at hs hg
    change (T.toCellScheme.scope (T.mirrorOrig 𝒰 t), T.toCellScheme.grade (T.mirrorOrig 𝒰 t)) ≤
      (T.toCellScheme.scope (T.mirrorOrig 𝒰 k), T.toCellScheme.grade (T.mirrorOrig 𝒰 k))
    refine ⟨?_, hg⟩
    induction k using Fin.addCases with
    | right j =>
      rw [mirrorOrig_natAdd, ((T.copyEquiv 𝒰).symm j).2.2.1]
      exact subset_univ _
    | left c =>
      rw [mirrorOrig_castAdd]
      rw [mirrorScope_castAdd] at hs
      induction t using Fin.addCases with
      | left c' =>
        rw [mirrorScope_castAdd] at hs
        rw [mirrorOrig_castAdd]
        exact hs
      | right j =>
        rw [mirrorScope_natAdd] at hs
        by_cases hc : T.toCellScheme.scope c = univ
        · rw [hc]; exact subset_univ _
        · exact absurd hs (hmix c hc _ ((T.copyEquiv 𝒰).symm j).2.1)

variable (hmix : ∀ c, T.toCellScheme.scope c ≠ univ → ∀ U ∈ 𝒰, ¬ U ⊆ T.toCellScheme.scope c)

/-- **The replicated scheme**: the cells of `T` followed by the copies, every cell reading the row
of its original. -/
noncomputable abbrev mirror : Scheme.{u} n where
  card := T.card + T.copyCount 𝒰
  toCellScheme := (mirrorData hmix).cells
  rows := (mirrorData hmix).rows T.rows

/-- The mirroring is saturated: a copy of every cell of the same graded index at the scope of
every cell. -/
theorem saturated_mirrorData (Y : Finset (Fin n) × ℕ) : (mirrorData hmix).Saturated Y := by
  intro t _ u₀ hu₀
  induction t using Fin.addCases with
  | left c =>
    refine ⟨Fin.castAdd _ u₀, mirrorOrig_castAdd _ _ u₀, ?_⟩
    change T.mirrorScope 𝒰 _ = T.mirrorScope 𝒰 _
    rw [mirrorScope_castAdd, mirrorScope_castAdd]
    have h := congrArg Prod.fst hu₀
    change T.toCellScheme.scope u₀ = T.toCellScheme.scope (T.mirrorOrig 𝒰 (Fin.castAdd _ c)) at h
    rwa [mirrorOrig_castAdd] at h
  | right j =>
    set p := (T.copyEquiv 𝒰).symm j with hp
    have hs : T.toCellScheme.scope (T.mirrorOrig 𝒰 (Fin.natAdd _ j)) = univ := by
      rw [mirrorOrig_natAdd]; exact p.2.2.1
    have hsc : T.toCellScheme.scope u₀ = univ := (congrArg Prod.fst hu₀).trans hs
    have hgr : T.toCellScheme.grade u₀ = T.toCellScheme.grade p.1.2 := by
      have h := congrArg Prod.snd hu₀
      change T.toCellScheme.grade u₀ = T.toCellScheme.grade (T.mirrorOrig 𝒰 (Fin.natAdd _ j)) at h
      rwa [mirrorOrig_natAdd] at h
    let q : T.CopyIdx 𝒰 := ⟨(p.1.1, u₀), p.2.1, hsc, hgr ▸ p.2.2.2⟩
    refine ⟨Fin.natAdd _ (T.copyEquiv 𝒰 q), ?_, ?_⟩
    · change T.mirrorOrig 𝒰 _ = u₀
      rw [mirrorOrig_natAdd, Equiv.symm_apply_apply]
    · change T.mirrorScope 𝒰 _ = T.mirrorScope 𝒰 _
      rw [mirrorScope_natAdd, mirrorScope_natAdd, Equiv.symm_apply_apply]

variable {hmix}

/-- **The replicated scheme is consistent** when `T` is. -/
theorem isConsistent_mirror (hT : T.rows.IsConsistent) : (mirror hmix).rows.IsConsistent :=
  (mirrorData hmix).isConsistent_rows hT (saturated_mirrorData hmix)

/-- **The replicated scheme is coded** when `T` is. -/
theorem isCoded_mirror (hT : T.IsCoded) : (mirror hmix).IsCoded := fun _ _ ↦ hT _ _

/-- **The replicated scheme is well formed** when `T` is and the mixed faces are faces. -/
theorem isWellFormed_mirror (hT : T.IsWellFormed) (h𝒰 : ∀ U ∈ 𝒰, U ∈ T.toCellScheme.faces) :
    (mirror hmix).IsWellFormed := by
  refine ⟨hT.ground_eq, ⟨inferInstance, hT.isWellFormed.isPlan, fun k ↦ ?_⟩⟩
  change (T.mirrorScope 𝒰 k, T.toCellScheme.grade (T.mirrorOrig 𝒰 k)) ∈ T.toCellScheme.gradedFaces
  induction k using Fin.addCases with
  | left c =>
    rw [mirrorScope_castAdd, mirrorOrig_castAdd]
    exact hT.isWellFormed.gradedIndex_mem c
  | right j =>
    rw [mirrorScope_natAdd, mirrorOrig_natAdd]
    set p := (T.copyEquiv 𝒰).symm j
    exact ⟨h𝒰 _ p.2.1, hT.isWellFormed.grade_pos _, p.2.2.2⟩

/-- **Completeness at the mixed faces**: a cell of full scope of `T` at a grade `j ≤ |U|` has a copy
at the graded index `(U, j)`. -/
theorem exists_gradedIndex_mirror {U : Finset (Fin n)} (hU : U ∈ 𝒰) {j : ℕ} (hj : j ≤ #U)
    {f : Fin T.card} (hf : T.toCellScheme.gradedIndex f = (univ, j)) :
    ∃ k, (mirror hmix).toCellScheme.gradedIndex k = (U, j) := by
  have hs : T.toCellScheme.scope f = univ := congrArg Prod.fst hf
  have hg : T.toCellScheme.grade f = j := congrArg Prod.snd hf
  let q : T.CopyIdx 𝒰 := ⟨(U, f), hU, hs, hg ▸ hj⟩
  refine ⟨Fin.natAdd _ (T.copyEquiv 𝒰 q), ?_⟩
  change (T.mirrorScope 𝒰 _, T.toCellScheme.grade (T.mirrorOrig 𝒰 _)) = _
  rw [mirrorScope_natAdd, mirrorOrig_natAdd, Equiv.symm_apply_apply]
  exact Prod.ext rfl hg

/-- An old cell keeps its graded index. -/
theorem gradedIndex_mirror_castAdd (c : Fin T.card) :
    (mirror hmix).toCellScheme.gradedIndex (Fin.castAdd _ c) = T.toCellScheme.gradedIndex c := by
  change (T.mirrorScope 𝒰 _, T.toCellScheme.grade (T.mirrorOrig 𝒰 _)) = _
  rw [mirrorScope_castAdd, mirrorOrig_castAdd]
  rfl

/-- A copy has the scope of its mixed face. -/
theorem scope_mirror_natAdd (j : Fin (T.copyCount 𝒰)) :
    (mirror hmix).toCellScheme.scope (Fin.natAdd _ j) = ((T.copyEquiv 𝒰).symm j).1.1 :=
  mirrorScope_natAdd _ _ j

/-- **Old cells read old cells as in `T`.** -/
theorem rowAt_mirror_castAdd (z x : Fin T.card) :
    (mirror hmix).rowAt (Fin.castAdd _ z) (Fin.castAdd _ x) = T.rowAt z x := by
  have hiff : Fin.castAdd (T.copyCount 𝒰) x ∈ (mirror hmix).toCellScheme.below
      ((mirror hmix).toCellScheme.gradedIndex (Fin.castAdd _ z)) ↔
      x ∈ T.toCellScheme.below (T.toCellScheme.gradedIndex z) := by
    rw [CellScheme.mem_below, CellScheme.mem_below, gradedIndex_mirror_castAdd,
      gradedIndex_mirror_castAdd]
  by_cases hx : x ∈ T.toCellScheme.below (T.toCellScheme.gradedIndex z)
  · rw [rowAt_of_mem (hiff.mpr hx), rowAt_of_mem hx]
    change T.rows.row (T.mirrorOrig 𝒰 _) ⟨T.mirrorOrig 𝒰 _, _⟩ = _
    exact T.rows.row_congr (mirrorOrig_castAdd _ _ z) (mirrorOrig_castAdd _ _ x)
  · rw [rowAt_of_notMem (mt hiff.mp hx), rowAt_of_notMem hx]

/-- **Every cell reads, at a cell below it, the row of its original at the other's original.** -/
theorem rowAt_mirror_of_mem {k t : Fin (T.card + T.copyCount 𝒰)}
    (ht : t ∈ (mirror hmix).toCellScheme.below ((mirror hmix).toCellScheme.gradedIndex k)) :
    (mirror hmix).rowAt k t = T.rowAt (T.mirrorOrig 𝒰 k) (T.mirrorOrig 𝒰 t) := by
  rw [rowAt_of_mem ht]
  exact (rowAt_of_mem (S := T) ((mirrorData hmix).orig_mem_below ht)).symm

/-- Two cells with the same original have the same grade. -/
theorem grade_mirror_eq_of_orig {d₁ d₂ : Fin (T.card + T.copyCount 𝒰)}
    (horig : T.mirrorOrig 𝒰 d₁ = T.mirrorOrig 𝒰 d₂) :
    (mirror hmix).toCellScheme.grade d₁ = (mirror hmix).toCellScheme.grade d₂ := by
  change T.toCellScheme.grade (T.mirrorOrig 𝒰 d₁) = T.toCellScheme.grade (T.mirrorOrig 𝒰 d₂)
  rw [horig]

/-- **Cells with the same original carry the same label.**  In a section lawful below `Y`, two
cells with the same original, the scope of the first inside that of the second and the second below
`Y`, have the same label: the second reads the first as itself (its row is that of the original),
so the first is at least the second; availability gives a cell of the graded index of the second
at least the first, which reads both alike, so the first is at most the second.  In particular a
copy carries the label of its original, and nested copies of one cell carry one label. -/
theorem eq_of_mirrorOrig_eq {Y : Finset (Fin n) × ℕ} {w : Fin (T.card + T.copyCount 𝒰) → Label.{u}}
    (hw : (mirror hmix).rows.IsLawfulBelow Y fun d ↦ w d) {d₁ d₂ : Fin (T.card + T.copyCount 𝒰)}
    (horig : T.mirrorOrig 𝒰 d₁ = T.mirrorOrig 𝒰 d₂)
    (hsc : (mirror hmix).toCellScheme.scope d₁ ⊆ (mirror hmix).toCellScheme.scope d₂)
    (h₂ : d₂ ∈ (mirror hmix).toCellScheme.below Y) : w d₁ = w d₂ := by
  obtain ⟨-, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hw
  have hg := grade_mirror_eq_of_orig (hmix := hmix) horig
  have hle : d₁ ∈ (mirror hmix).toCellScheme.below
      ((mirror hmix).toCellScheme.gradedIndex d₂) :=
    (CellScheme.gradedIndex_le_iff _).mpr ⟨hsc, hg.le⟩
  -- the reading of a cell `u` at a cell `d` below it, through the rows of the originals
  have hread {u : Fin (T.card + T.copyCount 𝒰)} (hu : u ∈ (mirror hmix).toCellScheme.below Y)
      {d d' : Fin (T.card + T.copyCount 𝒰)}
      (hd : d ∈ (mirror hmix).toCellScheme.below ((mirror hmix).toCellScheme.gradedIndex u))
      (hd' : d' ∈ (mirror hmix).toCellScheme.below ((mirror hmix).toCellScheme.gradedIndex u))
      (ho : T.mirrorOrig 𝒰 d = T.mirrorOrig 𝒰 d') : min (w d) (w u) = min (w d') (w u) := by
    obtain ⟨g, σ, -, hq⟩ := hloc u hu
    have e := hq ⟨d, hd⟩
    have e' := hq ⟨d', hd'⟩
    simp only at e e'
    rw [← rowAt_of_mem hd, rowAt_mirror_of_mem hd] at e
    rw [← rowAt_of_mem hd', rowAt_mirror_of_mem hd'] at e'
    rw [e, e', ho, grade_mirror_eq_of_orig (hmix := hmix) ho]
  -- the second reads the first as itself
  have h1 : w d₂ ≤ w d₁ := by
    have e := hread h₂ hle (CellScheme.mem_below_gradedIndex _ _) horig
    rw [min_self] at e
    rw [← e]
    exact min_le_left _ _
  -- availability above the first
  obtain ⟨u, hu, hle₁⟩ := havail d₁ d₂ h₂ hsc hg
  have huY : u ∈ (mirror hmix).toCellScheme.below Y :=
    CellScheme.Rows.mem_below_of_le (le_of_eq hu) h₂
  have hd₁ : d₁ ∈ (mirror hmix).toCellScheme.below ((mirror hmix).toCellScheme.gradedIndex u) :=
    le_trans (show (mirror hmix).toCellScheme.gradedIndex d₁ ≤ _ from hle) (le_of_eq hu.symm)
  have hd₂ : d₂ ∈ (mirror hmix).toCellScheme.below ((mirror hmix).toCellScheme.gradedIndex u) :=
    le_of_eq hu.symm
  have e := hread huY hd₁ hd₂ horig
  rw [min_eq_left hle₁] at e
  exact le_antisymm (e ▸ min_le_left _ _) h1

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.AttachmentMirror
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AttachmentLadderTower
-- import VaughtConjecture.Extension.MirrorScheme

/-!
# The replicated scheme over the attachment

Roadmap, Layer 3 ((R3) and (R4), the replicated carrier).

For a seed `I`, a root `g` of the context inside its first coatom, and the ladder tower over the
attachment at the height `m` (`Seed.attachmentBase`), the **mixed faces** (`Seed.mixedFaces`) are
the proper faces of the amalgam lying neither in the context face nor in the donor face.  No mixed
face lies inside the scope of a cell of proper scope of the tower (`Seed.not_subset_scope_tower`:
such a cell is a cell of the attachment, of scope inside the context face or the donor face), so
the tower carries copies of its cells of full scope at the mixed faces: the **replicated scheme**
(`Seed.replicated`, an instance of `Scheme.mirror`).

* **Laws** (`Seed.isWellFormed_replicated`, `Seed.isCoded_replicated`,
  `Seed.isConsistent_replicated`, `Seed.grade_lt_replicated`).
* **Completeness below the full grade** (`Seed.exists_gradedIndex_replicated`): the full faces
  from the tower (`Scheme.LadderBaseData.exists_gradedIndex_univ_ladderTower`), the faces inside
  the context or the donor face from the amalgam through the attachment, the mixed faces from the
  copies (`Scheme.exists_gradedIndex_mirror`).
* **The attachment inside the replicated scheme** (`Seed.attachEmb`): a strictly monotone lower
  embedding keeping scopes and rows (`Seed.isLowerEmbedding_attachEmb`,
  `Seed.comap_rows_attachEmb`), whose image contains every cell of scope inside the context face
  or the donor face (`Seed.mem_range_attachEmb`).  Hence the **literal faces**
  (`Seed.comap_left_replicated`, `Seed.comap_donor_replicated`): the context face of the
  replicated scheme is the first coatom type, its donor face the donor.

## References

The amalgam is [Kni26, Definition 4.3.1]; lawful sections and consistency are
[Kni26, Definitions 2.5.4 and 2.5.12].
-/

universe u

namespace VaughtConjecture

open Finset Label StageType

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} (I : Seed.{u} α m) (g : Fin n ↪ Fin m)

/-! ### The mixed faces -/

open Classical in
/-- The **mixed faces**: the proper faces of the amalgam lying neither in the context face nor in
the donor face. -/
noncomputable def mixedFaces : Finset (Finset (Fin (m + 2))) :=
  univ.filter fun U ↦ U ∈ I.amalgam.toCellScheme.faces ∧ U ≠ univ ∧
    ¬ U ⊆ univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∧
      ¬ U ⊆ univ.map (extendByLast (g.trans Fin.castSuccEmb))

theorem mem_mixedFaces {U : Finset (Fin (m + 2))} :
    U ∈ I.mixedFaces g ↔ U ∈ I.amalgam.toCellScheme.faces ∧ U ≠ univ ∧
      ¬ U ⊆ univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∧
        ¬ U ⊆ univ.map (extendByLast (g.trans Fin.castSuccEmb)) := by
  classical
  simp only [mixedFaces, mem_filter, mem_univ, true_and]

/-- Every cell of the attachment has scope inside the context face or the donor face. -/
theorem scope_attachment (d : Fin (I.attachment g).card) :
    (I.attachment g).toCellScheme.scope d ⊆
        univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∨
      (I.attachment g).toCellScheme.scope d ⊆
        univ.map (extendByLast (g.trans Fin.castSuccEmb)) :=
  (I.mem_attachmentCells g).mp ((I.attachmentCells g).orderEmbOfFin_mem rfl d)

/-- The face of the context, as a finite set of points, is not the ground set. -/
theorem map_castSuccEmb_ne_univ :
    univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ≠ univ :=
  Coatom.univ_map_left_ne

/-- The donor face, as a finite set of points, is not the ground set. -/
theorem map_extendByLast_ne_univ :
    univ.map (extendByLast (g.trans Fin.castSuccEmb)) ≠ (univ : Finset (Fin (m + 2))) := by
  intro he
  have h := mem_univ (Fin.castSucc (Fin.last m) : Fin (m + 2))
  rw [← he, mem_map] at h
  obtain ⟨a, -, ha⟩ := h
  induction a using Fin.lastCases with
  | last => rw [extendByLast_last] at ha; exact absurd ha (Fin.castSucc_lt_last _).ne'
  | cast a =>
    rw [extendByLast_castSucc, Function.Embedding.trans_apply] at ha
    have ha' := Fin.castSucc_injective _ ha
    simp at ha'

variable (H : ℕ) (Γ : Finset Label.{u})
  (A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop) (B' : ℕ)

/-- The ladder tower over the attachment at the height `m`. -/
noncomputable abbrev attachTower
    (G : ℕ → Finset Label.{u} := fun j ↦ Scheme.heightSet Γ B' j) : Scheme.{u} (m + 2) :=
  ((I.attachmentBase g).ladderTower H Γ A B' m G).S

/-- **No mixed face lies inside the scope of a cell of proper scope of the tower**: such a cell is
a cell of the attachment. -/
theorem not_subset_scope_tower {G : ℕ → Finset Label.{u}}
    (z : Fin (I.attachTower g H Γ A B' G).card)
    (hz : (I.attachTower g H Γ A B' G).toCellScheme.scope z ≠ univ) (U : Finset (Fin (m + 2)))
    (hU : U ∈ I.mixedFaces g) : ¬ U ⊆ (I.attachTower g H Γ A B' G).toCellScheme.scope z := by
  obtain ⟨d, rfl⟩ := (I.attachmentBase g).mem_range_baseCellEmb m z hz
  rw [Scheme.LadderBaseData.scope_baseCellEmb]
  obtain ⟨-, -, hc, hdn⟩ := (I.mem_mixedFaces g).mp hU
  intro hUd
  rcases I.scope_attachment g d with h | h
  · exact hc (hUd.trans h)
  · exact hdn (hUd.trans h)

/-- **The replicated scheme over the attachment**: the ladder tower over the attachment with a
copy of each cell of full scope at each mixed face of size at least its grade. -/
noncomputable abbrev replicated
    (G : ℕ → Finset Label.{u} := fun j ↦ Scheme.heightSet Γ B' j) : Scheme.{u} (m + 2) :=
  Scheme.mirror (I.not_subset_scope_tower g H Γ A B' (G := G))

variable {I g H Γ A B'} {G : ℕ → Finset Label.{u}}

/-! ### Laws -/

/-- The faces of the replicated scheme are those of the amalgam. -/
theorem faces_replicated :
    (I.replicated g H Γ A B' G).toCellScheme.faces = I.amalgam.toCellScheme.faces :=
  (I.attachmentBase g).faces_ladderTower m

/-- The ground set of the replicated scheme is that of the amalgam. -/
theorem ground_replicated :
    (I.replicated g H Γ A B' G).toCellScheme.ground = I.amalgam.toCellScheme.ground :=
  (I.attachmentBase g).ground_ladderTower m

/-- **The replicated scheme is well formed.** -/
theorem isWellFormed_replicated : (I.replicated g H Γ A B' G).IsWellFormed :=
  Scheme.isWellFormed_mirror (Scheme.LadderBaseData.isWellFormed_ladderTower (by omega))
    fun U hU ↦ (I.attachmentBase g).faces_ladderTower (H := H) (Γ := Γ) (A := A) (B' := B')
      (G := G) m ▸
      ((I.mem_mixedFaces g).mp hU).1

/-- **The replicated scheme is consistent.** -/
theorem isConsistent_replicated (hH : 0 < H) (hcard : (I.attachmentBase g).S.card ≤ H)
    (hΓ : ∀ x ∈ Γ, x ≤ gridPoint 2 B') (hA : ∀ k R, A (k + 3) R → A (k + 2) R) :
    (I.replicated g H Γ A B').rows.IsConsistent :=
  Scheme.isConsistent_mirror (Scheme.LadderBaseData.ladderTower_lawful hH hcard hΓ hA m).1

/-- **The replicated scheme is coded.** -/
theorem isCoded_replicated (hcard : (I.attachmentBase g).S.card ≤ H)
    (hΓω : ∀ x ∈ Γ, x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hA : ∀ k R, A (k + 3) R → A (k + 2) R) : (I.replicated g H Γ A B').IsCoded :=
  Scheme.isCoded_mirror (Scheme.LadderBaseData.isCoded_ladderTower hcard hΓω hA m)

/-- **Every cell of the replicated scheme has grade below the full grade.** -/
theorem grade_lt_replicated (k : Fin (I.replicated g H Γ A B' G).card) :
    (I.replicated g H Γ A B' G).toCellScheme.grade k < m + 2 :=
  Scheme.LadderBaseData.grade_lt_ladderTower (K := m) (by omega) _

/-- **Completeness of the replicated scheme below the full grade**, for nonempty catalogues. -/
theorem exists_gradedIndex_replicated (hH : 0 < H)
    (hne : ∀ k, ((I.attachmentBase g).towerCat Γ A (k + 2)).Nonempty)
    {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ (I.replicated g H Γ A B' G).toCellScheme.gradedFaces) (hX2 : X.2 < m + 2) :
    ∃ k, (I.replicated g H Γ A B' G).toCellScheme.gradedIndex k = X := by
  have hXF : X.1 ∈ I.amalgam.toCellScheme.faces := faces_replicated ▸ hX.1
  have hX0 : 0 < X.2 := hX.2.1
  by_cases hXu : X.1 = univ
  · obtain ⟨d, hd⟩ := (I.attachmentBase g).exists_gradedIndex_univ_ladderTower (B' := B') hH hne
      m X.2 hX0 (by omega)
    refine ⟨Fin.castAdd _ d, (Scheme.gradedIndex_mirror_castAdd d).trans ?_⟩
    rw [hd]
    exact Prod.ext hXu.symm rfl
  by_cases hXc : X.1 ⊆ univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∨
      X.1 ⊆ univ.map (extendByLast (g.trans Fin.castSuccEmb))
  · obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq X ⟨hXF, hX.2⟩ hXu
    have hcL : c ∈ I.attachmentCells g := (I.mem_attachmentCells g).mpr (by
      rw [show I.amalgam.toCellScheme.scope c = X.1 from congrArg Prod.fst hc]
      exact hXc)
    obtain ⟨d, hd⟩ : c ∈ Set.range (I.amalgam.toScheme.lowerEmb (I.attachmentCells g)) := by
      have h := ((I.attachmentCells g).range_orderEmbOfFin rfl).symm ▸ (mem_coe.mpr hcL)
      exact h
    refine ⟨Fin.castAdd _ ((I.attachmentBase g).baseCellEmb m d),
      (Scheme.gradedIndex_mirror_castAdd _).trans
        (((I.attachmentBase g).gradedIndex_baseCellEmb m d).trans ?_)⟩
    change I.amalgam.toCellScheme.gradedIndex (I.amalgam.toScheme.lowerEmb _ d) = X
    rw [hd, hc]
  · push Not at hXc
    have hU : X.1 ∈ I.mixedFaces g := (I.mem_mixedFaces g).mpr ⟨hXF, hXu, hXc.1, hXc.2⟩
    have hlt : #X.1 < m + 2 := by
      simpa using card_lt_card (ssubset_univ_iff.mpr hXu)
    obtain ⟨f, hf⟩ := (I.attachmentBase g).exists_gradedIndex_univ_ladderTower (B' := B') (A := A)
      hH hne m X.2 hX0 (by have := hX.2.2; omega)
    exact Scheme.exists_gradedIndex_mirror hU hX.2.2 hf

/-! ### The attachment inside the replicated scheme -/

variable (I g H Γ A B') in
/-- The cells of the attachment in the replicated scheme. -/
noncomputable def attachEmb (d : Fin (I.attachment g).card) :
    Fin (I.replicated g H Γ A B' G).card :=
  Fin.castAdd _ ((I.attachmentBase g).baseCellEmb m d)

theorem strictMono_attachEmb : StrictMono (I.attachEmb g H Γ A B' (G := G)) :=
  (Fin.castAddOrderEmb _).strictMono.comp ((I.attachmentBase g).strictMono_baseCellEmb m)

/-- The cells of the attachment keep their graded indices in the replicated scheme. -/
theorem gradedIndex_attachEmb (d : Fin (I.attachment g).card) :
    (I.replicated g H Γ A B' G).toCellScheme.gradedIndex (I.attachEmb g H Γ A B' d) =
      (I.attachment g).toCellScheme.gradedIndex d :=
  (Scheme.gradedIndex_mirror_castAdd _).trans ((I.attachmentBase g).gradedIndex_baseCellEmb m d)

theorem scope_attachEmb (d : Fin (I.attachment g).card) :
    (I.replicated g H Γ A B' G).toCellScheme.scope (I.attachEmb g H Γ A B' d) =
      (I.attachment g).toCellScheme.scope d :=
  congrArg Prod.fst (gradedIndex_attachEmb d)

/-- The copies have mixed scope. -/
theorem scope_replicated_natAdd
    (j : Fin ((I.attachTower g H Γ A B' G).copyCount (I.mixedFaces g))) :
    (I.replicated g H Γ A B' G).toCellScheme.scope (Fin.natAdd _ j) ∈ I.mixedFaces g := by
  rw [Scheme.scope_mirror_natAdd]
  exact (((I.attachTower g H Γ A B' G).copyEquiv (I.mixedFaces g)).symm j).2.1

/-- **Every cell of the replicated scheme of scope inside the context face or the donor face is a
cell of the attachment.** -/
theorem mem_range_attachEmb (z : Fin (I.replicated g H Γ A B' G).card)
    (hz : (I.replicated g H Γ A B' G).toCellScheme.scope z ⊆
        univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∨
      (I.replicated g H Γ A B' G).toCellScheme.scope z ⊆
        univ.map (extendByLast (g.trans Fin.castSuccEmb))) :
    z ∈ Set.range (I.attachEmb g H Γ A B') := by
  induction z using Fin.addCases with
  | right j =>
    exfalso
    obtain ⟨-, -, hc, hdn⟩ := (I.mem_mixedFaces g).mp (scope_replicated_natAdd j)
    exact hz.elim hc hdn
  | left c =>
    have hsc : (I.replicated g H Γ A B' G).toCellScheme.scope (Fin.castAdd _ c) =
        (I.attachTower g H Γ A B' G).toCellScheme.scope c :=
      congrArg Prod.fst
        (Scheme.gradedIndex_mirror_castAdd (hmix := I.not_subset_scope_tower g H Γ A B') c)
    have hne : (I.attachTower g H Γ A B' G).toCellScheme.scope c ≠ univ := by
      intro he
      rw [hsc, he] at hz
      rcases hz with h | h
      · exact map_castSuccEmb_ne_univ (univ_subset_iff.mp h)
      · exact map_extendByLast_ne_univ g (univ_subset_iff.mp h)
    obtain ⟨d, rfl⟩ := (I.attachmentBase g).mem_range_baseCellEmb m c hne
    exact ⟨d, rfl⟩

/-- **The attachment is a lower embedding into the replicated scheme.** -/
theorem isLowerEmbedding_attachEmb :
    (I.attachment g).toCellScheme.IsLowerEmbedding (I.replicated g H Γ A B' G).toCellScheme
      (I.attachEmb g H Γ A B') where
  injective := strictMono_attachEmb.injective
  grade_eq d := congrArg Prod.snd (gradedIndex_attachEmb d)
  le_iff s t := by rw [gradedIndex_attachEmb, gradedIndex_attachEmb]
  mem_range t z hz := by
    rw [gradedIndex_attachEmb] at hz
    exact mem_range_attachEmb z ((I.scope_attachment g t).imp (fun h ↦ hz.1.trans h)
      fun h ↦ hz.1.trans h)

/-- **The replicated scheme reads the cells of the attachment as the attachment does.** -/
theorem rowAt_attachEmb (z x : Fin (I.attachment g).card) :
    (I.replicated g H Γ A B' G).rowAt (I.attachEmb g H Γ A B' z) (I.attachEmb g H Γ A B' x) =
      (I.attachment g).rowAt z x :=
  (Scheme.rowAt_mirror_castAdd _ _).trans ((I.attachmentBase g).rowAt_baseCellEmb m z x)

/-- The original of a cell of the attachment in the replicated scheme is its cell in the tower. -/
theorem mirrorOrig_attachEmb (e : Fin (I.attachment g).card) :
    (I.attachTower g H Γ A B' G).mirrorOrig (I.mixedFaces g) (I.attachEmb g H Γ A B' e) =
      (I.attachmentBase g).baseCellEmb m e :=
  Scheme.mirrorOrig_castAdd _ _ _

/-- **The rows of the replicated scheme pull back to those of the attachment.** -/
theorem comap_rows_attachEmb :
    (I.replicated g H Γ A B' G).rows.comap isLowerEmbedding_attachEmb = (I.attachment g).rows := by
  ext s t
  rw [CellScheme.Rows.comap_row]
  have h := rowAt_attachEmb (I := I) (g := g) (H := H) (Γ := Γ) (A := A) (B' := B') (G := G) s t.1
  rw [Scheme.rowAt_of_mem, Scheme.rowAt_of_mem t.2] at h
  exact h

/-! ### The literal faces -/

/-- The cells of the replicated scheme visible through the context face are cells of the
attachment. -/
theorem mem_range_attachEmb_left (z : Fin (I.replicated g H Γ A B' G).card)
    (hz : ((I.replicated g H Γ A B' G).toCellScheme.scope z : Set (Fin (m + 2))) ⊆
      Set.range (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2))) :
    z ∈ Set.range (I.attachEmb g H Γ A B') :=
  mem_range_attachEmb z (.inl fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hz (mem_coe.mpr hx)
    exact mem_map_of_mem _ (mem_univ y))

/-- The cells of the replicated scheme visible through the donor face are cells of the
attachment. -/
theorem mem_range_attachEmb_donor (z : Fin (I.replicated g H Γ A B' G).card)
    (hz : ((I.replicated g H Γ A B' G).toCellScheme.scope z : Set (Fin (m + 2))) ⊆
      Set.range (extendByLast (g.trans Fin.castSuccEmb))) :
    z ∈ Set.range (I.attachEmb g H Γ A B') :=
  mem_range_attachEmb z (.inr fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hz (mem_coe.mpr hx)
    exact mem_map_of_mem _ (mem_univ y))

/-- **The context face of the replicated scheme is the first coatom type.** -/
theorem comap_left_replicated :
    (I.replicated g H Γ A B' G).comap Fin.castSuccEmb = I.left.toScheme :=
  ((Scheme.comap_eq_of_strictMono Fin.castSuccEmb strictMono_attachEmb isLowerEmbedding_attachEmb
    scope_attachEmb comap_rows_attachEmb ground_replicated faces_replicated
    mem_range_attachEmb_left).trans (I.comap_left_attachment g)).trans
    (congrArg StageType.toScheme ((restrictFace_eq_some_iff _ _).mp I.restrictFace_left).2)

/-- **The donor face of the replicated scheme is the donor.** -/
theorem comap_donor_replicated {d : StageType.{u} α (n + 1)}
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d) :
    (I.replicated g H Γ A B' G).comap (extendByLast (g.trans Fin.castSuccEmb)) = d.toScheme :=
  ((Scheme.comap_eq_of_strictMono _ strictMono_attachEmb isLowerEmbedding_attachEmb
    scope_attachEmb comap_rows_attachEmb ground_replicated faces_replicated
    mem_range_attachEmb_donor).trans (I.comap_donor_attachment g)).trans
    (congrArg StageType.toScheme ((restrictFace_eq_some_iff _ _).mp hd).2)

end Seed

namespace Seed

open Finset Label
variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H : ℕ}
  {Γ : Finset Label.{u}} {A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop} {B' : ℕ}
  {U : Finset (Fin (m + 2))}

/-- A mixed face is not empty. -/
theorem one_le_card_of_mem_mixedFaces (hU : U ∈ I.mixedFaces g) : 1 ≤ #U := by
  obtain ⟨-, -, hc, -⟩ := (I.mem_mixedFaces g).mp hU
  rcases U.eq_empty_or_nonempty with he | hne
  · exact absurd (he ▸ empty_subset _) hc
  · exact hne.card_pos

end Seed

namespace Seed

open Finset Label StageType
variable {α : Ordinal.{u}} {m n : ℕ} (I : Seed.{u} α m) (g : Fin n ↪ Fin m) (H : ℕ)
  (Γ : Finset Label.{u}) (A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop) (B' : ℕ)
variable {I g H Γ A B'}

/-- **The second coatom is a mixed face** when the root is not onto: it contains the new point
(so it is not inside the context face) and a point of the context outside the root (so it is not
inside the donor face). -/
theorem mem_mixedFaces_coatom (hg : ¬ Function.Surjective g) :
    univ.erase (Fin.castSucc (Fin.last m)) ∈ I.mixedFaces g := by
  rw [mem_mixedFaces]
  refine ⟨?_, fun he ↦ ?_, fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · rw [← Coatom.univ_map_right]
    exact ((StageType.restrictFace_eq_some_iff _ _).mp I.restrictFace_right).1
  · have h := mem_univ (Fin.castSucc (Fin.last m) : Fin (m + 2))
    rw [← he, mem_erase] at h
    exact h.1 rfl
  · have hl : Fin.last (m + 1) ∈ univ.erase (Fin.castSucc (Fin.last m)) :=
      mem_erase.mpr ⟨(Fin.castSucc_lt_last _).ne', mem_univ _⟩
    exact Coatom.last_notMem_univ_map_left (hsub hl)
  · obtain ⟨i, hi⟩ : ∃ i, ∀ x, g x ≠ i := by
      by_contra h
      push Not at h
      exact hg fun i ↦ (h i).imp fun _ h ↦ h
    have hmem : Fin.castSucc (Fin.castSucc i) ∈ univ.erase (Fin.castSucc (Fin.last m)) :=
      mem_erase.mpr ⟨fun h ↦ (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h),
        mem_univ _⟩
    obtain ⟨y, -, hy⟩ := mem_map.mp (hsub hmem)
    induction y using Fin.lastCases with
    | last =>
      rw [extendByLast_last] at hy
      exact (Fin.castSucc_lt_last _).ne' hy
    | cast y =>
      rw [extendByLast_castSucc, Function.Embedding.trans_apply] at hy
      exact hi y (Fin.castSucc_injective _ (Fin.castSucc_injective _ hy))

end Seed

end VaughtConjecture

end

-- VaughtConjecture.Realization.Expansion
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Scott.AtomicDiagram
-- import Mathlib.Data.Fin.VecNotation
-- import VaughtConjecture.Language.Structure

/-!
# Model expansions of base structures and their covers

Roadmap, Layer 2 (reduction of models; the realization/structure correspondence) and the
reduction of the main theorem to expansion domains ("Condition 3 from back-and-forth": model
expansions to the stages `λ_ξ`, charts, and covers); semantic contract, items 4, 9 and 12.

**Block stages.**  The **block stage** of index `ξ` is `λ_ξ = ω + ω · ξ` (`blockStage`): the stage
at which the block `[λ_ξ, λ_ξ + ω)` begins.  So `λ_0 = ω` is the base stage (`blockStage_zero`),
`λ_{ξ+1} = λ_ξ + ω` (`blockStage_add_one`), every block stage is a limit (`isSuccLimit_blockStage`)
at least `ω` (`omega0_le_blockStage`), block stages are strictly increasing
(`blockStage_strictMono`) and at least their index (`le_blockStage`), and they are countable at
countable indices (`blockStage_lt_omega_one`).  The stage `λ_ξ` is a permitted cutoff at the
stage `λ_{ξ+1}` (`isPermittedCutoff_blockStage`).  The reindexing `ξ ↦ 1 + ξ` of
`blockStage_eq_mul` is strictly increasing (Mathlib's `add_right_strictMono`), onto the positive
ordinals (`exists_one_add_eq_iff`), and preserves countability (`one_add_lt_omega_one_iff`).

**Model expansions.**  A realization `R` at stage `α` on the carrier of a base structure `M` (a
structure of `baseLanguage`) is an **expansion** of `M` (`Realization.IsExpansionOf`) when it is a
model whose stage reduction to `ω` has `M` as its structure: the literal equation of structures
on the same carrier, `(R.reduce _).toStructure = ‹_›`.  `ModelExpansion M α` is the type of these
expansions.  The definition is meant for stages `α ≥ ω`, where the reduction to `ω` is the base
reduct; below `ω` the reduction to `ω` only reads a type at the larger stage `ω`
(`StageType.reduce_eq_castLE`).  Neither uniqueness of the expansion at a stage nor coherence of
the expansions at different stages (output 4 of higher-stage reconstruction) is assumed or used:
any expansion is allowed, and two expansions of one base structure at one stage are different
elements.  The stage reduction of an expansion at a stage that is zero or a limit to a limit stage
`ω ≤ β ≤ α` is an expansion (`ModelExpansion.reduce`), by the reduction of models
(`IsModel.reduce`) and the composition law of stage reduction (`Realization.reduce_reduce`);
between block stages this is `ModelExpansion.reduceBlock`.  A model expansion transports along an
isomorphism of base structures, possibly on carriers in different universes
(`ModelExpansion.map`): the transported realization is a model, and its base reduct is the
structure induced by the isomorphism, which is the target structure
(`FirstOrder.Language.Equiv.inducedStructure_eq`).  At the base stage `ω` an expansion is the
realization of its base structure (`ModelExpansion.val_eq_toRealization`), so there is at most one
(`ModelExpansion.instSubsingletonOmega`), and a type assignment has one exactly when its
realization is a model (`ModelExpansion.nonempty_omega_iff`); uniqueness at higher stages is not
proved here.  At every stage, the realization of the base structure is the stage reduction of an
expansion to `ω` (`ModelExpansion.toRealization_eq_reduce`), so a tuple supported in the base
structure is typed in every expansion (`ModelExpansion.isSome_eval`).

**Countable stages.**  A model on a countable carrier has a countable stage
(`Realization.IsModel.lt_omega_one`): over one occurrence, the uniformity clause at each block
stage `λ_ζ` with `ζ < ω₁` gives a label in the block `[λ_ζ, λ_ζ + ω)`; the blocks are disjoint,
and the labels of a realization on a countable carrier are countably many
(`Realization.countable_setOf_label`).  So a base structure on a countable carrier has no model
expansion to a stage `α ≥ ω₁` (`ModelExpansion.isEmpty_of_omega_one_le`).

**Covers.**  A tuple `c : Fin k → M` **covers** a stage type `t` in `R` (`Realization.Covers`)
when it is injective and `R` evaluates it to `t`: `c` enumerates an actual occurrence of `t`.
Covers survive stage reduction, by the same tuple (`Realization.Covers.reduce`), and an injective
tuple covers exactly its evaluation (`Realization.covers_iff_eval`).  Covers in a transport along
a bijection are the transports of covers (`Realization.covers_map_iff`).  A tuple `c` **extends to a
cover** of a triple `(m, q, f)` — a stage type `q` on `m` points and an embedding
`f : Fin k ↪ Fin m` of coordinates — in `S` (`Realization.ExtendsToCover`) when some tuple `s`
covering `q` in `S` restricts along `f` to `c`; the triple is then a **rooted cover** of `c` in
`S`.  A tuple with a repeated coordinate has no rooted cover
(`Realization.ExtendsToCover.injective`).  The base relations of an expansion are read from its
covers through the base-reduct equation (`Realization.IsExpansionOf.relMap_comp_iff`), so two
covers of one stage type, in expansions of two base structures at any common stage, have the same
atomic type in the base language (`Realization.Covers.sameAtomicType`): the atomic diagram of a
cover is determined by its type.  A model, at any stage, has a cover of a stage type on no points
by the empty tuple (`Realization.IsModel.exists_covers_zero`), since the empty face of every
occurrence is closed; in particular so does every expansion (`ModelExpansion.exists_covers_zero`).

**Received types after reduction.**  A member `q` of the receiving family of `D` at the cutoff
`β` has the same stage reduction to `β` as `D` (`StageType.reduce_eq_of_mem_receivingFamily`):
the cutoff observation at `β` determines the stage reduction to `β`, since capping at `β` and
reduction to `β` have the same equality kernel (`Label.min_eq_min_iff_reduce_eq`).  This is the
only passage from a cutoff observation to a stage reduction used here; it concerns one received
type at a time, and it is not exact projected receiving (semantic contract, item 12).  Hence, with
finite-extension receiving, if `c` covers `t` in `R` and `t` is the face along `g` of a legal
stage type `D` at the stage of `R`, then `c` extends to a cover of the reduction of `D` to a
permitted cutoff `β` that is zero or a limit, with `g`, in the reduction of `R` to `β`
(`Realization.HasFiniteExtensionReceiving.extendsToCover_reduce`).

## Placement

This file belongs to Layer 2 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Ordinal FirstOrder Language Structure baseLanguage

/-! ### Block stages -/

/-- The **block stage** `λ_ξ = ω + ω · ξ` of index `ξ`: the stage at which the block
`[λ_ξ, λ_ξ + ω)` begins. -/
def blockStage (ξ : Ordinal.{u}) : Ordinal.{u} :=
  ω + ω * ξ

/-- The block stage of index `0` is the base stage `ω`. -/
@[simp] theorem blockStage_zero : blockStage (0 : Ordinal.{u}) = ω := by
  simp [blockStage]

/-- The next block stage is one block higher: `λ_{ξ+1} = λ_ξ + ω`. -/
theorem blockStage_add_one (ξ : Ordinal.{u}) : blockStage (ξ + 1) = blockStage ξ + ω := by
  rw [blockStage, blockStage, mul_add_one, add_assoc]

variable {η : Ordinal.{u}} in
/-- `λ_η + n` lies below `λ_{η+1}`. -/
theorem coe_add_lt_blockStage_add_one (n : ℕ) : blockStage η + n < blockStage (η + 1) := by
  rw [blockStage_add_one]; exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 n)

/-- The block stage is `ω · (1 + ξ)`. -/
theorem blockStage_eq_mul (ξ : Ordinal.{u}) : blockStage ξ = ω * (1 + ξ) := by
  rw [blockStage, mul_add, mul_one]

/-- **The reindexing `ξ ↦ 1 + ξ` is onto the positive ordinals.** -/
theorem exists_one_add_eq_iff {β : Ordinal.{u}} : (∃ ξ, 1 + ξ = β) ↔ β ≠ 0 := by
  refine ⟨?_, fun hβ ↦
    ⟨β - 1, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr hβ)⟩⟩
  rintro ⟨ξ, rfl⟩
  exact (lt_of_lt_of_le zero_lt_one le_self_add).ne'

/-- **The reindexing `ξ ↦ 1 + ξ` preserves countability.** -/
theorem one_add_lt_omega_one_iff {ξ : Ordinal.{u}} : 1 + ξ < ω₁ ↔ ξ < ω₁ := by
  refine ⟨fun h ↦ le_add_self.trans_lt h, fun h ↦ ?_⟩
  exact isPrincipal_add_omega 1 (one_lt_omega0.trans omega0_lt_omega_one) h

/-- Every block stage is a limit. -/
theorem isSuccLimit_blockStage (ξ : Ordinal.{u}) : Order.IsSuccLimit (blockStage ξ) := by
  rw [blockStage_eq_mul]
  exact isSuccLimit_mul_left isSuccLimit_omega0 (lt_of_lt_of_le zero_lt_one (le_self_add))

/-- Every block stage is zero or a limit. -/
theorem isSuccPrelimit_blockStage (ξ : Ordinal.{u}) : Order.IsSuccPrelimit (blockStage ξ) :=
  (isSuccLimit_blockStage ξ).isSuccPrelimit

/-- Every block stage is at least the base stage `ω`. -/
theorem omega0_le_blockStage (ξ : Ordinal.{u}) : ω ≤ blockStage ξ :=
  le_self_add

/-- Block stages are strictly increasing. -/
theorem blockStage_strictMono : StrictMono (blockStage : Ordinal.{u} → Ordinal.{u}) :=
  fun _ _ h ↦ add_lt_add_right (mul_lt_mul_iff_right₀ omega0_pos |>.mpr h) _

/-- Block stages are monotone. -/
theorem blockStage_mono : Monotone (blockStage : Ordinal.{u} → Ordinal.{u}) :=
  blockStage_strictMono.monotone

/-- A block stage is below the next one. -/
theorem blockStage_lt_blockStage_add_one (ξ : Ordinal.{u}) :
    blockStage ξ < blockStage (ξ + 1) :=
  blockStage_strictMono (Order.lt_add_one_iff.mpr le_rfl)

/-- The index of a block stage is at most the block stage: `ξ ≤ ω · ξ ≤ ω + ω · ξ`. -/
theorem le_blockStage (ξ : Ordinal.{u}) : ξ ≤ blockStage ξ :=
  (le_mul_right ξ omega0_pos).trans le_add_self

/-- The block stage of a countable index is countable. -/
theorem blockStage_lt_omega_one {ξ : Ordinal.{u}} (hξ : ξ < ω₁) : blockStage ξ < ω₁ :=
  isPrincipal_add_omega 1 omega0_lt_omega_one
    (isPrincipal_mul_omega 1 omega0_lt_omega_one hξ)

/-- The block stage `λ_ξ` is a permitted cutoff at the next block stage `λ_{ξ+1}`. -/
theorem isPermittedCutoff_blockStage (ξ : Ordinal.{u}) :
    Label.IsPermittedCutoff (blockStage (ξ + 1)) (blockStage ξ : Label.{u}) :=
  Label.isPermittedCutoff_coe.mpr (blockStage_lt_blockStage_add_one ξ)

namespace Realization

/-! ### Expansions of a base structure -/

section Expansion

variable {α β : Ordinal.{u}} {M : Type v} {N : Type w}

/-- A realization `R` at stage `α` on the carrier of a base structure `M` is an **expansion** of
`M` when it is a model whose stage reduction to `ω` has `M` as its structure.  It is meaningful
only for `ω ≤ α`, where the reduction to `ω` is the base reduct. -/
structure IsExpansionOf [baseLanguage.{u}.Structure M] (R : Realization.{u, v} α M) : Prop where
  /-- The realization is a model. -/
  isModel : R.IsModel
  /-- The base reduct: the structure of the reduction to `ω` is the base structure. -/
  toStructure_reduce : (R.reduce isSuccLimit_omega0.isSuccPrelimit).toStructure = ‹_›

/-- A tuple `c` **covers** the stage type `t` in `R` when it is injective and `R` evaluates it to
`t`: `c` enumerates an actual occurrence of `t`. -/
def Covers (R : Realization.{u, v} α M) {k : ℕ} (t : StageType.{u} α k) (c : Fin k → M) : Prop :=
  ∃ h : Function.Injective c, R.eval ⟨c, h⟩ = some t

variable {R : Realization.{u, v} α M} {k : ℕ} {t : StageType.{u} α k} {c : Fin k → M}

/-- An injective tuple covers its type. -/
theorem covers_of_eval (u : Fin k ↪ M) (h : R.eval u = some t) : R.Covers t u :=
  ⟨u.injective, h⟩

/-- A cover is injective. -/
theorem Covers.injective (h : R.Covers t c) : Function.Injective c :=
  h.1

/-- The evaluation of a cover is its type. -/
theorem Covers.eval_eq (h : R.Covers t c) : R.eval ⟨c, h.injective⟩ = some t :=
  h.2

/-- **Covers survive stage reduction**, by the same tuple. -/
theorem Covers.reduce (h : R.Covers t c) (hβ : Order.IsSuccPrelimit β) :
    (R.reduce hβ).Covers (t.reduce hβ) c :=
  ⟨h.1, by rw [reduce_eval, h.2, Option.map_some]⟩

/-- An injective tuple covers a stage type exactly when it is evaluated to it. -/
theorem covers_iff_eval (u : Fin k ↪ M) : R.Covers t u ↔ R.eval u = some t :=
  ⟨fun h ↦ h.eval_eq, covers_of_eval u⟩

/-- **A model has a cover of a stage type on no points**, by the empty tuple: the empty face of
any occurrence is closed. -/
theorem IsModel.exists_covers_zero (hR : R.IsModel) :
    ∃ t : StageType.{u} α 0, R.Covers t ![] := by
  obtain ⟨x⟩ := hR.nonempty_occurrence
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    (x.type.isSome_restrictFace_of_zero Function.Embedding.ofIsEmpty)
  refine ⟨t, fun i ↦ i.elim0, ?_⟩
  rw [← ht, ← Realization.eval_face hR.isConsistent x]
  congr 1
  ext i
  exact i.elim0

/-- A tuple `c` **extends to a cover** of a triple `(m, q, f)` in `S` when some tuple `s` covering
`q` in `S` restricts along `f` to `c`. -/
def ExtendsToCover (S : Realization.{u, v} α M) (c : Fin k → M)
    (x : Σ m : ℕ, StageType.{u} α m × (Fin k ↪ Fin m)) : Prop :=
  ∃ s : Fin x.1 → M, s ∘ x.2.2 = c ∧ S.Covers x.2.1 s

/-- A tuple that extends to a cover is injective: a tuple with a repeated coordinate has no rooted
cover. -/
theorem ExtendsToCover.injective {S : Realization.{u, v} β M} {c : Fin k → M}
    {x : Σ m : ℕ, StageType.{u} β m × (Fin k ↪ Fin m)} (h : S.ExtendsToCover c x) :
    Function.Injective c := by
  obtain ⟨s, rfl, hs⟩ := h
  exact hs.injective.comp x.2.2.injective

/-- Covers in a transport are the transports of covers. -/
theorem covers_map_iff (e : M ≃ N) {n : ℕ} {t : StageType.{u} α n} {c : Fin n → N} :
    (R.map e).Covers t c ↔ R.Covers t (e.symm ∘ c) := by
  refine ⟨fun ⟨hc, h⟩ ↦ ⟨e.symm.injective.comp hc, h⟩, fun ⟨hc, h⟩ ↦ ⟨?_, h⟩⟩
  exact (Function.Injective.of_comp (f := e.symm) hc)

/-- Rooted covers in a transport are the transports of rooted covers. -/
theorem extendsToCover_map_iff (e : M ≃ N) {n : ℕ} {c : Fin n → N}
    {x : Σ m : ℕ, StageType.{u} α m × (Fin n ↪ Fin m)} :
    (R.map e).ExtendsToCover c x ↔ R.ExtendsToCover (e.symm ∘ c) x := by
  refine ⟨fun ⟨s, hs, h⟩ ↦ ⟨e.symm ∘ s, ?_, (covers_map_iff e).mp h⟩,
    fun ⟨s, hs, h⟩ ↦ ⟨e ∘ s, ?_, (covers_map_iff e).mpr ?_⟩⟩
  · rw [Function.comp_assoc, hs]
  · rw [Function.comp_assoc, hs, ← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]
  · rwa [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]

/-- **The faces of a cover**: under exact consistency, the face of a cover along an injective
selection `s` of coordinates is evaluated to the face of its type along `s`. -/
theorem Covers.eval_comp (hR : R.IsConsistent) (h : R.Covers t c) {m : ℕ} {s : Fin m → Fin k}
    (hs : Function.Injective s) :
    R.eval ⟨c ∘ s, h.injective.comp hs⟩ = StageType.restrictFace ⟨s, hs⟩ t :=
  hR ⟨c, h.injective⟩ t ⟨s, hs⟩ h.eval_eq

/-- **The base relations of an expansion, read from a cover**: in an expansion `R` of `M`, a
relation `P` holds of a selection `c ∘ s` of the coordinates of a cover `c` of `t` exactly when `s`
is injective and the face of `t` along `s`, reduced to `ω`, is the stage type of `P`. -/
theorem IsExpansionOf.relMap_comp_iff [baseLanguage.{u}.Structure M] (hR : R.IsExpansionOf)
    (h : R.Covers t c) {l : ℕ} (P : baseLanguage.{u}.Relations l) (s : Fin l → Fin k) :
    RelMap P (c ∘ s) ↔ ∃ hs : Function.Injective s,
      (StageType.restrictFace ⟨s, hs⟩ t).map
        (StageType.reduce · isSuccLimit_omega0.isSuccPrelimit) = some (type P) := by
  obtain ⟨hmod, hstr⟩ := hR
  subst hstr
  rw [relMap_toStructure]
  constructor
  · rintro ⟨hcs, he⟩
    have hs : Function.Injective s := Function.Injective.of_comp hcs
    refine ⟨hs, ?_⟩
    rw [reduce_eval, h.eval_comp hmod.isConsistent hs] at he
    exact he
  · rintro ⟨hs, he⟩
    refine ⟨h.injective.comp hs, ?_⟩
    rw [reduce_eval, h.eval_comp hmod.isConsistent hs]
    exact he

/-- **Atomic agreement of covers**: two covers of one stage type, in expansions of two base
structures at a common stage, have the same atomic type in the base language.  Equalities agree
because both covers are injective; a relation holds of a selection of coordinates in either
structure exactly when the reduction to `ω` of the face of the common type along the selection is
the stage type of the relation (`IsExpansionOf.relMap_comp_iff`). -/
theorem Covers.sameAtomicType [baseLanguage.{u}.Structure M] [baseLanguage.{u}.Structure N]
    {S : Realization.{u, w} α N} {d : Fin k → N} (hR : R.IsExpansionOf) (hS : S.IsExpansionOf)
    (hc : R.Covers t c) (hd : S.Covers t d) : SameAtomicType (L := baseLanguage.{u}) c d := by
  intro idx
  cases idx with
  | eq i j => exact hc.injective.eq_iff.trans hd.injective.eq_iff.symm
  | rel P s => exact (hR.relMap_comp_iff hc P s).trans (hS.relMap_comp_iff hd P s).symm

end Expansion

end Realization

/-! ### The type of model expansions -/

section ModelExpansion

variable (M : Type v) [baseLanguage.{u}.Structure M]

/-- The **model expansions** of a base structure `M` to the stage `α`: the realizations at `α` on
the carrier of `M` that are expansions of `M`.  No uniqueness is imposed. -/
abbrev ModelExpansion (α : Ordinal.{u}) : Type (max (u + 1) v) :=
  {R : Realization.{u, v} α M // R.IsExpansionOf}

variable {M} {α β : Ordinal.{u}}

/-- **Reduction of a model expansion**: the stage reduction of an expansion at a stage `α` that is
zero or a limit to a limit stage `β` with `ω ≤ β ≤ α` is an expansion at `β`. -/
noncomputable def ModelExpansion.reduce (e : ModelExpansion M α) (hα : Order.IsSuccPrelimit α)
    (hβ : Order.IsSuccLimit β) (hωβ : ω ≤ β) (hβα : β ≤ α) : ModelExpansion M β :=
  ⟨e.1.reduce hβ.isSuccPrelimit, e.2.isModel.reduce hα hβ hβα, by
    rw [Realization.reduce_reduce _ _ _ hωβ]
    exact e.2.toStructure_reduce⟩

/-- The realization of a reduced expansion is the stage reduction. -/
@[simp] theorem ModelExpansion.reduce_val (e : ModelExpansion M α) (hα : Order.IsSuccPrelimit α)
    (hβ : Order.IsSuccLimit β) (hωβ : ω ≤ β) (hβα : β ≤ α) :
    (e.reduce hα hβ hωβ hβα).1 = e.1.reduce hβ.isSuccPrelimit :=
  rfl

/-- **Reduction of a model expansion between block stages**: for `β ≤ ξ`, the stage reduction of
an expansion at `λ_ξ` to `λ_β`. -/
noncomputable def ModelExpansion.reduceBlock {ξ β : Ordinal.{u}}
    (e : ModelExpansion M (blockStage ξ)) (h : β ≤ ξ) : ModelExpansion M (blockStage β) :=
  e.reduce (isSuccPrelimit_blockStage ξ) (isSuccLimit_blockStage β) (omega0_le_blockStage β)
    (blockStage_mono h)

/-- The realization of an expansion reduced between block stages is the stage reduction. -/
@[simp] theorem ModelExpansion.reduceBlock_val {ξ β : Ordinal.{u}}
    (e : ModelExpansion M (blockStage ξ)) (h : β ≤ ξ) :
    (e.reduceBlock h).1 = e.1.reduce (isSuccPrelimit_blockStage β) :=
  rfl

/-- **Transport of a model expansion** along an isomorphism `e : M ≃[baseLanguage] N` of base
structures: the transport of the realization along the underlying bijection is a model
(`IsModel.map`), and its base reduct is the structure induced by `e`, which is the structure of
`N` (`FirstOrder.Language.Equiv.inducedStructure_eq`).  The carriers may lie in different
universes. -/
def ModelExpansion.map {N : Type w} [baseLanguage.{u}.Structure N]
    (f : ModelExpansion M α) (e : M ≃[baseLanguage.{u}] N) : ModelExpansion N α :=
  ⟨f.1.map (e : M ≃ N), f.2.isModel.map _, by
    rw [Realization.reduce_map, Realization.toStructure_map, f.2.toStructure_reduce,
      e.inducedStructure_eq]⟩

/-- The realization of a transported expansion is the transported realization. -/
@[simp] theorem ModelExpansion.map_val {N : Type w} [baseLanguage.{u}.Structure N]
    (f : ModelExpansion M α) (e : M ≃[baseLanguage.{u}] N) : (f.map e).1 = f.1.map (e : M ≃ N) :=
  rfl

/-- Transport along the identity isomorphism is the identity. -/
@[simp] theorem ModelExpansion.map_refl (f : ModelExpansion M α) :
    f.map (Language.Equiv.refl baseLanguage.{u} M) = f :=
  Subtype.ext (Realization.map_refl f.1)

/-- Transport along an isomorphism and then along its inverse is the identity. -/
@[simp] theorem ModelExpansion.map_symm_map {N : Type w} [baseLanguage.{u}.Structure N]
    (f : ModelExpansion M α) (e : M ≃[baseLanguage.{u}] N) : (f.map e).map e.symm = f :=
  Subtype.ext (Realization.map_symm_map f.1 (e : M ≃ N))

/-- **An expansion has a cover of a stage type on no points**, since it is a model
(`Realization.IsModel.exists_covers_zero`). -/
theorem ModelExpansion.exists_covers_zero (e : ModelExpansion M α) :
    ∃ t : StageType.{u} α 0, e.1.Covers t ![] :=
  e.2.isModel.exists_covers_zero

/-! ### Model expansions at the base stage -/

/-- **An expansion at the base stage is the realization of the base structure**: its reduction
to `ω` is itself, so its structure is the base structure, and a realization with legal types is
the realization of its structure (`baseLanguage.toRealization_toStructure`). -/
theorem ModelExpansion.val_eq_toRealization (e : ModelExpansion M (ω : Ordinal.{u})) :
    e.1 = toRealization M := by
  obtain ⟨R, hR⟩ := e
  have h := hR.toStructure_reduce
  rw [Realization.reduce_self] at h
  -- the realization of `⟨R, hR⟩` is `R`; unfold the subtype projection before rewriting the
  -- base structure, which also occurs in the type of `hR`
  change R = toRealization M
  rw [← h]
  exact (toRealization_toStructure hR.isModel.hasLegalTypes).symm

/-- **The realization of the base structure is the base reduct of an expansion**: for a model
expansion `e` of `M` at any stage, the realization of `M` at `ω` is the stage reduction of `e` to
`ω`.  At the base stage this is `ModelExpansion.val_eq_toRealization`. -/
theorem ModelExpansion.toRealization_eq_reduce (e : ModelExpansion M α) :
    toRealization M = e.1.reduce isSuccLimit_omega0.isSuccPrelimit := by
  obtain ⟨R, hR⟩ := e
  have h := hR.toStructure_reduce
  -- the realization of `⟨R, hR⟩` is `R`; unfold the subtype projection before rewriting the
  -- base structure, which also occurs in the type of `hR`
  change toRealization M = R.reduce _
  rw [← h]
  exact toRealization_toStructure (hR.isModel.hasLegalTypes.reduce _)

/-- **A supported tuple is typed in every expansion**: a tuple supported in the realization of
`M` at `ω` has a type in every model expansion of `M`. -/
theorem ModelExpansion.isSome_eval (e : ModelExpansion M α) {n : ℕ} {u : Fin n ↪ M}
    (hu : ((toRealization M).eval u).isSome) : (e.1.eval u).isSome := by
  rwa [e.toRealization_eq_reduce, Realization.isSome_reduce_eval] at hu

/-- **At most one model expansion at the base stage.** -/
instance ModelExpansion.instSubsingletonOmega :
    Subsingleton (ModelExpansion M (ω : Ordinal.{u})) :=
  ⟨fun e e' ↦ Subtype.ext (e.val_eq_toRealization.trans e'.val_eq_toRealization.symm)⟩

/-- **Model expansions at the base stage**: a type assignment has a model expansion to `ω`
exactly when its realization is a model; the expansion is then that realization. -/
theorem ModelExpansion.nonempty_omega_iff (hT : IsTypeAssignment M) :
    Nonempty (ModelExpansion M (ω : Ordinal.{u})) ↔ (toRealization M).IsModel :=
  ⟨fun ⟨e⟩ ↦ e.val_eq_toRealization ▸ e.2.isModel, fun h ↦
    ⟨⟨toRealization M, h, by rw [Realization.reduce_self]; exact toStructure_toRealization hT⟩⟩⟩

end ModelExpansion

/-! ### Countable carriers have countable stages -/

namespace Realization

variable {α : Ordinal.{u}} {M : Type v}

/-- The labels of a realization on a countable carrier are countably many: each of the countably
many injective tuples has at most one type, with finitely many cells. -/
theorem countable_setOf_label [Countable M] (R : Realization.{u, v} α M) :
    {ℓ : Label.{u} | ∃ (n : ℕ) (t : Fin n ↪ M) (p : StageType.{u} α n) (d : Fin p.card),
      R.eval t = some p ∧ p.label d = ℓ}.Countable := by
  have h : {ℓ : Label.{u} | ∃ (n : ℕ) (t : Fin n ↪ M) (p : StageType.{u} α n) (d : Fin p.card),
      R.eval t = some p ∧ p.label d = ℓ} = ⋃ (n : ℕ) (t : Fin n ↪ M),
        {ℓ | ∃ (p : StageType.{u} α n) (d : Fin p.card), R.eval t = some p ∧ p.label d = ℓ} := by
    ext
    simp
  have (n : ℕ) : Countable (Fin n ↪ M) :=
    Function.Injective.countable (DFunLike.coe_injective (F := Fin n ↪ M))
  rw [h]
  refine Set.countable_iUnion fun n ↦ Set.countable_iUnion fun t ↦ ?_
  cases ht : R.eval t with
  | none => simp
  | some p =>
    refine (Set.finite_range p.label).countable.mono ?_
    rintro ℓ ⟨q, d, hq, rfl⟩
    cases hq
    exact ⟨d, rfl⟩

/-- A label in `[λ_ζ, λ_ζ + ω)` that is below `λ_ζ' + ω` has `ζ ≤ ζ'`: the blocks of distinct
block stages are disjoint. -/
theorem le_of_coe_blockStage_le_of_lt {ζ ζ' : Ordinal.{u}} {ℓ : Label.{u}}
    (h : (blockStage ζ : Label.{u}) ≤ ℓ)
    (h' : ℓ < ((blockStage ζ' + ω : Ordinal.{u}) : Label.{u})) : ζ ≤ ζ' := by
  rw [← blockStage_add_one] at h'
  have : blockStage ζ < blockStage (ζ' + 1) := by exact_mod_cast h.trans_lt h'
  exact Order.lt_add_one_iff.mp (blockStage_strictMono.lt_iff_lt.mp this)

/-- **A model on a countable carrier has a countable stage.**  Otherwise, over a fixed
occurrence, the uniformity clause at each block stage `λ_ζ` with `ζ < ω₁` gives a label in the
block `[λ_ζ, λ_ζ + ω)`; the blocks are disjoint, so these are `ℵ₁` many distinct labels of the
realization, which has only countably many (`countable_setOf_label`). -/
theorem IsModel.lt_omega_one [Countable M] {R : Realization.{u, v} α M} (hR : R.IsModel) :
    α < ω₁ := by
  classical
  by_contra hα
  push Not at hα
  obtain ⟨x⟩ := hR.nonempty_occurrence
  have hu (ζ : Set.Iio (ω₁ : Ordinal.{u})) := hR.uniformity x (blockStage ζ.1)
    (isSuccPrelimit_blockStage _) ((blockStage_lt_omega_one ζ.2).trans_le hα)
  choose t _ q hq hqe using hu
  choose d hd using hq
  let f : Ordinal.{u} → Label.{u} := fun ζ ↦
    if h : ζ < ω₁ then (q ⟨ζ, h⟩).label (d ⟨ζ, h⟩) else ⊥
  have hcount : (Set.Iio (ω₁ : Ordinal.{u})).Countable := by
    refine Set.MapsTo.countable_of_injOn (f := f) ?_ ?_ (countable_setOf_label R)
    · intro ζ hζ
      simp only [f, show ζ < ω₁ from hζ, ↓reduceDIte]
      exact ⟨_, _, _, _, hqe _, rfl⟩
    · intro ζ hζ ζ' hζ' h
      simp only [f, show ζ < ω₁ from hζ, show ζ' < ω₁ from hζ', ↓reduceDIte] at h
      have h1 := hd ⟨ζ, hζ⟩
      have h2 := hd ⟨ζ', hζ'⟩
      rw [h] at h1
      exact le_antisymm (le_of_coe_blockStage_le_of_lt h1.1 h2.2)
        (le_of_coe_blockStage_le_of_lt h2.1 h1.2)
  have := Cardinal.le_aleph0_iff_set_countable.mpr hcount
  rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega, Cardinal.lift_aleph] at this
  simp at this

end Realization

/-- **No model expansions at uncountable stages on countable carriers**: a model on a countable
carrier has a countable stage (`Realization.IsModel.lt_omega_one`). -/
theorem ModelExpansion.isEmpty_of_omega_one_le {M : Type v} [baseLanguage.{u}.Structure M]
    [Countable M] {α : Ordinal.{u}} (h : ω₁ ≤ α) : IsEmpty (ModelExpansion M α) :=
  ⟨fun e ↦ (e.2.isModel.lt_omega_one.trans_le h).false⟩

/-! ### Received types after reduction -/

/-- **The cutoff observation at `β` determines the stage reduction to `β`**: a member of the
receiving family of `D` at the cutoff `β` has the same stage reduction to `β` as `D`. -/
theorem StageType.reduce_eq_of_mem_receivingFamily {α β : Ordinal.{u}} {n : ℕ}
    {D q : StageType.{u} α n} (hβ : Order.IsSuccPrelimit β)
    (hq : q ∈ StageType.receivingFamily D (β : Label.{u})) : q.reduce hβ = D.reduce hβ :=
  StageType.ext hq.1 fun i j hij ↦ Label.min_eq_min_iff_reduce_eq.mp (hq.2 i j hij)

namespace Realization

variable {α β : Ordinal.{u}} {M : Type v} {k : ℕ}

/-- **Realizing a donor's reduction**: with finite-extension receiving, if `c` covers `t` in `R`
and `t` is the face along `g` of a legal stage type `D` at the stage of `R`, then the reduction of
`D` to a permitted cutoff `β` that is zero or a limit, with `g`, is a rooted cover of `c` in the
reduction of `R` to `β`. -/
theorem HasFiniteExtensionReceiving.extendsToCover_reduce {R : Realization.{u, v} α M}
    (hrec : R.HasFiniteExtensionReceiving) (hβ : Order.IsSuccPrelimit β)
    (hβα : Label.IsPermittedCutoff α (β : Label.{u})) {t : StageType.{u} α k} {c : Fin k → M}
    (hc : R.Covers t c) {m : ℕ} {D : StageType.{u} α m} {g : Fin k ↪ Fin m} (hD : D.IsLegal)
    (hg : StageType.restrictFace g D = some t) :
    (R.reduce hβ).ExtendsToCover c ⟨m, D.reduce hβ, g⟩ := by
  obtain ⟨u, hu, Q, hQ, huQ⟩ := hrec ⟨c, hc.injective⟩ t hc.eval_eq D g hD hg β hβα
  refine ⟨u, funext fun i ↦ DFunLike.congr_fun hu i, covers_of_eval u ?_⟩
  rw [reduce_eval, huQ, Option.map_some, StageType.reduce_eq_of_mem_receivingFamily hβ hQ]

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.ExactAge
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Karp.CountableCorollary
-- import VaughtConjecture.Geometry.ConvexGeometry
-- import VaughtConjecture.Realization.Basic
-- import VaughtConjecture.Realization.Expansion
-- import VaughtConjecture.Realization.Hull
-- import VaughtConjecture.Realization.Model

/-!
# Exact receiving within an age, and the exact-age comparison

Roadmap, Layer 4 (terminal classification by exact ages: two countable exactly consistent
covering realizations with the same exact age and exact receiving are isomorphic, by
back-and-forth over literal roots, one point at a time along a chain of closed sets); semantic
contract, items 4, 8 and 12.  This file proves the form for expansions of base structures: the
isomorphism is one of the base structures, which is what the count of the successor losses needs;
an isomorphism of the realizations themselves is not proved here.  The chain of closed sets
enters through the passage from one-point to multi-point exact receiving, not in the
back-and-forth itself.

**Exact receiving within an age.**  Let `A m` be a set of stage types on `m` points, for every
`m`.  A realization `R` has **exact receiving within `A`** (`Realization.ExactReceivingWithin`)
when, over every cover `c` of a stage type `t` and for every `D ∈ A m` restricting to `t` along
an embedding `g` of coordinates, some cover `u` of `D` itself extends `c` along `g`
(`u ∘ g = c`).  The received type is the donor, with no cutoff: this is the exact form of
receiving, not finite-extension receiving at a permitted cutoff
(`Realization.HasFiniteExtensionReceiving`), whose received type only agrees with the donor below
the cutoff.  The donors may add several points at once.  When `R` is exactly consistent
(`Realization.IsConsistent`) and `A` is closed under the face maps, the one-point form (donors
on one more point, along the initial segment) gives the multi-point
form (`ExactReceivingWithin.of_one_point`): the image of `g` is a closed face of `D`, and the
closed faces form a convex geometry, so a chain of closed sets, each one point larger than the
last (`Geometry.IsConvexGeometry.exists_insert_mem`), leads from the image of `g` to all points
of `D`; each step is one-point receiving of a face of `D`, which lies in `A`.  Exact receiving is
invariant under transport along bijections of carriers (`exactReceivingWithin_map_iff`).  Exact
receiving within the family of all legal stage types gives finite-cut receiving
(`ExactReceivingWithin.hasFiniteCutReceiving`): the donor itself is received, and it lies in each
of its receiving families.

**The pointed form.**  For a **core** `x₀ : Fin k₀ → M`, the families are indexed also by the
position of the core: `A m ι` for `ι : Fin k₀ ↪ Fin m`.  Exact receiving within `A` at `x₀`
(`Realization.ExactReceivingWithinAt`) asks the same only over the covers `c` containing the core
at positions `ι` (`c ∘ ι = x₀`), for the donors in `A m (ι.trans g)`.  Exact receiving within
`A` gives exact receiving within `A` at every core
(`ExactReceivingWithin.exactReceivingWithinAt`).

**The comparison.**  Two tuples `a` of `M` and `b` of `N` are **matched through covers** at the
cores `x₀`, `y₀` (`Realization.CoverMatch`) when there are covers `x` in `R` and `y` in `R'` of
one common stage type, containing the cores at common positions, and a common selector `s` of
coordinates with `a = x ∘ s` and `b = y ∘ s`.  The selector need not be injective, so repeated
coordinates are matched, and the empty tuples are matched as soon as the cores cover a common
type.  For expansions `R` of `M` and `R'` of `N` (`Realization.IsExpansionOf`), matched tuples
have the same atomic type in the base language (`Realization.Covers.sameAtomicType`,
`SameAtomicType.relabel`).  If every actual type of a cover containing the core lies in the
pointed age (**age inclusion**) and `R'` has exact receiving within it at its core, a new point
`m` of `M` is matched (`CoverMatch.exists_snoc`): cover `x` followed by `m` by a typed tuple `u`
with this initial segment (`Realization.IsCovering.exists_castAdd`, as in the forth step of
condition 3 of the reduction of the main theorem to expansion domains, the comparison of two
models in one expansion domain, `Expansion.exists_extend_covers`); its type `D` is in the age
and restricts to the common type along the coordinates
of `x` (`Realization.Covers.eval_comp`), and exact receiving gives a cover of `D` in `R'`
extending `y`.  Symmetrically for a new point of `N`.  So the matched tuples form a
back-and-forth system, and InfinitaryLogic's countable back-and-forth construction
(`PotentialIso.ofExtensionFamily` and `PotentialIso.countable_toEquiv_graph`, the form of
`countable_extensionFamily_implies_iso` that records where each point is sent) gives an
isomorphism of the base structures of countable carriers, which carries the core `x₀` to `y₀`
because every matched pair does
(`exists_equiv_comp_eq_of_exactReceivingWithinAt`).  The unpointed form
(`exists_equiv_comp_eq_of_exactReceivingWithin`, `nonempty_equiv_of_exactReceivingWithin`) starts
from any two covers of one common type.

**The rooted back-and-forth family.**  The matched tuples form, before any countability enters,
a potential isomorphism of the base structures (`Realization.rootedPotentialIso`, whose
family is `Realization.CoverMatch`, `Realization.mem_rootedPotentialIso_family`); its empty pair
is `CoverMatch.zero`, and the cores themselves form one of its pairs (`CoverMatch.root`).  The
carriers may lie in different universes.  Directly from it, matched tuples are back-and-forth
equivalent in the base language at every ordinal (`CoverMatch.bfEquiv`, InfinitaryLogic's
`PotentialIso.family_bfEquiv`) and satisfy the same infinitary formulas of the base language,
over any branching carrier (`CoverMatch.realize_formulaInf_iff`, InfinitaryLogic's
`BFEquiv_implies_agreeQR`).  Root compatibility of matched tuples, `a i = x₀ j ↔ b i = y₀ j`, is
proved (`CoverMatch.root_compatible`, `Realization.coverMatchRootCompatibleTarget`).  Countability
is used only afterwards, to obtain isomorphisms: the pointed comparison applies InfinitaryLogic's
countable back-and-forth construction to the rooted family and reads the core off its graph by
root compatibility.

Age inclusion is needed: exact receiving within a family missing the actual types is no
constraint at all (the empty family, `VaughtConjecture.Continuation.ExactAgeExamples`).  A root
whose type lies outside a face-closed family has no coface in it, so the forth step has no donor.

**Chart homogeneity.**  For `M = N` the comparison gives an automorphism of the base structure
carrying any cover of a stage type to any other cover of the same type
(`exists_automorphism_comp_eq_of_exactReceivingWithin`).  Chart homogeneity is thus derived from
exact receiving and age inclusion, not assumed; it is a by-product, not an input of the
comparison.

Everything here is unconditional.  The comparisons that use it, for the rigid-core, residual,
and hollow terminal models, and the countability of the successor losses that follows from them
are still to be proved; so are the exact receiving statements they need ((R1), (R2), (R3) of the
table of Layer 3).  Nothing here concerns the uniqueness or coherence of expansions, and no
characteristic arity is used.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Finset FirstOrder Language Structure

namespace Realization

variable {α : Ordinal.{u}} {M : Type v} {N : Type w} {k₀ : ℕ}

/-! ### Exact receiving within an age -/

section Receiving

variable (R : Realization.{u, v} α M)

/-- **Exact receiving within `A`**: over every cover `c` of a stage type `t`, every donor `D ∈ A m`
restricting to `t` along an embedding `g` of coordinates is the type of a cover `u` with
`u ∘ g = c`. -/
def ExactReceivingWithin (A : ∀ m, Set (StageType.{u} α m)) : Prop :=
  ∀ ⦃n m : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
    ∀ (D : StageType.{u} α m) (g : Fin n ↪ Fin m), D ∈ A m →
      StageType.restrictFace g D = some t → ∃ u : Fin m → M, R.Covers D u ∧ u ∘ g = c

/-- **Exact receiving within a pointed age at a core** `x₀`: exact receiving over the covers
containing the core at positions `ι`, for the donors in `A m (ι.trans g)`. -/
def ExactReceivingWithinAt (x₀ : Fin k₀ → M) (A : ∀ m, (Fin k₀ ↪ Fin m) → Set (StageType.{u} α m)) :
    Prop :=
  ∀ ⦃n m : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M) (ι : Fin k₀ ↪ Fin n), R.Covers t c →
    c ∘ ι = x₀ → ∀ (D : StageType.{u} α m) (g : Fin n ↪ Fin m), D ∈ A m (ι.trans g) →
      StageType.restrictFace g D = some t → ∃ u : Fin m → M, R.Covers D u ∧ u ∘ g = c

variable {R} {A : ∀ m, Set (StageType.{u} α m)}

/-- Exact receiving within an age gives exact receiving within it at every core. -/
theorem ExactReceivingWithin.exactReceivingWithinAt (h : R.ExactReceivingWithin A)
    (x₀ : Fin k₀ → M) : R.ExactReceivingWithinAt x₀ fun m _ ↦ A m :=
  fun _ _ t c _ hc _ D g hD hg ↦ h t c hc D g hD hg

/-- A cover of a stage type `t` along a bijection `e` of coordinates covers the type that `t`
reindexes. -/
private theorem covers_comp_symm (hR : R.IsConsistent) {n : ℕ} {D t : StageType.{u} α n}
    {c : Fin n → M} (hc : R.Covers t c) (e : Fin n ≃ Fin n) (ht : D.reindex e = t) :
    R.Covers D (c ∘ e.symm) := by
  subst ht
  refine ⟨hc.injective.comp e.symm.injective, ?_⟩
  have h := eval_equiv_trans_of_eval hR hc.eval_eq e.symm
  rw [StageType.reindex_reindex, Equiv.symm_trans_self, StageType.reindex_refl] at h
  exact h

/-- The image of `Fin.snoc g x` is the image of `g` with `x` added. -/
private theorem map_univ_snoc {n m : ℕ} (g : Fin n ↪ Fin m) (x : Fin m)
    (h : Function.Injective (Fin.snoc (α := fun _ ↦ Fin m) g x)) :
    univ.map ⟨_, h⟩ = insert x (univ.map g) := by
  ext y
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_insert,
    Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
  tauto

/-- One-point exact receiving along a chain of closed sets: by induction on the number of points
of the donor outside the image of `g`. -/
private theorem exists_covers_of_one_point (hR : R.IsConsistent)
    (hA : ∀ ⦃m k : ℕ⦄ (D : StageType.{u} α m) (f : Fin k ↪ Fin m) (p : StageType.{u} α k),
      D ∈ A m → StageType.restrictFace f D = some p → p ∈ A k)
    (h1 : ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
      ∀ D ∈ A (n + 1), StageType.restrictFace Fin.castSuccEmb D = some t →
        ∃ u : Fin (n + 1) → M, R.Covers D u ∧ u ∘ Fin.castSucc = c) {m : ℕ}
    (D : StageType.{u} α m) (hD : D ∈ A m) :
    ∀ (k n : ℕ), n + k = m → ∀ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
      ∀ g : Fin n ↪ Fin m, StageType.restrictFace g D = some t →
        ∃ u : Fin m → M, R.Covers D u ∧ u ∘ g = c := by
  intro k
  induction k with
  | zero =>
    intro n hn t c hc g hg
    subst hn
    -- `g` is a bijection; `t` is `D` reindexed along it
    have hb : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, rfl⟩
    let e : Fin (n + 0) ≃ Fin (n + 0) := Equiv.ofBijective g hb
    have hge : g = e.toEmbedding := by ext; rfl
    rw [hge, StageType.restrictFace_equiv, Option.some_inj] at hg
    refine ⟨c ∘ e.symm, covers_comp_symm hR hc e hg, funext fun i ↦ ?_⟩
    simp [hge]
  | succ k ih =>
    intro n hn t c hc g hg
    obtain ⟨hgf, -⟩ := (StageType.restrictFace_eq_some_iff D g).mp hg
    have hlt : univ.map g ⊂ univ := by
      refine ssubset_univ_iff.mpr fun he ↦ ?_
      have := card_map (s := (univ : Finset (Fin n))) g
      rw [he, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at this
      omega
    obtain ⟨x, -, hx, hxf⟩ := D.isPlan.isConvexGeometry.exists_insert_mem hgf D.univ_mem_faces hlt
    have hxg : x ∉ Set.range g := fun ⟨i, hi⟩ ↦ hx (hi ▸ mem_map_of_mem g (mem_univ i))
    have hinj : Function.Injective (Fin.snoc (α := fun _ ↦ Fin m) g x) :=
      Fin.snoc_injective_of_injective g.injective hxg
    let g' : Fin (n + 1) ↪ Fin m := ⟨_, hinj⟩
    have hg'f : univ.map g' ∈ D.toCellScheme.faces := by rwa [map_univ_snoc g x hinj]
    have hcg : Fin.castSuccEmb.trans g' = g := by ext i; simp [g']
    have hD' : StageType.restrictFace Fin.castSuccEmb (D.comap g' hg'f) = some t := by
      rw [StageType.restrictFace_trans D g' _ (StageType.restrictFace_of_mem D g' hg'f), hcg, hg]
    obtain ⟨c', hc', hc'c⟩ :=
      h1 t c hc _ (hA D g' _ hD (StageType.restrictFace_of_mem D g' hg'f)) hD'
    obtain ⟨u, hu, hug⟩ := ih (n + 1) (by omega) _ c' hc' g'
      (StageType.restrictFace_of_mem D g' hg'f)
    refine ⟨u, hu, ?_⟩
    rw [← hcg, ← hc'c, ← hug]
    rfl

/-- **One-point exact receiving gives exact receiving** within a family closed under the face
maps.  The image of `g` is a closed face of the donor `D`; a chain of closed faces, each one point
larger than the last (`Geometry.IsConvexGeometry.exists_insert_mem`), leads to all points of `D`,
and each step receives the face of `D` on one more point, which lies in `A`.  At the end the
embedding is a bijection and the cover is reindexed (`Realization.eval_equiv_trans_of_eval`,
which uses exact consistency).  Closure under reindexing is not needed. -/
theorem ExactReceivingWithin.of_one_point (hR : R.IsConsistent)
    (hA : ∀ ⦃m k : ℕ⦄ (D : StageType.{u} α m) (f : Fin k ↪ Fin m) (p : StageType.{u} α k),
      D ∈ A m → StageType.restrictFace f D = some p → p ∈ A k)
    (h1 : ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
      ∀ D ∈ A (n + 1), StageType.restrictFace Fin.castSuccEmb D = some t →
        ∃ u : Fin (n + 1) → M, R.Covers D u ∧ u ∘ Fin.castSucc = c) :
    R.ExactReceivingWithin A := by
  intro n m t c hc D g hD hg
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding g
  exact exists_covers_of_one_point hR hA h1 D hD (m - n) n (by omega) t c hc g hg

/-! ### Transport -/

/-- **Transport of exact receiving** along a bijection of carriers. -/
theorem ExactReceivingWithin.map (h : R.ExactReceivingWithin A) (e : M ≃ N) :
    (R.map e).ExactReceivingWithin A := by
  intro n m t c hc D g hD hg
  obtain ⟨u, hu, hug⟩ := h t _ ((covers_map_iff e).mp hc) D g hD hg
  refine ⟨e ∘ u, (covers_map_iff e).mpr ?_, ?_⟩
  · simpa [Function.comp_def] using hu
  · rw [Function.comp_assoc, hug, ← Function.comp_assoc, e.self_comp_symm, Function.id_comp]

/-- **Exact receiving is invariant under transport.** -/
@[simp] theorem exactReceivingWithin_map_iff (e : M ≃ N) :
    (R.map e).ExactReceivingWithin A ↔ R.ExactReceivingWithin A :=
  ⟨fun h ↦ map_symm_map R e ▸ h.map e.symm, fun h ↦ h.map e⟩

/-! ### Finite-cut receiving -/

/-- **Exact receiving of legal donors gives finite-cut receiving**: the donor itself is received,
and it lies in each of its receiving families. -/
theorem ExactReceivingWithin.hasFiniteCutReceiving
    (h : R.ExactReceivingWithin fun m ↦ {D : StageType.{u} α m | D.IsLegal}) :
    R.HasFiniteCutReceiving := by
  intro x d hd c _
  obtain ⟨u, hu, hug⟩ := h x.type x.tuple (covers_of_eval _ x.eval_tuple) d Fin.castSuccEmb hd.1
    hd.2
  exact ⟨⟨u, hu.injective⟩, Function.Embedding.ext (congrFun hug), d,
    StageType.self_mem_receivingFamily d c, hu.eval_eq⟩

end Receiving

/-! ### Tuples matched through covers -/

section Match

variable (R : Realization.{u, v} α M) (R' : Realization.{u, w} α N)

/-- Tuples `a` of `M` and `b` of `N` are **matched through covers** at the cores `x₀` and `y₀`:
some covers `x` in `R` and `y` in `R'` of one common stage type contain the cores at common
positions `ι`, and a common selector `s` of coordinates gives `a = x ∘ s` and `b = y ∘ s`. -/
def CoverMatch (x₀ : Fin k₀ → M) (y₀ : Fin k₀ → N) (n : ℕ) (a : Fin n → M) (b : Fin n → N) :
    Prop :=
  ∃ (k : ℕ) (t : StageType.{u} α k) (x : Fin k → M) (y : Fin k → N) (ι : Fin k₀ ↪ Fin k)
    (s : Fin n → Fin k), R.Covers t x ∧ R'.Covers t y ∧ x ∘ ι = x₀ ∧ y ∘ ι = y₀ ∧ a = x ∘ s ∧
      b = y ∘ s

variable {R R'} {x₀ : Fin k₀ → M} {y₀ : Fin k₀ → N}

/-- The cores are matched, and with them the empty tuples, once they cover a common type. -/
theorem CoverMatch.zero {p : StageType.{u} α k₀} (h₀ : R.Covers p x₀) (h₀' : R'.Covers p y₀) :
    CoverMatch R R' x₀ y₀ 0 Fin.elim0 Fin.elim0 :=
  ⟨k₀, p, x₀, y₀, Function.Embedding.refl _, Fin.elim0, h₀, h₀', rfl, rfl,
    funext fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩

/-- The cores themselves are matched, once they cover a common type: the covers are the cores,
and the selector is the identity. -/
theorem CoverMatch.root {p : StageType.{u} α k₀} (h₀ : R.Covers p x₀) (h₀' : R'.Covers p y₀) :
    CoverMatch R R' x₀ y₀ k₀ x₀ y₀ :=
  ⟨k₀, p, x₀, y₀, Function.Embedding.refl _, id, h₀, h₀', rfl, rfl, rfl, rfl⟩

/-- **Target: root compatibility of matched tuples.**  If `a` and `b` are matched through covers
at the cores `x₀` and `y₀`, then a coordinate `a i` is the core point `x₀ j` exactly when `b i` is
the core point `y₀ j`.  No countability, expansion, age or receiving hypothesis enters.  Proved
(`Realization.coverMatchRootCompatibleTarget`). -/
def CoverMatchRootCompatibleTarget : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type v⦄ ⦃N : Type w⦄ ⦃k₀ : ℕ⦄ (R : Realization.{u, v} α M)
    (R' : Realization.{u, w} α N) (x₀ : Fin k₀ → M) (y₀ : Fin k₀ → N) ⦃n : ℕ⦄ ⦃a : Fin n → M⦄
    ⦃b : Fin n → N⦄, CoverMatch R R' x₀ y₀ n a b →
      ∀ (i : Fin n) (j : Fin k₀), a i = x₀ j ↔ b i = y₀ j

/-- **Root compatibility of matched tuples**: a coordinate `a i` is the core point `x₀ j` exactly
when `b i` is the core point `y₀ j`.  Both sides say that the selector sends `i` to the position
of the core point `j`, by injectivity of the two covers. -/
theorem CoverMatch.root_compatible {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : CoverMatch R R' x₀ y₀ n a b) (i : Fin n) (j : Fin k₀) : a i = x₀ j ↔ b i = y₀ j := by
  obtain ⟨k, t, x, y, ι, s, hx, hy, rfl, rfl, rfl, rfl⟩ := h
  exact hx.injective.eq_iff.trans hy.injective.eq_iff.symm

/-- **Root compatibility of matched tuples**, the target form (`CoverMatch.root_compatible`). -/
theorem coverMatchRootCompatibleTarget : CoverMatchRootCompatibleTarget.{u, v, w} :=
  fun _ _ _ _ _ _ _ _ _ _ _ h ↦ h.root_compatible

/-- Matching is symmetric. -/
theorem CoverMatch.symm {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : CoverMatch R R' x₀ y₀ n a b) : CoverMatch R' R y₀ x₀ n b a := by
  obtain ⟨k, t, x, y, ι, s, hx, hy, hxι, hyι, ha, hb⟩ := h
  exact ⟨k, t, y, x, ι, s, hy, hx, hyι, hxι, hb, ha⟩

/-- **Matched tuples have the same atomic type** in the base language, for expansions at a
common stage (`Realization.Covers.sameAtomicType`). -/
theorem CoverMatch.sameAtomicType [baseLanguage.{u}.Structure M] [baseLanguage.{u}.Structure N]
    (he : R.IsExpansionOf) (he' : R'.IsExpansionOf) {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : CoverMatch R R' x₀ y₀ n a b) : SameAtomicType (L := baseLanguage.{u}) a b := by
  obtain ⟨k, t, x, y, ι, s, hx, hy, -, -, rfl, rfl⟩ := h
  exact (Covers.sameAtomicType he he' hx hy).relabel s

/-- **Forth**: under exact consistency and covering of `R`, age inclusion for `R` and exact
receiving within the pointed age for `R'`, a matched pair extends by any point of `M`.  A point
among the coordinates of the cover is matched by the selector; any other is covered with the
cover by a typed tuple of `R`, whose type is received exactly in `R'`. -/
theorem CoverMatch.exists_snoc (hR : R.IsConsistent) (hc : R.IsCovering)
    {A : ∀ m, (Fin k₀ ↪ Fin m) → Set (StageType.{u} α m)}
    (hage : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (ι : Fin k₀ ↪ Fin m) (D : StageType.{u} α m),
      R.eval s = some D → ⇑s ∘ ι = x₀ → D ∈ A m ι)
    (hr' : R'.ExactReceivingWithinAt y₀ A) {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : CoverMatch R R' x₀ y₀ n a b) (m : M) :
    ∃ m' : N, CoverMatch R R' x₀ y₀ (n + 1) (Fin.snoc a m) (Fin.snoc b m') := by
  obtain ⟨k, t, x, y, ι, s, hx, hy, hxι, hyι, rfl, rfl⟩ := h
  by_cases hm : m ∈ Set.range x
  · obtain ⟨i, rfl⟩ := hm
    exact ⟨y i, k, t, x, y, ι, Fin.snoc s i, hx, hy, hxι, hyι, (Fin.comp_snoc x s i).symm,
      (Fin.comp_snoc y s i).symm⟩
  have hinj : Function.Injective (Fin.snoc x m : Fin (k + 1) → M) :=
    Fin.snoc_injective_of_injective hx.injective hm
  obtain ⟨k₂, u, hu, hsome⟩ := hc.exists_castAdd hR ⟨Fin.snoc x m, hinj⟩
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hsome
  have hu' (i : Fin (k + 1)) : u (Fin.castAdd k₂ i) = (Fin.snoc x m : Fin (k + 1) → M) i :=
    DFunLike.congr_fun hu i
  -- the face of the coordinates of `x`
  let g : Fin k ↪ Fin (k + 1 + k₂) := Fin.castSuccEmb.trans (Fin.castAddEmb k₂)
  have hgu : ⇑u ∘ ⇑g = x := funext fun i ↦ by simpa [g] using hu' i.castSucc
  have hgD : StageType.restrictFace g D = some t := by
    rw [← hR u D g hD, ← hx.eval_eq]
    congr 1
    ext i
    exact congrFun hgu i
  have hDA : D ∈ A _ (ι.trans g) := hage u (ι.trans g) D hD (by
    rw [Function.Embedding.coe_trans, ← Function.comp_assoc, hgu, hxι])
  obtain ⟨u', hu'D, hgu'⟩ := hr' t y ι hy hyι D g hDA hgD
  refine ⟨u' (Fin.castAdd k₂ (Fin.last k)), k + 1 + k₂, D, u, u', ι.trans g,
    Fin.snoc (g ∘ s) (Fin.castAdd k₂ (Fin.last k)), covers_of_eval u hD, hu'D, ?_, ?_, ?_, ?_⟩
  · rw [Function.Embedding.coe_trans, ← Function.comp_assoc, hgu, hxι]
  · rw [Function.Embedding.coe_trans, ← Function.comp_assoc, hgu', hyι]
  · rw [Fin.comp_snoc, ← Function.comp_assoc, hgu]
    simpa using (hu' (Fin.last k)).symm
  · rw [Fin.comp_snoc, ← Function.comp_assoc, hgu']

end Match

/-! ### The rooted back-and-forth family -/

section Rooted

universe uι uβ

variable [baseLanguage.{u}.Structure M] [baseLanguage.{u}.Structure N]
  {R : Realization.{u, v} α M} {R' : Realization.{u, w} α N} {x₀ : Fin k₀ → M} {y₀ : Fin k₀ → N}
  {p : StageType.{u} α k₀} {A : ∀ m, (Fin k₀ ↪ Fin m) → Set (StageType.{u} α m)}

/-- **The rooted back-and-forth family** of two expansions at a common stage, as a potential
isomorphism of the base structures: its family is the tuples matched through covers at the cores
`x₀` and `y₀` (`Realization.CoverMatch`).  The empty pair is in it because the cores cover the
common type `p` (`CoverMatch.zero`); its pairs have the same atomic type in the base language
(`CoverMatch.sameAtomicType`); forth is age inclusion for `R` with exact receiving for `R'`, and
back is the converse (`CoverMatch.exists_snoc`).  No countability of the carriers is assumed, and
the carriers may lie in different universes. -/
def rootedPotentialIso (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hage : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (ι : Fin k₀ ↪ Fin m) (D : StageType.{u} α m),
      R.eval s = some D → ⇑s ∘ ι = x₀ → D ∈ A m ι)
    (hage' : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ N) (ι : Fin k₀ ↪ Fin m) (D : StageType.{u} α m),
      R'.eval s = some D → ⇑s ∘ ι = y₀ → D ∈ A m ι)
    (hr : R.ExactReceivingWithinAt x₀ A) (hr' : R'.ExactReceivingWithinAt y₀ A)
    (h₀ : R.Covers p x₀) (h₀' : R'.Covers p y₀) : PotentialIso baseLanguage.{u} M N :=
  PotentialIso.ofExtensionFamily (CoverMatch R R' x₀ y₀) (CoverMatch.zero h₀ h₀')
    (fun h ↦ h.sameAtomicType he he')
    (fun h m ↦ h.exists_snoc he.isModel.isConsistent he.isModel.isCovering hage hr' m)
    (fun h m' ↦ (h.symm.exists_snoc he'.isModel.isConsistent he'.isModel.isCovering hage' hr
      m').imp fun _ h' ↦ h'.symm)

variable (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
  (hage : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (ι : Fin k₀ ↪ Fin m) (D : StageType.{u} α m),
    R.eval s = some D → ⇑s ∘ ι = x₀ → D ∈ A m ι)
  (hage' : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ N) (ι : Fin k₀ ↪ Fin m) (D : StageType.{u} α m),
    R'.eval s = some D → ⇑s ∘ ι = y₀ → D ∈ A m ι)
  (hr : R.ExactReceivingWithinAt x₀ A) (hr' : R'.ExactReceivingWithinAt y₀ A)
  (h₀ : R.Covers p x₀) (h₀' : R'.Covers p y₀)

/-- The family of the rooted back-and-forth family is the matching through covers. -/
theorem rootedPotentialIso_family :
    (rootedPotentialIso he he' hage hage' hr hr' h₀ h₀').family =
      {q | CoverMatch R R' x₀ y₀ q.1 q.2.1 q.2.2} :=
  rfl

/-- Membership in the rooted back-and-forth family is matching through covers. -/
@[simp] theorem mem_rootedPotentialIso_family {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    (⟨n, a, b⟩ : Σ n : ℕ, (Fin n → M) × (Fin n → N)) ∈
        (rootedPotentialIso he he' hage hage' hr hr' h₀ h₀').family ↔
      CoverMatch R R' x₀ y₀ n a b :=
  Iff.rfl

/-- The cores form a pair of the rooted back-and-forth family (`CoverMatch.root`). -/
theorem root_mem_rootedPotentialIso_family :
    (⟨k₀, x₀, y₀⟩ : Σ n : ℕ, (Fin n → M) × (Fin n → N)) ∈
      (rootedPotentialIso he he' hage hage' hr hr' h₀ h₀').family :=
  CoverMatch.root h₀ h₀'

include he he' hage hage' hr hr' h₀ h₀' in
/-- **Back-and-forth equivalence of matched tuples** in the base language, at every ordinal of
every universe (InfinitaryLogic's `PotentialIso.family_bfEquiv` for the rooted back-and-forth
family).  The carriers may lie in different universes; no countability is assumed. -/
theorem CoverMatch.bfEquiv {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : CoverMatch R R' x₀ y₀ n a b) (β : Ordinal.{uβ}) :
    BFEquiv (L := baseLanguage.{u}) β n a b :=
  (rootedPotentialIso he he' hage hage' hr hr' h₀ h₀').family_bfEquiv β h

include he he' hage hage' hr hr' h₀ h₀' in
/-- **Infinitary agreement of matched tuples**: matched tuples satisfy the same infinitary
formulas of the base language, with free variables the coordinates, branching over any carrier
`ι` in any universe.  This is InfinitaryLogic's forward Karp lemma (`BFEquiv_implies_agreeQR`)
at the quantifier rank of the formula, applied to `CoverMatch.bfEquiv`.  The carriers may lie in
different universes; no countability is assumed. -/
theorem CoverMatch.realize_formulaInf_iff {ι : Type uι} {n : ℕ} {a : Fin n → M}
    {b : Fin n → N} (h : CoverMatch R R' x₀ y₀ n a b)
    (φ : baseLanguage.{u}.BoundedFormulaInf ι (Fin n) 0) :
    FormulaInf.Realize φ a ↔ FormulaInf.Realize φ b :=
  BFEquiv_implies_agreeQR φ.qrank a b (h.bfEquiv he he' hage hage' hr hr' h₀ h₀' φ.qrank) φ le_rfl

end Rooted

/-! ### The exact-age comparison -/

section Comparison

variable {M N : Type w} [baseLanguage.{u}.Structure M] [baseLanguage.{u}.Structure N]
  [Countable M] [Countable N] {R : Realization.{u, w} α M} {R' : Realization.{u, w} α N}

/-- **The pointed exact-age comparison.**  Let `R` and `R'` be expansions of countable base
structures `M` and `N` at a common stage, with cores `x₀` and `y₀` covering a common stage type.
If every actual type of a cover containing the core at positions `ι` lies in `A m ι`, in both
(age inclusion), and both have exact receiving within `A` at their cores, then some isomorphism of
the base structures carries `x₀` to `y₀`.  The matched tuples (`Realization.CoverMatch`) form a
back-and-forth system; the isomorphism is InfinitaryLogic's countable back-and-forth
construction, and it carries the core to the core because every matched pair does. -/
theorem exists_equiv_comp_eq_of_exactReceivingWithinAt {p : StageType.{u} α k₀}
    {x₀ : Fin k₀ → M} {y₀ : Fin k₀ → N} {A : ∀ m, (Fin k₀ ↪ Fin m) → Set (StageType.{u} α m)}
    (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hage : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (ι : Fin k₀ ↪ Fin m) (D : StageType.{u} α m),
      R.eval s = some D → ⇑s ∘ ι = x₀ → D ∈ A m ι)
    (hage' : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ N) (ι : Fin k₀ ↪ Fin m) (D : StageType.{u} α m),
      R'.eval s = some D → ⇑s ∘ ι = y₀ → D ∈ A m ι)
    (hr : R.ExactReceivingWithinAt x₀ A) (hr' : R'.ExactReceivingWithinAt y₀ A)
    (h₀ : R.Covers p x₀) (h₀' : R'.Covers p y₀) :
    ∃ e : M ≃[baseLanguage.{u}] N, ⇑e ∘ x₀ = y₀ := by
  obtain ⟨e, hgraph⟩ := (rootedPotentialIso he he' hage hage' hr hr' h₀ h₀').countable_toEquiv_graph
  refine ⟨e, funext fun j ↦ ?_⟩
  obtain ⟨⟨n, a, b⟩, hp, i, hai, hbi⟩ := hgraph (x₀ j)
  exact hbi.symm.trans ((CoverMatch.root_compatible hp i j).mp hai)

/-- **The exact-age comparison, rooted.**  Two expansions of countable base structures at a
common stage, whose actual types all lie in `A`, with exact receiving within `A`, and with covers
`x₀` and `y₀` of one common stage type, have an isomorphism of their base structures carrying
`x₀` to `y₀`.  The initial match may be the covers of the stage type on no points. -/
theorem exists_equiv_comp_eq_of_exactReceivingWithin {t : StageType.{u} α k₀}
    {x₀ : Fin k₀ → M} {y₀ : Fin k₀ → N} {A : ∀ m, Set (StageType.{u} α m)}
    (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hage : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (D : StageType.{u} α m), R.eval s = some D → D ∈ A m)
    (hage' : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ N) (D : StageType.{u} α m), R'.eval s = some D → D ∈ A m)
    (hr : R.ExactReceivingWithin A) (hr' : R'.ExactReceivingWithin A)
    (h₀ : R.Covers t x₀) (h₀' : R'.Covers t y₀) :
    ∃ e : M ≃[baseLanguage.{u}] N, ⇑e ∘ x₀ = y₀ :=
  exists_equiv_comp_eq_of_exactReceivingWithinAt (A := fun m _ ↦ A m) he he'
    (fun _ s _ D hD _ ↦ hage s D hD) (fun _ s _ D hD _ ↦ hage' s D hD)
    (hr.exactReceivingWithinAt x₀) (hr'.exactReceivingWithinAt y₀) h₀ h₀'

/-- **The exact-age comparison.**  Two expansions of countable base structures at a common
stage, whose actual types all lie in `A` and which have exact receiving within `A`, and which have
covers of one common stage type, have isomorphic base structures. -/
theorem nonempty_equiv_of_exactReceivingWithin {t : StageType.{u} α k₀}
    {x₀ : Fin k₀ → M} {y₀ : Fin k₀ → N} {A : ∀ m, Set (StageType.{u} α m)}
    (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hage : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (D : StageType.{u} α m), R.eval s = some D → D ∈ A m)
    (hage' : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ N) (D : StageType.{u} α m), R'.eval s = some D → D ∈ A m)
    (hr : R.ExactReceivingWithin A) (hr' : R'.ExactReceivingWithin A)
    (h₀ : R.Covers t x₀) (h₀' : R'.Covers t y₀) : Nonempty (M ≃[baseLanguage.{u}] N) :=
  let ⟨e, _⟩ := exists_equiv_comp_eq_of_exactReceivingWithin he he' hage hage' hr hr' h₀ h₀'
  ⟨e⟩

/-- **Chart homogeneity from exact receiving.**  In an expansion of a countable base structure
whose actual types all lie in `A` and which has exact receiving within `A`, any two covers of one
stage type are carried to each other by an automorphism of the base structure.  This derives
chart homogeneity, in the base language, from exact receiving and age inclusion; it is a
by-product of the comparison, not an input. -/
theorem exists_automorphism_comp_eq_of_exactReceivingWithin {t : StageType.{u} α k₀}
    {x₀ y₀ : Fin k₀ → M} {A : ∀ m, Set (StageType.{u} α m)} (he : R.IsExpansionOf)
    (hage : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (D : StageType.{u} α m), R.eval s = some D → D ∈ A m)
    (hr : R.ExactReceivingWithin A) (h₀ : R.Covers t x₀) (h₀' : R.Covers t y₀) :
    ∃ e : M ≃[baseLanguage.{u}] M, ⇑e ∘ x₀ = y₀ :=
  exists_equiv_comp_eq_of_exactReceivingWithin he he hage hage hr hr h₀ h₀'

end Comparison

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Stage.Cap
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fintype.Order
-- import VaughtConjecture.Stage.Legal
-- import VaughtConjecture.Stage.TopFree

/-!
# Capped stage types

**Capping a stage type.**  Let `t` be a stage type at stage `α` on `n` points and `c < α` an
ordinal self-visible at `n`.  The **capped stage type** `t.cap c` (`StageType.cap`) has the scheme
of `t` and the labels `min (t.label d) c`; its section is lawful by capping at a cap self-visible at
a bound of the grades ([Kni26, Lemma 2.5.8], `CellScheme.Rows.IsLawful.min_const_of_isSelfVisible`),
the grades of a cell being at most `n` (`StageType.grade_le`).  It is legal exactly when `t` is
(`StageType.isLegal_cap`), it is top-free since `c` is a proper label (`StageType.isTopFree_cap`),
and along a closed face whose labels are at most `c` it restricts to the same stage type as `t`,
labels included (`StageType.restrictFace_cap`).

**Capping the cells through a point.**  For a point `a`, the stage type `t.capThrough a c`
(`StageType.capThrough`) caps at `c` only the cells whose scope contains `a`.  It is lawful when
every cell whose scope avoids `a` and lies in the scope of a cell of the same grade containing `a`
is labelled at most `c` (`CellScheme.Rows.IsLawful.min_const_of_mem_scope`), and its faces along
embeddings whose range avoids `a` are those of `t` (`StageType.restrictFace_capThrough`).  Capping
the cells through the new point of a coface lowers its new top labels while keeping its private
face (`VaughtConjecture.Continuation.AnchoredDetermination`).

**Capping an upper set of cells.**  More generally, for a set `Z` of cells closed upward in the
graded order, `t.capOn Z c` (`StageType.capOn`) caps at `c` only the cells of `Z`.  It is lawful
when every cell outside `Z` whose scope lies in the scope of a cell of `Z` of the same grade is
labelled at most `c` (`CellScheme.Rows.IsLawful.min_const_of_upper`), and its faces along
embeddings whose visible cells in `Z` are labelled at most `c` are those of `t`
(`StageType.restrictFace_capOn_of_label_le`), in particular along embeddings whose visible cells
are outside `Z` (`StageType.restrictFace_capOn`).
The cells through a point of grade above a bound are such a set
(`VaughtConjecture.Continuation.AvailableTopDetermination`), and so are the cells of grade at least
a bound (`VaughtConjecture.Continuation.AvailableTopDeterminationCounterexample`).

**The cap.**  At a limit stage, such a cap exists above the labels of any two top-free stage types,
self-visible at any arity (`StageType.exists_cap`, from `Label.exists_lt_lt_isSelfVisible`): a
top-free label at a nonzero stage is bounded by an ordinal below the stage
(`StageType.IsTopFree.exists_label_le`).  Capping assumes nothing about the stage; the existence of
the cap assumes that the stage is zero or a limit and nonzero, that is, a limit ordinal.

**Bounds on the labels.**  At a nonzero stage, the labels of any stage type other than `⊤` are at
most one ordinal below the stage (`StageType.exists_label_le`); the bound for top-free stage types
is the case without top labels.  At a limit stage the successor of that ordinal is still below the
stage, so some ordinal below the stage lies strictly above every label other than `⊤`
(`StageType.exists_lt_forall_label_lt`): the cutoff at which a donor is received in the rigid-core
comparison (`VaughtConjecture.Continuation.Comparison`).

Capping makes the amalgam of two top-free stage types top-free
(`VaughtConjecture.ClassicalLimit.Amalgamation`), gives the received coface in finite-cut
receiving (`VaughtConjecture.ClassicalLimit.Receiving`), and shows that the empty core is rigid in
a legal type at a limit stage only when the type is top-free
(`VaughtConjecture.Continuation.Terminal`).

## Placement

This file belongs to Layer 1 of `roadmap/README.md`.

## References

Capping a lawful section is [Kni26, Lemma 2.5.8].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n m : ℕ}

/-! ### Capping a stage type -/

/-- The **capped stage type** of a stage type `t` on `n` points at an ordinal `c` below the stage
and self-visible at `n`: the scheme of `t` with the labels `min (t.label d) c`, a lawful section by
[Kni26, Lemma 2.5.8]. -/
noncomputable def cap (t : StageType.{u} α n) (c : Ordinal.{u}) (hc : IsSelfVisible n (c : Label))
    (hcα : c < α) : StageType.{u} α n where
  toScheme := t.toScheme
  label d := min (t.label d) c
  isWellFormed := t.isWellFormed
  isCoded := t.isCoded
  isLawful := t.isLawful.min_const_of_isSelfVisible t.grade_le hc
  atStage _ := .inl ((min_le_right _ _).trans_lt (atStage_coe.mpr hcα |>.resolve_right
    (WithBot.coe_injective.ne WithTop.coe_ne_top)))

variable {t : StageType.{u} α n} {c : Ordinal.{u}} {hc : IsSelfVisible n (c : Label)}
  {hcα : c < α}

/-- The scheme of a capped stage type is the scheme of the stage type. -/
@[simp] theorem cap_toScheme : (t.cap c hc hcα).toScheme = t.toScheme := rfl

/-- The labels of a capped stage type are the labels capped at the cap. -/
@[simp] theorem cap_label (d : Fin t.card) :
    (t.cap c hc hcα).label d = min (t.label d) c := rfl

/-- A capped stage type is legal exactly when the stage type is: legality concerns the scheme. -/
@[simp] theorem isLegal_cap : (t.cap c hc hcα).IsLegal ↔ t.IsLegal :=
  Iff.rfl

/-- A capped stage type is top-free: its labels are at most the cap, a proper label. -/
theorem isTopFree_cap : (t.cap c hc hcα).IsTopFree := fun d h ↦ by
  have hle : (t.cap c hc hcα).label d ≤ c := min_le_right _ _
  rw [h, top_le_iff] at hle
  exact WithBot.coe_injective.ne WithTop.coe_ne_top hle

/-- **Literal restriction of a capped stage type.**  Along a closed face whose labels are at most
the cap, a capped stage type restricts to the same stage type as the stage type itself. -/
theorem restrictFace_cap {f : Fin m ↪ Fin n} {p : StageType.{u} α m}
    (hp : restrictFace f t = some p) (hpc : ∀ d, p.label d ≤ c) :
    restrictFace f (t.cap c hc hcα) = some p := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t f).mp hp
  rw [restrictFace_of_mem (t.cap c hc hcα) f hf]
  refine congrArg some (ext rfl fun i j hij ↦ ?_)
  obtain rfl : i = j := Fin.ext hij
  exact min_eq_left (hpc i)

/-! ### Capping the cells through a point -/

/-- The **stage type capped through a point** `a`: the scheme of `t` with the cells whose scope
contains `a` capped at `c` and the other labels kept.  It is lawful when availability carries no
label above `c` into the cells through `a` (`CellScheme.Rows.IsLawful.min_const_of_mem_scope`):
every cell whose scope avoids `a` and lies in the scope of a cell of the same grade containing `a`
is labelled at most `c`. -/
noncomputable def capThrough (t : StageType.{u} α n) (a : Fin n) (c : Ordinal.{u})
    (hc : IsSelfVisible n (c : Label)) (hcα : c < α)
    (havail : ∀ s s', t.toCellScheme.scope s ⊆ t.toCellScheme.scope s' →
      t.toCellScheme.grade s = t.toCellScheme.grade s' → a ∉ t.toCellScheme.scope s →
      a ∈ t.toCellScheme.scope s' → t.label s ≤ c) : StageType.{u} α n where
  toScheme := t.toScheme
  label d := if a ∈ t.toCellScheme.scope d then min (t.label d) c else t.label d
  isWellFormed := t.isWellFormed
  isCoded := t.isCoded
  isLawful := t.isLawful.min_const_of_mem_scope a t.grade_le hc havail
  atStage d := by
    split_ifs
    · exact (t.cap c hc hcα).atStage d
    · exact t.atStage d

section CapThrough

variable {a : Fin n} {havail : ∀ s s',
  t.toCellScheme.scope s ⊆ t.toCellScheme.scope s' →
    t.toCellScheme.grade s = t.toCellScheme.grade s' → a ∉ t.toCellScheme.scope s →
    a ∈ t.toCellScheme.scope s' → t.label s ≤ c}

/-- The scheme of a type capped through a point is the scheme of the type. -/
@[simp] theorem capThrough_toScheme : (t.capThrough a c hc hcα havail).toScheme = t.toScheme :=
  rfl

/-- The labels of a type capped through `a`: capped at the cells through `a`, kept elsewhere. -/
theorem capThrough_label (d : Fin t.card) : (t.capThrough a c hc hcα havail).label d =
    if a ∈ t.toCellScheme.scope d then min (t.label d) c else t.label d :=
  rfl

/-- **Faces avoiding the point are unchanged**: along `f` whose range avoids `a`, a type capped
through `a` restricts as the type does, definedness included. -/
theorem restrictFace_capThrough {f : Fin m ↪ Fin n} (hf : a ∉ Set.range f) :
    restrictFace f (t.capThrough a c hc hcα havail) = restrictFace f t := by
  by_cases hfm : univ.map f ∈ t.toCellScheme.faces
  · rw [restrictFace_of_mem t f hfm, restrictFace_of_mem (t.capThrough a c hc hcα havail) f hfm]
    refine congrArg some (ext rfl fun i j hij ↦ ?_)
    obtain rfl : i = j := Fin.ext hij
    -- the cell of `t` under `i` is visible through `f`, so its scope avoids `a`
    have ha : a ∉ t.toCellScheme.scope (t.cellMap f i) := fun ha ↦
      hf (Scheme.mem_visibleCells.mp (t.cellMap_mem f i) (mem_coe.mpr ha))
    -- the capped type has the scheme of `t`, so its cell under `i` is that of `t`; unfold the
    -- capped label there (`StageType.capThrough_label`)
    change (if a ∈ t.toCellScheme.scope (t.cellMap f i) then _ else _) = t.label (t.cellMap f i)
    simp only [ha, ↓reduceIte]
    rfl
  · rw [restrictFace_of_notMem t f hfm,
      restrictFace_of_notMem (t.capThrough a c hc hcα havail) f hfm]

end CapThrough

/-! ### Capping an upper set of cells -/

/-- The **stage type capped on an upper set** `Z` of cells (closed upward in the graded order):
the scheme of `t` with the cells of `Z` capped at `c` and the other labels kept.  It is lawful
when availability carries no label above `c` into `Z`
(`CellScheme.Rows.IsLawful.min_const_of_upper`): every cell outside `Z` whose scope lies in the
scope of a cell of `Z` of the same grade is labelled at most `c`. -/
noncomputable def capOn (t : StageType.{u} α n) (Z : Fin t.card → Prop) [DecidablePred Z]
    (c : Ordinal.{u}) (hc : IsSelfVisible n (c : Label)) (hcα : c < α)
    (hZ : ∀ d s, Z d → t.toCellScheme.gradedIndex d ≤ t.toCellScheme.gradedIndex s → Z s)
    (havail : ∀ s s', t.toCellScheme.scope s ⊆ t.toCellScheme.scope s' →
      t.toCellScheme.grade s = t.toCellScheme.grade s' → ¬ Z s → Z s' → t.label s ≤ c) :
    StageType.{u} α n where
  toScheme := t.toScheme
  label d := if Z d then min (t.label d) c else t.label d
  isWellFormed := t.isWellFormed
  isCoded := t.isCoded
  isLawful := t.isLawful.min_const_of_upper Z hZ t.grade_le hc havail
  atStage d := by
    split_ifs
    · exact (t.cap c hc hcα).atStage d
    · exact t.atStage d

section CapOn

variable {Z : Fin t.card → Prop} [DecidablePred Z]
  {hZ : ∀ d s, Z d → t.toCellScheme.gradedIndex d ≤ t.toCellScheme.gradedIndex s → Z s}
  {havail : ∀ s s', t.toCellScheme.scope s ⊆ t.toCellScheme.scope s' →
    t.toCellScheme.grade s = t.toCellScheme.grade s' → ¬ Z s → Z s' → t.label s ≤ c}

/-- The scheme of a type capped on an upper set is the scheme of the type. -/
@[simp] theorem capOn_toScheme : (t.capOn Z c hc hcα hZ havail).toScheme = t.toScheme :=
  rfl

/-- The labels of a type capped on `Z`: capped at the cells of `Z`, kept elsewhere. -/
theorem capOn_label (d : Fin t.card) : (t.capOn Z c hc hcα hZ havail).label d =
    if Z d then min (t.label d) c else t.label d :=
  rfl

/-- **Faces whose capped cells are already below the cap are unchanged**: along `f` whose visible
cells in `Z` are labelled at most `c`, a type capped on `Z` restricts as the type does,
definedness included. -/
theorem restrictFace_capOn_of_label_le {f : Fin m ↪ Fin n}
    (hf : ∀ d ∈ t.visibleCells f, Z d → t.label d ≤ c) :
    restrictFace f (t.capOn Z c hc hcα hZ havail) = restrictFace f t :=
  -- the capped type has the scheme of `t`, so faces are compared through the labels of the
  -- visible cells (`StageType.restrictFace_congr_label`)
  restrictFace_congr_label rfl fun i j hij hi ↦ by
    -- the cells of the capped type are those of `t`: keep the cell `j` of `t`, and unfold the
    -- capped label there (`StageType.capOn_label`)
    obtain rfl : j = i := (Fin.ext hij).symm
    change (if Z j then min (t.label j) c else t.label j) = t.label j
    split_ifs with hZj
    · exact min_eq_left (hf j hi hZj)
    · rfl

/-- **Faces outside the upper set are unchanged**: along `f` whose visible cells are outside `Z`,
a type capped on `Z` restricts as the type does, definedness included. -/
theorem restrictFace_capOn {f : Fin m ↪ Fin n} (hf : ∀ d ∈ t.visibleCells f, ¬ Z d) :
    restrictFace f (t.capOn Z c hc hcα hZ havail) = restrictFace f t :=
  restrictFace_capOn_of_label_le fun d hd hZd ↦ absurd hZd (hf d hd)

end CapOn

/-! ### The cap -/

/-- A top-free label at a nonzero stage is at most an ordinal below the stage. -/
private theorem exists_le_of_atStage {x : Label.{u}} (hx : AtStage α x) (htop : x ≠ ⊤)
    (h0 : 0 < α) : ∃ o < α, x ≤ (o : Label) := by
  induction x using WithBot.recBotCoe with
  | bot => exact ⟨0, h0, bot_le⟩
  | coe y =>
    induction y using WithTop.recTopCoe with
    | top => exact absurd rfl htop
    | coe o => exact ⟨o, atStage_coe.mp hx, le_rfl⟩

/-- **The labels other than `⊤` are bounded below the stage**: at a nonzero stage `α`, every
label of a stage type other than `⊤` is at most one ordinal below `α`. -/
theorem exists_label_le (t : StageType.{u} α n) (h0 : 0 < α) :
    ∃ o < α, ∀ d, t.label d ≠ ⊤ → t.label d ≤ (o : Label) := by
  have key (d : Fin t.card) : ∃ o < α, t.label d ≠ ⊤ → t.label d ≤ (o : Label) := by
    by_cases hd : t.label d = ⊤
    · exact ⟨0, h0, fun h ↦ absurd hd h⟩
    · obtain ⟨o, ho, hle⟩ := exists_le_of_atStage (t.atStage d) hd h0
      exact ⟨o, ho, fun _ ↦ hle⟩
  have : Nonempty (Set.Iio α) := ⟨⟨0, h0⟩⟩
  choose g hg hgle using key
  obtain ⟨⟨o, ho⟩, hmax⟩ := Finite.exists_le fun d ↦ (⟨g d, hg d⟩ : Set.Iio α)
  exact ⟨o, ho, fun d hd ↦ (hgle d hd).trans (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
    (Subtype.coe_le_coe.mpr (hmax d))))⟩

/-- **The labels of a top-free stage type are bounded below the stage**: at a nonzero stage `α`,
every label of a top-free stage type is at most one ordinal below `α`. -/
theorem IsTopFree.exists_label_le (ht : t.IsTopFree) (h0 : 0 < α) :
    ∃ o < α, ∀ d, t.label d ≤ (o : Label) :=
  let ⟨o, ho, hle⟩ := t.exists_label_le h0
  ⟨o, ho, fun d ↦ hle d (ht d)⟩

/-- **A strict bound at a limit stage**: at a limit stage, some ordinal below the stage lies
above every label of a stage type other than `⊤`. -/
theorem exists_lt_forall_label_lt (hα : Order.IsSuccLimit α) (D : StageType.{u} α m) :
    ∃ δ < α, ∀ j, D.label j ≠ ⊤ → D.label j < (δ : Label.{u}) := by
  obtain ⟨o, ho, hle⟩ := D.exists_label_le hα.bot_lt
  exact ⟨Order.succ o, hα.succ_lt ho, fun j hj ↦
    (hle j hj).trans_lt (by exact_mod_cast Order.lt_succ o)⟩

/-- **The cap.**  At a limit stage `α`, for two top-free stage types and every arity `K` there is
an ordinal below `α`, self-visible at `K`, above every label of the two stage types. -/
theorem exists_cap (hα : Order.IsSuccPrelimit α) (h0 : 0 < α) {P : StageType.{u} α n}
    {R : StageType.{u} α m} (hP : P.IsTopFree) (hR : R.IsTopFree) (K : ℕ) :
    ∃ c : Ordinal.{u}, c < α ∧ IsSelfVisible K (c : Label) ∧ (∀ d, P.label d ≤ c) ∧
      ∀ d, R.label d ≤ c := by
  obtain ⟨o, ho, hPo⟩ := hP.exists_label_le h0
  obtain ⟨o', ho', hRo⟩ := hR.exists_label_le h0
  obtain ⟨c, hoc, hcα, hc⟩ := exists_lt_lt_isSelfVisible hα (max_lt ho ho') K
  have hle (x : Ordinal.{u}) (hx : x ≤ max o o') : (x : Label) ≤ c :=
    WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (hx.trans hoc.le))
  exact ⟨c, hcα, hc, fun d ↦ (hPo d).trans (hle o (le_max_left _ _)),
    fun d ↦ (hRo d).trans (hle o' (le_max_right _ _))⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.Terminal
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.ENat.Lattice
-- import Mathlib.Data.Fintype.Order
-- import VaughtConjecture.Realization.Basic
-- import VaughtConjecture.Realization.Expansion
-- import VaughtConjecture.Realization.Hull
-- import VaughtConjecture.Realization.Model
-- import VaughtConjecture.Scheme.Row
-- import VaughtConjecture.Stage.Legal
-- import VaughtConjecture.Stage.Cap

/-!
# Terminal models, top grade, admissible top supports, and rigid cores

Roadmap, Layer 4 (terminal classification: rigid finite core, eventual top grade, hollow
unbounded growth; the working definitions of admissible top support and rigid core; top-grade
growth defined directly through covers, not through characteristic arity); semantic contract,
item 8 (a rigid core is a top-support condition, not automorphism rigidity; the grade-zero case is
handled by the empty rigid core).

**Terminality.**  A realization `R` at the block stage `λ_ξ` (`blockStage ξ`) is **terminal at
`ξ`** (`Realization.IsTerminalAt`) when no model at the next block stage `λ_{ξ+1}` on the same
carrier has `R` as its stage reduction to `λ_ξ`.  Equivalently, no model at any stage `β > λ_ξ`
that is zero or a limit reduces to `R` (`isTerminalAt_iff_forall_lt`): such a `β` is at least
`λ_{ξ+1}`, and a model at `β` reduces to a model at `λ_{ξ+1}` (`IsModel.reduce`) with the same
reduction to `λ_ξ` (`Realization.reduce_reduce`).  If no model at `λ_{ξ+1}` on the carrier of a
base structure `M` is an expansion of `M`, every expansion of `M` at `λ_ξ` is terminal
(`IsExpansionOf.isTerminalAt`): a model at `λ_{ξ+1}` reducing to it would have the base reduct
`M`.  No uniqueness of expansions is used.  Terminality transports along a bijection of carriers
(`IsTerminalAt.map`), so a model expansion transported along an isomorphism of base structures
(`ModelExpansion.map`) is terminal when the original is.

**Top grade.**  The **top grade** of a stage type (`StageType.topGrade`) is the largest grade of a
cell labelled `⊤`, and `0` if there is none; it is `0` exactly for the top-free types
(`StageType.topGrade_eq_zero_iff`), since grades are positive, and it does not increase along
face maps (`StageType.topGrade_le_of_restrictFace`).  The **top-grade supremum** of a realization
(`Realization.topGradeSup`, in `ℕ∞`) is the supremum of the top grades of its occurrences.  Under
exact consistency the top grade is monotone along the occurrences ordered by inclusion of
supports (`Realization.Occurrence.topGrade_mono`), and under covering the occurrences containing
any finite set are directed (`Realization.IsCovering.directedOn_setOf_subset_support`), so the
supremum is the eventual value along the covers of any finite set
(`topGradeSup_eq_iSup_subset_support`); when it is a natural number `K`, the top grade is `K` on
every occurrence containing some fixed one (`exists_forall_le_topGrade_eq`).  Bounded growth is
`topGradeSup = K` for a natural number `K`; unbounded growth is `topGradeSup = ⊤`.

**Admissible top supports and rigid cores.**  The cells of a stage type are indexed by
`Fin t.card`, and labels of two types on the same scheme are compared at equal positions.  A set
`H` of cells of `t` is an **admissible top support** (`StageType.IsAdmissibleTopSupport`) when some
legal stage type `t'` on the scheme of `t` agrees with `t` at every cell not labelled `⊤` in `t`,
is `⊤` exactly on `H`, and has proper labels (ordinals below the stage) at the other top cells of
`t`.  So `H` consists of top cells of `t` (`IsAdmissibleTopSupport.subset`), and the top cells of a
legal `t` form an admissible top support (`isAdmissibleTopSupport_top`).  For a face embedding
`e : Fin k ↪ Fin n`, the core along `e` is **rigid** in `t` (`StageType.IsRigidCoreIn`) when every
admissible top support containing the top cells supported on the core (the cells visible through
`e`, `Scheme.visibleCells`, the range of the cell map of the face) contains every top cell.
Rigidity concerns admissible top supports, not automorphisms.  A larger core is rigid when a
smaller one is (`IsRigidCoreIn.mono`), a top-free type has every core rigid
(`isRigidCoreIn_of_isTopFree`).  At a limit stage, a core on which no top cell is supported is not
rigid in a legal type that is not top-free (`not_isRigidCoreIn_of_forall_visibleCells`): the type
capped at a cap self-visible at the arity, below the stage and above every proper label
(`StageType.cap`, lawful by [Kni26, Lemma 2.5.8]), keeps the other labels and lowers every top
label to the cap, so the empty set is an admissible top support.  In particular a top-free face is
not a rigid core of a legal type that is not top-free
(`not_isRigidCoreIn_of_restrictFace_isTopFree`), and the empty core is rigid in a legal type
exactly when the type is top-free (`isRigidCoreIn_empty_iff_isTopFree`).

A tuple `c` is a **globally rigid core** of `R` (`Realization.IsGloballyRigidCore`) when the core
along `e` is rigid in `t` for every cover `x` of a stage type `t` in `R` and every `e` with
`x ∘ e = c`.  Every tuple containing the points of an injective globally rigid core is one
(`IsGloballyRigidCore.mono`), so
a covering realization (every injective tuple is a face of a cover) has a globally rigid core
among the injectively enumerated finite sets exactly when it has one among the covers.  For a
model at a limit stage, the top-grade supremum is `0` exactly when every actual type
is top-free (`topGradeSup_eq_zero_iff`), exactly when the empty tuple is a globally rigid core
(`IsModel.isGloballyRigidCore_empty_iff`).

Everything here is unconditional.  What uses it is still to be proved: the classification of
terminal models into the rigid-core, residual, and hollow kinds (which needs the continuation
criterion, output 3 of higher-stage reconstruction, and only its sufficiency direction), the
comparisons for each kind (from (R1), (R2), (R3) of the table of Layer 3), and the countability of
the successor losses.  Nothing here concerns uniqueness or coherence of expansions, global
termination, the converse of output 3, a canonical choice of kind, or characteristic arity.
Hollowness is deliberately not defined here: the anchor predicate is still to be transcribed, and
its stable-label form is to be a theorem for models (semantic contract, item 8).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v

namespace VaughtConjecture

open Finset Label

variable {α : Ordinal.{u}} {M : Type v} {n m k : ℕ}

/-! ### Terminality -/

namespace Realization

/-- A realization `R` at the block stage `λ_ξ` is **terminal at `ξ`** when no model at the next
block stage `λ_{ξ+1}` on the same carrier has `R` as its stage reduction to `λ_ξ`. -/
def IsTerminalAt (ξ : Ordinal.{u}) (R : Realization.{u, v} (blockStage ξ) M) : Prop :=
  ∀ R' : Realization.{u, v} (blockStage (ξ + 1)) M, R'.IsModel →
    R'.reduce (isSuccPrelimit_blockStage ξ) ≠ R

/-- A stage above a block stage that is zero or a limit is at least the next block stage. -/
private theorem blockStage_add_one_le {ξ β : Ordinal.{u}} (hβ : Order.IsSuccPrelimit β)
    (h : blockStage ξ < β) : blockStage (ξ + 1) ≤ β := by
  rw [blockStage_add_one]
  refine (Ordinal.add_le_iff Ordinal.omega0_ne_zero).mpr fun d hd ↦ ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hd
  exact hβ.add_natCast_lt h n

/-- **Terminality against all higher stages**: `R` is terminal at `ξ` exactly when no model at any
stage `β > λ_ξ` that is zero or a limit reduces to `R`. -/
theorem isTerminalAt_iff_forall_lt {ξ : Ordinal.{u}} {R : Realization.{u, v} (blockStage ξ) M} :
    R.IsTerminalAt ξ ↔ ∀ ⦃β : Ordinal.{u}⦄, Order.IsSuccPrelimit β → blockStage ξ < β →
      ∀ R' : Realization.{u, v} β M, R'.IsModel →
        R'.reduce (isSuccPrelimit_blockStage ξ) ≠ R := by
  refine ⟨fun h β hβ hlt R' hR' ↦ ?_, fun h ↦ h (isSuccPrelimit_blockStage (ξ + 1))
    (blockStage_lt_blockStage_add_one ξ)⟩
  have hle := blockStage_add_one_le hβ hlt
  rw [← R'.reduce_reduce (isSuccPrelimit_blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ)
    (blockStage_lt_blockStage_add_one ξ).le]
  exact h _ (hR'.reduce hβ (isSuccLimit_blockStage (ξ + 1)) hle)

/-- **Expansions are terminal when the next block has none**: if no model at `λ_{ξ+1}` on the
carrier of the base structure `M` is an expansion of `M`, every expansion of `M` at `λ_ξ` is
terminal at `ξ`.  A model at `λ_{ξ+1}` reducing to it would have base reduct `M`
(`Realization.reduce_reduce`). -/
theorem IsExpansionOf.isTerminalAt [baseLanguage.{u}.Structure M] {ξ : Ordinal.{u}}
    {R : Realization.{u, v} (blockStage ξ) M} (hR : R.IsExpansionOf)
    (h : IsEmpty (ModelExpansion M (blockStage (ξ + 1)))) : R.IsTerminalAt ξ := by
  intro R' hR' heq
  refine h.false ⟨R', hR', ?_⟩
  rw [← R'.reduce_reduce (isSuccPrelimit_blockStage ξ) Ordinal.isSuccLimit_omega0.isSuccPrelimit
    (omega0_le_blockStage ξ), heq]
  exact hR.toStructure_reduce

/-- **Terminality transports along a bijection of carriers**: if `R` is terminal at `ξ`, so is its
transport along `e : M ≃ N`.  A model at `λ_{ξ+1}` on `N` reducing to the transport would
transport back to a model on `M` reducing to `R` (`Realization.reduce_map`, `IsModel.map`). -/
theorem IsTerminalAt.map {N : Type*} {ξ : Ordinal.{u}} {R : Realization.{u, v} (blockStage ξ) M}
    (h : R.IsTerminalAt ξ) (e : M ≃ N) : (R.map e).IsTerminalAt ξ := by
  intro R' hR' hred
  apply h (R'.map e.symm) (hR'.map _)
  rw [reduce_map, hred, map_symm_map]

end Realization

/-! ### Top grade -/

namespace StageType

variable {t : StageType.{u} α n}

open Classical in
/-- The **top grade** of a stage type: the largest grade of a cell labelled `⊤`, and `0` if there
is none. -/
noncomputable def topGrade (t : StageType.{u} α n) : ℕ :=
  ({d | t.label d = ⊤} : Finset (Fin t.card)).sup t.toCellScheme.grade

/-- A cell labelled `⊤` has grade at most the top grade. -/
theorem grade_le_topGrade {d : Fin t.card} (hd : t.label d = ⊤) :
    t.toCellScheme.grade d ≤ t.topGrade := by
  classical
  exact le_sup (f := t.toCellScheme.grade) (by simpa using hd)

/-- The top grade is at most `K` exactly when every cell labelled `⊤` has grade at most `K`. -/
theorem topGrade_le_iff {K : ℕ} :
    t.topGrade ≤ K ↔ ∀ d, t.label d = ⊤ → t.toCellScheme.grade d ≤ K := by
  classical
  simp [topGrade]

/-- **The top grade under reindexing**: reindexing along a bijection keeps the cells labelled `⊤`
with their grades. -/
theorem topGrade_reindex (t : StageType.{u} α k) (σ : Equiv.Perm (Fin k)) :
    (t.reindex σ).topGrade = t.topGrade := by
  have hsurj := t.toScheme.surjective_cellMap_equiv σ
  refine le_antisymm (topGrade_le_iff.mpr fun d hd ↦ grade_le_topGrade (t := t) hd)
    (topGrade_le_iff.mpr fun d hd ↦ ?_)
  obtain ⟨d', rfl⟩ := hsurj d
  exact grade_le_topGrade (t := t.reindex σ) (d := d') hd

/-- **The top grade is `0` exactly for top-free types**, since grades are positive. -/
theorem topGrade_eq_zero_iff : t.topGrade = 0 ↔ t.IsTopFree := by
  rw [← Nat.le_zero, topGrade_le_iff]
  exact forall_congr' fun d ↦ ⟨fun h hd ↦ (t.isWellFormed.isWellFormed.grade_pos d).ne'
    (Nat.le_zero.mp (h hd)), fun h hd ↦ absurd hd h⟩

/-- **The top grade does not increase along face maps.** -/
theorem topGrade_le_of_restrictFace {f : Fin m ↪ Fin n} {p : StageType.{u} α m}
    (h : restrictFace f t = some p) : p.topGrade ≤ t.topGrade := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t f).mp h
  exact topGrade_le_iff.mpr fun i hi ↦ grade_le_topGrade (t := t) hi

end StageType

/-! ### The top-grade supremum -/

namespace Realization

variable {R : Realization.{u, v} α M}

/-- The **top-grade supremum** of a realization: the supremum of the top grades of its
occurrences, in `ℕ∞`.  Bounded growth is a natural number value; unbounded growth is `⊤`. -/
noncomputable def topGradeSup (R : Realization.{u, v} α M) : ℕ∞ :=
  ⨆ x : R.Occurrence, (x.type.topGrade : ℕ∞)

/-- The top grade of an occurrence is at most the top-grade supremum. -/
theorem Occurrence.topGrade_le_topGradeSup (x : R.Occurrence) :
    (x.type.topGrade : ℕ∞) ≤ R.topGradeSup :=
  le_iSup (fun y : R.Occurrence ↦ (y.type.topGrade : ℕ∞)) x

/-- Under exact consistency the top grade is monotone along inclusion of supports. -/
theorem Occurrence.topGrade_mono (hR : R.IsConsistent) {x y : R.Occurrence} (h : x ≤ y) :
    x.type.topGrade ≤ y.type.topGrade := by
  obtain ⟨f, -, hf⟩ := (Occurrence.le_iff_exists_restrictFace hR).mp h
  exact StageType.topGrade_le_of_restrictFace hf

/-- **The top-grade supremum is the eventual value along covers**: under exact consistency and
covering, it is the supremum over the occurrences containing any given finite set. -/
theorem topGradeSup_eq_iSup_subset_support (hR : R.IsConsistent) (hc : R.IsCovering)
    (F : Finset M) :
    R.topGradeSup = ⨆ x : {x : R.Occurrence // F ⊆ x.support}, (x.1.type.topGrade : ℕ∞) := by
  classical
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ x.1.topGrade_le_topGradeSup)
  obtain ⟨z, hz⟩ := hc.exists_subset_support (F ∪ x.support)
  refine le_iSup_of_le (⟨z, subset_union_left.trans hz⟩ : {x : R.Occurrence // F ⊆ x.support}) ?_
  exact Nat.cast_le.mpr (Occurrence.topGrade_mono hR (subset_union_right.trans hz))

/-- **Bounded growth is eventually constant**: if the top-grade supremum is a natural number `K`,
then under exact consistency and covering every occurrence containing some fixed occurrence has
top grade `K`. -/
theorem exists_forall_le_topGrade_eq (hR : R.IsConsistent) (hc : R.IsCovering) {K : ℕ}
    (h : R.topGradeSup = K) : ∃ x : R.Occurrence, ∀ y, x ≤ y → y.type.topGrade = K := by
  have := hc.nonempty_occurrence
  obtain ⟨x, hx⟩ := ENat.exists_eq_iSup_of_lt_top
    (f := fun y : R.Occurrence ↦ (y.type.topGrade : ℕ∞))
    (show R.topGradeSup < ⊤ from h ▸ ENat.natCast_lt_top K)
  have hxK : x.type.topGrade = K := by exact_mod_cast hx.trans h
  refine ⟨x, fun y hy ↦ le_antisymm ?_ (hxK ▸ Occurrence.topGrade_mono hR hy)⟩
  exact_mod_cast h ▸ y.topGrade_le_topGradeSup

/-- **Top-grade supremum zero**: the top-grade supremum is `0` exactly when every actual type is
top-free. -/
theorem topGradeSup_eq_zero_iff : R.topGradeSup = 0 ↔ ∀ x : R.Occurrence, x.type.IsTopFree := by
  simp only [topGradeSup, ENat.iSup_eq_zero, Nat.cast_eq_zero, StageType.topGrade_eq_zero_iff]

/-- **The top-grade supremum is invariant under transport**: the occurrences of a transport are
the transports of the occurrences, with the same types. -/
@[simp] theorem topGradeSup_map {N : Type*} (e : M ≃ N) : (R.map e).topGradeSup = R.topGradeSup :=
  le_antisymm (iSup_le fun y ↦ (y.comap e).topGrade_le_topGradeSup)
    (iSup_le fun x ↦ (x.map e).topGrade_le_topGradeSup)

end Realization

/-! ### Admissible top supports and rigid cores -/

namespace StageType

variable {t : StageType.{u} α n}

variable (t) in
/-- A set `H` of cells of `t` is an **admissible top support** when some legal stage type `t'` on
the scheme of `t` agrees with `t` at every cell not labelled `⊤` in `t`, is `⊤` exactly on `H`, and
has proper labels at the other top cells of `t`.  Cells are compared at equal positions. -/
def IsAdmissibleTopSupport (H : Set (Fin t.card)) : Prop :=
  ∃ t' : StageType.{u} α n, t'.IsLegal ∧ t'.toScheme = t.toScheme ∧
    ∀ (i : Fin t'.card) (j : Fin t.card), (i : ℕ) = j →
      (t.label j ≠ ⊤ → t'.label i = t.label j) ∧ (t'.label i = ⊤ ↔ j ∈ H) ∧
        (t.label j = ⊤ → j ∉ H → (t'.label i).IsProper)

/-- An admissible top support consists of top cells. -/
theorem IsAdmissibleTopSupport.subset {H : Set (Fin t.card)} (h : t.IsAdmissibleTopSupport H) :
    H ⊆ {d | t.label d = ⊤} := by
  obtain ⟨t', -, hs, h'⟩ := h
  intro d hd
  by_contra hne
  have hc : t'.card = t.card := congrArg Scheme.card hs
  obtain ⟨hagree, htop, -⟩ := h' (Fin.cast hc.symm d) d rfl
  exact hne ((hagree hne).symm.trans ((htop).mpr hd))

/-- The top cells of a legal stage type form an admissible top support, witnessed by the type. -/
theorem isAdmissibleTopSupport_top (ht : t.IsLegal) :
    t.IsAdmissibleTopSupport {d | t.label d = ⊤} := by
  refine ⟨t, ht, rfl, fun i j hij ↦ ?_⟩
  obtain rfl : i = j := Fin.ext hij
  exact ⟨fun _ ↦ rfl, Iff.rfl, fun h h' ↦ absurd h h'⟩

variable (t) in
/-- The core along a face embedding `e` is **rigid** in `t` when every admissible top support
containing the top cells supported on the core (the cells visible through `e`) contains every top
cell. -/
def IsRigidCoreIn (e : Fin k ↪ Fin n) : Prop :=
  ∀ H : Set (Fin t.card), t.IsAdmissibleTopSupport H →
    (∀ d ∈ t.visibleCells e, t.label d = ⊤ → d ∈ H) → ∀ d, t.label d = ⊤ → d ∈ H

/-- **A larger core is rigid** when a smaller one is: more cells are supported on it. -/
theorem IsRigidCoreIn.mono {e : Fin k ↪ Fin n} {e' : Fin m ↪ Fin n} (h : t.IsRigidCoreIn e)
    (he : Set.range e ⊆ Set.range e') : t.IsRigidCoreIn e' :=
  fun H hH hcore ↦ h H hH fun d hd ↦
    hcore d (Scheme.mem_visibleCells.mpr ((Scheme.mem_visibleCells.mp hd).trans he))

/-- In a top-free stage type every core is rigid. -/
theorem isRigidCoreIn_of_isTopFree (ht : t.IsTopFree) (e : Fin k ↪ Fin n) : t.IsRigidCoreIn e :=
  fun _ _ _ d hd ↦ absurd hd (ht d)

/-- **A core carrying no top is not rigid in a type with a top**, at a limit stage: if a legal `t`
is not top-free and no top cell of `t` is supported on the core along `e`, the core is not rigid in
`t`.  The type capped at an ordinal below the stage, self-visible at the arity and above every
proper label (`cap`, lawful by [Kni26, Lemma 2.5.8]), lowers every top label to a proper one,
keeping the others: the empty set is an admissible top support, it contains the top cells
supported on the core, of which there are none, and it misses a top cell of `t`. -/
theorem not_isRigidCoreIn_of_forall_visibleCells (hα : Order.IsSuccLimit α) (ht : t.IsLegal)
    {e : Fin k ↪ Fin n} (hvis : ∀ d ∈ t.visibleCells e, t.label d ≠ ⊤) (ht' : ¬ t.IsTopFree) :
    ¬ t.IsRigidCoreIn e := by
  intro hrig
  obtain ⟨o, hoα, ho⟩ := t.exists_label_le hα.bot_lt
  obtain ⟨c, hoc, hcα, hc⟩ := exists_lt_lt_isSelfVisible hα.isSuccPrelimit hoα n
  have hoc' : (o : Label.{u}) < c := by exact_mod_cast hoc
  have hadm : t.IsAdmissibleTopSupport ∅ := by
    refine ⟨t.cap c hc hcα, ht, rfl, fun i j hij ↦ ?_⟩
    obtain rfl : i = j := Fin.ext hij
    refine ⟨fun hne ↦ min_eq_left ((ho i hne).trans hoc'.le), ?_, fun hi _ ↦ ?_⟩
    · exact iff_of_false (isTopFree_cap i) (Set.notMem_empty i)
    · rw [cap_label (t := t) i, hi, min_eq_right le_top]
      exact isProper_coe c
  exact ht' fun d hd ↦ Set.notMem_empty d
    (hrig ∅ hadm (fun d' hd' htop ↦ absurd htop (hvis d' hd')) d hd)

/-- **A top-free core is not rigid in a type with a top**, at a limit stage: if a legal `D` has a
top-free face `p` along `e` and is not top-free, the core along `e` is not rigid in `D`.  The top
cells supported on the core are cells of the face, so there are none
(`not_isRigidCoreIn_of_forall_visibleCells`). -/
theorem not_isRigidCoreIn_of_restrictFace_isTopFree (hα : Order.IsSuccLimit α)
    {D : StageType.{u} α m} (hD : D.IsLegal) {e : Fin n ↪ Fin m} {p : StageType.{u} α n}
    (he : restrictFace e D = some p) (hp : p.IsTopFree) (hD' : ¬ D.IsTopFree) :
    ¬ D.IsRigidCoreIn e := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D e).mp he
  refine not_isRigidCoreIn_of_forall_visibleCells hα hD (fun y hy ↦ ?_) hD'
  obtain ⟨i, rfl⟩ : y ∈ Set.range (D.cellMap e) := by
    rw [Scheme.range_cellMap]
    exact hy
  exact hp i

/-- **The empty core is rigid exactly in the top-free types**: at a limit stage, the empty core is
rigid in a legal stage type exactly when the type is top-free.  No cell is supported on the empty
core, so otherwise the core is not rigid (`not_isRigidCoreIn_of_forall_visibleCells`). -/
theorem isRigidCoreIn_empty_iff_isTopFree (hα : Order.IsSuccLimit α) (ht : t.IsLegal)
    (e : Fin 0 ↪ Fin n) : t.IsRigidCoreIn e ↔ t.IsTopFree := by
  refine ⟨fun h ↦ by_contra fun ht' ↦ not_isRigidCoreIn_of_forall_visibleCells hα ht
    (fun d hd _ ↦ ?_) ht' h, fun h ↦ isRigidCoreIn_of_isTopFree h e⟩
  -- no cell is supported on the empty core: its scope would be empty
  have hs : t.toCellScheme.scope d = ∅ := by
    rw [Scheme.mem_visibleCells, Set.range_eq_empty] at hd
    exact coe_eq_empty.mp (Set.subset_empty_iff.mp hd)
  have hle := t.isWellFormed.isWellFormed.grade_le_card d
  have hpos := t.isWellFormed.isWellFormed.grade_pos d
  rw [hs, card_empty] at hle
  omega

end StageType

/-! ### Globally rigid cores -/

namespace Realization

variable {R : Realization.{u, v} α M}

variable (R) in
/-- A tuple `c` is a **globally rigid core** of `R` when, for every cover `x` of a stage type `t`
in `R` and every face embedding `e` with `x ∘ e = c`, the core along `e` is rigid in `t`. -/
def IsGloballyRigidCore (c : Fin k → M) : Prop :=
  ∀ ⦃m : ℕ⦄ (t : StageType.{u} α m) (x : Fin m → M) (e : Fin k ↪ Fin m), R.Covers t x →
    x ∘ e = c → t.IsRigidCoreIn e

/-- **A larger core is globally rigid**: every tuple containing the points of an injective
globally rigid core is a globally rigid core.  So a covering realization (every injective tuple
is a face of a cover) has a globally rigid core among its injectively enumerated finite sets
exactly when it has one among its covers. -/
theorem IsGloballyRigidCore.mono {c : Fin k → M} {c' : Fin m → M}
    (h : R.IsGloballyRigidCore c) (hc : Function.Injective c) (hcc : Set.range c ⊆ Set.range c') :
    R.IsGloballyRigidCore c' := by
  intro n t x e' hx hxe'
  have hmem (i : Fin k) : ∃ j, x (e' j) = c i := by
    obtain ⟨j, hj⟩ := hcc ⟨i, rfl⟩
    exact ⟨j, (congrFun hxe' j).trans hj⟩
  choose j hj using hmem
  have hxc : x ∘ (e' ∘ j) = c := funext hj
  have hinj : Function.Injective (e' ∘ j) := Function.Injective.of_comp (f := x) (hxc ▸ hc)
  refine (h t x ⟨_, hinj⟩ hx hxc).mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨j i, rfl⟩

/-- **Top-free realizations**: if every actual type is top-free, every tuple is a globally rigid
core. -/
theorem isGloballyRigidCore_of_forall_isTopFree (h : ∀ x : R.Occurrence, x.type.IsTopFree)
    (c : Fin k → M) : R.IsGloballyRigidCore c :=
  fun _ t x e hx _ ↦
    StageType.isRigidCoreIn_of_isTopFree (h ⟨_, ⟨x, hx.injective⟩, t, hx.eval_eq⟩) e

/-- **The empty core of a model**: for a model at a limit stage, the empty tuple is a globally
rigid core exactly when the top-grade supremum is `0`, that is, exactly when every actual type is
top-free (`topGradeSup_eq_zero_iff`). -/
theorem IsModel.isGloballyRigidCore_empty_iff (hR : R.IsModel) (hα : Order.IsSuccLimit α) :
    R.IsGloballyRigidCore ![] ↔ R.topGradeSup = 0 := by
  rw [topGradeSup_eq_zero_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ isGloballyRigidCore_of_forall_isTopFree h _⟩
  refine (StageType.isRigidCoreIn_empty_iff_isTopFree hα (hR.isLegal _ _ x.eval_tuple)
    Function.Embedding.ofIsEmpty).mp ?_
  exact h x.type x.tuple _ (covers_of_eval _ x.eval_tuple) (funext fun i ↦ i.elim0)

/-- **Globally rigid cores in a transport** are the transports of globally rigid cores: the covers
of a transport are the transports of the covers (`covers_map_iff`). -/
theorem isGloballyRigidCore_map_iff {N : Type*} (e : M ≃ N) {c : Fin k → N} :
    (R.map e).IsGloballyRigidCore c ↔ R.IsGloballyRigidCore (e.symm ∘ c) := by
  refine ⟨fun h m t x f hx hxf ↦ h t (e ∘ x) f ((covers_map_iff e).mpr ?_) ?_,
    fun h m t x f hx hxf ↦ h t (e.symm ∘ x) f ((covers_map_iff e).mp hx) ?_⟩
  · rwa [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
  · rw [Function.comp_assoc, hxf, ← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]
  · rw [Function.comp_assoc, hxf]

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.Comparison
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactAge
-- import VaughtConjecture.Continuation.Terminal

/-!
# Comparison of expansions sharing a property

Roadmap, Layer 4 (the rigid-core, residual, and hollow comparisons, as instances of the exact-age
comparison of `VaughtConjecture.Continuation.ExactAge`); semantic contract, item 8.

Terminality is not a hypothesis here: each comparison holds for any two expansions sharing its
property.  Terminality enters only in showing that every terminal model has one of these
properties (the countable cover of the terminal classes, Layer 4).

**Rigid cores from finite-extension receiving.**  Let `R` be exactly consistent at a limit stage
with finite-extension receiving (`Realization.HasFiniteExtensionReceiving`).  Over a cover `c` of a
stage type `t`, let `D` be a legal donor restricting to `t` along `g`, in which the root is a rigid
core (`StageType.IsRigidCoreIn D g`).  Then some cover of `D` itself extends `c`
(`Realization.exists_covers_of_isRigidCoreIn`):

* since the stage is a limit, some ordinal `δ` below the stage lies above every label of `D` other
  than `⊤` (`StageType.exists_lt_forall_label_lt`), and `δ` is a permitted cutoff;
* receiving `D` at `δ` gives a cover `u` with `u ∘ g = c` whose type `q` agrees with `D` below `δ`:
  so `q` agrees with `D` at every cell not labelled `⊤` in `D`, and at the top cells of `D` it is
  `⊤` or an ordinal at least `δ`; hence `q` witnesses that its own top cells form an admissible
  top support of `D` (`StageType.IsAdmissibleTopSupport`);
* by exact consistency the face of `q` along `g` is the type `t` of the root, which is also the
  face of `D`: so `q` agrees with `D` at every cell visible through `g`, and the top cells of `D`
  supported on the root are top cells of `q`;
* rigidity of the root in `D` makes every top cell of `D` a top cell of `q`, so `q = D`
  (`StageType.eq_of_mem_receivingFamily_of_isRigidCoreIn`).

Only exact consistency, the limit stage, legality of the donor, and rigidity in the donor are
used: neither covering, nor any family clause of a model, nor any property of the root beyond
being a cover.  Without rigidity, receiving at a cutoff is not exact
(`VaughtConjecture.Continuation.ComparisonExamples`: a capped donor).

**The rigid-core comparison.**  For a stage type `p` on `k₀` points, the **pointed age of a rigid
core of type `p`** (`StageType.rigidCoreAge`) consists, at positions `ι : Fin k₀ ↪ Fin m`, of the
legal stage types with face `p` along `ι` in which the core along `ι` is rigid.  Exact receiving
within it at any core follows from the above, since a donor in which the core is rigid has the
root, which contains the core, rigid too (`StageType.IsRigidCoreIn.mono`).  In a model in which a
cover `x₀` of `p` is a globally rigid core (`Realization.IsGloballyRigidCore`), every actual type of
a cover containing `x₀` lies in this age.  So the exact-age comparison applies to two expansions
with finite-extension receiving and globally rigid cores of one type `p`
(`Realization.exists_equiv_comp_eq_of_isGloballyRigidCore`): their base structures are isomorphic,
by an isomorphism carrying one core to the other.  Finite-extension receiving of models is (R1) of
the table of Layer 3 (equivalently finite-cut receiving,
`Realization.hasFiniteExtensionReceiving_iff`), still to be proved for models in general; here it
is a hypothesis of each comparison.  No other receiving statement for donors with top cells is
used: rigidity is what makes cutoff receiving exact.

**The top-free comparison** is the instance on no points.  There is a single stage type on no
points (`StageType.eq_of_zero`), every model covers it by the empty tuple
(`Realization.IsModel.exists_covers_zero`), and at a limit stage the empty core is rigid in a legal
type exactly when the type is top-free (`StageType.isRigidCoreIn_empty_iff_isTopFree`), so the
pointed age on no points is the set of legal top-free types (`StageType.rigidCoreAge_zero`), and
the empty tuple is a globally rigid core of a model exactly when its top-grade supremum is `0`.  So
two expansions with finite-extension receiving and top-grade supremum `0` have isomorphic base
structures (`Realization.nonempty_equiv_of_topGradeSup_eq_zero`).

**The residual and hollow comparisons, under named hypotheses.**  (R2) and (R3) of the table of
Layer 3 are stated here as hypotheses, at the strength of the table and at limit stages:

* `Realization.ResidualReceiving` ((R2)): in a model with no cover that is a globally rigid core
  and with top-grade supremum `K`, over every cover, the empty one included, every one-point coface
  of top grade at most `K` is the type of the cover extended by one point;
* `Realization.HollowReceiving H` ((R3)): in a model satisfying `H` with unbounded top-grade
  growth, over every cover, the empty one included, every one-point coface is the type of the cover
  extended by one point.

Hollowness is not defined in this library yet: the predicate `H` is a parameter, to be fixed as the
hollowness predicate of the continuation criterion (output 3 of higher-stage reconstruction), so
that one predicate is used in both.  Both statements are still to be proved; by the table, both use,
among other inputs, the coatom extension construction ((R6)), that is, the coatom extension property
`StageType.HasCoatomExtensions`, compiled in this repository (theorem named) at every stage that is
zero or a limit (`StageType.hasCoatomExtensions`).  The families `{D | D legal, topGrade D ≤ K}` and
`{D | D legal}` are closed under the face maps (`StageType.IsLegal.restrictFace`,
`StageType.topGrade_le_of_restrictFace`), so the one-point form gives exact receiving within them
(`Realization.ExactReceivingWithin.of_one_point`); every actual type of a model lies in them (top
grade at most the top-grade supremum, `Occurrence.topGrade_le_topGradeSup`), and the initial match
is the pair of empty covers.  Hence the residual comparison
(`Realization.nonempty_equiv_of_residual`: two expansions with no cover that is a globally rigid
core and with the same top-grade supremum `K`, under `ResidualReceiving`) and the hollow comparison
(`Realization.nonempty_equiv_of_hollow`: two expansions satisfying `H` with unbounded growth, under
`HollowReceiving H`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Finset FirstOrder Language Label

variable {α : Ordinal.{u}} {n m k₀ : ℕ}

/-! ### Exact receiving at a rigid root -/

namespace StageType

/-- **Receiving at a rigid root is exact.**  Let `q` agree with a legal `D` below a cutoff `δ`
above every label of `D` other than `⊤`, and let `q` and `D` have a common face along `g`.  If the
root along `g` is a rigid core in `D`, then `q = D`: the top cells of `q` form an admissible top
support of `D` containing the top cells supported on the root. -/
theorem eq_of_mem_receivingFamily_of_isRigidCoreIn {D q : StageType.{u} α m} (hD : D.IsLegal)
    {δ : Ordinal.{u}} (hδ : ∀ j, D.label j ≠ ⊤ → D.label j < (δ : Label.{u}))
    (hq : q ∈ receivingFamily D δ)
    {g : Fin n ↪ Fin m} {t : StageType.{u} α n} (hqg : restrictFace g q = some t)
    (hDg : restrictFace g D = some t) (hrig : D.IsRigidCoreIn g) : q = D := by
  obtain ⟨hs, hl⟩ := hq
  obtain ⟨S, ℓ, hw, hc, hlaw, hat⟩ := q
  obtain ⟨S', ℓ', hw', hc', hlaw', hat'⟩ := D
  obtain rfl : S = S' := hs
  have hl (j : Fin S.card) : min (ℓ j) δ = min (ℓ' j) δ := hl j j rfl
  -- the labels other than `⊤` are kept
  have hnt (j : Fin S.card) (hj : ℓ' j ≠ ⊤) : ℓ j = ℓ' j := by
    have h := hl j
    rw [min_eq_left (hδ j hj).le] at h
    rcases le_total (ℓ j) δ with h' | h'
    · rwa [min_eq_left h'] at h
    · rw [min_eq_right h'] at h
      exact absurd (h ▸ hδ j hj) (lt_irrefl _)
  -- the cells visible through `g` are kept
  have hvis (j : Fin S.card) (hj : j ∈ S.visibleCells g) : ℓ j = ℓ' j := by
    obtain ⟨hfq, hq⟩ := (restrictFace_eq_some_iff _ g).mp hqg
    obtain ⟨hfD, hD⟩ := (restrictFace_eq_some_iff _ g).mp hDg
    obtain ⟨k, rfl⟩ : j ∈ Set.range (S.cellMap g) := by
      rw [Scheme.range_cellMap]
      exact hj
    exact label_congr (hq.trans hD.symm) (i := k) (j := k) rfl
  -- the top cells of `q` form an admissible top support of `D`
  have hadm : IsAdmissibleTopSupport ⟨S, ℓ', hw', hc', hlaw', hat'⟩ {j | ℓ j = ⊤} := by
    -- legality concerns only the scheme, so `hD` is also the legality of `q`
    refine ⟨⟨S, ℓ, hw, hc, hlaw, hat⟩, hD, rfl, fun i j hij ↦ ?_⟩
    obtain rfl : i = j := Fin.ext hij
    refine ⟨hnt i, Iff.rfl, fun htop hi ↦ ?_⟩
    -- unfold the labels of the structure literals
    change ℓ i ≠ ⊤ at hi
    change (ℓ i).IsProper
    have h := hl i
    simp only at htop
    rw [htop, min_eq_right le_top] at h
    have hge : (δ : Label.{u}) ≤ ℓ i := by
      by_contra hlt
      rw [min_eq_left (le_of_not_ge hlt)] at h
      exact hlt h.ge
    revert hge hi
    induction ℓ i using Label.recBotCoeTop with
    | bot => exact fun _ hge ↦ absurd hge (by simp)
    | coe o => exact fun _ _ ↦ isProper_coe o
    | top => exact fun h _ ↦ absurd rfl h
  have htop := hrig _ hadm fun j hj htop ↦ (hvis j hj).trans htop
  refine ext rfl fun i j hij ↦ ?_
  obtain rfl : i = j := Fin.ext hij
  by_cases hi : ℓ' i = ⊤
  · exact (htop i hi).trans hi.symm
  · exact hnt i hi

/-- The **pointed age of a rigid core of type `p`**: at positions `ι`, the legal stage types whose
face along `ι` is `p` and in which the core along `ι` is rigid. -/
def rigidCoreAge (p : StageType.{u} α k₀) (m : ℕ) (ι : Fin k₀ ↪ Fin m) :
    Set (StageType.{u} α m) :=
  {D | D.IsLegal ∧ restrictFace ι D = some p ∧ D.IsRigidCoreIn ι}

/-- **Membership in the pointed age of a rigid core**: a legal stage type with face `p` along `ι`,
in which the core along `ι` is rigid. -/
@[simp] theorem mem_rigidCoreAge {p : StageType.{u} α k₀} {ι : Fin k₀ ↪ Fin m}
    {D : StageType.{u} α m} :
    D ∈ rigidCoreAge p m ι ↔ D.IsLegal ∧ restrictFace ι D = some p ∧ D.IsRigidCoreIn ι :=
  Iff.rfl

/-- **The pointed age on no points** is the set of legal top-free stage types, at a limit stage:
the stage type on no points is unique, and the empty core is rigid exactly in the top-free
types. -/
theorem rigidCoreAge_zero (hα : Order.IsSuccLimit α) (p : StageType.{u} α 0)
    (ι : Fin 0 ↪ Fin m) : rigidCoreAge p m ι = {D | D.IsLegal ∧ D.IsTopFree} := by
  ext D
  refine ⟨fun ⟨hD, _, hr⟩ ↦ ⟨hD, (isRigidCoreIn_empty_iff_isTopFree hα hD ι).mp hr⟩,
    fun ⟨hD, ht⟩ ↦ ⟨hD, ?_, isRigidCoreIn_of_isTopFree ht ι⟩⟩
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (D.isSome_restrictFace_of_zero ι)
  rw [hp', eq_of_zero p' p]

/-- Legality and a bound on the top grade pass to faces. -/
theorem isLegal_and_topGrade_le_of_restrictFace {K : ℕ} {D : StageType.{u} α m}
    (hD : D.IsLegal ∧ D.topGrade ≤ K) {f : Fin n ↪ Fin m} {p : StageType.{u} α n}
    (hf : StageType.restrictFace f D = some p) : p.IsLegal ∧ p.topGrade ≤ K :=
  ⟨hD.1.restrictFace f hf, (StageType.topGrade_le_of_restrictFace hf).trans hD.2⟩

end StageType

namespace Realization

section Receiving

variable {M : Type w} {R : Realization.{u, w} α M}

/-- **Exact receiving at a rigid root, from finite-extension receiving.**  In an exactly
consistent realization at a limit stage with finite-extension receiving, a legal donor over a
cover `c`, in which the root is a rigid core, is the type of a cover extending `c`.  The donor is
received at a cutoff above all its labels other than `⊤`. -/
theorem exists_covers_of_isRigidCoreIn (hR : R.IsConsistent) (hα : Order.IsSuccLimit α)
    (hrec : R.HasFiniteExtensionReceiving) {t : StageType.{u} α n} {c : Fin n → M}
    (hc : R.Covers t c) {D : StageType.{u} α m} {g : Fin n ↪ Fin m} (hD : D.IsLegal)
    (hg : StageType.restrictFace g D = some t) (hrig : D.IsRigidCoreIn g) :
    ∃ u : Fin m → M, R.Covers D u ∧ u ∘ g = c := by
  obtain ⟨δ, hδα, hδ⟩ := D.exists_lt_forall_label_lt hα
  obtain ⟨u, hu, q, hq, huq⟩ :=
    hrec ⟨c, hc.injective⟩ t hc.eval_eq D g hD hg δ (isPermittedCutoff_coe.mpr hδα)
  have hqg : StageType.restrictFace g q = some t := by
    rw [← hR u q g huq, hu]
    exact hc.eval_eq
  obtain rfl := StageType.eq_of_mem_receivingFamily_of_isRigidCoreIn hD hδ hq hqg hg hrig
  exact ⟨u, covers_of_eval u huq, funext fun i ↦ DFunLike.congr_fun hu i⟩

/-- **Exact receiving within the pointed age of a rigid core**, at any core, for an exactly
consistent realization at a limit stage with finite-extension receiving. -/
theorem exactReceivingWithinAt_rigidCoreAge (hR : R.IsConsistent) (hα : Order.IsSuccLimit α)
    (hrec : R.HasFiniteExtensionReceiving) (x₀ : Fin k₀ → M) (p : StageType.{u} α k₀) :
    R.ExactReceivingWithinAt x₀ (StageType.rigidCoreAge p) :=
  fun _ _ _ _ ι hc _ _ g hD hg ↦
    exists_covers_of_isRigidCoreIn hR hα hrec hc (StageType.mem_rigidCoreAge.mp hD).1 hg
      ((StageType.mem_rigidCoreAge.mp hD).2.2.mono (by rintro _ ⟨i, rfl⟩; exact ⟨ι i, rfl⟩))

/-- **The top-free case**: exact receiving of the legal top-free stage types, for an exactly
consistent realization at a limit stage with finite-extension receiving; every core is rigid in a
top-free type. -/
theorem exactReceivingWithin_isTopFree (hR : R.IsConsistent) (hα : Order.IsSuccLimit α)
    (hrec : R.HasFiniteExtensionReceiving) :
    R.ExactReceivingWithin fun _ ↦ {D | D.IsLegal ∧ D.IsTopFree} :=
  fun _ _ _ _ hc _ g hD hg ↦ exists_covers_of_isRigidCoreIn hR hα hrec hc hD.1 hg
    (StageType.isRigidCoreIn_of_isTopFree hD.2 g)

/-- **Age inclusion at a globally rigid core**: in a model in which a cover `x₀` of `p` is a
globally rigid core, every actual type of a cover containing `x₀` at positions `ι` lies in the
pointed age of a rigid core of type `p`. -/
theorem IsGloballyRigidCore.mem_rigidCoreAge {p : StageType.{u} α k₀} {x₀ : Fin k₀ → M}
    (hcore : R.IsGloballyRigidCore x₀) (hR : R.IsModel) (hc : R.Covers p x₀) {s : Fin m ↪ M}
    (ι : Fin k₀ ↪ Fin m) {D : StageType.{u} α m} (hs : R.eval s = some D) (hsι : ⇑s ∘ ι = x₀) :
    D ∈ StageType.rigidCoreAge p m ι := by
  refine StageType.mem_rigidCoreAge.mpr
    ⟨hR.isLegal s D hs, ?_, hcore D s ι (covers_of_eval s hs) hsι⟩
  rw [← hR.isConsistent s D ι hs, ← hc.eval_eq]
  congr 1
  ext i
  exact congrFun hsι i

/-- In a model, the actual types are legal with top grade at most the top-grade supremum. -/
theorem IsModel.isLegal_and_topGrade_le {K : ℕ} (hR : R.IsModel) (hK : R.topGradeSup = K)
    {s : Fin m ↪ M} {D : StageType.{u} α m} (hs : R.eval s = some D) :
    D.IsLegal ∧ D.topGrade ≤ K :=
  ⟨hR.isLegal s D hs, by exact_mod_cast hK ▸ (⟨m, s, D, hs⟩ : R.Occurrence).topGrade_le_topGradeSup⟩

end Receiving

/-! ### The named receiving hypotheses -/

/-- **Exact residual receiving**, (R2) of the table of Layer 3, still to be proved: in a model at a
limit stage with no cover that is a globally rigid core and with top-grade supremum `K`, over
every cover `c` of a stage type `t`, the empty cover included, every one-point coface of `t` of
top grade at most `K` is the type of `c` extended by one point. -/
structure ResidualReceiving : Prop where
  /-- Over every cover, every one-point coface of top grade at most `K` is received exactly. -/
  exists_covers ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ ⦃K : ℕ⦄ :
    Order.IsSuccLimit α → R.IsModel →
      (¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
        R.IsGloballyRigidCore c) →
      R.topGradeSup = K → ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
        ∀ D ∈ t.cofaces, D.topGrade ≤ K → ∃ y : M, R.Covers D (Fin.snoc c y)

/-- **Exact hollow-growth receiving**, (R3) of the table of Layer 3, still to be proved: in a
model at a limit stage satisfying `H`, with unbounded top-grade growth, over every cover `c` of a
stage type `t`, the empty cover included, every one-point coface of `t` is the type of `c`
extended by one point.  The predicate `H` is to be fixed as the hollowness predicate of the
continuation criterion (output 3 of higher-stage reconstruction); it is a parameter here. -/
structure HollowReceiving (H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop) :
    Prop where
  /-- Over every cover, every one-point coface is received exactly. -/
  exists_covers ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ :
    Order.IsSuccLimit α → R.IsModel → H R → R.topGradeSup = ⊤ →
      ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
        ∀ D ∈ t.cofaces, ∃ y : M, R.Covers D (Fin.snoc c y)

/-! ### The comparisons -/

section Comparison

variable {M N : Type w} [baseLanguage.{u}.Structure M] [baseLanguage.{u}.Structure N]
  [Countable M] [Countable N] {R : Realization.{u, w} α M} {R' : Realization.{u, w} α N}

/-- **The rigid-core comparison**: two expansions of countable base structures at a limit stage,
with finite-extension receiving, and with globally rigid cores `x₀` and `y₀` covering one stage
type `p`, have an isomorphism of their base structures carrying `x₀` to `y₀`. -/
theorem exists_equiv_comp_eq_of_isGloballyRigidCore {p : StageType.{u} α k₀} {x₀ : Fin k₀ → M}
    {y₀ : Fin k₀ → N} (hα : Order.IsSuccLimit α) (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hrec : R.HasFiniteExtensionReceiving) (hrec' : R'.HasFiniteExtensionReceiving)
    (hc : R.Covers p x₀) (hc' : R'.Covers p y₀) (hcore : R.IsGloballyRigidCore x₀)
    (hcore' : R'.IsGloballyRigidCore y₀) : ∃ e : M ≃[baseLanguage.{u}] N, ⇑e ∘ x₀ = y₀ :=
  exists_equiv_comp_eq_of_exactReceivingWithinAt he he'
    (fun _ _ ι _ hs hsι ↦ hcore.mem_rigidCoreAge he.isModel hc ι hs hsι)
    (fun _ _ ι _ hs hsι ↦ hcore'.mem_rigidCoreAge he'.isModel hc' ι hs hsι)
    (exactReceivingWithinAt_rigidCoreAge he.isModel.isConsistent hα hrec x₀ p)
    (exactReceivingWithinAt_rigidCoreAge he'.isModel.isConsistent hα hrec' y₀ p) hc hc'

/-- **The rigid-core comparison**, unpointed. -/
theorem nonempty_equiv_of_isGloballyRigidCore {p : StageType.{u} α k₀} {x₀ : Fin k₀ → M}
    {y₀ : Fin k₀ → N} (hα : Order.IsSuccLimit α) (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hrec : R.HasFiniteExtensionReceiving) (hrec' : R'.HasFiniteExtensionReceiving)
    (hc : R.Covers p x₀) (hc' : R'.Covers p y₀) (hcore : R.IsGloballyRigidCore x₀)
    (hcore' : R'.IsGloballyRigidCore y₀) : Nonempty (M ≃[baseLanguage.{u}] N) :=
  let ⟨e, _⟩ := exists_equiv_comp_eq_of_isGloballyRigidCore hα he he' hrec hrec' hc hc' hcore
    hcore'
  ⟨e⟩

omit [Countable M] [Countable N] in
/-- Two expansions have covers of one stage type on no points by the empty tuples. -/
private theorem exists_covers_zero₂ (he : R.IsExpansionOf) (he' : R'.IsExpansionOf) :
    ∃ p : StageType.{u} α 0, R.Covers p ![] ∧ R'.Covers p ![] := by
  obtain ⟨p, hp⟩ := he.isModel.exists_covers_zero
  obtain ⟨p', hp'⟩ := he'.isModel.exists_covers_zero
  exact ⟨p, hp, StageType.eq_of_zero p' p ▸ hp'⟩

/-- **The top-free comparison**, the rigid-core comparison on no points: two expansions of
countable base structures at a limit stage, with finite-extension receiving and top-grade
supremum `0`, have isomorphic base structures. -/
theorem nonempty_equiv_of_topGradeSup_eq_zero (hα : Order.IsSuccLimit α) (he : R.IsExpansionOf)
    (he' : R'.IsExpansionOf) (hrec : R.HasFiniteExtensionReceiving)
    (hrec' : R'.HasFiniteExtensionReceiving) (h : R.topGradeSup = 0) (h' : R'.topGradeSup = 0) :
    Nonempty (M ≃[baseLanguage.{u}] N) :=
  let ⟨_, hp, hp'⟩ := exists_covers_zero₂ he he'
  nonempty_equiv_of_isGloballyRigidCore hα he he' hrec hrec' hp hp'
    ((he.isModel.isGloballyRigidCore_empty_iff hα).mpr h)
    ((he'.isModel.isGloballyRigidCore_empty_iff hα).mpr h')

/-- The comparison over a face-closed family from one-point exact receiving, starting from the
empty covers. -/
private theorem nonempty_equiv_of_one_point {A : ∀ m, Set (StageType.{u} α m)}
    (hA : ∀ ⦃m k : ℕ⦄ (D : StageType.{u} α m) (f : Fin k ↪ Fin m) (p : StageType.{u} α k),
      D ∈ A m → StageType.restrictFace f D = some p → p ∈ A k)
    (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hage : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (D : StageType.{u} α m), R.eval s = some D → D ∈ A m)
    (hage' : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ N) (D : StageType.{u} α m), R'.eval s = some D → D ∈ A m)
    (h1 : ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
      ∀ D ∈ A (n + 1), StageType.restrictFace Fin.castSuccEmb D = some t →
        ∃ y : M, R.Covers D (Fin.snoc c y))
    (h1' : ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → N), R'.Covers t c →
      ∀ D ∈ A (n + 1), StageType.restrictFace Fin.castSuccEmb D = some t →
        ∃ y : N, R'.Covers D (Fin.snoc c y)) :
    Nonempty (M ≃[baseLanguage.{u}] N) :=
  let ⟨_, hp, hp'⟩ := exists_covers_zero₂ he he'
  nonempty_equiv_of_exactReceivingWithin he he' hage hage'
    (.of_one_point he.isModel.isConsistent hA fun _ t c hc D hD hDt ↦
      let ⟨y, hy⟩ := h1 t c hc D hD hDt
      ⟨Fin.snoc c y, hy, Fin.snoc_comp_castSucc⟩)
    (.of_one_point he'.isModel.isConsistent hA fun _ t c hc D hD hDt ↦
      let ⟨y, hy⟩ := h1' t c hc D hD hDt
      ⟨Fin.snoc c y, hy, Fin.snoc_comp_castSucc⟩) hp hp'

/-- **The residual comparison**, under (R2): two expansions of countable base structures at a
limit stage, with no cover that is a globally rigid core and with the same top-grade supremum
`K`, have isomorphic base structures.  The age is that of the legal types of top grade at most
`K`. -/
theorem nonempty_equiv_of_residual (hres : ResidualReceiving.{u, w}) (hα : Order.IsSuccLimit α)
    (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hcore : ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c)
    (hcore' : ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → N), R'.Covers p c ∧
      R'.IsGloballyRigidCore c)
    {K : ℕ} (hK : R.topGradeSup = K) (hK' : R'.topGradeSup = K) :
    Nonempty (M ≃[baseLanguage.{u}] N) :=
  nonempty_equiv_of_one_point (A := fun _ ↦ {D | D.IsLegal ∧ D.topGrade ≤ K})
    (fun _ _ _ _ _ hD hf ↦ StageType.isLegal_and_topGrade_le_of_restrictFace hD hf) he he'
    (fun _ _ _ hs ↦ he.isModel.isLegal_and_topGrade_le hK hs)
    (fun _ _ _ hs ↦ he'.isModel.isLegal_and_topGrade_le hK' hs)
    (fun _ t c hc D hD hDt ↦ hres.exists_covers hα he.isModel hcore hK t c hc D ⟨hD.1, hDt⟩ hD.2)
    (fun _ t c hc D hD hDt ↦ hres.exists_covers hα he'.isModel hcore' hK' t c hc D ⟨hD.1, hDt⟩
      hD.2)

/-- **The hollow comparison**, under (R3) for a predicate `H` (to be fixed as hollowness): two
expansions of countable base structures at a limit stage satisfying `H`, with unbounded
top-grade growth, have isomorphic base structures.  The age is that of all legal types. -/
theorem nonempty_equiv_of_hollow
    {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    (hhol : HollowReceiving.{u, w} H) (hα : Order.IsSuccLimit α) (he : R.IsExpansionOf)
    (he' : R'.IsExpansionOf) (hH : H R) (hH' : H R') (h : R.topGradeSup = ⊤)
    (h' : R'.topGradeSup = ⊤) : Nonempty (M ≃[baseLanguage.{u}] N) :=
  nonempty_equiv_of_one_point (A := fun _ ↦ {D | D.IsLegal})
    (fun _ _ _ f _ hD hf ↦ StageType.IsLegal.restrictFace f hD hf) he he'
    (fun _ s D hs ↦ he.isModel.isLegal s D hs) (fun _ s D hs ↦ he'.isModel.isLegal s D hs)
    (fun _ t c hc D hD hDt ↦ hhol.exists_covers hα he.isModel hH h t c hc D ⟨hD, hDt⟩)
    (fun _ t c hc D hD hDt ↦ hhol.exists_covers hα he'.isModel hH' h' t c hc D ⟨hD, hDt⟩)

end Comparison

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Realization.Receiving
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Basic
-- import VaughtConjecture.Realization.Model

/-!
# Receiving for finite extensions

Roadmap, Layer 3 (receiving for finite extensions); semantic contract, item 12 (one permitted
cutoff at a time; the donor is a type at the stage of the realization, so no projected-donor
lifting is involved).

Fix a realization `R` at a stage `α`.  A **root** is a typed tuple `t` of `R`, of type `p`.  A
**donor** over `t` is a legal stage type `D` on `m` points together with an embedding
`g : Fin n ↪ Fin m` of coordinates along which `D` restricts to `p`.  Receiving the donor gives a
tuple `u` with `g.trans u = t`, so that `t` is kept literally.  Finite-cut receiving
(`HasFiniteCutReceiving`) receives donors on one new point; finite-extension receiving
(`HasFiniteExtensionReceiving`) receives donors on any finite number of new points.  This file
proves that the first gives the second for an exactly consistent realization at a stage that is
zero or a limit
(`HasFiniteCutReceiving.hasFiniteExtensionReceiving`), so that the two are equivalent there
(`hasFiniteExtensionReceiving_iff`, `IsModel.hasFiniteExtensionReceiving_iff`).  No countability
of the stage, covering, legality of the types of `R`, or family clause of a model is used.

**The chain.**  The points of `D` outside the face `g` are added one at a time, in an order given
by the **donor's plan** (the closed faces of the scheme of `D`): by accessibility of the plan
(`Geometry.IsPlan.exists_insert_mem`) some point `x` outside the face spans, with the face, a
closed face again, so the face `g` followed by `x` (`Fin.Embedding.snoc`) restricts `D` to a legal
stage type `D₁` on `n + 1` points whose face along the initial segment is that of `D` along `g`.
The chain is run at an **auxiliary cap** `c'`, an ordinal with `c < c' < α` self-visible at the
arity `m` of the donor (`Label.exists_lt_lt_isSelfVisible`); at the end the observation at the
requested cutoff `c` is read off by capping (`StageType.mem_receivingFamily_of_le`).  The
**received root** of a step is the tuple received so far: it extends `t` literally, and its type
`q` agrees with the corresponding face of `D` at `c'`.  Each step has two parts.

* **Repair** (`StageType.exists_restrictFace_eq_mem_receivingFamily`): the type `q` of the
  received root agrees with the face of `D₁` along the initial segment only at the cap.
  Bountifulness of the scheme of `D₁` extends the labels of `q` to a lawful section with the
  observation of `D₁` at `c'`; its stage reduction is a legal coface `d` of `q` with the
  observation of `D₁` at `c'`.
* **Receive**: finite-cut receiving over the received root, with donor `d` at the permitted cutoff
  `c'`, gives one new point; the extended tuple is the next received root, and its type agrees
  with `d`, hence with `D₁`, at `c'` (`StageType.mem_receivingFamily_trans`).

When every point of `D` has been added, the received root enumerates the points of `D` in the
order of the chain; reindexing it along the final face, now a bijection (exact consistency,
`eval_equiv_trans_of_eval`) gives a tuple `u` with `g.trans u = t` and a type in the receiving
family of `D` (`StageType.reindex_mem_receivingFamily`).

**Where literal restriction could be lost.**

* *The next donor is not a coface of the received root.*  The face `D₁` of `D` restricts along
  the initial segment to the face `p'` of `D` along `g`, whereas the received root has a type `q`
  that agrees with `p'` only below the cap: labels at or above the cap may differ, and
  some may be the formal top.  In general `q ≠ p'`, so `D₁` is not a coface of `q` and finite-cut
  receiving does not apply to it.  The repair replaces `D₁` by a coface `d` of `q`.
* *The requested cutoff cannot be the repair cap.*  Bountifulness extends lawful sections only at
  caps self-visible at the arity of the scheme, and a permitted cutoff need not be self-visible
  at any positive arity: `0` is not, and neither is the cutoff `λ_η = ω + ω · η` of the transfer
  of `VaughtConjecture.Expansion.Agreement`, whose finite part is `0` (`Label.isSelfVisible_coe`).
  The auxiliary cap `c'` is self-visible at the arity `m` of `D`, hence at every arity of the
  chain (`Label.IsSelfVisible.mono`).
* *Agreement is kept at the auxiliary cap through the chain.*  If a step received only at `c`,
  the next repair, at `c'`, would lack its hypothesis (agreement of `q` with `p'` at `c'`).  So
  every step receives at `c'`, which is a permitted cutoff because `c' < α`; this is why `c'`
  is an ordinal strictly below the stage, and not the formal top, which is self-visible but not
  permitted.
* *The root `t` itself* is never lost: each step extends the received root literally, and the
  composite embeddings agree by `Fin.Embedding.init_snoc`.
* *The order of the chain and the coordinates of `D`* differ; the final reindexing along a
  bijection is where exact consistency is used, and it is the only place.

**Hypotheses.**  The stage is zero or a limit (`Order.IsSuccPrelimit α`): the repaired type is a
stage reduction of a lawful section (`StageType.ofIsLawful`), and the auxiliary cap exists
strictly between `c` and `α`.  At stage zero there are no permitted cutoffs, so the statement is
vacuous there.  Exact consistency (`IsConsistent`) is used once, in the final reindexing: when `g`
is a permutation of the coordinates of the root, the requested tuple is a permutation of `t`,
which without permutation invariance may be untyped.

**Descent along stage reduction** (`HasFiniteCutReceiving.reduce`).  The stage reduction of a
realization with finite-cut receiving at a stage `α` that is zero or a limit, to a stage `β ≤ α`
that is zero or a limit, has finite-cut receiving.  A coface `d` at `β` of a reduced type is lifted,
by bountifulness of its scheme, to a coface at `α` agreeing with `d` at an auxiliary cap `c'`
strictly between the cutoff and `β` and self-visible at the arity of `d`
(`StageType.exists_isLawful_lift`); that coface is received at `c'`, a permitted cutoff at `α`, and
the received occurrence, reduced to `β`, agrees with `d` below the cutoff.  This is receiving one
permitted cutoff at a time, not exact projected receiving (semantic contract, item 12): the
received type need not reduce to `d` itself.

**Infinitude** (`infinite_of_hasFiniteCutReceiving`).  An exactly consistent, covering realization
at a positive stage with the finite-cut receiving property is infinite once the type of every
occurrence has a coface: the empty face of an occurrence is typed, and receiving a coface at the
cutoff `0` extends each occurrence by a point off it (`RealizesOver.exists_notMem`), so there are
occurrences of every arity.  This is the realization form of the infinitude of models of the
density sentence; no clause of a model is used.

**Status.**  The reduction of finite-extension receiving to finite-cut receiving, and the descent of
finite-cut receiving along stage reduction, are proved here.  Finite-cut receiving of models in
general, (R1) of the table of Layer 3, is open (the universal gated extension hypothesis
`StageType.HasGatedPinnedExtensions` fails at every stage,
`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`, and the coupled form
`StageType.HasCoupledGatedPinnedExtensions` is false at every stage above `1`,
`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`), and through
`Expansion.FiniteCutReceiving` it is the remaining hypothesis of the transfer of
`VaughtConjecture.Expansion.Agreement`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u v

namespace VaughtConjecture.Realization

open Finset Label StageType

variable {α : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} α M}

/-- **Receiving along the donor's plan, at a self-visible cap.**  Let `R` have the finite-cut
receiving property and be exactly consistent at a stage that is zero or a limit, let `D` be a
legal stage type on `m` points, and let `c` be a permitted cutoff self-visible at `m`.  If a root
`t` has a type `p` that agrees at `c` with the face `p'` of `D` along `g`, then some tuple `u`
extends `t` along `g` literally and has a type that agrees with `D` at `c`.  The proof is by
induction on the number `m - n` of new points; at `p = p'` this is finite-extension receiving at
the cap `c`. -/
theorem HasFiniteCutReceiving.exists_extend_of_mem_receivingFamily
    (hrec : R.HasFiniteCutReceiving) (hR : R.IsConsistent) (hα : Order.IsSuccPrelimit α)
    {m : ℕ} {D : StageType.{u} α m} (hD : D.IsLegal)
    {c : Label.{u}} (hc : IsPermittedCutoff α c) (hcv : IsSelfVisible m c)
    {n : ℕ} {t : Fin n ↪ M} {p : StageType.{u} α n} (ht : R.eval t = some p)
    {g : Fin n ↪ Fin m} {p' : StageType.{u} α n} (hg : restrictFace g D = some p')
    (hp : p ∈ receivingFamily p' c) :
    ∃ u : Fin m ↪ M, g.trans u = t ∧ ∃ q ∈ receivingFamily D c, R.eval u = some q := by
  induction hk : m - n using Nat.strong_induction_on generalizing n t p p' g with
  | _ k ih =>
    subst hk
    by_cases hsurj : Function.Surjective g
    · -- The face is the whole donor: `D` is `p'` transported along the inverse of `g`, and the
      -- root, reindexed along the inverse of `g`, is received.
      set G := Equiv.ofBijective g ⟨g.injective, hsurj⟩
      have hDp : p'.reindex G.symm = D := by
        have h := map_reindex_restrictFace D g G.symm
        rw [hg, Option.map_some] at h
        have hid : G.symm.toEmbedding.trans g = Function.Embedding.refl (Fin m) :=
          Function.Embedding.ext fun i ↦ G.apply_symm_apply i
        rw [hid, restrictFace_refl] at h
        exact Option.some_injective _ h
      refine ⟨G.symm.toEmbedding.trans t, ?_, p.reindex G.symm,
        hDp ▸ reindex_mem_receivingFamily G.symm hp, eval_equiv_trans_of_eval hR ht G.symm⟩
      exact Function.Embedding.ext fun i ↦ congrArg t (G.symm_apply_apply i)
    -- A point `x` of `D` outside the face whose addition keeps the face closed.
    have hgD : univ.map g ∈ D.toCellScheme.faces := ((restrictFace_eq_some_iff D g).mp hg).1
    have hplan := D.isWellFormed.isWellFormed.isPlan
    rw [D.isWellFormed.ground_eq] at hplan
    have hne : univ.map g ≠ univ := fun he ↦ hsurj fun y ↦ by
      have hy : y ∈ univ.map g := he ▸ mem_univ y
      simpa using hy
    obtain ⟨x, hx, hxD⟩ := hplan.exists_insert_mem hgD hne
    have hx' : x ∉ Set.range g := fun ⟨i, hi⟩ ↦ hx (by simp [← hi])
    set g' := Fin.Embedding.snoc g hx'
    have hgg' : Fin.castSuccEmb.trans g' = g := Fin.Embedding.init_snoc g hx'
    have hg'D : univ.map g' ∈ D.toCellScheme.faces := by
      rwa [Fin.Embedding.univ_map_snoc]
    have hDg' : restrictFace g' D = some (D.comap g' hg'D) := restrictFace_of_mem D g' hg'D
    have hD₁p' : restrictFace Fin.castSuccEmb (D.comap g' hg'D) = some p' := by
      rw [restrictFace_trans D g' _ hDg', hgg', hg]
    have hnm : n < m := by
      have hle : n ≤ m := by simpa using Fintype.card_le_of_embedding g
      refine lt_of_le_of_ne hle fun he ↦ hsurj ?_
      exact ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, by simp [he]⟩).2
    -- Repair: a coface `d` of `p` with the observation of the enlarged face at `c`.
    obtain ⟨d, hd, hdp, hdD⟩ := exists_restrictFace_eq_mem_receivingFamily hα
      (hD.restrictFace g' hDg') hD₁p' (hcv.mono hnm) hc.2.le hp
    -- Receive `d` over `t` at `c`.
    obtain ⟨v, hv, q, hq, hvq⟩ := hrec ⟨n, t, p, ht⟩ d ⟨hd, hdp⟩ c hc
    -- The remaining points.
    obtain ⟨u, hu, q', hq', huq'⟩ :=
      ih (m - (n + 1)) (by omega) hvq hDg' (mem_receivingFamily_trans hq hdD) rfl
    refine ⟨u, ?_, q', hq', huq'⟩
    rw [← hgg', Function.Embedding.trans_assoc, hu, hv]

/-- **Finite-cut receiving gives finite-extension receiving** at a stage that is zero or a limit,
for an exactly consistent realization.  For a permitted cutoff `δ` and a donor on `m` points, the
chain of `HasFiniteCutReceiving.exists_extend_of_mem_receivingFamily` is run at the auxiliary cap
`δ + (m + 1)`, strictly between `δ` and the stage and self-visible at `m`, and the observation at
`δ` is read off at the end. -/
theorem HasFiniteCutReceiving.hasFiniteExtensionReceiving (h : R.HasFiniteCutReceiving)
    (hR : R.IsConsistent) (hα : Order.IsSuccPrelimit α) : R.HasFiniteExtensionReceiving := by
  intro n m t p ht D g hD hg c hc
  obtain ⟨δ, hδ, rfl⟩ := isPermittedCutoff_iff.mp hc
  obtain ⟨c', hδc', hc'α, hc'⟩ := exists_lt_lt_isSelfVisible hα hδ m
  obtain ⟨u, hu, q, hq, huq⟩ := h.exists_extend_of_mem_receivingFamily hR hα hD
    (isPermittedCutoff_coe.mpr hc'α) hc' ht hg (self_mem_receivingFamily p _)
  exact ⟨u, hu, q, mem_receivingFamily_of_le hq (by exact_mod_cast hδc'.le), huq⟩

/-- **Finite-extension receiving is finite-cut receiving** for an exactly consistent realization
at a stage that is zero or a limit. -/
theorem hasFiniteExtensionReceiving_iff (hR : R.IsConsistent) (hα : Order.IsSuccPrelimit α) :
    R.HasFiniteExtensionReceiving ↔ R.HasFiniteCutReceiving :=
  ⟨HasFiniteExtensionReceiving.hasFiniteCutReceiving, (·.hasFiniteExtensionReceiving hR hα)⟩

/-- A model at a stage that is zero or a limit has finite-extension receiving exactly when it has
finite-cut receiving. -/
theorem IsModel.hasFiniteExtensionReceiving_iff (hR : R.IsModel) (hα : Order.IsSuccPrelimit α) :
    R.HasFiniteExtensionReceiving ↔ R.HasFiniteCutReceiving :=
  Realization.hasFiniteExtensionReceiving_iff hR.isConsistent hα

/-! ### Infinitude -/

/-- **Infinitude from receiving**: an exactly consistent, covering realization at a positive stage
with the finite-cut receiving property, in which the type of every occurrence has a coface, is
infinite.  Receiving a coface at the cutoff `0` extends every occurrence by a new point, so there
are occurrences of every arity. -/
theorem infinite_of_hasFiniteCutReceiving (h0 : 0 < α) (hc : R.IsConsistent)
    (hcov : R.IsCovering) (hr : R.HasFiniteCutReceiving)
    (hcof : ∀ x : R.Occurrence, x.type.cofaces.Nonempty) : Infinite M := by
  have hk (k : ℕ) : ∃ x : R.Occurrence, x.arity = k := by
    induction k with
    | zero =>
      obtain ⟨x⟩ := hcov.nonempty_occurrence
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((isSome_eval_face_iff hc x
        (Function.Embedding.ofIsEmpty (α := Fin 0))).mpr (by simpa using x.type.isPlan.empty_mem))
      exact ⟨⟨0, _, p, hp⟩, rfl⟩
    | succ k ih =>
      obtain ⟨x, rfl⟩ := ih
      obtain ⟨Q, hQ⟩ := hcof x
      obtain ⟨u, -, q, -, hq⟩ := hr x Q hQ 0 (isPermittedCutoff_zero.mpr h0)
      exact ⟨⟨_, u, q, hq⟩, rfl⟩
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  have := Fintype.ofFinite M
  obtain ⟨x, hx⟩ := hk (Fintype.card M + 1)
  have h := Fintype.card_le_of_embedding x.tuple
  rw [Fintype.card_fin, hx] at h
  omega

/-! ### Descent along stage reduction -/

/-- **Receiving descends along stage reduction**, cutoff by cutoff: the stage reduction of a
realization with the finite-cut receiving property at a stage `α` that is zero or a limit, to a
stage `β ≤ α` that is zero or a limit, has the finite-cut receiving property.

Over an occurrence of the reduction, the reduction of an occurrence `x` of `R`
(`Occurrence.exists_reduce_eq`), a coface `d` at `β` of the reduced type and a permitted cutoff
`δ < β`: an ordinal `c'` with `δ < c' < β`, self-visible at the arity of `d`, exists since `β` is
zero or a limit (`Label.exists_lt_lt_isSelfVisible`); bountifulness of the scheme of `d` lifts it
to a lawful section with the observation of `d` at `c'` extending the labels of the type of `x`
(`StageType.exists_isLawful_lift`), whose reduction to `α` is a coface `d'` of the type of `x`
(`StageType.ofIsLawful_mem_cofaces_of_lift`, where `α` zero or a limit is used).  Receiving `d'`
in `R` at the permitted cutoff `c' < β ≤ α` and reducing to `β` gives an occurrence whose type
agrees with `d` below `c'`, hence below `δ` (`Label.min_reduce_of_le`).

This is receiving at each permitted cutoff below `β` separately, with an occurrence depending on
the cutoff.  It is not exact projected receiving, which would receive `d` itself in the reduction
and needs projected-donor lifting (semantic contract, item 12).  At `β = 0` there is no permitted
cutoff, and the statement is vacuous. -/
theorem HasFiniteCutReceiving.reduce {β : Ordinal.{u}} (h : R.HasFiniteCutReceiving)
    (hα : Order.IsSuccPrelimit α) (hβ : Order.IsSuccPrelimit β) (hβα : β ≤ α) :
    (R.reduce hβ).HasFiniteCutReceiving := by
  intro y d hd c hc
  obtain ⟨x, rfl⟩ := Occurrence.exists_reduce_eq hβ y
  obtain ⟨δ, hδ, rfl⟩ := isPermittedCutoff_iff.mp hc
  obtain ⟨c', hδc', hc'β, hc'⟩ := exists_lt_lt_isSelfVisible hβ hδ (x.arity + 1)
  have hc'le : (c' : Label.{u}) ≤ β := by exact_mod_cast hc'β.le
  have hδc : (δ : Label.{u}) ≤ c' := by exact_mod_cast hδc'.le
  obtain ⟨ρ, hρ, hρc, hext⟩ := exists_isLawful_lift (p := x.type) hβ hd.1 hd.2 hc' hc'le
  obtain ⟨u, hu, q, hq, hqe⟩ := h x _ (ofIsLawful_mem_cofaces_of_lift hα hβ hd hρ hext) c'
    (isPermittedCutoff_coe.mpr (hc'β.trans_le hβα))
  refine ⟨u, hu, q.reduce hβ, ⟨hq.1, fun i j hij ↦ ?_⟩,
    congrArg (Option.map (StageType.reduce · hβ)) hqe⟩
  -- agreement at `c'`, then at `δ ≤ c'`
  have key : min (q.label i) c' = min (d.label j) c' := by
    rw [hq.2 i j hij, ofIsLawful_label, min_reduce_of_le (hc'le.trans (by exact_mod_cast hβα)),
      hρc j]
  -- the labels of `q.reduce hβ` are `Label.reduce β (q.label i)` (`StageType.reduce_label`)
  change min (Label.reduce β (q.label i)) _ = _
  rw [min_reduce_of_le (hδc.trans hc'le)]
  simpa only [min_assoc, min_eq_right hδc] using congrArg (min · (δ : Label.{u})) key

end VaughtConjecture.Realization

end

-- VaughtConjecture.Continuation.ExactReceiving
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Comparison
-- import VaughtConjecture.Extension.Basic
-- import VaughtConjecture.Realization.Receiving

/-!
# Exact residual and hollow receiving: reformulations and reduction to determination

Roadmap, Layer 3 ((R2) and (R3) of the table of 3.4: exact residual receiving and exact
hollow-growth receiving) and Layer 4 (the residual and hollow comparisons); semantic contract,
items 4 and 8.

(R2) (`Realization.ResidualReceiving`) and (R3) (`Realization.HollowReceiving H`) are stated in
`VaughtConjecture.Continuation.Comparison` as one-point statements over every cover of a model at a
limit stage: in a model with no cover that is a globally rigid core and with top-grade supremum
`K`, every one-point coface of top grade at most `K` of the type of a cover is the type of the
cover extended by one point; in a model satisfying `H` with top-grade supremum `⊤`, every one-point
coface is.  This file proves what follows from these statements and reduces each to a statement
about stage types together with a statement about models, both named.

**Exact reformulations.**  For an exactly consistent realization, one-point exact receiving of a
family closed under the face maps is exact receiving of every member of the family over every
cover, on any number of new points (`Realization.ExactReceivingWithin.of_one_point`).  So (R2) is
exact receiving of the legal stage types of top grade at most `K` in every residual model
(`Realization.residualReceiving_iff`), and (R3) exact receiving of all legal stage types in every
model satisfying `H` with unbounded growth (`Realization.hollowReceiving_iff`).  These are
reformulations, not reductions.

**(R3) excludes non-rigid donors over a rigid core.**  (R3) has no hypothesis excluding a globally
rigid core, and the definitions do not exclude a cover-hollow model with unbounded growth and a
globally rigid core (`VaughtConjecture.Continuation.Classification`).  In such a model a received
donor is the type of a cover containing the core, so under (R3) the core is rigid in every legal
donor over its type (`Realization.HollowReceiving.isRigidCoreIn`).  So (R3) asserts that such
models have no legal donor over a rigid core in which the core is not rigid.  With (R3) for
cover-hollowness, the count uses (R3) at every cover-hollow model with unbounded growth, a globally
rigid core included: the cover of the terminal models (`Realization.exists_hasTerminalProperty`)
checks unbounded growth first and assigns the hollow property whatever the cores are, and the
hollow property (`Realization.HasTerminalProperty`) does not exclude a globally rigid core.

The restricted alternative (`VaughtConjecture.Continuation.RestrictedHollow`) excludes a globally
rigid core from the hollow property and from the predicate given to (R3)
(`Realization.HasRestrictedTerminalProperty`, `Realization.IsCoverHollowWithoutRigidCoreAtBlock`):
the cover of the terminal models survives (`Realization.exists_hasRestrictedTerminalProperty`),
models with a globally rigid core go through the rigid-core comparison, and the count needs (R3)
only for that stronger predicate, which (R3) for cover-hollowness implies
(`Realization.HollowReceiving.withoutRigidCore`, an instance of `Realization.HollowReceiving.mono`).
It is a separate hypothesis set, not shown equivalent to (R3) for cover-hollowness.

**The rigid part is (R1).**  Under finite-cut receiving ((R1), `Realization.HasFiniteCutReceiving`),
at a limit stage, a one-point coface in which the root is a rigid core is received exactly
(`Realization.exists_covers_snoc_of_isRigidCoreIn`, the one-point case of the rigid-core receiving
`Realization.exists_covers_of_isRigidCoreIn` of the rigid-core comparison): top-free cofaces in
particular.  So (R2) and (R3) follow from (R1) for every model at every limit stage, together
with their restriction to the cofaces in which the root is not a rigid core
(`Realization.ResidualReceiving.of_not_isRigidCoreIn`,
`Realization.HollowReceiving.of_not_isRigidCoreIn`).  That restriction is where literal-top
recovery is needed: receiving at a cutoff above the labels of the donor that are not `⊤` returns a
type agreeing with the donor except that a top cell may carry an ordinal at least the cutoff.

This receiving hypothesis ranges over every limit stage at fixed universe levels and is not
supplied by the countable-stage `Expansion.FiniteCutReceiving`, the library's (R1) for models
(limit stages below `ω₁`, universe `0`).  The mismatch comes from (R2) and (R3), which are
themselves stated at every limit stage.

**Determination.**  Let `t'` be a stage type on `k` points, `h : Fin n ↪ Fin k`, and `d` a stage
type on `n + 1` points.  For a set `U` of stage types on `k + 1` points, `d` is **determined over
`t'` along `h` within `U`** (`StageType.IsDeterminedWithin`) when every member of `U` whose face
along the initial segment is `t'` has face `d` along `h` followed by the new point
(`extendByLast h`).  If a cover `c'` of `t'` in an exactly consistent realization realizes a member
of `U` over it (`Realization.RealizesOver`), then `d` is the type of `c' ∘ h` extended by one point
(`Realization.exists_covers_snoc_of_isDeterminedWithin`).  Two families supply the realized
member:

* the stage types on the scheme of a coface `D'` of `t'` (`StageType.saturationFamily`), realized
  by generalized saturation, clause 4(a)i of modelhood
  (`Realization.IsModel.realizesOver_saturationFamily`); no receiving is used;
* the receiving family of a coface `D'` of `t'` at a permitted cutoff
  (`StageType.receivingFamily`), realized by finite-cut receiving
  (`Realization.HasFiniteCutReceiving.realizesOver_receivingFamily`), which is (R1).

The rigid-core case is the instance with `t'` the root, `h` the identity, `D' = d`, and a cutoff
above every label of `d` other than `⊤`
(`StageType.isDeterminedWithin_receivingFamily_of_isRigidCoreIn`, from
`StageType.isDeterminedWithin_receivingFamily_of_isRigidCoreIn_castSucc`, the arbitrary-face
instance of `StageType.eq_of_mem_receivingFamily_of_isRigidCoreIn`).  Determination is antitone
in its family (`StageType.IsDeterminedWithin.mono`), so it persists at larger receiving cutoffs
(`StageType.IsDeterminedWithin.receivingFamily_of_le`).

**The reductions.**  Each of (R2) and (R3) is reduced to two named statements, for a predicate
`P` on pairs `(t', h)`, the **acquired context**:

* an **acquisition** statement about models: every cover `c` of a model of the kind in question
  extends to a cover `c'` of some `t'` with `c' ∘ h = c` and `P t' h`
  (`Realization.ResidualAcquisition`, `Realization.HollowAcquisition`);
* a **determination** statement about stage types: over every legal `t'` with `P t' h`, every
  one-point coface `d` (of top grade at most `K` in the residual case) of the face of `t'` along
  `h` is determined over `t'` along `h`, at a permitted cutoff within the receiving family of some
  coface of `t'` in the residual case (`Realization.CutoffDetermination`), and within the stage
  types on the scheme of some coface of `t'` in the hollow case
  (`Realization.SchemeDetermination`).

Then (R2) follows from (R1) for every model at every limit stage (a receiving hypothesis that
ranges over every limit stage at fixed universe levels and is not supplied by the countable-stage
`Expansion.FiniteCutReceiving`, as above), residual acquisition, and cutoff
determination (`Realization.residualReceiving_of_cutoffDetermination`), and (R3) from hollow
acquisition and scheme determination, with no receiving
(`Realization.hollowReceiving_of_schemeDetermination`).  This is the form of the constructions of
3.3: in the residual case the acquired context is the private context with a private gap at grade
`K`, the coface `D'` is the display on the LOW scheme, and LOW recovery is cutoff determination;
in the hollow case the acquired context has the private cap and the marker labelled `⊤`, the
coface `D'` is on the constructed legal scheme of the growth construction, and the marker clause of
`Correct` gives scheme determination.  Neither predicate `P` is defined here, neither acquisition
nor determination is proved here for any `P`, and determination is proved only in the rigid-core
instance.  The predicate of the anchored private context, which takes the donor, is in
`VaughtConjecture.Continuation.AnchoredDetermination`: acquisition holds for it in every model, and
determination fails for it.

**Determination needs an acquired context.**  Over a top-free root `t` along the identity, a
one-point coface `d` of `t` that is not top-free is determined neither at a cutoff nor by a scheme
(`StageType.not_isDeterminedWithin_receivingFamily_of_isTopFree`,
`StageType.not_isDeterminedWithin_saturationFamily_of_isTopFree`): a determining coface would be
`d` itself, and the cap of `d` (`StageType.cap`) at an ordinal above the cutoff and the labels of
`t` is a top-free stage type on the scheme of `d`, in its receiving family, with face `t`.  So
cutoff determination and scheme determination for the predicate that is always true fail, already
at the empty root and the one-point stage type whose only cell is an apex labelled `⊤`
(`VaughtConjecture.Continuation.ExactReceivingExamples`).  So, along the identity, the acquired
context must carry information that a top-free root lacks; in 3.3 it is
acquired from the absence of a rigid core (the private gap) or from hollowness (the private cap and
the marker labelled `⊤`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Finset Label

variable {α : Ordinal.{u}} {n k m : ℕ}

/-! ### Determination -/

namespace StageType

/-- A one-point type `d` is **determined over `t'` along `h` within `U`**: every member of `U`
whose face along the initial segment is `t'` has face `d` along `h` followed by the new point. -/
def IsDeterminedWithin (U : Set (StageType.{u} α (k + 1))) (t' : StageType.{u} α k)
    (h : Fin n ↪ Fin k) (d : StageType.{u} α (n + 1)) : Prop :=
  ∀ q ∈ U, restrictFace Fin.castSuccEmb q = some t' → restrictFace (extendByLast h) q = some d

/-- Determination is antitone in the family. -/
theorem IsDeterminedWithin.mono {U V : Set (StageType.{u} α (k + 1))} {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)} (hV : IsDeterminedWithin V t' h d)
    (hUV : U ⊆ V) : IsDeterminedWithin U t' h d :=
  fun q hq ↦ hV q (hUV hq)

/-- **Determination at a cutoff persists at every larger cutoff**: the receiving family shrinks as
the cutoff grows. -/
theorem IsDeterminedWithin.receivingFamily_of_le {D : StageType.{u} α (k + 1)} {δ δ' : Label.{u}}
    {t' : StageType.{u} α k} {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)}
    (hdet : IsDeterminedWithin (receivingFamily D δ) t' h d) (hδ : δ ≤ δ') :
    IsDeterminedWithin (receivingFamily D δ') t' h d :=
  hdet.mono fun _ hq ↦ mem_receivingFamily_of_le hq hδ

/-- **Determination over a rigid context**, the rigid-core instance along a face: if a legal `D'`
has face `t'` along the initial segment and `d` along `h` followed by the new point, and the
private face is a rigid core of `D'`, then `d` is determined over `t'` along `h` within the
receiving family of `D'` at a cutoff above every label of `D'` other than `⊤`. -/
theorem isDeterminedWithin_receivingFamily_of_isRigidCoreIn_castSucc {t' : StageType.{u} α k}
    {D' : StageType.{u} α (k + 1)} (hD' : D'.IsLegal)
    (hD't' : restrictFace Fin.castSuccEmb D' = some t') {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (hD'd : restrictFace (extendByLast h) D' = some d)
    (hrig : D'.IsRigidCoreIn Fin.castSuccEmb) {δ : Ordinal.{u}}
    (hδ : ∀ j, D'.label j ≠ ⊤ → D'.label j < (δ : Label.{u})) :
    IsDeterminedWithin (receivingFamily D' δ) t' h d := fun q hq hqt ↦ by
  rw [eq_of_mem_receivingFamily_of_isRigidCoreIn hD' hδ hq hqt hD't' hrig]
  exact hD'd

/-- **The rigid-core instance of determination**: a legal one-point coface `d` of `t` in which the
root is a rigid core is determined over `t` along the identity within its receiving family at a
cutoff above every label of `d` other than `⊤`. -/
theorem isDeterminedWithin_receivingFamily_of_isRigidCoreIn {t : StageType.{u} α n}
    {d : StageType.{u} α (n + 1)}
    (hd : d.IsLegal) (hdt : restrictFace Fin.castSuccEmb d = some t)
    (hrig : d.IsRigidCoreIn Fin.castSuccEmb) {δ : Ordinal.{u}}
    (hδ : ∀ j, d.label j ≠ ⊤ → d.label j < (δ : Label.{u})) :
    IsDeterminedWithin (receivingFamily d δ) t (Function.Embedding.refl (Fin n)) d := by
  exact isDeterminedWithin_receivingFamily_of_isRigidCoreIn_castSucc hd hdt
    (by rw [extendByLast_refl, restrictFace_refl]) hrig hδ

/-- A one-point type determined over its root along the identity, within a family containing a
coface `D'` of the root, is `D'`. -/
private theorem eq_of_isDeterminedWithin_refl {U : Set (StageType.{u} α (n + 1))}
    {t : StageType.{u} α n} {d D' : StageType.{u} α (n + 1)}
    (hdet : IsDeterminedWithin U t (Function.Embedding.refl (Fin n)) d) (hD'U : D' ∈ U)
    (hD' : restrictFace Fin.castSuccEmb D' = some t) : D' = d := by
  have h := hdet D' hD'U hD'
  rwa [extendByLast_refl, restrictFace_refl, Option.some_inj] at h

/-- Over a top-free root, a cap of a one-point coface above a given ordinal keeps the root. -/
private theorem exists_cap_restrictFace (hα : Order.IsSuccLimit α) {t : StageType.{u} α n}
    (ht : t.IsTopFree) {d : StageType.{u} α (n + 1)}
    (hdt : restrictFace Fin.castSuccEmb d = some t) {o₀ : Ordinal.{u}} (ho₀ : o₀ < α) :
    ∃ (c : Ordinal.{u}) (hc : IsSelfVisible (n + 1) (c : Label.{u})) (hcα : c < α), o₀ ≤ c ∧
      restrictFace Fin.castSuccEmb (d.cap c hc hcα) = some t := by
  obtain ⟨o, ho, hto⟩ := ht.exists_label_le hα.bot_lt
  obtain ⟨c, hoc, hcα, hc⟩ := exists_lt_lt_isSelfVisible hα.isSuccPrelimit (max_lt ho ho₀) (n + 1)
  refine ⟨c, hc, hcα, (le_max_right _ _).trans hoc.le,
    restrictFace_cap hdt fun i ↦ (hto i).trans ?_⟩
  exact_mod_cast (le_max_left o o₀).trans hoc.le

/-- **No determination at a cutoff over a top-free root along the identity**: at a limit stage, if
`t` is top-free and its one-point coface `d` is not, then for every coface `D'` of `t` and every
permitted cutoff `δ`, `d` is not determined over `t` along the identity within the receiving family
of `D'` at `δ`.  Such a `D'` would be `d`, and the cap of `d` at an ordinal at least `δ` and above
the labels of `t` is a top-free member of that family with face `t`. -/
theorem not_isDeterminedWithin_receivingFamily_of_isTopFree (hα : Order.IsSuccLimit α)
    {t : StageType.{u} α n} (ht : t.IsTopFree) {d : StageType.{u} α (n + 1)}
    (hdt : restrictFace Fin.castSuccEmb d = some t) (hd : ¬ d.IsTopFree)
    {D' : StageType.{u} α (n + 1)} (hD' : restrictFace Fin.castSuccEmb D' = some t)
    {δ : Label.{u}} (hδ : IsPermittedCutoff α δ) :
    ¬ IsDeterminedWithin (receivingFamily D' δ) t (Function.Embedding.refl (Fin n)) d := by
  intro hdet
  obtain rfl := eq_of_isDeterminedWithin_refl hdet (self_mem_receivingFamily D' δ) hD'
  obtain ⟨o₀, ho₀, rfl⟩ := isPermittedCutoff_iff.mp hδ
  obtain ⟨c, hc, hcα, hoc, hcap⟩ := exists_cap_restrictFace hα ht hdt ho₀
  have hmem : D'.cap c hc hcα ∈ receivingFamily D' o₀ := by
    refine ⟨rfl, fun i j hij ↦ ?_⟩
    obtain rfl : i = j := Fin.ext hij
    -- the label of the cap at `i` is `min (D'.label i) c` by definition
    change min (min (D'.label i) c) _ = _
    have hoc' : ((o₀ : Ordinal.{u}) : Label.{u}) ≤ (c : Label.{u}) := by exact_mod_cast hoc
    rw [min_assoc, min_eq_right hoc']
  exact hd (eq_of_isDeterminedWithin_refl hdet hmem hcap ▸ isTopFree_cap)

/-- **No determination by a scheme over a top-free root along the identity**: at a limit stage, if
`t` is top-free and its one-point coface `d` is not, then for every coface `D'` of `t`, `d` is not
determined over `t` along the identity within the stage types on the scheme of `D'`.  Such a `D'`
would be `d`, and a cap of `d` above the labels of `t` is a top-free stage type on that scheme with
face `t`. -/
theorem not_isDeterminedWithin_saturationFamily_of_isTopFree (hα : Order.IsSuccLimit α)
    {t : StageType.{u} α n} (ht : t.IsTopFree) {d : StageType.{u} α (n + 1)}
    (hdt : restrictFace Fin.castSuccEmb d = some t) (hd : ¬ d.IsTopFree)
    {D' : StageType.{u} α (n + 1)} (hD' : restrictFace Fin.castSuccEmb D' = some t) :
    ¬ IsDeterminedWithin (saturationFamily D'.toScheme) t (Function.Embedding.refl (Fin n)) d := by
  intro hdet
  obtain rfl := eq_of_isDeterminedWithin_refl hdet rfl hD'
  obtain ⟨c, hc, hcα, -, hcap⟩ := exists_cap_restrictFace hα ht hdt (o₀ := 0) hα.bot_lt
  exact hd (eq_of_isDeterminedWithin_refl (D' := D'.cap c hc hcα) hdet rfl hcap ▸ isTopFree_cap)

/-! ### Determination under relabelling -/

/-- **Determination relabels**: if `d` is determined over `t'.reindex σ` along `h''` within the
receiving family of `D''` at `δ`, then `d` is determined over `t'` along `h''.trans σ` within the
receiving family of `D''.reindex τ⁻¹` at `δ`, for the extension `τ` of `σ` fixing the new point.
A member `q` of the second family with face `t'` reindexes along `τ` to a member of the first
family with face `t'.reindex σ`. -/
theorem IsDeterminedWithin.reindex_extendPerm {t' : StageType.{u} α k} {σ : Equiv.Perm (Fin k)}
    {D'' : StageType.{u} α (k + 1)} {δ : Label.{u}} {h'' : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)}
    (hdet : IsDeterminedWithin (receivingFamily D'' δ) (t'.reindex σ) h'' d) :
    IsDeterminedWithin (receivingFamily (D''.reindex (extendPerm σ).symm) δ) t'
      (h''.trans σ.toEmbedding) d := by
  intro q hq hqt
  have hq' := reindex_mem_receivingFamily (extendPerm σ) hq
  rw [reindex_reindex, Equiv.self_trans_symm, reindex_refl] at hq'
  have hface : restrictFace Fin.castSuccEmb (q.reindex (extendPerm σ)) = some (t'.reindex σ) := by
    rw [restrictFace_reindex, castSuccEmb_trans_extendPerm, ← restrictFace_trans q _ _ hqt,
      restrictFace_equiv]
  have h := hdet _ hq' hface
  rwa [restrictFace_reindex, extendByLast_trans_extendPerm] at h

end StageType

namespace Realization

variable {M : Type w} {R : Realization.{u, w} α M}

/-- The tuple `u ∘ extendByLast h` is the tuple `c' ∘ h` extended by the last point of `u`, when `u`
extends `c'`. -/
private theorem comp_extendByLast_eq {u : Fin (k + 1) ↪ M} {c' : Fin k → M}
    (hu : ∀ i, u (Fin.castSucc i) = c' i) (h : Fin n ↪ Fin k) :
    ⇑((extendByLast h).trans u) = Fin.snoc (c' ∘ h) (u (Fin.last k)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [hu]

/-- **Exact receiving from determination**: if a cover `c'` of `t'` in an exactly consistent
realization realizes a member of `U` over it, and `d` is determined over `t'` along `h` within
`U`, then `d` is the type of `c' ∘ h` extended by one point. -/
theorem exists_covers_snoc_of_isDeterminedWithin (hR : R.IsConsistent) {t' : StageType.{u} α k}
    {c' : Fin k → M} (hc' : R.Covers t' c') {U : Set (StageType.{u} α (k + 1))}
    (hU : R.RealizesOver ⟨c', hc'.injective⟩ U) {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (hdet : StageType.IsDeterminedWithin U t' h d) :
    ∃ y : M, R.Covers d (Fin.snoc (c' ∘ h) y) := by
  obtain ⟨u, hu, q, hq, he⟩ := hU
  have hu' (i : Fin k) : u (Fin.castSucc i) = c' i := DFunLike.congr_fun hu i
  have hqt : StageType.restrictFace Fin.castSuccEmb q = some t' := by
    rw [← hR u q _ he, hu]
    exact hc'.eval_eq
  have hev := hR u q (extendByLast h) he
  rw [hdet q hq hqt] at hev
  refine ⟨u (Fin.last k), ?_⟩
  rw [← comp_extendByLast_eq hu' h]
  exact covers_of_eval _ hev

/-- **Generalized saturation realizes the scheme of a coface**: over a cover `c'` of `t'` in a
model, some coface of `t'` on the scheme of a given coface `D'` is realized. -/
theorem IsModel.realizesOver_saturationFamily (hR : R.IsModel) {t' : StageType.{u} α k}
    {c' : Fin k → M} (hc' : R.Covers t' c') {D' : StageType.{u} α (k + 1)} (hD' : D' ∈ t'.cofaces) :
    R.RealizesOver ⟨c', hc'.injective⟩ (StageType.saturationFamily D'.toScheme) :=
  hR.saturation ⟨k, ⟨c', hc'.injective⟩, t', hc'.eval_eq⟩ D'.toScheme ⟨D', hD', rfl⟩

/-- **Finite-cut receiving realizes the receiving family of a coface** over a cover. -/
theorem HasFiniteCutReceiving.realizesOver_receivingFamily (hrec : R.HasFiniteCutReceiving)
    {t' : StageType.{u} α k} {c' : Fin k → M} (hc' : R.Covers t' c')
    {D' : StageType.{u} α (k + 1)} (hD' : D' ∈ t'.cofaces) {δ : Label.{u}}
    (hδ : IsPermittedCutoff α δ) :
    R.RealizesOver ⟨c', hc'.injective⟩ (StageType.receivingFamily D' δ) :=
  hrec ⟨k, ⟨c', hc'.injective⟩, t', hc'.eval_eq⟩ D' hD' δ hδ

/-- One-point exact receiving of `D` over `c` from a cover of `D` extending `c`. -/
private theorem covers_snoc_of_covers {c : Fin n → M} {D : StageType.{u} α (n + 1)}
    {u : Fin (n + 1) → M} (hu : R.Covers D u) (huc : u ∘ Fin.castSucc = c) :
    R.Covers D (Fin.snoc c (u (Fin.last n))) := by
  subst huc
  have h : (Fin.snoc (u ∘ Fin.castSucc) (u (Fin.last n)) : Fin (n + 1) → M) = u :=
    Fin.snoc_init_self u
  rwa [h]

/-- **Exact receiving at a rigid root, one point at a time**: in an exactly consistent realization
at a limit stage with finite-cut receiving, a one-point coface of the type of a cover in which the
root is a rigid core is the type of the cover extended by one point.  The one-point case of
`Realization.exists_covers_of_isRigidCoreIn`, with finite-extension receiving from finite-cut
receiving (`Realization.HasFiniteCutReceiving.hasFiniteExtensionReceiving`). -/
theorem exists_covers_snoc_of_isRigidCoreIn (hR : R.IsConsistent) (hα : Order.IsSuccLimit α)
    (hrec : R.HasFiniteCutReceiving) {t : StageType.{u} α n} {c : Fin n → M} (hc : R.Covers t c)
    {d : StageType.{u} α (n + 1)} (hd : d ∈ t.cofaces) (hrig : d.IsRigidCoreIn Fin.castSuccEmb) :
    ∃ y : M, R.Covers d (Fin.snoc c y) := by
  obtain ⟨u, hu, huc⟩ := exists_covers_of_isRigidCoreIn hR hα
    (hrec.hasFiniteExtensionReceiving hR hα.isSuccPrelimit) hc hd.1 hd.2 hrig
  exact ⟨_, covers_snoc_of_covers hu huc⟩

/-! ### Exact reformulations -/

/-- One-point exact receiving of a face-closed family gives exact receiving within it. -/
private theorem exactReceivingWithin_of_snoc (hR : R.IsConsistent)
    {A : ∀ m, Set (StageType.{u} α m)}
    (hA : ∀ ⦃m k : ℕ⦄ (D : StageType.{u} α m) (f : Fin k ↪ Fin m) (p : StageType.{u} α k),
      D ∈ A m → StageType.restrictFace f D = some p → p ∈ A k)
    (h1 : ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
      ∀ D ∈ A (n + 1), StageType.restrictFace Fin.castSuccEmb D = some t →
        ∃ y : M, R.Covers D (Fin.snoc c y)) :
    R.ExactReceivingWithin A :=
  .of_one_point hR hA fun _ t c hc D hD hDt ↦
    let ⟨y, hy⟩ := h1 t c hc D hD hDt
    ⟨Fin.snoc c y, hy, Fin.snoc_comp_castSucc⟩

/-- **(R2) is exact receiving of the legal stage types of top grade at most `K`** in every model at
a limit stage with no cover that is a globally rigid core and with top-grade supremum `K`, on any
number of new points.  An exact reformulation. -/
theorem residualReceiving_iff : ResidualReceiving.{u, w} ↔
    ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ ⦃K : ℕ⦄,
      Order.IsSuccLimit α → R.IsModel →
      (¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
        R.IsGloballyRigidCore c) →
      R.topGradeSup = K → R.ExactReceivingWithin fun _ ↦ {D | D.IsLegal ∧ D.topGrade ≤ K} := by
  refine ⟨fun h α M R K hα hR hcore hK ↦ exactReceivingWithin_of_snoc hR.isConsistent
    (fun _ _ _ _ _ hD hf ↦ StageType.isLegal_and_topGrade_le_of_restrictFace hD hf)
    fun _ t c hc D hD hDt ↦ h.exists_covers hα hR hcore hK t c hc D ⟨hD.1, hDt⟩ hD.2,
    fun h ↦ ⟨fun α M R K hα hR hcore hK n t c hc D hD hDK ↦ ?_⟩⟩
  obtain ⟨u, hu, huc⟩ := h hα hR hcore hK t c hc D Fin.castSuccEmb ⟨hD.1, hDK⟩ hD.2
  exact ⟨_, covers_snoc_of_covers hu huc⟩

/-- **(R3) is exact receiving of all legal stage types** in every model at a limit stage satisfying
`H` with top-grade supremum `⊤`, on any number of new points.  An exact reformulation. -/
theorem hollowReceiving_iff {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop} :
    HollowReceiving.{u, w} H ↔
      ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
        Order.IsSuccLimit α → R.IsModel → H R → R.topGradeSup = ⊤ →
          R.ExactReceivingWithin fun _ ↦ {D | D.IsLegal} := by
  refine ⟨fun h α M R hα hR hH htop ↦ exactReceivingWithin_of_snoc hR.isConsistent
    (fun _ _ _ f _ hD hf ↦ StageType.IsLegal.restrictFace f hD hf)
    fun _ t c hc D hD hDt ↦ h.exists_covers hα hR hH htop t c hc D ⟨hD, hDt⟩,
    fun h ↦ ⟨fun α M R hα hR hH htop n t c hc D hD ↦ ?_⟩⟩
  obtain ⟨u, hu, huc⟩ := h hα hR hH htop t c hc D Fin.castSuccEmb hD.1 hD.2
  exact ⟨_, covers_snoc_of_covers hu huc⟩

/-! ### (R3) over a rigid core -/

/-- **Under (R3), a globally rigid core is rigid in every legal donor over its type**: in a model
at a limit stage satisfying `H` with top-grade supremum `⊤`, if a cover `c` of `t` is a globally
rigid core, then for every legal `D` restricting to `t` along `g`, the core along `g` is rigid in
`D`.  The donor is received exactly over `c`, and its type is that of a cover containing `c`. -/
theorem HollowReceiving.isRigidCoreIn
    {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    (hhol : HollowReceiving.{u, w} H) (hα : Order.IsSuccLimit α) (hR : R.IsModel) (hH : H R)
    (htop : R.topGradeSup = ⊤) {t : StageType.{u} α n} {c : Fin n → M} (hc : R.Covers t c)
    (hcore : R.IsGloballyRigidCore c) {D : StageType.{u} α m} {g : Fin n ↪ Fin m}
    (hD : D.IsLegal) (hg : StageType.restrictFace g D = some t) : D.IsRigidCoreIn g := by
  obtain ⟨u, hu, hug⟩ := hollowReceiving_iff.mp hhol hα hR hH htop t c hc D g hD hg
  exact hcore D u g hu hug

/-- **(R3) is antitone in the predicate**: (R3) for `H` gives (R3) for every stronger predicate,
for instance `H` together with the absence of a globally rigid core
(`Realization.HollowReceiving.withoutRigidCore`). -/
theorem HollowReceiving.mono
    {H H' : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    (hhol : HollowReceiving.{u, w} H)
    (hH : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄, H' R → H R) :
    HollowReceiving.{u, w} H' where
  exists_covers _ _ _ hα hR hH' htop := hhol.exists_covers hα hR (hH hH') htop

/-! ### The rigid part from (R1) -/

/-- **(R2) from (R1) and the non-rigid cofaces**: if every model at every limit stage has
finite-cut receiving, then (R2) follows from its restriction to the cofaces in which the root is
not a rigid core.  The receiving hypothesis ranges over every limit stage at fixed universe levels
and is not supplied by the countable-stage `Expansion.FiniteCutReceiving`. -/
theorem ResidualReceiving.of_not_isRigidCoreIn
    (hrec : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving)
    (h : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ ⦃K : ℕ⦄,
      Order.IsSuccLimit α → R.IsModel →
      (¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
        R.IsGloballyRigidCore c) →
      R.topGradeSup = K → ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
        ∀ D ∈ t.cofaces, D.topGrade ≤ K → ¬ D.IsRigidCoreIn Fin.castSuccEmb →
          ∃ y : M, R.Covers D (Fin.snoc c y)) :
    ResidualReceiving.{u, w} where
  exists_covers α M R K hα hR hcore hK n t c hc D hD hDK := by
    by_cases hrig : D.IsRigidCoreIn Fin.castSuccEmb
    · exact exists_covers_snoc_of_isRigidCoreIn hR.isConsistent hα (hrec hα hR) hc hD hrig
    · exact h hα hR hcore hK t c hc D hD hDK hrig

/-- **(R3) from (R1) and the non-rigid cofaces**: if every model at every limit stage has
finite-cut receiving, then (R3) follows from its restriction to the cofaces in which the root is
not a rigid core.  The receiving hypothesis ranges over every limit stage at fixed universe levels
and is not supplied by the countable-stage `Expansion.FiniteCutReceiving`. -/
theorem HollowReceiving.of_not_isRigidCoreIn
    {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    (hrec : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving)
    (h : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → H R → R.topGradeSup = ⊤ →
        ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
          ∀ D ∈ t.cofaces, ¬ D.IsRigidCoreIn Fin.castSuccEmb →
            ∃ y : M, R.Covers D (Fin.snoc c y)) :
    HollowReceiving.{u, w} H where
  exists_covers α M R hα hR hH htop n t c hc D hD := by
    by_cases hrig : D.IsRigidCoreIn Fin.castSuccEmb
    · exact exists_covers_snoc_of_isRigidCoreIn hR.isConsistent hα (hrec hα hR) hc hD hrig
    · exact h hα hR hH htop t c hc D hD hrig

/-! ### Acquisition and determination -/

/-- **Residual acquisition** for a predicate `P` on acquired contexts (depending on the eventual
top grade `K`): in every model at a limit stage with no cover that is a globally rigid core and
with top-grade supremum `K`, every cover `c` extends to a cover `c'` of some `t'` along some `h`
(`c' ∘ h = c`) with `P K t' h`.  A statement about models; not proved for any `P` here. -/
structure ResidualAcquisition
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop) :
    Prop where
  /-- Every cover extends to a cover of an acquired context. -/
  exists_context ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ ⦃K : ℕ⦄ :
    Order.IsSuccLimit α → R.IsModel →
      (¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
        R.IsGloballyRigidCore c) →
      R.topGradeSup = K → ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
        ∃ (k : ℕ) (t' : StageType.{u} α k) (c' : Fin k → M) (h : Fin n ↪ Fin k),
          R.Covers t' c' ∧ c' ∘ h = c ∧ P K t' h

/-- **Cutoff determination** for `P`, a statement about stage types: at a limit stage, over every
legal `t'` with `P K t' h`, every one-point coface `d` of top grade at most `K` of the face of `t'`
along `h` is determined over `t'` along `h` within the receiving family, at a permitted cutoff, of
some coface of `t'`.  Not proved for any `P` here. -/
structure CutoffDetermination
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop) :
    Prop where
  /-- Every coface of the face is determined at a cutoff. -/
  exists_coface ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) :
    Order.IsSuccLimit α → t'.IsLegal → P K t' h → ∀ t : StageType.{u} α n,
      StageType.restrictFace h t' = some t → ∀ d ∈ t.cofaces, d.topGrade ≤ K →
        ∃ D' ∈ t'.cofaces, ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
          StageType.IsDeterminedWithin (StageType.receivingFamily D' δ) t' h d

/-- **Hollow acquisition** for a predicate `P` on acquired contexts: in every model at a limit
stage satisfying `H` with top-grade supremum `⊤`, every cover `c` extends to a cover `c'` of some
`t'` along some `h` (`c' ∘ h = c`) with `P t' h`.  A statement about models; not proved for any
`P` here. -/
structure HollowAcquisition (H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop)
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop) : Prop where
  /-- Every cover extends to a cover of an acquired context. -/
  exists_context ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ :
    Order.IsSuccLimit α → R.IsModel → H R → R.topGradeSup = ⊤ →
      ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
        ∃ (k : ℕ) (t' : StageType.{u} α k) (c' : Fin k → M) (h : Fin n ↪ Fin k),
          R.Covers t' c' ∧ c' ∘ h = c ∧ P t' h

/-- **Scheme determination** for `P`, a statement about stage types: at a limit stage, over every
legal `t'` with `P t' h`, every one-point coface `d` of the face of `t'` along `h` is determined
over `t'` along `h` within the stage types on the scheme of some coface of `t'`.  Not proved for
any `P` here. -/
structure SchemeDetermination
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop) : Prop where
  /-- Every coface of the face is determined by a scheme. -/
  exists_coface ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) :
    Order.IsSuccLimit α → t'.IsLegal → P t' h → ∀ t : StageType.{u} α n,
      StageType.restrictFace h t' = some t → ∀ d ∈ t.cofaces,
        ∃ D' ∈ t'.cofaces,
          StageType.IsDeterminedWithin (StageType.saturationFamily D'.toScheme) t' h d

/-! ### Hollow cutoff determination -/

/-- **Hollow cutoff determination** for `P`, a statement about stage types: at a limit stage, over
every legal `t'` with `P t' h`, every one-point coface `d` of the face of `t'` along `h` is
determined over `t'` along `h` within the receiving family, at a permitted cutoff, of some coface
of `t'`.  The coface and the cutoff are chosen for the input, before any member of the family.
The statement of `CutoffDetermination` without the bound on the top grade of `d`.  Not proved for
any `P` here. -/
structure HollowCutoffDetermination
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop) : Prop where
  /-- Every coface of the face is determined at a cutoff. -/
  exists_coface ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) :
    Order.IsSuccLimit α → t'.IsLegal → P t' h → ∀ t : StageType.{u} α n,
      StageType.restrictFace h t' = some t → ∀ d ∈ t.cofaces,
        ∃ D' ∈ t'.cofaces, ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
          StageType.IsDeterminedWithin (StageType.receivingFamily D' δ) t' h d

/-- **Scheme determination gives hollow cutoff determination**: the receiving family of `D'` at
any cutoff lies in the stage types on the scheme of `D'`, and the cutoff `0` is permitted at every
limit stage. -/
theorem HollowCutoffDetermination.of_schemeDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (h : SchemeDetermination.{u} P) : HollowCutoffDetermination.{u} P where
  exists_coface α n k t' g hα ht' hP t ht d hd := by
    obtain ⟨D', hD', hdet⟩ := h.exists_coface t' g hα ht' hP t ht d hd
    exact ⟨D', hD', ((0 : Ordinal.{u}) : Label.{u}), isPermittedCutoff_coe.mpr hα.bot_lt,
      hdet.mono fun _ hq ↦ hq.1⟩

/-- **The face of an acquired context**: under exact consistency, if `c'` covers `t'` and
`c' ∘ h` is a cover `c` of `t`, the face of `t'` along `h` is `t`. -/
theorem restrictFace_of_covers (hR : R.IsConsistent) {t : StageType.{u} α n}
    {c : Fin n → M} (hc : R.Covers t c) {t' : StageType.{u} α k} {c' : Fin k → M}
    (hc' : R.Covers t' c') {h : Fin n ↪ Fin k} (hcc' : c' ∘ h = c) :
    StageType.restrictFace h t' = some t := by
  rw [← hR ⟨c', hc'.injective⟩ t' h hc'.eval_eq, ← hc.eval_eq]
  congr 1
  ext i
  exact congrFun hcc' i

/-- **(R2) from (R1), residual acquisition, and cutoff determination**, for any predicate `P` on
acquired contexts.  (R1) is assumed for every model at every limit stage: the receiving
hypothesis ranges over every limit stage at fixed universe levels and is not supplied by the
countable-stage `Expansion.FiniteCutReceiving`.  No `P` is defined in this file; this is a
template. -/
theorem residualReceiving_of_cutoffDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hrec : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving)
    (hacq : ResidualAcquisition.{u, w} P) (hdet : CutoffDetermination.{u} P) :
    ResidualReceiving.{u, w} where
  exists_covers α M R K hα hR hcore hK n t c hc d hd hdK := by
    obtain ⟨k, t', c', h, hc', hcc', hP⟩ := hacq.exists_context hα hR hcore hK t c hc
    obtain ⟨D', hD', δ, hδ, hdet'⟩ := hdet.exists_coface t' h hα (hR.isLegal _ _ hc'.eval_eq) hP
      t (restrictFace_of_covers hR.isConsistent hc hc' hcc') d hd hdK
    rw [← hcc']
    exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
      ((hrec hα hR).realizesOver_receivingFamily hc' hD' hδ) hdet'

/-- **(R3) from hollow acquisition and scheme determination**, for any predicate `P` on acquired
contexts.  No receiving is used: the coface is realized by generalized saturation. -/
theorem hollowReceiving_of_schemeDetermination
    {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hacq : HollowAcquisition.{u, w} H P) (hdet : SchemeDetermination.{u} P) :
    HollowReceiving.{u, w} H where
  exists_covers α M R hα hR hH htop n t c hc d hd := by
    obtain ⟨k, t', c', h, hc', hcc', hP⟩ := hacq.exists_context hα hR hH htop t c hc
    obtain ⟨D', hD', hdet'⟩ := hdet.exists_coface t' h hα (hR.isLegal _ _ hc'.eval_eq) hP t
      (restrictFace_of_covers hR.isConsistent hc hc' hcc') d hd
    rw [← hcc']
    exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
      (hR.realizesOver_saturationFamily hc' hD') hdet'

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Realization.BlockStages
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.Expansion
-- import VaughtConjecture.Stage.Countable

/-!
# Stage types at block stages: determination by reductions and by thresholds

Roadmap, Layers 1–2 (stage reduction between block stages): the finite facts used at limit block
stages by the gluing of model expansions (`VaughtConjecture.Realization.Limit`) and at the limit,
successor and base steps of the quantitative reconstruction pathway of `roadmap/COMPANIONS.md`,
row 1.

The block stages are `λ_ξ = ω + ω · ξ` (`blockStage`).  Three finite facts about stage types at
block stages, each a statement about one type, with no realization involved:

* **Limit blocks** (`StageType.eq_of_forall_reduce_eq_of_isSuccLimit`): at a limit index `η`, a
  stage type at `λ_η` is determined by its reductions to the lower block stages `λ_ξ`, `ξ < η`.
  Every ordinal below `λ_η` lies below some `λ_ξ` (`exists_lt_blockStage_of_isSuccLimit`), so a
  label below `λ_η` is kept by the reduction to that `λ_ξ`, and the formal top is the only label
  sent to the top by every such reduction.
* **One block** (`StageType.eq_of_reduce_eq_of_threshold_iff`): a stage type at `λ_{η+1}` is
  determined by its reduction to `λ_η` together with its **thresholds**: for each cell whose
  reduction to `λ_η` is the formal top and each `n : ℕ`, whether its label is at least `λ_η + n`.
  The labels of such cells lie in the block `[λ_η, λ_η + ω)` or are the formal top, and two such
  labels with the same thresholds are equal (`Label.eq_of_forall_threshold_iff`); the other labels
  are kept by the reduction (`StageType.eq_of_reduce_eq_of_label_eq`).
* **Reduction to a larger stage is injective** (`StageType.reduce_injective_of_le`), since it only
  relabels the stage (`StageType.reduce_eq_castLE`).

Conversely to `isSuccLimit_blockStage`, **every successor-limit ordinal is a block stage**
(`exists_blockStage_eq_of_isSuccLimit`): a successor limit is `ω · β` with `β ≥ 1`, which is
`λ_{β-1}`.  So the successor-limit ordinals are exactly the block stages.

## Placement

This file belongs to Layer 2 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Ordinal Order

/-! ### Ordinals below a limit block stage -/

/-- **Every ordinal below a limit block stage lies below a lower block stage**: for a limit index
`η`, every `v < λ_η` is below `λ_ξ` for some `ξ < η`. -/
theorem exists_lt_blockStage_of_isSuccLimit {η v : Ordinal.{u}} (hη : IsSuccLimit η)
    (hv : v < blockStage η) : ∃ ξ < η, v < blockStage ξ := by
  rw [blockStage_eq_mul, one_add_of_omega0_le (omega0_le_of_isSuccLimit hη),
    lt_mul_iff_of_isSuccLimit hη] at hv
  obtain ⟨ξ, hξ, hv⟩ := hv
  exact ⟨ξ, hξ, hv.trans_le (CanonicallyOrderedAdd.le_add_self _ _)⟩

/-! ### Successor limits are block stages -/

/-- **Every successor-limit ordinal is a block stage**: the converse of `isSuccLimit_blockStage`.
-/
theorem exists_blockStage_eq_of_isSuccLimit {α : Ordinal.{u}} (hα : IsSuccLimit α) :
    ∃ ξ, blockStage ξ = α := by
  obtain ⟨β, rfl⟩ := isSuccPrelimit_iff_omega0_dvd.mp hα.isSuccPrelimit
  have hβ : 1 ≤ β := one_le_iff_ne_zero.mpr fun h ↦ hα.ne_bot (by simp [h])
  exact ⟨β - 1, by rw [blockStage_eq_mul, Ordinal.add_sub_cancel_of_le hβ]⟩

namespace Label

variable {x y : Label.{u}}

/-- Every label below a limit block stage, bottom included, is below a lower block stage. -/
theorem exists_lt_blockStage_of_lt {η : Ordinal.{u}} (hη : IsSuccLimit η)
    (hx : x < (blockStage η : Label.{u})) : ∃ ξ < η, x < (blockStage ξ : Label.{u}) := by
  induction x using recBotCoeTop with
  | bot => exact ⟨0, hη.pos, WithBot.bot_lt_coe _⟩
  | coe o =>
    obtain ⟨ξ, hξ, ho⟩ := exists_lt_blockStage_of_isSuccLimit hη
      (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hx))
    exact ⟨ξ, hξ, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ho)⟩
  | top => exact absurd hx not_top_lt

/-- **A label at a limit block stage is determined by its reductions to the lower block stages.**
-/
theorem eq_of_forall_reduce_blockStage_eq {η : Ordinal.{u}} (hη : IsSuccLimit η)
    (hx : AtStage (blockStage η) x) (hy : AtStage (blockStage η) y)
    (h : ∀ ξ < η, reduce (blockStage ξ) x = reduce (blockStage ξ) y) : x = y := by
  have key : ∀ x y : Label.{u}, x < (blockStage η : Label.{u}) →
      (∀ ξ < η, reduce (blockStage ξ) x = reduce (blockStage ξ) y) → x = y := by
    intro x y hx h
    obtain ⟨ξ, hξ, hxξ⟩ := exists_lt_blockStage_of_lt hη hx
    have h1 := h ξ hξ
    rw [reduce_of_lt hxξ] at h1
    rwa [reduce_of_lt (reduce_lt_iff.mp (h1 ▸ hxξ))] at h1
  rcases hx with hx | rfl
  · exact key x y hx h
  rcases hy with hy | rfl
  · exact (key y ⊤ hy fun ξ hξ ↦ (h ξ hξ).symm).symm
  · rfl

/-- A label in `[β, β + ω)` is `β + j` for some `j : ℕ`. -/
private theorem exists_eq_add_natCast {β : Ordinal.{u}} (hx : (β : Label.{u}) ≤ x)
    (hx' : AtStage (β + ω) x) (hne : x ≠ ⊤) : ∃ j : ℕ, x = ((β + j : Ordinal.{u}) : Label.{u}) := by
  induction x using recBotCoeTop with
  | bot => exact absurd hx (not_le.mpr (WithBot.bot_lt_coe _))
  | coe o =>
    have hβo : β ≤ o := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hx)
    have hlt : o < β + ω := atStage_coe.mp hx'
    have hsub : o - β < ω := by
      by_contra hc
      refine hlt.not_ge ?_
      rw [← Ordinal.add_sub_cancel_of_le hβo]
      exact add_le_add_right (not_lt.mp hc) β
    obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp hsub
    exact ⟨j, by rw [← hj, Ordinal.add_sub_cancel_of_le hβo]⟩
  | top => exact absurd rfl hne

/-- **Two labels of `[β, β + ω) ∪ {⊤}` with the same thresholds are equal**: if `x` and `y` lie in
`[β, β + ω) ∪ {⊤}` and, for every `n : ℕ`, `β + n ≤ x` exactly when `β + n ≤ y`, then `x = y`.
-/
theorem eq_of_forall_threshold_iff {β : Ordinal.{u}} (hx : (β : Label.{u}) ≤ x)
    (hx' : AtStage (β + ω) x) (hy : (β : Label.{u}) ≤ y) (hy' : AtStage (β + ω) y)
    (h : ∀ n : ℕ,
      ((β + n : Ordinal.{u}) : Label.{u}) ≤ x ↔ ((β + n : Ordinal.{u}) : Label.{u}) ≤ y) :
    x = y := by
  have key : ∀ x y : Label.{u}, (β : Label.{u}) ≤ x → AtStage (β + ω) x →
      (∀ n : ℕ, ((β + n : Ordinal.{u}) : Label.{u}) ≤ y →
        ((β + n : Ordinal.{u}) : Label.{u}) ≤ x) → ¬ x < y := by
    intro x y hx hx' h hlt
    obtain ⟨j, rfl⟩ := exists_eq_add_natCast hx hx' (ne_top_of_lt hlt)
    have hle : ((β + (j + 1 : ℕ) : Ordinal.{u}) : Label.{u}) ≤ y := by
      rw [Nat.cast_add_one, ← add_assoc]
      exact not_lt.mp fun h' ↦ (lt_coe_add_one_iff.mp h').not_gt hlt
    have := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp (h (j + 1) hle))
    rw [Nat.cast_add_one, ← add_assoc] at this
    exact this.not_gt (Order.lt_add_one_iff.mpr le_rfl)
  rcases lt_trichotomy x y with hlt | heq | hlt
  · exact absurd hlt (key x y hx hx' fun n ↦ (h n).mpr)
  · exact heq
  · exact absurd hlt (key y x hy hy' fun n ↦ (h n).mp)

end Label

namespace StageType

variable {α β : Ordinal.{u}} {k : ℕ}

/-! ### Limit blocks -/

/-- **A stage type at a limit block stage is determined by its reductions to the lower block
stages**: if `t` and `t'` at `λ_η`, for a limit `η`, have the same reduction to `λ_ξ` for every
`ξ < η`, then `t = t'`. -/
theorem eq_of_forall_reduce_eq_of_isSuccLimit {η : Ordinal.{u}} (hη : IsSuccLimit η)
    {t t' : StageType.{u} (blockStage η) k}
    (h : ∀ ξ < η,
      t.reduce (isSuccPrelimit_blockStage ξ) = t'.reduce (isSuccPrelimit_blockStage ξ)) :
    t = t' := by
  have hs := congrArg StageType.toScheme (h 0 hη.pos)
  exact ext hs fun i j hij ↦ Label.eq_of_forall_reduce_blockStage_eq hη (t.atStage i)
    (t'.atStage j) fun ξ hξ ↦ label_congr (h ξ hξ) hij

/-! ### One block -/

/-- **A stage type is determined by its reduction and its labels at the cells reducing to the
top**: if `t` and `t'` have the same reduction to `β` and the same labels at the cells whose
reduction to `β` is the formal top (cells matched by position), then `t = t'`.  The other labels
are below `β`, where reduction keeps them. -/
theorem eq_of_reduce_eq_of_label_eq {t t' : StageType.{u} α k} (hβ : IsSuccPrelimit β)
    (h : t.reduce hβ = t'.reduce hβ)
    (hl : ∀ (i : Fin t.card) (j : Fin t'.card), (i : ℕ) = j → (t.reduce hβ).label i = ⊤ →
      t.label i = t'.label j) : t = t' := by
  have hs := congrArg StageType.toScheme h
  refine ext hs fun i j hij ↦ ?_
  by_cases hi : (t.reduce hβ).label i = ⊤
  · exact hl i j hij hi
  · have hr : Label.reduce β (t.label i) = Label.reduce β (t'.label j) := label_congr h hij
    have hxi : t.label i < β := not_le.mp (mt Label.reduce_eq_top_iff.mpr hi)
    rw [Label.reduce_of_lt hxi] at hr
    rwa [Label.reduce_of_lt (Label.reduce_lt_iff.mp (hr ▸ hxi))] at hr

/-- The label of a cell of a type at `λ_{η+1}` that reduces to the top at `λ_η` lies in the block
`[λ_η, λ_η + ω)` or is the formal top. -/
theorem label_mem_block {η : Ordinal.{u}} (t : StageType.{u} (blockStage (η + 1)) k)
    {d : Fin t.card} (hd : (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤) :
    (blockStage η : Label.{u}) ≤ t.label d ∧ Label.AtStage (blockStage η + ω) (t.label d) :=
  ⟨Label.reduce_eq_top_iff.mp hd, blockStage_add_one η ▸ t.atStage d⟩

/-- **A stage type at `λ_{η+1}` is determined by its reduction to `λ_η` and its thresholds**: if
`t` and `t'` have the same reduction to `λ_η` and, at every cell reducing to the top there (cells
matched by position), the same thresholds `λ_η + n ≤ label` for all `n : ℕ`, then `t = t'`. -/
theorem eq_of_reduce_eq_of_threshold_iff {η : Ordinal.{u}}
    {t t' : StageType.{u} (blockStage (η + 1)) k}
    (h : t.reduce (isSuccPrelimit_blockStage η) = t'.reduce (isSuccPrelimit_blockStage η))
    (hl : ∀ (i : Fin t.card) (j : Fin t'.card), (i : ℕ) = j →
      (t.reduce (isSuccPrelimit_blockStage η)).label i = ⊤ → ∀ n : ℕ,
        (((blockStage η + n : Ordinal.{u}) : Label.{u}) ≤ t.label i ↔
          ((blockStage η + n : Ordinal.{u}) : Label.{u}) ≤ t'.label j)) : t = t' := by
  refine eq_of_reduce_eq_of_label_eq _ h fun i j hij hi ↦ ?_
  have hj : (t'.reduce (isSuccPrelimit_blockStage η)).label j = ⊤ :=
    (label_congr h hij).symm.trans hi
  exact Label.eq_of_forall_threshold_iff (t.label_mem_block hi).1 (t.label_mem_block hi).2
    (t'.label_mem_block hj).1 (t'.label_mem_block hj).2 (hl i j hij hi)

/-! ### Reduction to a larger stage -/

/-- **Reduction to a larger stage is injective**: for `α ≤ β`, it only relabels the stage. -/
theorem reduce_injective_of_le {n : ℕ} (hβ : IsSuccPrelimit β) (h : α ≤ β) :
    Function.Injective fun t : StageType.{u} α n ↦ t.reduce hβ := by
  intro t t' htt
  simp only [reduce_eq_castLE _ hβ h] at htt
  have hs := congrArg StageType.toScheme htt
  exact ext hs fun i j hij ↦ label_congr htt hij

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Stage.Threshold
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.ENat.Lattice
-- import VaughtConjecture.Stage.Legal

/-!
# Forcing thresholds and the provisional offset

Roadmap, Layer 1 (stage types, exact face maps, stage reduction) and Layer 4, outputs 1–2 (the
provisional finite offset of a cell, determined by finite data); semantic contract, item 3.
Everything here concerns stage types only: no realization and no model is involved.

Throughout, `β` is a stage that is zero or a limit (`hβ : Order.IsSuccPrelimit β`) and `α` is a
second stage; in the application `β = λ_η` and `α = λ_{η+1}` are consecutive block stages.

**Forcing.**  Let `q` be a stage type at `β` on `m` points, `f : Fin k ↪ Fin m` an embedding of
coordinates along which `q` restricts to `p` (`restrictFace f q = some p`), and `d` a cell of `p`.
The pair `(q, f)` **forces** the threshold `n : ℕ` at `d` (`StageType.ForcesThreshold α hβ q f p d
n`) when every stage type `Q` at `α` whose reduction to `β` is `q` has, on its face `P` along `f`,
a label at least `β + n` at the cell of `P` at the position of `d`.  The quantifier ranges over all
stage types at `α`: no realization, and no legality (legality depends only on the scheme, which
`Q` shares with `q`).  Forcing reads only the finite data `(q, f, p, d)`.

* Forcing is downward closed in `n` (`ForcesThreshold.mono`), and transported along an equality
  of roots (`ForcesThreshold.congr_root`).
* **Forcing is monotone along extensions** of `q` (`ForcesThreshold.trans_face`): if `q` is the
  face of `q'` along `g`, a threshold forced at `(q, f)` is forced at `(q', f.trans g)`.  Only
  the commutation of reduction with face maps (`restrictFace_reduce`) and the composition law of
  face maps (`restrictFace_trans`) are used.
* **The order law** (`forcesThreshold_of_le_grade`): if the label of `d` in `p` is the formal top
  and `n` is at most the grade of `d`, then `(q, f)` forces `n`.  A label at least `β` that is
  self-visible at the grade `g` of its cell is at least `β + g`, since `β` is a multiple of `ω`
  (`Label.coe_add_le_of_isSelfVisible`, in `VaughtConjecture.Label.Visibility`).
* **A tie** (`forcesThreshold_of_row_le`): if a cell `C` of `q` is labelled the formal top, the
  cell `e` of `q` transported from `d` lies below `C`, and the row of `C` is at least as large at
  `e` as at `C`, then `(q, f)` forces the grade of `C`.  Locality of `Q` at `C`
  (`Label.TransformsTo.le_of_le`) gives that the label of `e` is at least that of `C`, which is at
  least `β` plus the grade of `C` by the order law.
* **Forcing through the row of a cell** (`forcesThreshold_of_row_le_of_grade_le`): if cells `C`
  and `x` of `q` are labelled the formal top, `x` and `e` lie below `C`, the row of `C` is at most
  as large at `x` as at `e`, and the grade of `e` is at most that of `x`, then `(q, f)` forces
  every threshold up to the grades of `C` and `x`.  Locality at `C` gives
  `min (Q x) (Q C) ≤ min (Q e) (Q C)`, and the order law bounds `Q x` and `Q C` from below.  The
  tie is the case `x = C`; in general `x` need not lie above `e`.
* **Capped lifts** (`StageType.capLiftOfLt`, `StageType.capLiftOfLt_reduce`): for `β + K < α`
  and `K` at least the grade of every cell of `q` labelled the formal top, the labels of `q`
  capped at `β + K` form a lift of `q` to `α`; they are lawful because `β + K` is self-visible at
  the grade of each such cell ([Kni26, Lemma 2.5.8]).
* **No forcing above the top grade** (`not_forcesThreshold_of_topGrade_le`): if every cell of `q`
  labelled the formal top has grade at most `K` and `β + K < α`, then `(q, f)` does not force
  `K + 1` at a cell labelled the formal top, since the capped lift has the label `β + K` there.
  Its case with every grade of `q` at most `K` is `not_forcesThreshold_of_grade_le`: a pair forcing
  `n` (with `β + (n - 1) < α`) has a cell of grade at least `n`, by whatever mechanism it forces.

**The provisional offset** of `d` at `(q, f)` (`StageType.provisionalOffset`) is the supremum in
`ℕ∞` of the thresholds forced at `d`.  When `q` restricts to `p` along `f` and `d` reduces to the
formal top, `n` is at most the provisional offset exactly when `(q, f)` forces `n`
(`le_provisionalOffset_iff`); for `n ≠ 0` no hypothesis is needed
(`natCast_le_provisionalOffset_iff`).  Provisional offsets are monotone along extensions
(`provisionalOffset_le_trans_face`).  By the order law the provisional offset is at least the
grade of `d`.  A single pair `(q, f)` is not claimed here to force only finitely many thresholds;
the value `⊤` of a supremum over many pairs is allowed.

**Faces of the root and attained offsets.**

* A *lift* of `q` is a stage type at `α` reducing to `q`.  A lift of `q` restricts along `f` to a
  lift of `p` (`StageType.exists_restrictFace_reduce_eq`, in `VaughtConjecture.Stage.Basic`).
* **Forcing at a face of the root** (`ForcesThreshold.trans_comap_iff`): if `q` restricts to `p`
  along `h` and `f` spans a closed face of `p`, forcing at `(q, f.trans h)` for the root
  `p.comap f hf` at a cell `i` is forcing at `(q, h)` for `p` at the transported cell
  `p.cellMap f i`.
* **The provisional offset is attained** (`exists_lift_label_eq_ofOffset`): if `q` restricts to
  `p` along `f` and `d` is labelled the formal top in `p`, some stage type at `β + ω` reducing to
  `q` carries, at the position of `d` on its face along `f`, exactly the label `Label.ofOffset β`
  of the provisional offset.  A finite offset `o` is forced and `o + 1` is not, so a lift
  witnessing the failure of `o + 1` has the label `β + o`; an infinite offset makes every lift
  carry the formal top there.  This reading by lifts applies only when `q` restricts to `p` along
  `f`: otherwise `(q, f)` forces no threshold at `d`, its provisional offset is `0`, and nothing is
  said about lifts.

These are used for comparing stable offsets along faces of a cover and for realizing the stable
labels by lifts (roadmap, Layer 4, output 1; `Realization.stableOffset_comap` and
`Realization.locality_stableSection`, in `VaughtConjecture.Continuation.Candidate`).

**Offsets as labels.**  `Label.ofOffset β o` is `β + o` for a finite `o` and the formal top for
`o = ⊤` (`Label.ofOffset_eq_top_iff`); its thresholds are those of `o`
(`Label.coe_add_le_ofOffset_iff`), it lies in `[β, β + ω) ∪ {⊤}` (`Label.le_ofOffset`,
`Label.atStage_ofOffset`), and it is never `β + ω` (`Label.ofOffset_ne_coe_add_omega0`): an
infinite offset is the formal top, not `β + ω`.

**Forced thresholds at twins.**  For `β + ω ≤ α` the capped lift exists for every `K` at least the
grade of every cell of `q` labelled the formal top (`StageType.capLift`,
`StageType.capLift_reduce`: the capped lift below `α`, as `β + K < α` follows from `β + ω ≤ α`).
For a legal `q` and cells `s₀`, `t₀` of `q` with `s₀` labelled the formal top, the scope of `s₀` in
that of `t₀` and equal grades, every threshold `N` forced at `s₀` by `q` itself is forced at some
cell labelled the formal top at the graded index of `t₀` (`StageType.exists_forcesThreshold_twin`):

* for `N` at most the grade of `s₀`, at the cell given by availability of `q`, by the order law;
* otherwise the capped lift gives `N ≤ K` for the largest grade `K` of a cell labelled the formal
  top; completeness and availability of `q` give a cell `D` of full scope and grade `K` labelled
  the formal top; availability of the row of `D`, lawful below `D` by consistency of the rows,
  gives a cell `w` at the graded index of `t₀` at which the row of `D` is at least its value at
  `s₀`; and locality of every lift `Q` at `D` gives `min (Q s₀) (Q D) ≤ Q w`, while
  `Q D ≥ β + K ≥ β + N` by the order law.

The same holds for a rooted cover `(q, f)` with root `p`, the cells taken in `p`
(`StageType.exists_forcesThreshold_twin_face`): the cell found in `q` lies in the face spanned by
`f`.  This is the availability of the stable section at twins
(`Realization.availability_stableSection_of_hasLegalTypes`, in
`VaughtConjecture.Continuation.Candidate`).

## Placement

This file belongs to Layer 1 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Ordinal

/-- For a positive natural number `n`, `n` is at most a supremum in `ℕ∞` exactly when it is at most
one of its terms. -/
theorem natCast_le_iSup_iff_of_ne_zero {ι : Sort*} {f : ι → ℕ∞} {n : ℕ} (hn : n ≠ 0) :
    (n : ℕ∞) ≤ ⨆ i, f i ↔ ∃ i, (n : ℕ∞) ≤ f i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Nat.cast_succ, ENat.natCast_add_one_le_iff, lt_iSup_iff]

namespace Label

variable {β : Ordinal.{u}} {x : Label.{u}} {n : ℕ} {o : ℕ∞}

/-- The **label of an offset** `o : ℕ∞` above `β`: `β + o` for finite `o`, the formal top for
`o = ⊤`. -/
noncomputable def ofOffset (β : Ordinal.{u}) (o : ℕ∞) : Label.{u} :=
  if o = ⊤ then ⊤ else ((β + o.toNat : Ordinal.{u}) : Label.{u})

/-- The label of the infinite offset is the formal top. -/
@[simp] theorem ofOffset_top : ofOffset β ⊤ = ⊤ := ite_eq_left rfl

/-- The label of a finite offset `n` is `β + n`. -/
@[simp] theorem ofOffset_natCast (n : ℕ) :
    ofOffset β n = ((β + n : Ordinal.{u}) : Label.{u}) := by
  simp [ofOffset]

/-- The label of an offset is monotone in the offset. -/
theorem ofOffset_mono : Monotone (ofOffset β) := by
  intro o o' h
  induction o' using ENat.recTopCoe with
  | top => exact ofOffset_top ▸ le_top
  | coe m' =>
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top m') h)
    rw [ofOffset_natCast, ofOffset_natCast]
    exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
      (add_le_add_right (Nat.cast_le.mpr (ENat.natCast_le_natCast.mp h)) _))

/-- The label of an offset is the formal top exactly when the offset is infinite. -/
@[simp] theorem ofOffset_eq_top_iff : ofOffset β o = ⊤ ↔ o = ⊤ := by
  induction o using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [ofOffset_natCast]
    exact iff_of_false (fun h ↦ WithTop.coe_ne_top (WithBot.coe_injective h))
      (ENat.natCast_ne_top m)

/-- **The thresholds of the label of an offset** are those of the offset. -/
theorem coe_add_le_ofOffset_iff :
    ((β + n : Ordinal.{u}) : Label.{u}) ≤ ofOffset β o ↔ (n : ℕ∞) ≤ o := by
  induction o using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [ofOffset_natCast, WithBot.coe_le_coe, WithTop.coe_le_coe, add_le_add_iff_left,
      Nat.cast_le, Nat.cast_le]

/-- The label of an offset is at least `β`. -/
theorem le_ofOffset : (β : Label.{u}) ≤ ofOffset β o := by
  simpa using coe_add_le_ofOffset_iff (β := β) (n := 0) (o := o) |>.mpr zero_le

/-- The label of an offset occurs at the stage `β + ω`. -/
theorem atStage_ofOffset : AtStage (β + ω) (ofOffset β o) := by
  induction o using ENat.recTopCoe with
  | top => exact Or.inr ofOffset_top
  | coe m =>
    rw [ofOffset_natCast]
    exact atStage_coe.mpr (add_lt_add_right (natCast_lt_omega0 m) β)

/-- **An infinite offset is not `β + ω`**: the label of an offset is never `β + ω`. -/
theorem ofOffset_ne_coe_add_omega0 : ofOffset β o ≠ ((β + ω : Ordinal.{u}) : Label.{u}) := by
  induction o using ENat.recTopCoe with
  | top => exact fun h ↦ WithTop.top_ne_coe (WithBot.coe_injective h)
  | coe m =>
    rw [ofOffset_natCast]
    exact fun h ↦ (add_lt_add_right (natCast_lt_omega0 m) β).ne
      (WithTop.coe_injective (WithBot.coe_injective h))

end Label

namespace StageType

variable {α β : Ordinal.{u}} {k m m' : ℕ} {q : StageType.{u} β m} {f : Fin k ↪ Fin m}
  {p : StageType.{u} β k} {d : Fin p.card} {n n' : ℕ}

/-! ### Forcing -/

/-- The pair `(q, f)` **forces** the threshold `n` at the cell `d` of `p`: `q` restricts to `p`
along `f`, and every stage type `Q` at `α` reducing to `q` at `β` has, on its face along `f`, a
label at least `β + n` at the position of `d`. -/
def ForcesThreshold (α : Ordinal.{u}) (hβ : Order.IsSuccPrelimit β) (q : StageType.{u} β m)
    (f : Fin k ↪ Fin m) (p : StageType.{u} β k) (d : Fin p.card) (n : ℕ) : Prop :=
  restrictFace f q = some p ∧
    ∀ (Q : StageType.{u} α m) (P : StageType.{u} α k), Q.reduce hβ = q →
      restrictFace f Q = some P → ∀ i : Fin P.card, (i : ℕ) = d →
        ((β + n : Ordinal.{u}) : Label.{u}) ≤ P.label i

variable {hβ : Order.IsSuccPrelimit β}

/-- A pair forcing a threshold restricts to the root along the embedding. -/
theorem ForcesThreshold.restrictFace_eq (h : ForcesThreshold α hβ q f p d n) :
    restrictFace f q = some p :=
  h.1

/-- **Forcing is downward closed** in the threshold. -/
theorem ForcesThreshold.mono (h : ForcesThreshold α hβ q f p d n) (hn : n' ≤ n) :
    ForcesThreshold α hβ q f p d n' :=
  ⟨h.1, fun Q P hQ hP i hi ↦ le_trans (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
    (add_le_add_right (Nat.cast_le.mpr hn) β))) (h.2 Q P hQ hP i hi)⟩

/-- **Forcing along an equality of roots**: a threshold forced at a cell of `p` is forced at the
cell of the same position of a stage type equal to `p`. -/
theorem ForcesThreshold.congr_root {α β : Ordinal.{u}} {hβ : Order.IsSuccPrelimit β} {m k : ℕ}
    {q : StageType.{u} β m} {f : Fin k ↪ Fin m} {p p' : StageType.{u} β k} {d : Fin p.card}
    {n : ℕ} (h : ForcesThreshold α hβ q f p d n) (hp : p = p') (d' : Fin p'.card)
    (hd : (d : ℕ) = d') : ForcesThreshold α hβ q f p' d' n := by
  subst hp
  obtain rfl : d = d' := Fin.ext hd
  exact h

/-- **Forcing is monotone along extensions**: if `q` is the face of `q'` along `g`, a threshold
forced at `(q, f)` is forced at `(q', f.trans g)`. -/
theorem ForcesThreshold.trans_face {q' : StageType.{u} β m'} {g : Fin m ↪ Fin m'}
    (hg : restrictFace g q' = some q) (h : ForcesThreshold α hβ q f p d n) :
    ForcesThreshold α hβ q' (f.trans g) p d n := by
  refine ⟨(restrictFace_trans q' g f hg).symm.trans h.1, fun Q' P hQ' hP ↦ ?_⟩
  have hQ := restrictFace_reduce Q' g hβ
  rw [hQ', hg] at hQ
  obtain ⟨Q, hQg, hQq⟩ := Option.map_eq_some_iff.mp hQ.symm
  exact h.2 Q P hQq ((restrictFace_trans Q' g f hQg).trans hP)

/-- **The order law**: if `q` restricts to `p` along `f` and the label of `d` in `p` is the formal
top, then `(q, f)` forces every threshold up to the grade of `d`. -/
theorem forcesThreshold_of_le_grade (hfp : restrictFace f q = some p) (hd : p.label d = ⊤)
    (hn : n ≤ p.toCellScheme.grade d) : ForcesThreshold α hβ q f p d n := by
  refine ⟨hfp, fun Q P hQ hP i hi ↦ ?_⟩
  have hPp : P.reduce hβ = p := by
    have h := restrictFace_reduce Q f hβ
    rw [hQ, hfp, hP, Option.map_some] at h
    exact (Option.some_injective _ h).symm
  subst hPp
  have hid : i = d := Fin.ext hi
  subst hid
  exact Label.coe_add_le_of_isSelfVisible hβ (Label.reduce_eq_top_iff.mp hd)
    ((P.isLawful.orderly i).mono hn)

/-- Every pair restricting to `p` forces the threshold `0` at a cell labelled the formal top. -/
theorem forcesThreshold_zero (hfp : restrictFace f q = some p) (hd : p.label d = ⊤) :
    ForcesThreshold α hβ q f p d 0 :=
  forcesThreshold_of_le_grade hfp hd (Nat.zero_le _)

/-- **Forcing through the row of a cell.**  Let `C` and `x` be cells of `q` labelled the formal
top, with `x` and the cell `e` carrying `d` below `C`.  If the row of `C` is at most as large at `x`
as at `e`, and the grade of `e` is at most that of `x`, then `(q, f)` forces at `d` every threshold
`n` up to the grades of `C` and `x`.  For `x = C` this is the tie (`forcesThreshold_of_row_le`). -/
theorem forcesThreshold_of_row_le_of_grade_le (hfp : restrictFace f q = some p) {C x e : Fin q.card}
    (he : ∀ i : Fin (q.toScheme.comap f).card, (i : ℕ) = d → q.cellMap f i = e)
    (hC : q.label C = ⊤) (hx : q.label x = ⊤)
    (hxC : x ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex C))
    (heC : e ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex C))
    (hrow : q.rows.row C ⟨x, hxC⟩ ≤ q.rows.row C ⟨e, heC⟩)
    (hgrade : q.toCellScheme.grade e ≤ q.toCellScheme.grade x) {n : ℕ}
    (hnC : n ≤ q.toCellScheme.grade C) (hnx : n ≤ q.toCellScheme.grade x) :
    ForcesThreshold α hβ q f p d n := by
  refine ⟨hfp, fun Q P hQ hP i hi ↦ ?_⟩
  subst hQ
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff Q f).mp hP
  -- locality at `C`: the row is monotone in the source and antitone in the grade
  have hloc : min (Q.label x) (Q.label C) ≤ min (Q.label e) (Q.label C) :=
    (Q.isLawful.locality C).le_of_le (d := ⟨x, hxC⟩) (d' := ⟨e, heC⟩) hrow hgrade
  have hCβ := Label.coe_add_le_of_isSelfVisible hβ (Label.reduce_eq_top_iff.mp hC)
    ((Q.isLawful.orderly C).mono hnC)
  have hxβ := Label.coe_add_le_of_isSelfVisible hβ (Label.reduce_eq_top_iff.mp hx)
    ((Q.isLawful.orderly x).mono hnx)
  have hie : Q.cellMap f i = e := he i hi
  rw [comap_label, hie]
  exact (le_min hxβ hCβ).trans (hloc.trans (min_le_left _ _))

/-- **A tie forces the grade of the tied cell**: if a cell `C` of `q` is labelled the formal top,
the cell `e` of `q` transported from `d` along `f` lies below `C`, and the row of `C` is at least
as large at `e` as at `C`, then `(q, f)` forces the grade of `C`.  This is the case `x = C` of
`forcesThreshold_of_row_le_of_grade_le`. -/
theorem forcesThreshold_of_row_le (hfp : restrictFace f q = some p) {C e : Fin q.card}
    (he : ∀ i : Fin (q.toScheme.comap f).card, (i : ℕ) = d → q.cellMap f i = e)
    (hC : q.label C = ⊤) (heC : e ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex C))
    (hrow : q.rows.row C ⟨C, q.toCellScheme.mem_below_gradedIndex C⟩ ≤ q.rows.row C ⟨e, heC⟩) :
    ForcesThreshold α hβ q f p d (q.toCellScheme.grade C) :=
  forcesThreshold_of_row_le_of_grade_le hfp he hC hC _ heC hrow heC.2 le_rfl le_rfl

/-! ### Capped lifts -/

variable (hβ) in
/-- **The capped lift below `α`**: for `β + K < α` and `K` at least the grade of every cell of `q`
labelled the formal top, the scheme of `q` with the labels `min (q.label d) (β + K)` is a stage
type at `α`.  Its labels are lawful because `β + K` is self-visible at the grade of each cell
labelled the formal top ([Kni26, Lemma 2.5.8]). -/
noncomputable def capLiftOfLt (q : StageType.{u} β m) (K : ℕ) (hα : β + K < α)
    (hK : ∀ d, q.label d = ⊤ → q.toCellScheme.grade d ≤ K) : StageType.{u} α m where
  toScheme := q.toScheme
  label d := min (q.label d) ((β + K : Ordinal.{u}) : Label.{u})
  isWellFormed := q.isWellFormed
  isCoded := q.isCoded
  isLawful := q.isLawful.min_const fun d hd ↦ by
    rcases q.atStage d with h | h
    · exact absurd h ((Label.coe_le_coe_add β K).trans hd).not_gt
    · exact Label.isSelfVisible_coe_add hβ (hK d h)
  atStage _ := .inl ((min_le_right _ _).trans_lt
    (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hα)))

variable (hβ) in
/-- The label of the capped lift below `α` at a cell is the minimum of the label of `q` and
`β + K`. -/
@[simp] theorem capLiftOfLt_label (q : StageType.{u} β m) (K : ℕ) (hα : β + K < α)
    (hK : ∀ d, q.label d = ⊤ → q.toCellScheme.grade d ≤ K) (d : Fin q.card) :
    (capLiftOfLt hβ q K hα hK).label d = min (q.label d) ((β + K : Ordinal.{u}) : Label.{u}) :=
  rfl

variable (hβ) in
/-- The capped lift below `α` reduces to `q`. -/
theorem capLiftOfLt_reduce (q : StageType.{u} β m) (K : ℕ) (hα : β + K < α)
    (hK : ∀ d, q.label d = ⊤ → q.toCellScheme.grade d ≤ K) :
    (capLiftOfLt hβ q K hα hK).reduce hβ = q :=
  StageType.ext rfl fun i j hij ↦ by
    obtain rfl : i = j := Fin.ext hij
    -- `i` is indexed by the reduction, so both lemmas are given their arguments explicitly
    rw [reduce_label (t := capLiftOfLt hβ q K hα hK) hβ i, capLiftOfLt_label hβ q K hα hK i]
    rcases q.atStage i with h | h
    · rw [min_eq_left (h.le.trans (Label.coe_le_coe_add β K)), Label.reduce_of_lt h]
    · rw [h, min_eq_right le_top]
      exact Label.reduce_of_le (Label.coe_le_coe_add β K)

/-- **No forcing above the top grade.**  If every cell of `q` labelled the formal top has grade at
most `K` and `β + K` lies below `α`, then `(q, f)` does not force `K + 1` at a cell `d` of `p`
labelled the formal top: capping the labels of `q` at `β + K` (self-visible at the grade of every
cell labelled the formal top) gives a stage type at `α` reducing to `q` whose label at the
position of `d` is `β + K`.  Only the cells labelled the formal top are bounded; the other cells
of `q` may have any grade. -/
theorem not_forcesThreshold_of_topGrade_le {K : ℕ} (hα : β + K < α)
    (hK : ∀ c, q.label c = ⊤ → q.toCellScheme.grade c ≤ K) (hfp : restrictFace f q = some p)
    (hd : p.label d = ⊤) : ¬ ForcesThreshold α hβ q f p d (K + 1) := by
  set c : Label.{u} := ((β + K : Ordinal.{u}) : Label.{u})
  set Q := capLiftOfLt hβ q K hα hK
  have hQ : Q.reduce hβ = q := capLiftOfLt_reduce hβ q K hα _
  obtain ⟨hf, hcomap⟩ := (restrictFace_eq_some_iff q f).mp hfp
  intro h
  have hf' : Finset.univ.map f ∈ Q.toCellScheme.faces := hf
  have hcard : (q.comap f hf).card = p.card :=
    congrArg (fun s : StageType.{u} β k ↦ s.card) hcomap
  set i₀ : Fin (Q.comap f hf').card := ⟨d, lt_of_lt_of_eq d.2 hcard.symm⟩
  have hle := h.2 Q (Q.comap f hf') hQ (restrictFace_of_mem Q f hf') i₀ rfl
  have hqd : q.label (q.cellMap f i₀) = ⊤ := by
    rw [show q.label (q.cellMap f i₀) = (q.comap f hf).label i₀ from (comap_label q f hf i₀).symm]
    exact (label_congr hcomap rfl).trans hd
  have hP : (Q.comap f hf').label i₀ = c := by
    -- the label of the face of `Q`, unfolded (`comap_label`, `capLiftOfLt_label`; `Q` has the
    -- scheme of `q`)
    change min (q.label (q.cellMap f i₀)) c = c
    rw [hqd, min_top_left]
  rw [hP, Nat.cast_add_one, ← add_assoc] at hle
  exact (lt_add_one (β + K)).not_ge (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle))

/-- **No forcing above the grades.**  If every cell of `q` has grade at most `K` and `β + K` lies
below `α`, then `(q, f)` does not force `K + 1` at a cell `d` of `p` labelled the formal top; the
case of `not_forcesThreshold_of_topGrade_le` in which every grade is bounded.  So when
`β + (n - 1) < α`, a pair forcing `n` at such a cell has a cell of grade at least `n`, hence at
least `n` points, whatever the mechanism of the forcing. -/
theorem not_forcesThreshold_of_grade_le {K : ℕ} (hα : β + K < α)
    (hK : ∀ c, q.toCellScheme.grade c ≤ K) (hfp : restrictFace f q = some p)
    (hd : p.label d = ⊤) : ¬ ForcesThreshold α hβ q f p d (K + 1) :=
  not_forcesThreshold_of_topGrade_le hα (fun c _ ↦ hK c) hfp hd

/-! ### The provisional offset -/

/-- The **provisional offset** of the cell `d` at `(q, f)`: the supremum in `ℕ∞` of the
thresholds forced at `d`. -/
noncomputable def provisionalOffset (α : Ordinal.{u}) (hβ : Order.IsSuccPrelimit β)
    (q : StageType.{u} β m) (f : Fin k ↪ Fin m) (p : StageType.{u} β k) (d : Fin p.card) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ForcesThreshold α hβ q f p d n), (n : ℕ∞)

/-- A forced threshold is at most the provisional offset. -/
theorem ForcesThreshold.le_provisionalOffset (h : ForcesThreshold α hβ q f p d n) :
    (n : ℕ∞) ≤ provisionalOffset α hβ q f p d :=
  le_iSup₂ (f := fun n (_ : ForcesThreshold α hβ q f p d n) ↦ (n : ℕ∞)) n h

/-- **Provisional offsets are monotone along extensions**: if `q` is the face of `q'` along `g`,
the provisional offset at `(q, f)` is at most that at `(q', f.trans g)`. -/
theorem provisionalOffset_le_trans_face {q' : StageType.{u} β m'} {g : Fin m ↪ Fin m'}
    (hg : restrictFace g q' = some q) :
    provisionalOffset α hβ q f p d ≤ provisionalOffset α hβ q' (f.trans g) p d :=
  iSup₂_le fun _ h ↦ (h.trans_face hg).le_provisionalOffset

/-- A positive `n` is at most the provisional offset exactly when it is forced. -/
theorem natCast_le_provisionalOffset_iff (hn : n ≠ 0) :
    (n : ℕ∞) ≤ provisionalOffset α hβ q f p d ↔ ForcesThreshold α hβ q f p d n := by
  refine ⟨fun h ↦ ?_, ForcesThreshold.le_provisionalOffset⟩
  obtain ⟨n', hn'⟩ := (natCast_le_iSup_iff_of_ne_zero hn).mp h
  obtain ⟨h', hle⟩ := (natCast_le_iSup_iff_of_ne_zero hn).mp hn'
  exact h'.mono (Nat.cast_le.mp hle)

/-- **The provisional offset characterizes forcing**: if `q` restricts to `p` along `f` and `d`
is labelled the formal top in `p`, then `n` is at most the provisional offset exactly when
`(q, f)` forces `n`. -/
theorem le_provisionalOffset_iff (hfp : restrictFace f q = some p) (hd : p.label d = ⊤) :
    (n : ℕ∞) ≤ provisionalOffset α hβ q f p d ↔ ForcesThreshold α hβ q f p d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨fun _ ↦ forcesThreshold_zero hfp hd, ForcesThreshold.le_provisionalOffset⟩
  · exact natCast_le_provisionalOffset_iff hn

/-- **The order-law lower bound**: the provisional offset is at least the grade of `d`. -/
theorem grade_le_provisionalOffset (hfp : restrictFace f q = some p) (hd : p.label d = ⊤) :
    (p.toCellScheme.grade d : ℕ∞) ≤ provisionalOffset α hβ q f p d :=
  (forcesThreshold_of_le_grade hfp hd le_rfl).le_provisionalOffset

/-! ### Faces of the root and lifts attaining the provisional offset -/

/-- **Forcing at a face of the root is forcing at the transported cell**: if `q` restricts to `p`
along `h` and `f` spans a closed face of `p`, then `(q, f.trans h)` forces `n` at the cell `i` of
the face `p.comap f hf` exactly when `(q, h)` forces `n` at the cell `p.cellMap f i` of `p`.
Cells are matched by position. -/
theorem ForcesThreshold.trans_comap_iff {j : ℕ} {h : Fin k ↪ Fin m}
    (hp : restrictFace h q = some p) {f : Fin j ↪ Fin k}
    (hf : Finset.univ.map f ∈ p.toCellScheme.faces) (i : Fin (p.comap f hf).card) :
    ForcesThreshold α hβ q (f.trans h) (p.comap f hf) i n ↔
      ForcesThreshold α hβ q h p (p.cellMap f i) n := by
  have hq : restrictFace (f.trans h) q = some (p.comap f hf) := by
    rw [← restrictFace_trans q h f hp, restrictFace_of_mem p f hf]
  refine ⟨fun ⟨_, H⟩ ↦ ⟨hp, fun Q P hQ hP i' hi' ↦ ?_⟩,
    fun ⟨_, H⟩ ↦ ⟨hq, fun Q P' hQ hP' i' hi' ↦ ?_⟩⟩
  · obtain ⟨P₀, hP₀, hPp⟩ := exists_restrictFace_reduce_eq hp hQ
    rw [hP₀] at hP
    cases hP
    subst hPp
    have hf' : Finset.univ.map f ∈ P.toCellScheme.faces := hf
    have h' : ((β + n : Ordinal.{u}) : Label.{u}) ≤ P.label (P.cellMap f i) := H Q
      (P.comap f hf') hQ (by rw [← restrictFace_trans Q h f hP₀, restrictFace_of_mem P f hf']) i rfl
    exact h'.trans_eq (congrArg P.label (Fin.ext hi'.symm))
  · obtain ⟨P, hP, hPp⟩ := exists_restrictFace_reduce_eq hp hQ
    subst hPp
    have hf' : Finset.univ.map f ∈ P.toCellScheme.faces := hf
    rw [← restrictFace_trans Q h f hP, restrictFace_of_mem P f hf'] at hP'
    obtain rfl := Option.some_injective _ hP'
    rw [comap_label]
    exact H Q P hQ hP _ (congrArg Fin.val (congrArg (P.cellMap f) (Fin.ext hi')))

/-- **A lift attaining the provisional offset**: if `q` restricts to `p` along `f` and `d` is
labelled the formal top in `p`, some stage type at `β + ω` reducing to `q` has, on its face along
`f`, the label `β + o` at the position of `d`, where `o` is the provisional offset of `d` at
`(q, f)` (the formal top when `o = ⊤`).  For a finite offset `o`, a lift witnessing that `o + 1` is
not forced has this label, since `o` is forced; for `o = ⊤`, every lift has the label `⊤`. -/
theorem exists_lift_label_eq_ofOffset (hfp : restrictFace f q = some p) (hd : p.label d = ⊤) :
    ∃ Q : StageType.{u} (β + ω) m, Q.reduce hβ = q ∧ ∃ P, restrictFace f Q = some P ∧
      ∀ i : Fin P.card, (i : ℕ) = d →
        P.label i = Label.ofOffset β (provisionalOffset (β + ω) hβ q f p d) := by
  induction h : provisionalOffset (β + ω) hβ q f p d using ENat.recTopCoe with
  | top =>
    have hQ : (q.castLE (le_self_add : β ≤ β + ω)).reduce hβ = q := by
      rw [reduce_castLE, reduce_self]
    obtain ⟨P, hP, -⟩ := exists_restrictFace_reduce_eq hfp hQ
    refine ⟨_, hQ, P, hP, fun i hi ↦ ?_⟩
    rw [Label.ofOffset_top]
    by_contra hne
    have hlt : P.label i < ((β + ω : Ordinal.{u}) : Label.{u}) := (P.atStage i).resolve_right hne
    have hall : ∀ n : ℕ, ((β + n : Ordinal.{u}) : Label.{u}) ≤ P.label i := fun n ↦
      ((le_provisionalOffset_iff hfp hd).mp (h ▸ le_top)).2 _ P hQ hP i hi
    induction hx : P.label i using Label.recBotCoeTop with
    | bot => exact (WithBot.bot_lt_coe _).not_ge (hx ▸ hall 0)
    | top => exact hne hx
    | coe v =>
      rw [hx] at hlt hall
      obtain ⟨c, hc, hvc⟩ := (Ordinal.lt_add_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).mp
        (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hlt))
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hc
      exact hvc.not_ge (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp (hall n)))
  | coe o =>
    have hn : ForcesThreshold (β + ω) hβ q f p d o := (le_provisionalOffset_iff hfp hd).mp h.ge
    have hn1 : ¬ ForcesThreshold (β + ω) hβ q f p d (o + 1) := fun h1 ↦ by
      have := h1.le_provisionalOffset
      rw [h, Nat.cast_le] at this
      omega
    simp only [ForcesThreshold, hfp, true_and, not_forall] at hn1
    obtain ⟨Q, P, hQ, hP, i, hi, hlt⟩ := hn1
    refine ⟨Q, hQ, P, hP, fun i' hi' ↦ ?_⟩
    obtain rfl : i' = i := Fin.ext (hi'.trans hi.symm)
    rw [Label.ofOffset_natCast]
    refine le_antisymm ?_ (hn.2 Q P hQ hP i' hi')
    rw [Nat.cast_add_one, ← add_assoc] at hlt
    exact Label.lt_coe_add_one_iff.mp (not_le.mp hlt)

/-! ### Forced thresholds at twins -/

section Twins

open Finset

/-- `β + K < α` for `β + ω ≤ α`. -/
private theorem add_natCast_lt_of_le (hα : β + ω ≤ α) (K : ℕ) : β + K < α :=
  (add_lt_add_right (natCast_lt_omega0 K) β).trans_le hα

/-- `β + N ≤ β + K` as labels exactly when `N ≤ K`. -/
private theorem coe_add_le_coe_add_iff {N K : ℕ} :
    ((β + N : Ordinal.{u}) : Label.{u}) ≤ ((β + K : Ordinal.{u}) : Label.{u}) ↔ N ≤ K := by
  rw [WithBot.coe_le_coe, WithTop.coe_le_coe, add_le_add_iff_left, Nat.cast_le]

variable (hβ) in
/-- **The capped lift**: the lift of `q` to a stage `α ≥ β + ω` with the label `β + K` at every
cell labelled the formal top, for `K` at least the grade of each such cell: the capped lift below
`α` (`capLiftOfLt`), since `β + K < β + ω ≤ α`. -/
noncomputable def capLift (hα : β + ω ≤ α) (q : StageType.{u} β m) (K : ℕ)
    (hK : ∀ d, q.label d = ⊤ → q.toCellScheme.grade d ≤ K) : StageType.{u} α m :=
  capLiftOfLt hβ q K (add_natCast_lt_of_le hα K) hK

variable (hβ) in
/-- The label of the capped lift at a cell is the minimum of the label of `q` and `β + K`. -/
@[simp] theorem capLift_label (hα : β + ω ≤ α) (q : StageType.{u} β m) (K : ℕ)
    (hK : ∀ d, q.label d = ⊤ → q.toCellScheme.grade d ≤ K) (d : Fin q.card) :
    (capLift hβ hα q K hK).label d = min (q.label d) ((β + K : Ordinal.{u}) : Label.{u}) :=
  rfl

variable (hβ) in
/-- The capped lift reduces to `q`. -/
theorem capLift_reduce (hα : β + ω ≤ α) (q : StageType.{u} β m) (K : ℕ)
    (hK : ∀ d, q.label d = ⊤ → q.toCellScheme.grade d ≤ K) :
    (capLift hβ hα q K hK).reduce hβ = q :=
  capLiftOfLt_reduce hβ q K _ hK

/-- **Forced twins**: if `q` is legal and every lift of `q` to `α ≥ β + ω` is at least `β + N` at a
cell `s₀` labelled the formal top, then for every cell `t₀` with the scope of `s₀` in that of `t₀`
and equal grades, some cell labelled the formal top at the graded index of `t₀` is at least `β + N`
in every lift.  For `N` above the grade of `s₀`: the capped lift gives `N ≤ K` for the largest
grade `K` of a cell labelled the formal top; completeness and availability give a cell `D` of full
scope and grade `K` labelled the formal top; availability of the row of `D`, which is lawful below
`D`, names the cell `w`; and locality of every lift at `D` gives `min (Q s₀) (Q D) ≤ Q w`. -/
theorem exists_forcesThreshold_twin (hα : β + ω ≤ α) (hq : q.IsLegal) {s₀ t₀ : Fin q.card}
    (hst : q.toCellScheme.scope s₀ ⊆ q.toCellScheme.scope t₀)
    (hg : q.toCellScheme.grade s₀ = q.toCellScheme.grade t₀) (hs : q.label s₀ = ⊤) {N : ℕ}
    (hN : ForcesThreshold α hβ q (Function.Embedding.refl _) q s₀ N) :
    ∃ w, q.toCellScheme.gradedIndex w = q.toCellScheme.gradedIndex t₀ ∧ q.label w = ⊤ ∧
      ForcesThreshold α hβ q (Function.Embedding.refl _) q w N := by
  classical
  obtain ⟨w₀, hw₀, hle₀⟩ := q.isLawful.availability s₀ t₀ hst hg
  have hw₀t : q.label w₀ = ⊤ := top_le_iff.mp (hs ▸ hle₀)
  by_cases hNg : N ≤ q.toCellScheme.grade s₀
  · refine ⟨w₀, hw₀, hw₀t, forcesThreshold_of_le_grade (restrictFace_refl q) hw₀t ?_⟩
    have : q.toCellScheme.grade w₀ = q.toCellScheme.grade t₀ := congrArg Prod.snd hw₀
    omega
  push Not at hNg
  -- the largest grade `K` of a cell labelled the formal top
  set T := univ.filter fun d : Fin q.card ↦ q.label d = ⊤ with hTdef
  have hT : T.Nonempty := ⟨s₀, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  set K := T.sup fun d ↦ q.toCellScheme.grade d with hKdef
  have hK : ∀ d, q.label d = ⊤ → q.toCellScheme.grade d ≤ K := fun d hd ↦
    le_sup (f := fun d ↦ q.toCellScheme.grade d) (mem_filter.mpr ⟨mem_univ _, hd⟩)
  -- `N ≤ K`: the capped lift has `β + K` at `s₀`
  have hQ₀ := capLift_reduce hβ hα q K hK
  have hNK : N ≤ K := by
    have h := hN.2 _ _ hQ₀ (restrictFace_refl _) s₀ rfl
    rw [capLift_label, hs, min_eq_right le_top] at h
    exact coe_add_le_coe_add_iff.mp h
  -- a full-scope cell `D` of grade `K` labelled the formal top
  obtain ⟨E, hE, hEK⟩ := exists_mem_eq_sup T hT fun d ↦ q.toCellScheme.grade d
  have hEK' : K = q.toCellScheme.grade E := hEK
  have hEt : q.label E = ⊤ := (mem_filter.mp hE).2
  obtain ⟨D', hD'⟩ := hq.isComplete ((univ : Finset (Fin m)), K)
    ⟨q.univ_mem_faces, by omega, by
      change K ≤ #(Finset.univ : Finset (Fin m))
      rw [Finset.card_univ, Fintype.card_fin, hEK']; exact q.grade_le E⟩
  have hD's : q.toCellScheme.scope D' = Finset.univ := congrArg Prod.fst hD'
  have hD'g : q.toCellScheme.grade D' = K := congrArg Prod.snd hD'
  obtain ⟨D, hD, hED⟩ := q.isLawful.availability E D' (hD's ▸ subset_univ _) (by
    rw [hD'g, hEK'])
  have hDt : q.label D = ⊤ := top_le_iff.mp (hEt ▸ hED)
  have hDi : q.toCellScheme.gradedIndex D = ((univ : Finset (Fin m)), K) := hD.trans hD'
  have hDg : q.toCellScheme.grade D = K := congrArg Prod.snd hDi
  have hbelow : ∀ d, q.toCellScheme.grade d ≤ K →
      d ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex D) := fun d hd ↦ by
    rw [CellScheme.mem_below, hDi]
    exact Prod.mk_le_mk.mpr ⟨subset_univ _, hd⟩
  have hs₀D := hbelow s₀ (by omega)
  have ht₀D := hbelow t₀ (by omega)
  -- the availability witness in the row of `D`
  obtain ⟨u, hu, hrow⟩ := (CellScheme.Rows.isLawfulBelow_iff.mp (hq.isConsistent D)).availability
    ⟨s₀, hs₀D⟩ ⟨t₀, ht₀D⟩ hst hg
  have hu' : q.toCellScheme.gradedIndex u.1 = q.toCellScheme.gradedIndex t₀ := hu
  have hug : q.toCellScheme.grade u.1 = q.toCellScheme.grade s₀ :=
    (congrArg Prod.snd hu').trans hg.symm
  have hforce : ForcesThreshold α hβ q (Function.Embedding.refl _) q u.1 N := by
    refine ⟨restrictFace_refl q, fun Q P hQ hP i hi ↦ ?_⟩
    obtain rfl : P = Q := Option.some_injective _ (hP.symm.trans (restrictFace_refl Q))
    subst hQ
    obtain rfl : i = u.1 := Fin.ext hi
    have h₁ := hN.2 P P rfl (restrictFace_refl P) s₀ rfl
    have h₂ := (forcesThreshold_of_le_grade (n := N) (restrictFace_refl _) hDt (by omega)).2
      P P rfl (restrictFace_refl P) D rfl
    have h₃ := (P.isLawful.locality D).le_of_le (d := ⟨s₀, hs₀D⟩) (d' := u) hrow hug.le
    exact (le_min h₁ h₂).trans (h₃.trans (min_le_left _ _))
  refine ⟨u.1, hu', ?_, hforce⟩
  have h := hforce.2 _ _ hQ₀ (restrictFace_refl _) u.1 rfl
  rw [capLift_label] at h
  rcases q.atStage u.1 with hlt | htop
  · exact absurd ((Label.coe_le_coe_add β N).trans (h.trans (min_le_left _ _))) (not_le.mpr hlt)
  · exact htop

/-- **Forced twins over a face**: if a legal `q` restricts to `p` along `f` and `(q, f)` forces `N`
at a cell `s₀` of `p` labelled the formal top, then `(q, f)` forces `N` at some cell labelled the
formal top at the graded index of every `t₀` with the scope of `s₀` in that of `t₀` and equal
grades.  The cell given by `exists_forcesThreshold_twin` in `q` lies in the face spanned by `f`. -/
theorem exists_forcesThreshold_twin_face (hα : β + ω ≤ α) (hq : q.IsLegal)
    (hp : restrictFace f q = some p) {s₀ t₀ : Fin p.card}
    (hst : p.toCellScheme.scope s₀ ⊆ p.toCellScheme.scope t₀)
    (hg : p.toCellScheme.grade s₀ = p.toCellScheme.grade t₀) (hs : p.label s₀ = ⊤) {N : ℕ}
    (hN : ForcesThreshold α hβ q f p s₀ N) :
    ∃ w, p.toCellScheme.gradedIndex w = p.toCellScheme.gradedIndex t₀ ∧ p.label w = ⊤ ∧
      ForcesThreshold α hβ q f p w N := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff q f).mp hp
  have key (i : Fin (q.comap f hf).card) (n : ℕ) :
      ForcesThreshold α hβ q f (q.comap f hf) i n ↔
        ForcesThreshold α hβ q (Function.Embedding.refl _) q (q.cellMap f i) n := by
    have h := ForcesThreshold.trans_comap_iff (α := α) (hβ := hβ) (n := n)
      (restrictFace_refl q) hf i
    rwa [Function.Embedding.trans_refl] at h
  have hst' : q.toCellScheme.scope (q.cellMap f s₀) ⊆ q.toCellScheme.scope (q.cellMap f t₀) := by
    rw [← q.toScheme.map_comap_scope f s₀, ← q.toScheme.map_comap_scope f t₀]
    exact map_subset_map.mpr hst
  obtain ⟨w', hw', hw't, hw'f⟩ := exists_forcesThreshold_twin hα hq hst' hg hs ((key s₀ N).mp hN)
  have hvis : w' ∈ Set.range (q.cellMap f) := by
    rw [Scheme.range_cellMap, mem_coe, Scheme.mem_visibleCells, show q.toCellScheme.scope w' =
      q.toCellScheme.scope (q.cellMap f t₀) from congrArg Prod.fst hw']
    exact Scheme.mem_visibleCells.mp (q.toScheme.cellMap_mem f t₀)
  obtain ⟨w, rfl⟩ := hvis
  refine ⟨w, ?_, hw't, (key w N).mpr hw'f⟩
  -- the graded index of `comap f hf` is that of the underlying scheme `q.toScheme.comap f`
  change (q.toScheme.comap f).toCellScheme.gradedIndex w =
    (q.toScheme.comap f).toCellScheme.gradedIndex t₀
  have h := hw'
  rw [← q.toScheme.map_comap_gradedIndex f w, ← q.toScheme.map_comap_gradedIndex f t₀] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (map_injective f h₁) h₂

end Twins

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.Normalization
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.BlockStages
-- import VaughtConjecture.Realization.Expansion
-- import VaughtConjecture.Realization.Model
-- import VaughtConjecture.Stage.Threshold

/-!
# Normalization: the stable label as a supremum over rooted covers

Roadmap, Layer 4, outputs 1–2 of higher-stage reconstruction (the stable values of the provisional
observations on actual rooted covers, and normalization); semantic contract, items 7 and 12.

Throughout, `λ_η = blockStage η` and `λ_{η+1} = λ_η + ω` are consecutive block stages, `R` is a
realization at `λ_{η+1}` on a carrier `M`, and `S := R↓λ_η` is its stage reduction.  Let `c` cover
a stage type `t` in `R` (`Realization.Covers`), with **root** `p := t↓λ_η`, and let `d` be a cell
of `t` whose reduction to `λ_η` is the formal top; its label lies in the block `[λ_η, λ_η + ω)` or
is the formal top (`StageType.label_mem_block`).

**Rooted covers.**  A **rooted cover** of `c` in `S` is a triple `x = (m, q, f)` — a stage type
`q` at `λ_η` on `m` points and an embedding `f : Fin k ↪ Fin m` — such that `c` extends to a cover
of `x` in `S` (`Realization.ExtendsToCover`): some tuple `s` covering `q` in `S` has `s ∘ f = c`.
A tuple with a repeated coordinate has no rooted cover (`Realization.ExtendsToCover.injective`,
in `VaughtConjecture.Realization.Expansion`).

**Forcing and the provisional offset** (`VaughtConjecture.Stage.Threshold`).  A rooted cover
`(m, q, f)` **forces** the threshold `n` at `d` when every stage type at `λ_{η+1}` reducing to `q`
has, on its face along `f`, a label at least `λ_η + n` at `d`
(`StageType.ForcesThreshold`).  The **provisional offset** of `d` at the cover is the supremum in
`ℕ∞` of the thresholds forced (`StageType.provisionalOffset`); it depends only on `(q, f, p, d)`.

**The stable offset and the stable label.**  The **stable offset** of `d` at `c` in `S`
(`Realization.stableOffset`) is the supremum, over the rooted covers of `c` in `S`, of their
provisional offsets, and the **stable label** (`Realization.stableLabel`) is `λ_η + n` for a finite
stable offset `n` and the formal top for the stable offset `⊤` (`Label.ofOffset`), never
`λ_η + ω`.  The stable value is thus a **supremum over rooted covers** of an offset determined by
finite data: the cover's type at `λ_η`, the coordinate embedding and the transported cell.
Forcing only grows along extensions of rooted covers (`StageType.ForcesThreshold.trans_face`,
which uses face maps and stage reduction alone; in an exactly consistent realization the type of
a rooted cover restricts to that of a smaller one along the coordinates), so the provisional
offsets never decrease along extensions, and an eventual-value construction that allows decreases
does not arise.  The identification of the supremum with an eventual value along a directed
family of rooted covers is not needed by any statement here and is not formalized.

**Results.**

* **Soundness** (`Realization.Covers.le_label_of_forcesThreshold`), unconditional: under exact
  consistency alone, a rooted cover forcing `n` at `d` gives `λ_η + n ≤ t.label d`.  It holds for
  any stage `α` and any stage `β` that is zero or a limit.
* **Realizing a donor's reduction**
  (`Realization.HasFiniteExtensionReceiving.extendsToCover_reduce`, in
  `VaughtConjecture.Realization.Expansion`): with finite-extension
  receiving, for a legal stage type `D` at the stage of `R` whose face along `g` is `t`, the
  reduction of `D`, with `g`, is a rooted cover of `c`.  Only the cutoff `λ_η` is
  used, and only the reduction of the received type is read: a member of the receiving family at
  `λ_η` has the reduction of the donor (`StageType.reduce_eq_of_mem_receivingFamily`).  This is not
  exact projected receiving (semantic contract, item 12).
* **Forcing donors** (`ForcingDonors η`), a finite statement about legal stage types with no
  realization: whenever a legal `t` at `λ_{η+1}` has label at least `λ_η + n` at a cell `d` reducing
  to the formal top, some legal `D` at `λ_{η+1}` has `t` as its face along some `g`, and
  `(D↓λ_η, g)` forces `n` at `d`.  It is compiled in this repository (theorem named) at every block
  index (`forcingDonors_blockStage`): a finite construction of Layer 3 (new points, a full-scope
  cell tied to `d` by its row, and completeness above it), from the coatom extension property
  (`forcingDonors_of_hasCoatomExtensions`), without (R1).  Its case `n ≤` the grade of `d` holds
  with `D = t` by the order law (`StageType.forcesThreshold_of_le_grade`).
* **The threshold lemma** (`Realization.le_label_iff_exists_forcesThreshold`): for `R` exactly
  consistent, with legal types and finite-extension receiving, and given forcing donors at `η`,
  `λ_η + n ≤ t.label d` exactly when some rooted cover of `c` in `R↓λ_η` forces `n` at `d`.  The
  right side depends on `R` only through `R↓λ_η`.  Soundness gives one direction; forcing donors
  and receiving the donor's reduction give the other.
* **Normalization of labels** (`Realization.label_eq_stableLabel`), under the same hypotheses: the
  label of `d` is the stable label, by `Label.eq_of_forall_threshold_iff`.
* **Determination by the reduction** (`Realization.eq_of_reduce_eq_of_forcingDonors`): two exactly
  consistent realizations at `λ_{η+1}` with legal types, finite-extension receiving and equal
  reductions to `λ_η` are equal, given forcing donors at `η`; by `Realization.ext` and
  `StageType.eq_of_reduce_eq_of_threshold_iff`.

**Conditional and unconditional.**  Soundness is unconditional.  Completeness — the threshold
lemma, normalization of labels and determination by the reduction — is conditional on
finite-extension receiving of the realizations at `λ_{η+1}`, which follows from (R1) of the table of
Layer 3 (finite-cut receiving of models; still to be proved), and on forcing donors at `η` (compiled
in this repository (theorem named) at every block index, `forcingDonors_blockStage`).  The four
extension clauses of a model enter only through (R1).

**What is not assumed or claimed.**

* No uniqueness or coherence of expansions is assumed: determination by the reduction is proved,
  for any two realizations satisfying the hypotheses (conditional on forcing donors and receiving,
  as above).
* No global termination: the stable offset `⊤` (unbounded growth along the rooted covers) is
  allowed, and decodes to the formal top, not to `λ_η + ω`.
* No exact projected receiving and no lifting of projected donors: donors live at `λ_{η+1}`, the
  single cutoff `λ_η` is used, and only the reduction of a received type is read.
* No existence: normalization says that every realization satisfying the hypotheses carries the
  stable labels, not that one exists; the domain guard is not given here.  Lawfulness of the stable
  labelling as a stage type at every typed tuple, when no realization is given (output 1, the
  candidate realization), and the modelhood criterion (output 3) are not proved here.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v

namespace VaughtConjecture

open Ordinal

namespace Realization

variable {α β : Ordinal.{u}} {M : Type v} {k : ℕ}

/-! ### Soundness -/

/-- **Soundness** (unconditional): under exact consistency, if `c` covers `t` in `R` and a rooted
cover of `c` in the reduction of `R` to `β` forces `n` at `d`, then the label of `d` in `t` is at
least `β + n`. -/
theorem Covers.le_label_of_forcesThreshold {R : Realization.{u, v} α M} (hR : R.IsConsistent)
    (hβ : Order.IsSuccPrelimit β) {t : StageType.{u} α k} {c : Fin k → M} (hc : R.Covers t c)
    {d : Fin t.card} {n : ℕ} {x : Σ m : ℕ, StageType.{u} β m × (Fin k ↪ Fin m)}
    (hx : StageType.ForcesThreshold α hβ x.2.1 x.2.2 (t.reduce hβ) d n)
    (hcov : (R.reduce hβ).ExtendsToCover c x) :
    ((β + n : Ordinal.{u}) : Label.{u}) ≤ t.label d := by
  obtain ⟨s, hsc, hs, hsq⟩ := hcov
  rw [reduce_eval, Option.map_eq_some_iff] at hsq
  obtain ⟨Q, hQ, hQq⟩ := hsq
  have hface : R.eval (x.2.2.trans ⟨s, hs⟩) = StageType.restrictFace x.2.2 Q := hR _ Q x.2.2 hQ
  have hct : x.2.2.trans ⟨s, hs⟩ = ⟨c, hc.injective⟩ := by
    ext i
    exact congrFun hsc i
  rw [hct, hc.eval_eq] at hface
  exact hx.2 Q t hQq hface.symm d rfl

end Realization

/-! ### Forcing donors -/

/-- **Forcing donors** at the block index `η`: for every legal stage type `t` at `λ_{η+1}`, every
cell `d` of `t` reducing to the formal top at `λ_η` and every `n` with `λ_η + n ≤ t.label d`, some
legal stage type `D` at `λ_{η+1}` has `t` as its face along some `g`, and `(D↓λ_η, g)` forces `n` at
`d`.  A finite statement about stage types, with no realization, compiled in this repository
(theorem named) at every block index (`forcingDonors_blockStage`).  It is derived from the coatom
extension property at the next block stage `λ_{η+1}` (`forcingDonors_of_hasCoatomExtensions`, in
`VaughtConjecture.Extension.ForcingDonorsCoatom`), by a finite construction of Layer 3 without (R1)
and without a completion. -/
def ForcingDonors (η : Ordinal.{u}) : Prop :=
  ∀ ⦃k : ℕ⦄ (t : StageType.{u} (blockStage (η + 1)) k), t.IsLegal → ∀ d : Fin t.card,
    (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤ → ∀ n : ℕ,
      ((blockStage η + n : Ordinal.{u}) : Label.{u}) ≤ t.label d →
        ∃ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin k ↪ Fin m),
          D.IsLegal ∧ StageType.restrictFace g D = some t ∧
          StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
            (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η)) d n

namespace Realization

variable {α β : Ordinal.{u}} {M : Type v} {k : ℕ}

/-! ### The threshold lemma -/

section Threshold

variable {η : Ordinal.{u}} {R : Realization.{u, v} (blockStage (η + 1)) M}
  {t : StageType.{u} (blockStage (η + 1)) k} {c : Fin k → M}

/-- **The threshold lemma**, conditional on finite-extension receiving (from (R1), still to be
proved) and on forcing donors at `η` (compiled in this repository (theorem named) at every block
index, `forcingDonors_blockStage`): if `c` covers `t` in `R` and the cell `d` of `t` reduces to the
formal top at `λ_η`, then the label of `d` is at least `λ_η + n` exactly when some rooted cover of
`c` in the reduction of `R` to `λ_η` forces `n` at `d`.  Hypotheses by use: `hR` (soundness, from
right to left); `hl`, `hd` and `hF` (the donor, from left to right); `hrec` (realizing the donor's
reduction, from left to right); `hc` (both directions). -/
theorem le_label_iff_exists_forcesThreshold (hR : R.IsConsistent) (hl : R.HasLegalTypes)
    (hrec : R.HasFiniteExtensionReceiving) (hF : ForcingDonors.{u} η) (hc : R.Covers t c)
    (d : Fin t.card) (hd : (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤) (n : ℕ) :
    ((blockStage η + n : Ordinal.{u}) : Label.{u}) ≤ t.label d ↔
      ∃ x : Σ m : ℕ, StageType.{u} (blockStage η) m × (Fin k ↪ Fin m),
        StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η) x.2.1 x.2.2
          (t.reduce (isSuccPrelimit_blockStage η)) d n ∧
        (R.reduce (isSuccPrelimit_blockStage η)).ExtendsToCover c x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hcov⟩ ↦ hc.le_label_of_forcesThreshold hR _ hx hcov⟩
  obtain ⟨m, D, g, hD, hg, hforce⟩ := hF t (hl _ t hc.eval_eq) d hd n h
  exact ⟨⟨m, D.reduce _, g⟩, hforce,
    hrec.extendsToCover_reduce _ (isPermittedCutoff_blockStage η) hc hD hg⟩

end Threshold

/-! ### The stable offset and the stable label -/

section Stable

variable (S : Realization.{u, v} β M) (α) (hβ : Order.IsSuccPrelimit β) (c : Fin k → M)
  (p : StageType.{u} β k) (d : Fin p.card)

/-- The **stable offset** of the cell `d` of the root `p` at `c` in `S`: the supremum, over the
rooted covers of `c` in `S`, of their provisional offsets. -/
noncomputable def stableOffset : ℕ∞ :=
  ⨆ (x : Σ m : ℕ, StageType.{u} β m × (Fin k ↪ Fin m)) (_ : S.ExtendsToCover c x),
    StageType.provisionalOffset α hβ x.2.1 x.2.2 p d

/-- The **stable label** of the cell `d` of the root `p` at `c` in `S`: `β + n` for a finite
stable offset `n`, and the formal top for the stable offset `⊤`. -/
noncomputable def stableLabel : Label.{u} :=
  Label.ofOffset β (S.stableOffset α hβ c p d)

variable {S α hβ c p d}

/-- Equal roots and cells at equal positions have the same stable offset. -/
theorem stableOffset_congr {p' : StageType.{u} β k} (h : p = p') {d' : Fin p'.card}
    (hd : (d : ℕ) = d') : S.stableOffset α hβ c p d = S.stableOffset α hβ c p' d' := by
  subst h
  rw [Fin.ext hd]

/-- Equal roots and cells at equal positions have the same stable label. -/
theorem stableLabel_congr {p' : StageType.{u} β k} (h : p = p') {d' : Fin p'.card}
    (hd : (d : ℕ) = d') : S.stableLabel α hβ c p d = S.stableLabel α hβ c p' d' := by
  rw [stableLabel, stableLabel, stableOffset_congr h hd]

/-- **The thresholds of the stable offset**: if `c` covers the root `p` in `S` and `d` is
labelled the formal top in `p`, then `n` is at most the stable offset exactly when some rooted
cover of `c` in `S` forces `n` at `d`. -/
theorem natCast_le_stableOffset_iff (hc : S.Covers p c) (hd : p.label d = ⊤) {n : ℕ} :
    (n : ℕ∞) ≤ S.stableOffset α hβ c p d ↔
      ∃ x : Σ m : ℕ, StageType.{u} β m × (Fin k ↪ Fin m),
        StageType.ForcesThreshold α hβ x.2.1 x.2.2 p d n ∧ S.ExtendsToCover c x := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨fun _ ↦ ⟨⟨k, p, Function.Embedding.refl _⟩, ?_, c, rfl, hc⟩, fun _ ↦ by simp⟩
    exact StageType.forcesThreshold_zero (StageType.restrictFace_refl p) hd
  · rw [stableOffset, natCast_le_iSup_iff_of_ne_zero hn]
    simp only [natCast_le_iSup_iff_of_ne_zero hn, StageType.natCast_le_provisionalOffset_iff hn]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, h, hx⟩, fun ⟨x, h, hx⟩ ↦ ⟨x, hx, h⟩⟩

/-- **The thresholds of the stable label**: if `c` covers the root `p` in `S` and `d` is labelled
the formal top in `p`, then the stable label is at least `β + n` exactly when some rooted cover of
`c` in `S` forces `n` at `d`. -/
theorem coe_add_le_stableLabel_iff (hc : S.Covers p c) (hd : p.label d = ⊤) {n : ℕ} :
    ((β + n : Ordinal.{u}) : Label.{u}) ≤ S.stableLabel α hβ c p d ↔
      ∃ x : Σ m : ℕ, StageType.{u} β m × (Fin k ↪ Fin m),
        StageType.ForcesThreshold α hβ x.2.1 x.2.2 p d n ∧ S.ExtendsToCover c x :=
  Label.coe_add_le_ofOffset_iff.trans (natCast_le_stableOffset_iff hc hd)

end Stable

/-! ### Normalization -/

section Normalization

variable {η : Ordinal.{u}} {R : Realization.{u, v} (blockStage (η + 1)) M}
  {t : StageType.{u} (blockStage (η + 1)) k} {c : Fin k → M}

/-- **Normalization of labels**, conditional on finite-extension receiving (from (R1), still to be
proved) and on forcing donors at `η` (compiled in this repository (theorem named) at every block
index, `forcingDonors_blockStage`): at a cover `c` of `t` in `R`, the label of a cell of `t`
reducing to the formal top at `λ_η` is its stable label, computed in the reduction of `R` to `λ_η`
from the root `t↓λ_η`. -/
theorem label_eq_stableLabel (hR : R.IsConsistent) (hl : R.HasLegalTypes)
    (hrec : R.HasFiniteExtensionReceiving) (hF : ForcingDonors.{u} η) (hc : R.Covers t c)
    (d : Fin t.card) (hd : (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤) :
    t.label d = (R.reduce (isSuccPrelimit_blockStage η)).stableLabel (blockStage (η + 1))
      (isSuccPrelimit_blockStage η) c (t.reduce (isSuccPrelimit_blockStage η)) d :=
  Label.eq_of_forall_threshold_iff (t.label_mem_block hd).1 (t.label_mem_block hd).2
    Label.le_ofOffset Label.atStage_ofOffset fun n ↦
      (le_label_iff_exists_forcesThreshold hR hl hrec hF hc d hd n).trans
        (coe_add_le_stableLabel_iff (hc.reduce _) hd).symm

/-- **Determination by the reduction**, conditional on finite-extension receiving of both
realizations (from (R1), still to be proved) and on forcing donors at `η` (compiled in this
repository (theorem named) at every block index, `forcingDonors_blockStage`): two exactly consistent
realizations at `λ_{η+1}` with legal types and equal reductions to `λ_η` are equal.  No uniqueness
or coherence of expansions is assumed. -/
theorem eq_of_reduce_eq_of_forcingDonors (hF : ForcingDonors.{u} η)
    {R' : Realization.{u, v} (blockStage (η + 1)) M} (hR : R.IsConsistent)
    (hR' : R'.IsConsistent) (hl : R.HasLegalTypes) (hl' : R'.HasLegalTypes)
    (hrec : R.HasFiniteExtensionReceiving) (hrec' : R'.HasFiniteExtensionReceiving)
    (h : R.reduce (isSuccPrelimit_blockStage η) = R'.reduce (isSuccPrelimit_blockStage η)) :
    R = R' := by
  refine Realization.ext fun u ↦ ?_
  have hu : (R.eval u).map (StageType.reduce · (isSuccPrelimit_blockStage η)) =
      (R'.eval u).map (StageType.reduce · (isSuccPrelimit_blockStage η)) := by
    rw [← reduce_eval, ← reduce_eval, h]
  cases ht : R.eval u with
  | none =>
    rw [ht, Option.map_none] at hu
    exact (Option.map_eq_none_iff.mp hu.symm).symm
  | some t =>
    rw [ht, Option.map_some] at hu
    obtain ⟨t', ht', htt'⟩ := Option.map_eq_some_iff.mp hu.symm
    rw [ht']
    refine congrArg some (StageType.eq_of_reduce_eq_of_threshold_iff htt'.symm
      fun i j hij hi n ↦ ?_)
    have hj : (t'.reduce (isSuccPrelimit_blockStage η)).label j = ⊤ :=
      (StageType.label_congr htt'.symm hij).symm.trans hi
    rw [label_eq_stableLabel hR hl hrec hF (covers_of_eval u ht) i hi,
      label_eq_stableLabel hR' hl' hrec' hF (covers_of_eval u ht') j hj, h,
      stableLabel_congr htt'.symm hij]

end Normalization

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.Hollow
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactAge
-- import VaughtConjecture.Continuation.Normalization
-- import VaughtConjecture.Continuation.Terminal

/-!
# Cover-hollowness, stable-label fixedness, and terminality

Roadmap, Layer 4 (hollowness and its stable-label fixedness formulation; output 3 of higher-stage
reconstruction, the modelhood criterion, and the cover-hollow half of its converse; output 2,
forcing donors); semantic contract, item 8.

Throughout, `R` is a realization at the block stage `λ_ξ = blockStage ξ` on a carrier `M`, and
`λ_{ξ+1} = λ_ξ + ω` is the next block stage.  Stable offsets and stable labels
(`Realization.stableOffset`, `Realization.stableLabel`, in
`VaughtConjecture.Continuation.Normalization`) are those of `R` itself, read at `λ_{ξ+1}`.

**Anchors at the top.**  Let `x` be an occurrence of `R`, `a` a cell of its type labelled the
formal top, and `N : ℕ`.  The triple `(x, a, N)` is an **anchor at the top**
(`Realization.IsTopAnchor`) when no rooted cover of `x` forces `N` at `a`: for every triple
`y = (m, q, f)` such that the tuple of `x` extends along `f` to a cover of `q` in `R`
(`Realization.ExtendsToCover`; these are the rooted covers compatible with `x`), the pair `(q, f)`
does not force the threshold `N` at `a` (`StageType.ForcesThreshold` at `λ_{ξ+1}`).  The threshold
is read at the transported position of `a`: on the face along `f` of a stage type at `λ_{ξ+1}`
reducing to `q`, at the cell at the position of `a`.  Unfolded, every compatible rooted cover
`(q, f)` satisfies one of two alternatives:

* `q` does not restrict along `f` to the type of `x`; then `(q, f)` forces no threshold, and the
  condition holds for it trivially (without exact consistency such covers can occur);
* `q` restricts along `f` to the type of `x`, and some stage type at `λ_{ξ+1}` reducing to `q`
  has, on its face along `f`, a label below `λ_ξ + N` at the position of `a`.

So the reading by a stage type at `λ_{ξ+1}` with a label below `λ_ξ + N` applies only to the
covers whose type restricts along `f` to the type of `x`.  The bound `N` is chosen before the
quantifier over covers, and the condition refers to all stage types reducing to the types of the
covers.

* `N = 0` never gives an anchor (`Realization.not_isTopAnchor_zero`), and an anchor at `N` is one
  at every larger bound (`Realization.IsTopAnchor.mono`).
* An anchor is exactly a finite bound on the stable offset
  (`Realization.isTopAnchor_iff_not_natCast_le_stableOffset`).

**Cover-hollowness.**  `R` **has an anchor at the top** (`Realization.HasTopAnchor`) when some
anchor at the top exists, and `R` is **cover-hollow** (`Realization.IsCoverHollow`) when it has
none.  A realization whose types are top-free is cover-hollow vacuously
(`Realization.isCoverHollow_of_isTopFree`): cover-hollowness is not the assertion that there are no
cells labelled the formal top.

**Cover-hollowness at a block stage.**  Cover-hollowness is defined at block stages only, while
(R3) of the table of Layer 3 (`Realization.HollowReceiving`, in
`VaughtConjecture.Continuation.Comparison`) takes a predicate on realizations at every stage.  A
realization at `α` is **cover-hollow at a block stage** (`Realization.IsCoverHollowAtBlock`) when
`α = λ_ξ` for some `ξ` and it is cover-hollow there; at `λ_ξ` this is cover-hollowness
(`Realization.isCoverHollowAtBlock_iff`), since the block stages are strictly increasing.  Every
successor-limit stage, the only stages at which (R3) applies, is a block stage
(`exists_blockStage_eq_of_isSuccLimit`), so (R3) for this predicate is (R3) for cover-hollowness at
the block stages.

**Stable-label fixedness** (`Realization.isCoverHollow_iff_forall_stableLabel_eq_top`): `R` is
cover-hollow exactly when every cell of an occurrence labelled the formal top has the stable label
`⊤`.  Both directions unfold the thresholds of the stable offset
(`Realization.natCast_le_stableOffset_iff`) and the label of an offset
(`Label.ofOffset_eq_top_iff`); the tuple of an occurrence covers its type, and nothing else is used.
The theorem has **no hypothesis**: no exact consistency, covering, modelhood, finite-extension
receiving, (R1) or forcing donors.  When `R` is not cover-hollow, some cell labelled the formal top
has a proper stable label `λ_ξ + i`
(`Realization.exists_stableLabel_eq_coe_add_of_not_isCoverHollow`).

**Relation to the original definition of hollowness.**  The roadmap retains the original anchor
definition of hollowness (roadmap, Layer 4; semantic contract, item 8), with stable-label fixedness
as a theorem for models.  `IsCoverHollow` is a separate predicate, phrased through rooted covers
and forcing; it is not that definition, and no equivalence with it is claimed here.  Four later
modules compare it with the row reading of an anchor, `Realization.IsRowAnchor` (defined in
`VaughtConjecture.Continuation.ActualCoverTransport`), a native reading of [Kni26, Definition 5.4.2]
over the definitions of this repository, and with its global form:

* `VaughtConjecture.Continuation.ActualCoverTransport`: under legal types, a row anchor at `K` gives
  an anchor at the top at `K + 1` (`Realization.IsRowAnchor.isTopAnchor`,
  `Realization.HasRowAnchor.hasTopAnchor`), so a model that is cover-hollow at a block stage has no
  row anchor (`Realization.IsCoverHollowAtBlock.not_hasRowAnchor`);
* `VaughtConjecture.Continuation.RowComparison`: the row comparison at a cell of high grade, for a
  lawful labelling (`StageType.rowAt_lt_visibilityReplace_of_isLawful`) and, at a model, through
  the stable section (`Realization.IsModel.rowAt_lt_visibilityReplace_of_stableOffset_lt`);
* `VaughtConjecture.Continuation.ActualCoverConverse`: at a model, an anchor at the top at `N` is a
  row anchor at the same bound `N` (`Realization.IsTopAnchor.isRowAnchor`, through
  `Realization.stableOffset_eq_of_covers`); hence, for a model at a block stage, a row anchor
  exists exactly when an anchor at the top exists (`Realization.HasTopAnchor.hasRowAnchor`,
  `Realization.IsModel.hasRowAnchor_iff_hasTopAnchor`), and the model is cover-hollow exactly when
  it has no row anchor (`Realization.IsModel.isCoverHollow_iff_not_hasRowAnchor`);
* `VaughtConjecture.Continuation.GlobalRowAnchor`: the global row anchor
  `Realization.IsGlobalRowAnchor`, a native global-cell rendering of the printed inequality with
  its cells quantified over the whole realization, agrees at a model with the row anchor at the
  same bound (`Realization.IsModel.isGlobalRowAnchor_iff_isRowAnchor`), so a model at a block
  stage is cover-hollow exactly when it has no global row anchor
  (`Realization.IsModel.isCoverHollow_iff_not_hasGlobalRowAnchor`).  Its label `⊤` of the anchor
  is an explicit formalization adjustment, supported by the compiled degeneracy of the inequality
  without it (`Realization.isMinimalAtInfinity_of_label_ne_top`,
  `Realization.IsModel.exists_isMinimalAtInfinity`), not an erratum confirmed by the author.

The bounds differ between row anchors and anchors at the top: `K` to `K + 1` under legal types,
`N` to `N` at models.  Existential quantification over the bound absorbs the shift; no
equivalence of these two readings at one bound is proved.  Neither the row anchor nor the global
row anchor is shown to agree with the printed definition of [Kni26, Definition 5.4.2]:
characteristic arity and the hypothesis `0 < K ≤ ∞` have no counterpart, the coded domains are
not reconstructed, and nothing identifies the models of [Kni26, Definition 3.2.1] (the
manuscript's strongly coded templates) with the realizations satisfying `Realization.IsModel`;
so the equivalence of `IsCoverHollow` with the original hollowness, as printed, is still to be
proved.

The countable cover of terminal classes (condition 2, terminal countability;
`VaughtConjecture.Expansion.Losses`) and the modelhood criterion (output 3, `ContinuationCriterion`)
are stated with `IsCoverHollow` elsewhere.  Classification and receiving for `IsCoverHollow` enter
there as separate named hypotheses, the continuation criterion and (R3); neither follows from
anything proved here.

**Cover-hollowness from exact receiving** (`Realization.isCoverHollow_of_exactReceivingWithin`).
A realization at `λ_ξ` with legal types and exact receiving of every legal donor
(`Realization.ExactReceivingWithin`, in `VaughtConjecture.Continuation.ExactAge`) is cover-hollow,
conditional on forcing donors at `ξ` (`ForcingDonors`, in
`VaughtConjecture.Continuation.Normalization`).  Forcing donors is used only at legal stage types
at `λ_ξ` read at `λ_{ξ+1}` (`StageType.castLE`): at a cell labelled the formal top, every threshold
is forced by a legal extension (`StageType.exists_forcesThreshold_of_label_eq_top`).  For a cell
`a` labelled the formal top in an occurrence `x` and a bound `N`, the extension of the type of `x`
forcing `N` at `a` is received over `x`, so `(x, a, N)` is not an anchor at the top.

**Terminality of cover-hollow realizations** (`Realization.IsCoverHollow.isTerminalAt`), with no
hypothesis on `R`: no model at `λ_{ξ+1}` reduces to a cover-hollow `R`
(`Realization.IsTerminalAt`, in `VaughtConjecture.Continuation.Terminal`).  Let `R'` be a model at
`λ_{ξ+1}` reducing to `R`.  Uniformity of `R'` at `γ = λ_ξ` gives a cover `u` of a type `q` with a
label `L` in `[λ_ξ, λ_ξ + ω)` at some cell `d`, which is the formal top in the reduction.  Choose
`N` with `L < λ_ξ + N`.  Since `R` has no anchor at the top, some rooted cover of `u` in `R` forces
the threshold `N` at `d`, and soundness (`Realization.Covers.le_label_of_forcesThreshold`, from
exact consistency of `R'` alone) gives `λ_ξ + N ≤ L`, a contradiction.  This is the cover-hollow
half of the converse of output 3: a realization with a model expansion to `λ_{ξ+1}` is not
cover-hollow.  It extends to every model the special case of the stable candidate
(`Realization.not_isModel_stableCandidate_of_isCoverHollow`, in
`VaughtConjecture.Continuation.Candidate`).

The word *anchor* here is unrelated to the anchor of a donor cell in `Extension/Gate` (a private
cell from which a gate reading reads the label of a donor cell).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Ordinal

namespace Realization

variable {ξ : Ordinal.{u}} {M : Type v}

section Definitions

variable (R : Realization.{u, v} (blockStage ξ) M)

/-- An **anchor at the top**: the cell `a` of the type of the occurrence `x` is labelled the
formal top, and no rooted cover compatible with `x` forces the threshold `N` at `a`.  A compatible
rooted cover is a triple `y = (m, q, f)` such that the tuple of `x` extends along `f` to a cover of
`q` in `R`; forcing is read at `λ_{ξ+1}`, at the position of `a` on the face along `f`.  A
compatible rooted cover whose type `q` does not restrict along `f` to the type of `x` never
forces, since the first condition of `StageType.ForcesThreshold` is `restrictFace f q = some _`;
without exact consistency such covers can occur, and the condition above holds for them
trivially. -/
def IsTopAnchor (x : R.Occurrence) (a : Fin x.type.card) (N : ℕ) : Prop :=
  x.type.label a = ⊤ ∧ ∀ y : Σ m : ℕ, StageType.{u} (blockStage ξ) m × (Fin x.arity ↪ Fin m),
    R.ExtendsToCover x.tuple y →
      ¬ StageType.ForcesThreshold (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) y.2.1 y.2.2
        x.type a N

/-- The realization **has an anchor at the top**: some occurrence, cell and bound form one. -/
def HasTopAnchor : Prop :=
  ∃ (x : R.Occurrence) (a : Fin x.type.card) (N : ℕ), R.IsTopAnchor x a N

/-- The realization is **cover-hollow**: it has no anchor at the top.  This is not the original
anchor definition of hollowness of the roadmap.  At a model it is the absence of a row anchor
(`Realization.IsModel.isCoverHollow_iff_not_hasRowAnchor`), for the native rooted reading
`Realization.IsRowAnchor`, and equally the absence of a global row anchor
(`Realization.IsModel.isCoverHollow_iff_not_hasGlobalRowAnchor`), for the native global-cell
rendering `Realization.IsGlobalRowAnchor`, which agrees with the rooted reading at a model at the
same bound and makes the label `⊤` of the anchor an explicit formalization adjustment.  Neither
is shown to agree with [Kni26, Definition 5.4.2]: characteristic arity, the coded domains and the
correspondence of the manuscript's models with `Realization.IsModel` remain open, and the
equivalence with the original definition, as printed, is still to be proved. -/
def IsCoverHollow : Prop :=
  ¬ R.HasTopAnchor

end Definitions

/-- A realization at `α` is **cover-hollow at a block stage** when `α` is a block stage `λ_ξ` and
the realization is cover-hollow there. -/
def IsCoverHollowAtBlock {α : Ordinal.{u}} {M : Type w} (R : Realization.{u, w} α M) : Prop :=
  ∃ (ξ : Ordinal.{u}) (h : α = blockStage ξ), (h ▸ R).IsCoverHollow

/-- At a block stage, cover-hollowness at a block stage is cover-hollowness. -/
theorem isCoverHollowAtBlock_iff {ξ : Ordinal.{u}} {M : Type w}
    {R : Realization.{u, w} (blockStage ξ) M} : R.IsCoverHollowAtBlock ↔ R.IsCoverHollow := by
  refine ⟨fun ⟨ξ', h, hR⟩ ↦ ?_, fun h ↦ ⟨ξ, rfl, h⟩⟩
  obtain rfl := blockStage_strictMono.injective h
  exact hR

variable {R : Realization.{u, v} (blockStage ξ) M} {x : R.Occurrence} {a : Fin x.type.card}
  {N N' : ℕ}

/-- An anchor at a bound is an anchor at every larger bound: forcing is downward closed. -/
theorem IsTopAnchor.mono (h : R.IsTopAnchor x a N) (hN : N ≤ N') : R.IsTopAnchor x a N' :=
  ⟨h.1, fun y hy hf ↦ h.2 y hy (hf.mono hN)⟩

/-- **No anchor at the bound `0`**: the trivial rooted cover forces `0` at every cell labelled the
formal top. -/
theorem not_isTopAnchor_zero (x : R.Occurrence) (a : Fin x.type.card) : ¬ R.IsTopAnchor x a 0 :=
  fun ⟨ha, h⟩ ↦ h ⟨x.arity, x.type, Function.Embedding.refl _⟩
    ⟨x.tuple, rfl, covers_of_eval _ x.eval_tuple⟩
    (StageType.forcesThreshold_zero (StageType.restrictFace_refl _) ha)

/-- **An anchor is a finite bound on the stable offset**: at a cell labelled the formal top,
`(x, a, N)` is an anchor at the top exactly when `N` exceeds the stable offset of `a` at `x`. -/
theorem isTopAnchor_iff_not_natCast_le_stableOffset (ha : x.type.label a = ⊤) :
    R.IsTopAnchor x a N ↔ ¬ (N : ℕ∞) ≤
      R.stableOffset (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) x.tuple x.type a := by
  rw [natCast_le_stableOffset_iff (covers_of_eval _ x.eval_tuple) ha, IsTopAnchor]
  simp only [ha, true_and, not_exists, not_and]
  exact forall_congr' fun y ↦ ⟨fun h hf hy ↦ h hy hf, fun h hy hf ↦ h hf hy⟩

/-- **Stable-label fixedness**: `R` is cover-hollow exactly when every cell of an occurrence that
is labelled the formal top has the stable label `⊤`.  No hypothesis on `R` is needed. -/
theorem isCoverHollow_iff_forall_stableLabel_eq_top :
    R.IsCoverHollow ↔ ∀ (x : R.Occurrence) (a : Fin x.type.card), x.type.label a = ⊤ →
      R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) x.tuple x.type a = ⊤ := by
  simp only [IsCoverHollow, HasTopAnchor, not_exists, stableLabel, Label.ofOffset_eq_top_iff]
  refine forall_congr' fun x ↦ forall_congr' fun a ↦ ⟨fun h ha ↦ ?_, fun h N hN ↦ ?_⟩
  · refine ENat.eq_top_iff_forall_ge.mpr fun N ↦ ?_
    by_contra hN
    exact h N ((isTopAnchor_iff_not_natCast_le_stableOffset ha).mpr hN)
  · exact (isTopAnchor_iff_not_natCast_le_stableOffset hN.1).mp hN ((h hN.1).symm ▸ le_top)

/-- **The attained proper stable label**: if `R` is not cover-hollow, some cell of an occurrence
that is labelled the formal top has the stable label `λ_ξ + i` for some `i : ℕ`. -/
theorem exists_stableLabel_eq_coe_add_of_not_isCoverHollow (h : ¬ R.IsCoverHollow) :
    ∃ (x : R.Occurrence) (a : Fin x.type.card) (i : ℕ), x.type.label a = ⊤ ∧
      R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) x.tuple x.type a =
        ((blockStage ξ + i : Ordinal.{u}) : Label.{u}) := by
  rw [isCoverHollow_iff_forall_stableLabel_eq_top] at h
  push Not at h
  obtain ⟨x, a, ha, hne⟩ := h
  have ho : R.stableOffset (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) x.tuple x.type a ≠
      ⊤ := fun ho ↦ hne (Label.ofOffset_eq_top_iff.mpr ho)
  exact ⟨x, a, _, ha, (ite_eq_right ho : Label.ofOffset _ _ = _)⟩

/-- **A top-free realization is cover-hollow**, vacuously: no cell is labelled the formal top. -/
theorem isCoverHollow_of_isTopFree (h : ∀ x : R.Occurrence, x.type.IsTopFree) :
    R.IsCoverHollow :=
  fun ⟨x, a, _, ha, _⟩ ↦ h x a ha

/-- **An anchor at the top transports** along a bijection of carriers: the transport of the
occurrence is an anchor at the same cell and bound, since the rooted covers of the transport are
the transports of the rooted covers (`extendsToCover_map_iff`). -/
theorem HasTopAnchor.map {L : Type*} (h : R.HasTopAnchor) (e : M ≃ L) : (R.map e).HasTopAnchor :=
  let ⟨x, a, N, ha, hx⟩ := h
  ⟨x.map e, a, N, ha, fun y hy ↦ hx y <| by
    have hc : e.symm ∘ (x.map e).tuple = x.tuple := funext fun i ↦ e.symm_apply_apply (x.tuple i)
    exact hc ▸ (extendsToCover_map_iff e).mp hy⟩

/-- **Cover-hollowness is invariant under transport** along a bijection of carriers. -/
@[simp] theorem isCoverHollow_map_iff {L : Type*} (e : M ≃ L) :
    (R.map e).IsCoverHollow ↔ R.IsCoverHollow :=
  not_congr ⟨fun h ↦ map_symm_map R e ▸ h.map e.symm, fun h ↦ h.map e⟩

end Realization

/-! ### Forcing every threshold at a cell labelled the formal top -/

namespace StageType

/-- **Every threshold at a top cell is forced by a legal extension**, conditional on forcing donors
at `η`: for a legal stage type `p` at `λ_η` with a cell `d` labelled the formal top and every `n`,
some legal stage type `D` at `λ_η` restricts to `p` along some `g`, and `(D, g)` forces the
threshold `n` at `d`.  Forcing donors is applied to `p` read at `λ_{η+1}` (`StageType.castLE`),
where the label of `d` is still the formal top, so every threshold is below it.

Forcing donors `ForcingDonors η` is a hypothesis here: a finite statement of Layer 4, output 2,
compiled in this repository (theorem named) at every block index (`forcingDonors_blockStage`). -/
theorem exists_forcesThreshold_of_label_eq_top {η : Ordinal.{u}} (hF : ForcingDonors.{u} η)
    {k : ℕ} {p : StageType.{u} (blockStage η) k} (hp : p.IsLegal) {d : Fin p.card}
    (hd : p.label d = ⊤) (n : ℕ) :
    ∃ (m : ℕ) (D : StageType.{u} (blockStage η) m) (g : Fin k ↪ Fin m), D.IsLegal ∧
      restrictFace g D = some p ∧
        ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η) D g p d n := by
  have hle := (blockStage_lt_blockStage_add_one η).le
  have hβ := isSuccPrelimit_blockStage η
  have hp' : (p.castLE hle).reduce hβ = p := reduce_eq_castLE p hβ le_rfl
  have htop : ((p.castLE hle).reduce hβ).label d = ⊤ :=
    Label.reduce_of_le (by rw [castLE_label, hd]; exact le_top)
  obtain ⟨m, D, g, hD, hDg, hforce⟩ := hF (p.castLE hle) ((isLegal_castLE_iff p hle).mpr hp) d
    htop n (by rw [castLE_label, hd]; exact le_top)
  refine ⟨m, D.reduce hβ, g, hD.reduce hβ, ?_, hforce.congr_root hp' d rfl⟩
  rw [restrictFace_reduce, hDg, Option.map_some, hp']

end StageType

/-! ### Cover-hollowness from exact receiving, and terminality -/

namespace Realization

section Terminality

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

/-- **Exact receiving of legal donors makes a realization cover-hollow**, conditional on forcing
donors at `ξ`: at a cell `a` labelled the formal top in an occurrence `x`, every bound `N` is
forced by a legal extension of the type of `x`
(`StageType.exists_forcesThreshold_of_label_eq_top`), which is received over `x`, so `(x, a, N)`
is not an anchor at the top.

Forcing donors `ForcingDonors ξ` is a hypothesis here: a finite statement of Layer 4, output 2,
compiled in this repository (theorem named) at every block index (`forcingDonors_blockStage`). -/
theorem isCoverHollow_of_exactReceivingWithin (hF : ForcingDonors.{u} ξ) (hl : R.HasLegalTypes)
    (h : R.ExactReceivingWithin fun m ↦ {D : StageType.{u} (blockStage ξ) m | D.IsLegal}) :
    R.IsCoverHollow := by
  rintro ⟨x, a, N, ha, hno⟩
  obtain ⟨m, D, g, hD, hDg, hforce⟩ :=
    StageType.exists_forcesThreshold_of_label_eq_top hF (hl _ _ x.eval_tuple) ha N
  obtain ⟨v, hv, hvg⟩ := h x.type x.tuple (covers_of_eval _ x.eval_tuple) D g hD hDg
  exact hno ⟨m, D, g⟩ ⟨v, hvg, hv⟩ hforce

/-- A label in the block `[β, β + ω)` is below `β + n` for some `n`. -/
private theorem exists_lt_coe_add_of_lt_coe_add_omega0 {β : Ordinal.{u}} {L : Label.{u}}
    (h₁ : (β : Label.{u}) ≤ L) (h₂ : L < ((β + ω : Ordinal.{u}) : Label.{u})) :
    ∃ n : ℕ, L < ((β + n : Ordinal.{u}) : Label.{u}) := by
  induction L using WithBot.recBotCoe with
  | bot => exact absurd h₁ (not_le.mpr (WithBot.bot_lt_coe _))
  | coe L =>
    induction L using WithTop.recTopCoe with
    | top => exact absurd h₂ (not_lt.mpr (WithBot.coe_le_coe.mpr le_top))
    | coe o =>
      have ho : o < β + ω := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h₂)
      obtain ⟨c, hc, hoc⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).mp ho
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hc
      refine ⟨n + 1, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (hoc.trans_lt ?_))⟩
      exact add_lt_add_right (by exact_mod_cast Nat.lt_succ_self n) β

/-- **Cover-hollow realizations are terminal**, with no hypothesis: no model at `λ_{ξ+1}` reduces
to a cover-hollow realization at `λ_ξ`.  Uniformity of such a model `R'` at `γ = λ_ξ` gives a cover
of a type with a label `L` in `[λ_ξ, λ_ξ + ω)` at a cell that is the formal top in the reduction;
cover-hollowness gives, for every `N`, a rooted cover forcing `N` there, and soundness
(`Realization.Covers.le_label_of_forcesThreshold`, from exact consistency of `R'`) gives
`λ_ξ + N ≤ L` for every `N`, which is impossible. -/
theorem IsCoverHollow.isTerminalAt (h : R.IsCoverHollow) : R.IsTerminalAt ξ := by
  intro R' hR' hred
  have hβ := isSuccPrelimit_blockStage ξ
  obtain ⟨x⟩ := hR'.nonempty_occurrence
  obtain ⟨u, -, q, ⟨d, h₁, h₂⟩, hq⟩ :=
    hR'.uniformity x _ hβ (blockStage_lt_blockStage_add_one ξ)
  let y : R.Occurrence := ⟨_, u, q.reduce hβ, by rw [← hred, reduce_eval, hq, Option.map_some]⟩
  obtain ⟨N, hN⟩ := exists_lt_coe_add_of_lt_coe_add_omega0 h₁ h₂
  have hnot : ¬ R.IsTopAnchor y d N := fun hy ↦ h ⟨y, d, N, hy⟩
  simp only [IsTopAnchor, not_and, not_forall, not_not] at hnot
  obtain ⟨z, hz, hforce⟩ := hnot (Label.reduce_of_le h₁)
  have hle := Covers.le_label_of_forcesThreshold hR'.isConsistent hβ (covers_of_eval u hq) hforce
    (hred ▸ hz)
  exact hle.not_gt hN
end Terminality

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Realization.CapToModel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.Model

/-!
# The cap-to-model theorem at a limit stage

Roadmap, Layer 3, 3.4 (the cap-to-model theorem); the section on the top-free witnesses, step 7
(modelhood); semantic contract, item 5 (the four unchanged extension families) and item 12 (one
permitted cutoff at a time).

Let `R` be a realization at a nonzero limit stage `α` on a nonempty carrier, with legal types,
exactly consistent and covering, and with the finite-cut receiving property.  Then `R` is a model
(`Realization.isModel_of_hasFiniteCutReceiving`) as soon as, over every occurrence, the
uniformity and dominance instances of the clause of a model have a member among the cofaces of its
type: the hypotheses `hunif` and `hdom`, the instances of [Kni26, Lemmas 4.4.2 and 4.4.3].
The conclusion is `Realization.IsModel` with its four families unchanged; no exactness is added to
it.

Each clause receives a member of its instance at one permitted cutoff, and the received type stays
in the family (the receiving family of a member lies in the family):

* **generalized saturation** at the cutoff `0`: the received type has the scheme of the donor
  (`StageType.receivingFamily_subset_saturationFamily`);
* **the bottom pattern** at the cutoff `0`, or any cutoff other than `⊥`: `min x c = ⊥` exactly
  when `x = ⊥` (`StageType.receivingFamily_subset_bottomPatternFamily`);
* **uniformity** at the cutoff `L + 1`, for a member with a label `L` in `[γ, γ + ω)`:
  `min x (L + 1) = L` forces `x = L` (`StageType.receivingFamily_subset_uniformityFamily`);
* **high-arity dominance** at the cutoff `γ + 1`: `min x (γ + 1) = γ + 1` forces `γ < x`, at a
  cell of the same grade, the schemes being equal
  (`StageType.receivingFamily_subset_dominanceFamily`).

The guarded clauses come with their member; the uniformity and dominance clauses are not guarded,
which is why `hunif` and `hdom` are hypotheses.  The cutoffs `L + 1` and `γ + 1` are below the
stage because it is a limit; at stage `0` there is no permitted cutoff, so the stage hypothesis
cannot be dropped (`VaughtConjecture.Realization.ModelExamples`).

The theorem is stated at the stage `α` itself: the cap-to-model theorem at `ω`, applied to the
reduction of `R` to `ω`, gives modelhood at `ω` only, since every label at least `ω` becomes the
formal top there (`VaughtConjecture.ClassicalLimit.Modelhood`).

## Placement

This file belongs to Layer 3, 3.4, of `roadmap/README.md`.

## References

Models are [Kni26, Definition 3.2.1]; the nonemptiness of the uniformity and dominance instances is
[Kni26, Lemmas 4.4.2 and 4.4.3].
-/

universe u v

namespace VaughtConjecture

open Label

namespace StageType

variable {α γ : Ordinal.{u}} {n : ℕ}

/-- The cells of a member of a receiving family correspond to those of the donor, with the same
grade and the same observation at the cutoff. -/
theorem exists_cell_of_mem_receivingFamily {d q : StageType.{u} α n} {c : Label.{u}}
    (hq : q ∈ receivingFamily d c) (j : Fin d.card) :
    ∃ i : Fin q.card, q.toCellScheme.grade i = d.toCellScheme.grade j ∧
      min (q.label i) c = min (d.label j) c := by
  obtain ⟨hS, hl⟩ := hq
  obtain ⟨S, ℓ, _, _, _, _⟩ := q
  obtain ⟨S', ℓ', _, _, _, _⟩ := d
  obtain rfl : S = S' := hS
  exact ⟨j, rfl, hl j j rfl⟩

variable {d : StageType.{u} α (n + 1)}

/-- Receiving keeps the scheme, hence generalized saturation, at every cutoff. -/
theorem receivingFamily_subset_saturationFamily {S : Scheme.{u} (n + 1)}
    (hd : d ∈ saturationFamily S) (c : Label.{u}) : receivingFamily d c ⊆ saturationFamily S :=
  fun _ hq ↦ hq.1.trans hd

/-- Receiving keeps the bottom pattern at every cutoff other than `⊥`. -/
theorem receivingFamily_subset_bottomPatternFamily {S : Scheme.{u} (n + 1)}
    {ρ : Fin S.card → Label.{u}} (hd : d ∈ bottomPatternFamily S ρ) {c : Label.{u}} (hc : c ≠ ⊥) :
    receivingFamily d c ⊆ bottomPatternFamily S ρ := by
  rintro q ⟨hqd, hl⟩
  obtain ⟨hdS, hpat⟩ := hd
  obtain ⟨T, ℓ, _, _, _, _⟩ := q
  obtain ⟨T', ℓ', _, _, _, _⟩ := d
  obtain rfl : T = T' := hqd
  subst hdS
  refine ⟨rfl, fun i j hij hg ↦ (Iff.trans ?_ (hpat i j hij hg))⟩
  simpa only [eq_iff_iff, min_eq_bot, hc, or_false] using congrArg (· = ⊥) (hl i i rfl)

/-- Receiving at the cutoff `L + 1` keeps a label `L` in `[γ, γ + ω)`, hence uniformity. -/
theorem receivingFamily_subset_uniformityFamily {j : Fin d.card} {L : Ordinal.{u}}
    (hdL : d.label j = L) (hγL : γ ≤ L) (hLγ : L < γ + Ordinal.omega0) :
    receivingFamily d ((L + 1 : Ordinal.{u}) : Label.{u}) ⊆ uniformityFamily γ := by
  intro q hq
  obtain ⟨i, -, hi⟩ := exists_cell_of_mem_receivingFamily hq j
  have hL : (L : Label.{u}) < ((L + 1 : Ordinal.{u}) : Label.{u}) := by
    exact_mod_cast Order.lt_add_one_iff.mpr le_rfl
  rw [hdL, min_eq_left hL.le] at hi
  have hqi : q.label i = L := (min_eq_iff.mp hi).elim And.left fun h ↦ absurd h.1 hL.ne'
  exact ⟨i, by rw [hqi]; exact_mod_cast hγL, by rw [hqi]; exact_mod_cast hLγ⟩

/-- Receiving at the cutoff `γ + 1` keeps a label above `γ` at a cell of full grade, hence
high-arity dominance. -/
theorem receivingFamily_subset_dominanceFamily (hd : d ∈ dominanceFamily γ) :
    receivingFamily d ((γ + 1 : Ordinal.{u}) : Label.{u}) ⊆ dominanceFamily γ := by
  intro q hq
  obtain ⟨j, hg, hγj⟩ := hd
  obtain ⟨i, hgi, hi⟩ := exists_cell_of_mem_receivingFamily hq j
  have hsucc : ((γ + 1 : Ordinal.{u}) : Label.{u}) ≤ d.label j := by
    induction h : d.label j using recBotCoeTop with
    | bot => rw [h] at hγj; exact absurd hγj not_lt_bot
    | coe o => rw [h] at hγj; exact_mod_cast Order.add_one_le_of_lt (by exact_mod_cast hγj)
    | top => exact le_top
  rw [min_eq_right hsucc] at hi
  refine ⟨i, hgi.trans hg, lt_of_lt_of_le ?_ (min_eq_right_iff.mp hi)⟩
  exact_mod_cast Order.lt_add_one_iff.mpr le_rfl

end StageType

namespace Realization

open StageType

variable {α : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} α M}

/-! ### The four clauses from finite-cut receiving -/

/-- **Generalized saturation from receiving**, at the cutoff `0`. -/
theorem HasFiniteCutReceiving.saturation (hr : R.HasFiniteCutReceiving) (hα : 0 < α)
    (x : R.Occurrence) (S : Scheme.{u} (x.arity + 1))
    (hne : (x.type.cofaces ∩ saturationFamily S).Nonempty) :
    R.RealizesOver x.tuple (saturationFamily S) := by
  obtain ⟨d, hd, hdS⟩ := hne
  exact (hr x d hd 0 (isPermittedCutoff_zero.mpr hα)).mono
    (receivingFamily_subset_saturationFamily hdS 0)

/-- **The bottom pattern from receiving**, at the cutoff `0`. -/
theorem HasFiniteCutReceiving.bottomPattern (hr : R.HasFiniteCutReceiving) (hα : 0 < α)
    (x : R.Occurrence) (S : Scheme.{u} (x.arity + 1)) (ρ : Fin S.card → Label.{u})
    (hne : (x.type.cofaces ∩ bottomPatternFamily S ρ).Nonempty) :
    R.RealizesOver x.tuple (bottomPatternFamily S ρ) := by
  obtain ⟨d, hd, hdS⟩ := hne
  exact (hr x d hd 0 (isPermittedCutoff_zero.mpr hα)).mono
    (receivingFamily_subset_bottomPatternFamily hdS WithBot.coe_ne_bot)

/-- **Uniformity from receiving**: at a stage that is zero or a limit, a coface with a label `L`
in `[γ, γ + ω)` is received at the cutoff `L + 1`.  No hypothesis on `γ` is used. -/
theorem HasFiniteCutReceiving.uniformity (hr : R.HasFiniteCutReceiving)
    (hα : Order.IsSuccPrelimit α) (x : R.Occurrence) (γ : Ordinal.{u})
    (hne : (x.type.cofaces ∩ uniformityFamily γ).Nonempty) :
    R.RealizesOver x.tuple (uniformityFamily γ) := by
  obtain ⟨d, hd, j, hγj, hjγ⟩ := hne
  induction h : d.label j using recBotCoeTop with
  | bot => rw [h] at hγj; exact absurd hγj (not_le.mpr (WithBot.bot_lt_coe _))
  | top => rw [h] at hjγ; exact absurd hjγ (not_lt.mpr le_top)
  | coe L =>
    rw [h] at hγj hjγ
    have hLα : L < α := atStage_coe.mp (h ▸ d.atStage j)
    exact (hr x d hd _ (isPermittedCutoff_coe.mpr (by simpa using hα.add_natCast_lt hLα 1))).mono
      (receivingFamily_subset_uniformityFamily h (by exact_mod_cast hγj) (by exact_mod_cast hjγ))

/-- **High-arity dominance from receiving**: at a stage that is zero or a limit, for `γ` below the
stage, a coface with a label above `γ` at a cell of full grade is received at the cutoff
`γ + 1`. -/
theorem HasFiniteCutReceiving.dominance (hr : R.HasFiniteCutReceiving)
    (hα : Order.IsSuccPrelimit α) (x : R.Occurrence) {γ : Ordinal.{u}} (hγα : γ < α)
    (hne : (x.type.cofaces ∩ dominanceFamily γ).Nonempty) :
    R.RealizesOver x.tuple (dominanceFamily γ) := by
  obtain ⟨d, hd, hdγ⟩ := hne
  exact (hr x d hd _ (isPermittedCutoff_coe.mpr (by simpa using hα.add_natCast_lt hγα 1))).mono
    (receivingFamily_subset_dominanceFamily hdγ)

/-! ### The cap-to-model theorem -/

/-- **The cap-to-model theorem at a nonzero limit stage** (roadmap, Layer 3, 3.4): a realization
on a nonempty carrier with legal types, exactly consistent, covering, and with the finite-cut
receiving property is a model, provided the uniformity and dominance instances over every
occurrence are nonempty ([Kni26, Lemmas 4.4.2 and 4.4.3], here the hypotheses `hunif` and
`hdom`).  The conclusion is the four-family `IsModel`; each clause is received at one permitted
cutoff (`HasFiniteCutReceiving.saturation`, `.bottomPattern`, `.uniformity`, `.dominance`). -/
theorem isModel_of_hasFiniteCutReceiving (hα : Order.IsSuccLimit α) (hne : Nonempty M)
    (hl : R.HasLegalTypes) (hc : R.IsConsistent) (hcov : R.IsCovering)
    (hr : R.HasFiniteCutReceiving)
    (hunif : ∀ (x : R.Occurrence) (γ : Ordinal.{u}), Order.IsSuccPrelimit γ → γ < α →
      (x.type.cofaces ∩ uniformityFamily γ).Nonempty)
    (hdom : ∀ (x : R.Occurrence) (γ : Ordinal.{u}), γ < α →
      (x.type.cofaces ∩ dominanceFamily γ).Nonempty) :
    R.IsModel where
  nonempty := hne
  isLegal := hl
  isConsistent := hc
  isCovering := hcov
  saturation := hr.saturation (by simpa [Ordinal.bot_eq_zero] using hα.bot_lt)
  bottomPattern := hr.bottomPattern (by simpa [Ordinal.bot_eq_zero] using hα.bot_lt)
  uniformity x γ hγ hγα := hr.uniformity hα.isSuccPrelimit x γ (hunif x γ hγ hγα)
  dominance x γ hγα := hr.dominance hα.isSuccPrelimit x hγα (hdom x γ hγα)

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Extension.Gate
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Gluing
-- import VaughtConjecture.Scheme.Row

/-!
# Gate recovery

Roadmap, Layer 3, 3.3 (the recovery statements, item 1: agreement below a cutoff in the ordinary
construction (R1)); the vocabulary of Layer 3 (private context, private cap, display, gate,
reference cells).

**Setting.**  Fix a cell scheme `D` with semantic rows `R`, and in it:

* a set `P` of **private cells** (in (R1), the cells visible through the embedding of the private
  context) and a set `Q` of **donor cells** (the cells visible through the embedding of the donor,
  the root followed by the new point); the cells in both are the cells of the root;
* a labelling `w`, the **display**: in (R1) a lawful labelling that is literally the private labels
  on `P` and the donor labels on `Q`; here only its values on `P` and `Q` are read, not its
  lawfulness and not its value at the gate;
* the **private cap** `C ∈ P`, a cell with `w C ≠ ⊥`;
* the **gate** `G`, a cell of the grade `N` of `C` whose scope contains that of `C`, above every
  donor cell.  The cells other than `G` with the graded index of `G` are its **twins**.

The row of the gate **reads** a donor cell `e` outside `P` in one of four ways (`GateReads`):

* `bot`: `w e = ⊥`, and the row of `G` is bottom at `e`;
* `botAnchor`: `w e = ⊥`, and the row of `G` at `e` is at most its value at a private cell
  labelled `⊥`;
* `ref`: `w e = vr_N(w z, i)` for a private cell `z`, the **anchor** of `e`, and some `i ≤ N`, and
  the row of `G` at `e` is `vr_N` of its value at `z`, with the same `i`; the reference cells of the
  roadmap are the anchors;
* `top`: `w C ≤ w e`, and the row of `G` at `e` is at least its value at a private cell labelled
  at least `w C`.

`IsGate` collects these data.  It says nothing about the twins.

**Gate recovery** (`IsGate.recover`).  Let `q` be a lawful labelling that is literally `w` on the
private cells and is bottom at every twin of the gate.  Then `w C ≤ q G`, and `q` agrees with the
display on every donor cell below the label `w C` of the private cap:
`min (q e) (w C) = min (w e) (w C)`.  Exactly, a donor label below `w C` is recovered
(`IsGate.eq_of_lt_cap`), and a donor label at least `w C`, the formal top in particular, comes back
only as a value at least `w C` (`IsGate.cap_le_of_cap_le`); when `w C = ⊤` every donor label is
recovered (`IsGate.eq_of_cap_eq_top`).

* **The lower bound on the gate comes from availability.**  Availability
  ([Kni26, Definition 2.5.4]) for the pair `C`, `G` gives a cell `u` with the graded index
  of `G` and `q C ≤ q u`.  When every twin is bottom and `q C = w C` is not, `u` is the gate: this
  is the **gate inequality** `w C ≤ q G` (`IsLawful.cap_le_gate`), and in particular the gate is
  not bottom (`IsGate.gate_ne_bot`).  Locality at the gate gives no lower bound: lowering the
  gate's value to any `x ≤ q G` self-visible at `N` keeps the locality at the gate
  (`IsLawful.locality_lower_gate`, by the cap rule `Label.TransformsTo.min_const`).
* **One witness.**  The locality at the gate gives one witness `(g, σ)` with `q G ≤ g N`, so
  `min (q d) (q G) = min (σ (R.row G d)) (q G)` for every cell `d` below the gate
  (`IsLawful.exists_gateWitness`).  The readings are decoded with this witness alone.  At an anchor
  `z` with `w z < q G`, the equation `q z = w z` determines `σ` at the row's value, which then lies
  below `q G ≤ g N`, so the fifth law of a witness at the threshold `N` carries the replacement
  `vr_N(·, i)` from `z` to `e`; at an anchor with `w z ≥ q G`, the same law, applied to a second
  replacement that undoes the first (`Label.exists_visibilityReplace_visibilityReplace`), keeps `σ`
  at least `q G` (`Label.IsWitness.min_apply_visibilityReplace`,
  `Label.IsWitness.le_apply_visibilityReplace_of_le`).  No composition of witnesses is used: the
  transitivity of [Kni26, Lemma 2.3.14] is not correct as stated
  (`Label.TransformsTo.not_transitive`).  No threshold other than the grade `N` of the gate is
  used, so the suppressor may be bottom above `N`: every cell below the gate has grade at most `N`.
  Neither the offset bound of [Kni26, Lemma 2.5.13], which is not correct as stated, nor any
  coding, legality, or completion is used.
* **Why agreement stops at `w C`.**  An anchor labelled `μ + k` with `k < N` (`μ` zero or a limit)
  and at most `w C` gives `μ + N = vr_N(μ + k, N) ≤ w C`, since `w C` is self-visible at `N`
  (`Label.visibilityReplace_le_of_le`).  So `w C` is at least the **actual cut**, the largest
  `μ + N` over the blocks of such anchors, and agreement holds below the actual cut.  Above `w C`
  nothing bounds the gate or the donor tops: a lawful labelling may realize a donor top as `w C`
  itself (`VaughtConjecture.Extension.GateExamples`).

**Gate recovery with the twin–gate coupling** (`IsGate.recover_of_twinsReadGate`).  The twin
hypothesis of `IsGate.recover` enters only through the gate inequality `w C ≤ q G`
(`IsGate.recover_of_cap_le_gate`).  The rows **couple the twins to the gate**
(`TwinsReadGate`) when every twin `t` of `G` reads `G` at least as it reads `C`:
`R.row t C ≤ R.row t G`.  Then every lawful labelling `q` has `q C ≤ q G`
(`cap_le_gate_of_twinsReadGate`): availability gives a cell `u` with the graded index of `G` and
`q C ≤ q u`, and if `u` is a twin, locality at `u` with its witness `(g, σ)` gives, at equal
grades, `q C = min (σ (R.row u C)) (g N) ≤ min (σ (R.row u G)) (g N) = min (q G) (q u) ≤ q G`.
The coupling is a condition on rows, so it holds for every lawful labelling of the rows at once,
and nothing is assumed about the values at the twins: a twin may carry any label, `⊤` included.
It is the weakest condition on the entries `R.row t C`, `R.row t G` under which every witness reads
`C` at most as `G`, since the identity is a witness (`Label.le_iff_forall_isWitness`).  It is not
necessary for the gate inequality: a twin whose own entry is `⊥` is `⊥` in every lawful labelling
and never serves availability.

**Findings.**

* *The recovery hypothesis is the bottom pattern of the whole graded index of the gate*: the gate
  is not bottom and its twins are bottom.  A literal private face and a non-bottom gate do not
  imply agreement from lawfulness alone when the gate has a twin: a twin labelled `⊤` serves
  availability against the cap, so the cap no longer bounds the gate from below, and the bottom
  pattern of the twins cannot be dropped (the counterexamples `GateExamples.twin_bottom_gate` and
  `GateExamples.twin_small_gate`).  The twin of those counterexamples reads the cap at `⊤` and the
  gate at `3`, so its rows do not couple it to the gate
  (`CoupledGateExamples.not_twinsReadGate_twin`); a condition on the rows that replaces the bottom
  pattern of the twins is the coupling above.  When the gate has no twins, the literal private face
  alone gives recovery (`IsGate.recover_of_unique`), and the gate is not bottom by the gate
  inequality.  When the gate's row is bottom at every twin, a non-bottom gate makes the twins
  bottom (`IsLawful.eq_bot_of_row_eq_bot`, `IsGate.recover_of_row_twin`).  The bottom-pattern
  clause of a model ([Kni26, Definition 3.2.1], clause 4(a)ii) realizes exactly this pattern once
  the display has it, since the grade `N` of the gate is at most the arity of the private context.
* *An anchor may be self-visible at `N`, may lie above the private cap, and `i = N` is allowed.*
  A self-visible anchor reads its own label.  If the anchor's label is at least `q G`, so is the
  donor label, and the reading still bounds `q e` below by `q G`.
* *The legality of a scheme carrying a gate is not addressed here.*  Such a scheme lives on the
  private points and the new point, and its plan contains the root with the new point and the
  whole set; accessibility of plans and completeness then put cells on a chain of faces between
  them, and the restriction to the last coatom of that chain is an exact pinned extension of a face
  of the private context over the root.  So the construction of a legal gated scheme contains
  completion problems of the kind of (R6).  With its twins labelled `⊥`, such a scheme need not
  exist: the universal gated extension hypothesis `StageType.HasGatedPinnedExtensions` fails at
  every stage (`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`).  With the coupling of
  the rows in place of the labels `⊥` of the twins, a legal scheme carrying a gate exists at the
  input of that refutation (`CoupledGateExamples.exists_coupledGatedExtension_comap_g₁`); the
  universal form `StageType.HasCoupledGatedPinnedExtensions` is false at every stage above `1`
  (`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`, at a private type with
  a proper anchor below the cap), and general (R1) is open.

**Readers** (`ReadsOnly`, `IsLawful.recover_of_readsOnly`).  A gate may have twins that are not
`⊥`.  The row of a cell `G` **reads only** a set `S` of cells (`ReadsOnly`) when it is `⊥` at
every other cell of the graded index of `G` outside `S`; the members of `S` that are gates in the
sense of `IsGate` are its **readers**, and a member `K` that the row of `G` reads at least as `G`
itself is a **ceiling** of `G`.  In a lawful labelling not `⊥` at `G`, every cell of the graded
index of `G` outside `S`, other than `G` itself, is `⊥` (`IsLawful.eq_bot_of_row_eq_bot`),
and a ceiling is at least `G`
(`IsLawful.le_of_row_self_le`); so **availability** (the second law of a lawful section: a cell of
the grade of `G` with scope inside that of `G` lies below some cell of the graded index of `G`)
puts the private cap below a member of `S` (`IsLawful.exists_mem_le_of_readsOnly`).  If every
member of `S` is a reader, gate recovery through that member gives agreement with the display on
every donor cell below the label of the cap, for every lawful labelling literally the display on
the private cells and not `⊥` at `G` (`IsLawful.recover_of_readsOnly`).  Availability may reach a
twin of `G`; it suffices that the twins it can reach are readers.  A reading through an anchor is
transported to every lawful labelling below the value of the reading cell
(`IsLawful.min_eq_visibilityReplace_of_row_eq`).

**One dominating cell reads one order** (`row_lt_of_le_dominant`).  If, in a labelling lawful
below the graded index `Y` of a cell `K`, `K` dominates every cell of graded index `Y`, the row of
`K` orders any two cells of the grade of `Y` with scopes inside that of `Y` as the labelling does.
A row of `G` that is `⊥` at every other cell of its graded index except one ceiling makes that
ceiling dominant in every labelling lawful below that graded index and not `⊥` at `G`
(`IsLawfulBelow.le_of_readsOnly_singleton`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.

## References

Witnesses and the transformation relation are [Kni26, Definition 2.3.9], visibility replacement is
[Kni26, Definition 2.2.3], and lawful sections, with locality and availability, are
[Kni26, Definition 2.5.4].
-/

universe u

namespace VaughtConjecture.Label

variable {N i : ℕ} {a b c v x : Label.{u}} {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}

/-! ### Scalar lemmas -/

/-- A minimum that lies strictly below its second argument is its first argument. -/
theorem left_eq_of_min_eq_of_lt (h : min a b = v) (hv : v < b) : a = v :=
  ((min_eq_iff.mp h).resolve_right fun h' ↦ hv.ne' h'.1).1

/-- A label that is not self-visible at `N` lies strictly below every label self-visible at `N`
above it. -/
theorem lt_of_not_isSelfVisible_of_le (hx : ¬ IsSelfVisible N x) (hc : IsSelfVisible N c)
    (h : x ≤ c) : x < c :=
  h.lt_of_ne fun hxc ↦ hx (hxc ▸ hc)

/-- Visibility replacement with a value `i < N` of a label that is not self-visible at `N` is not
self-visible at `N`. -/
theorem not_isSelfVisible_visibilityReplace (hx : ¬ IsSelfVisible N x) (hi : i < N) :
    ¬ IsSelfVisible N (visibilityReplace N i x) := by
  induction x using recBotCoeTop with
  | bot => exact absurd (isSelfVisible_bot N) hx
  | coe o =>
    rw [isSelfVisible_coe, not_le] at hx
    rw [visibilityReplace_coe, isSelfVisible_coe, Ordinal.visibilityReplace_mod, ite_eq_left hx,
      Nat.cast_le, not_le]
    exact hi
  | top => exact absurd (isSelfVisible_top N) hx

/-- Visibility replacement with a value `i < N` keeps a label that is not self-visible at `N`
strictly below every label self-visible at `N` above it. -/
theorem visibilityReplace_lt_of_not_isSelfVisible (hx : ¬ IsSelfVisible N x)
    (hc : IsSelfVisible N c) (h : x ≤ c) (hi : i < N) : visibilityReplace N i x < c :=
  lt_of_not_isSelfVisible_of_le (not_isSelfVisible_visibilityReplace hx hi) hc
    (visibilityReplace_le_of_le hi.le hc h)

/-- Visibility replacement with a value `i < N` keeps a label strictly below a label self-visible
at `N` strictly below it. -/
theorem visibilityReplace_lt_of_lt (hc : IsSelfVisible N c) (h : x < c) (hi : i < N) :
    visibilityReplace N i x < c := by
  by_cases hx : IsSelfVisible N x
  · rwa [hx.visibilityReplace_eq]
  · exact visibilityReplace_lt_of_not_isSelfVisible hx hc h.le hi

/-- Visibility replacement with a value `i ≤ N` keeps a label at least a label self-visible at
`N` below it. -/
theorem le_visibilityReplace_of_le (hc : IsSelfVisible N c) (h : c ≤ x) (hi : i ≤ N) :
    c ≤ visibilityReplace N i x := by
  by_contra hlt
  rw [not_le] at hlt
  rcases hi.lt_or_eq with hi | rfl
  · obtain ⟨j, hj, hx⟩ := exists_visibilityReplace_visibilityReplace hi x
    exact (visibilityReplace_lt_of_lt hc hlt hj).not_ge (hx.symm ▸ h)
  · exact (h.trans (le_visibilityReplace (by omega) x)).not_gt hlt

/-! ### One witness below a self-visible cap -/

/-- Past a cap `c` self-visible at `N` and at most `g N`, a shifter stays past it at every
replacement `vr_N(·, i)` with `i ≤ N`. -/
theorem IsWitness.le_apply_visibilityReplace_of_le (hw : IsWitness g σ) (hc : IsSelfVisible N c)
    (hcg : c ≤ g N) (hx : c ≤ σ x) (hi : i ≤ N) : c ≤ σ (visibilityReplace N i x) := by
  by_contra hlt
  rw [not_le] at hlt
  rcases hi.lt_or_eq with hi | rfl
  · -- The label is recovered by a second replacement, with which the shifter commutes.
    obtain ⟨j, hj, hx'⟩ := exists_visibilityReplace_visibilityReplace hi x
    have h := hw.visibilityReplace_comm _ N (hlt.le.trans hcg) j hj.le
    rw [hx'] at h
    exact (h ▸ visibilityReplace_lt_of_lt hc hlt hj).not_ge hx
  · exact (hx.trans (hw.monotone (le_visibilityReplace (by omega) x))).not_gt hlt

/-- **Capped commutation with visibility replacement.**  If a shifter agrees with the label `a`
at the source `x` up to a cap `c` self-visible at `N` and at most `g N`, then it agrees with
`vr_N(a, i)` at `vr_N(x, i)` up to `c`, for every `i ≤ N`. -/
theorem IsWitness.min_apply_visibilityReplace (hw : IsWitness g σ) (hc : IsSelfVisible N c)
    (hcg : c ≤ g N) (hx : min (σ x) c = min a c) (hi : i ≤ N) :
    min (σ (visibilityReplace N i x)) c = min (visibilityReplace N i a) c := by
  rcases lt_or_ge a c with hac | hca
  · -- Below the cap the shifter is determined, and the guard of the fifth law holds.
    have hσ : σ x = a := left_eq_of_min_eq_of_lt (hx.trans (min_eq_left hac.le)) hac
    rw [hw.visibilityReplace_comm x N (hσ ▸ hac.le.trans hcg) i hi, hσ]
  · have hσ : c ≤ σ x := min_eq_right_iff.mp (hx.trans (min_eq_right hca))
    rw [min_eq_right (hw.le_apply_visibilityReplace_of_le hc hcg hσ hi),
      min_eq_right (le_visibilityReplace_of_le hc hca hi)]

end VaughtConjecture.Label

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {G C : ι} {P Q : Set ι}
  {w q : ι → Label.{u}}

/-! ### Gates -/

/-- How the row of the gate `G` reads a cell `e` below it, relative to the display `w`, the
private cap `C`, and the private cells `P`. -/
inductive GateReads (R : D.Rows.{u}) (G C : ι) (P : Set ι) (w : ι → Label.{u})
    (e : D.below (D.gradedIndex G)) : Prop
  /-- A bottom label, read as bottom. -/
  | bot (hwe : w e = ⊥) (hrow : R.row G e = ⊥)
  /-- A bottom label, read at most as a private cell labelled bottom. -/
  | botAnchor (z : D.below (D.gradedIndex G)) (hz : z.1 ∈ P) (hwz : w z = ⊥) (hwe : w e = ⊥)
      (hrow : R.row G e ≤ R.row G z)
  /-- A label `vr_N(w z, i)` of the anchor `z`, read as `vr_N` of the reading of `z`. -/
  | ref (z : D.below (D.gradedIndex G)) (hz : z.1 ∈ P) (i : ℕ) (hi : i ≤ D.grade G)
      (hwe : w e = visibilityReplace (D.grade G) i (w z))
      (hrow : R.row G e = visibilityReplace (D.grade G) i (R.row G z))
  /-- A label at least that of the private cap, read at least as a private cell labelled at
  least that of the private cap. -/
  | top (z : D.below (D.gradedIndex G)) (hz : z.1 ∈ P) (hzC : w C ≤ w z) (heC : w C ≤ w e)
      (hrow : R.row G z ≤ R.row G e)

/-- **Gate data**: the private cap `C` is a private cell, not bottom in the display `w`, of the
grade of the gate `G` with scope inside that of `G`; every donor cell lies below the gate, and the
row of the gate reads every donor cell outside the private cells.  Nothing is said about the
twins of the gate. -/
structure IsGate (R : D.Rows.{u}) (G C : ι) (P Q : Set ι) (w : ι → Label.{u}) : Prop where
  /-- The private cap is a private cell. -/
  cap_mem : C ∈ P
  /-- The scope of the private cap lies in that of the gate. -/
  scope_cap_subset : D.scope C ⊆ D.scope G
  /-- The private cap has the grade of the gate. -/
  grade_cap : D.grade C = D.grade G
  /-- The private cap is not bottom in the display. -/
  cap_ne_bot : w C ≠ ⊥
  /-- Every donor cell lies below the gate. -/
  le_gate : ∀ e ∈ Q, D.gradedIndex e ≤ D.gradedIndex G
  /-- The row of the gate reads every donor cell outside the private cells. -/
  reads : ∀ e (he : e ∈ Q), e ∉ P → GateReads R G C P w ⟨e, le_gate e he⟩

/-- **The twins read the gate at least as the cap**: every twin `t` of `G` (a cell `t ≠ G` with
the graded index of `G`) reads `C` at most as it reads `G`, `R.row t C ≤ R.row t G`.  A condition
on the rows, not on any labelling. -/
def TwinsReadGate (R : D.Rows.{u}) (G C : ι) : Prop :=
  ∀ t (hC : C ∈ D.below (D.gradedIndex t)) (hG : G ∈ D.below (D.gradedIndex t)),
    D.gradedIndex t = D.gradedIndex G → t ≠ G → R.row t ⟨C, hC⟩ ≤ R.row t ⟨G, hG⟩

namespace IsLawful

/-- **One witness at the gate.**  The locality at a cell `G` has a witness `(g, σ)` with
`q G ≤ g N`, `N` the grade of `G`; below `G` it decodes the row of `G` up to `q G`. -/
theorem exists_gateWitness (hq : R.IsLawful q) (G : ι) :
    ∃ g σ, IsWitness g σ ∧ q G ≤ g (D.grade G) ∧
      ∀ d : D.below (D.gradedIndex G), min (q d) (q G) = min (σ (R.row G d)) (q G) := by
  obtain ⟨g, σ, hw, heq⟩ := hq.locality G
  have heq : ∀ d : D.below (D.gradedIndex G),
      min (q d) (q G) = min (σ (R.row G d)) (g (D.grade d)) := heq
  have hG : q G ≤ g (D.grade G) := by
    have h := heq ⟨G, D.mem_below_gradedIndex G⟩
    rw [min_self] at h
    exact h ▸ min_le_right _ _
  refine ⟨g, σ, hw, hG, fun d ↦ ?_⟩
  have hgd : q G ≤ g (D.grade d) := hG.trans (hw.antitone ((D.mem_below).mp d.2).2)
  calc min (q d) (q G) = min (min (q d) (q G)) (q G) := by rw [min_assoc, min_self]
    _ = min (min (σ (R.row G d)) (g (D.grade d))) (q G) := by rw [heq d]
    _ = min (σ (R.row G d)) (q G) := by rw [min_assoc, min_eq_right hgd]

/-- **The gate inequality.**  If the scope of `C` lies in that of `G`, their grades agree, and
every other cell with the graded index of `G` is bottom, then `q C ≤ q G`, by availability. -/
theorem cap_le_gate (hq : R.IsLawful q) (hCG : D.scope C ⊆ D.scope G)
    (hgr : D.grade C = D.grade G)
    (htwin : ∀ t, D.gradedIndex t = D.gradedIndex G → t ≠ G → q t = ⊥) : q C ≤ q G := by
  obtain ⟨u, hu, hle⟩ := hq.availability C G hCG hgr
  rcases eq_or_ne u G with rfl | huG
  · exact hle
  · exact (hle.trans_eq (htwin u hu huG)).trans bot_le

/-- **Locality at the gate gives no lower bound on the gate.**  Lowering the value of a lawful
labelling at `G` to any `x ≤ q G` self-visible at the grade of `G` keeps the locality at `G`, by the
cap rule.  So a lower bound on the gate comes from availability, and through it from the bottom
pattern of the cells with the graded index of `G`. -/
theorem locality_lower_gate [DecidableEq ι] (hq : R.IsLawful q) (G : ι) {x : Label.{u}}
    (hx : IsSelfVisible (D.grade G) x) (hxG : x ≤ q G) :
    TransformsTo (fun d : D.below (D.gradedIndex G) ↦ D.grade d) (R.row G)
      fun d ↦ min (Function.update q G x d) (Function.update q G x G) := by
  have h := (hq.locality G).min_const (fun d ↦ ((D.mem_below).mp d.2).2) hx
  convert h using 2 with d
  rw [Function.update_self]
  by_cases hd : d.1 = G
  · rw [hd, Function.update_self, min_self, min_self, min_eq_right hxG]
  · rw [Function.update_of_ne hd, min_assoc, min_eq_right hxG]

/-- A cell read as bottom by the row of a cell `G` that is not bottom is bottom. -/
theorem eq_bot_of_row_eq_bot (hq : R.IsLawful q) (hG : q G ≠ ⊥)
    {t : D.below (D.gradedIndex G)} (hrow : R.row G t = ⊥) : q t = ⊥ :=
  (min_eq_bot.mp ((hq.locality G).eq_bot hrow)).resolve_right hG

/-- From agreement up to the gate, the two outcomes of a reading. -/
private theorem eq_or_le_of_min_eq {e : ι} (hCG : w C ≤ q G)
    (h : min (q e) (q G) = min (w e) (q G)) :
    (q e = w e ∧ w e < w C) ∨ (w C ≤ q e ∧ w C ≤ w e) := by
  rcases lt_or_ge (w e) (w C) with hlt | hle
  · exact .inl ⟨left_eq_of_min_eq_of_lt (h.trans (min_eq_left (hlt.le.trans hCG)))
      (hlt.trans_le hCG), hlt⟩
  · exact .inr ⟨(le_min hle hCG).trans (h.symm ▸ min_le_left _ _), hle⟩

/-- **The outcome of a reading.**  Let `q` be lawful, literally `w` on the private cells, with
`w C ≤ q G` and `w C ≠ ⊥`.  A donor cell read by the gate's row either has its display label,
which lies below `w C`, or has a value at least `w C`, as does its display label. -/
theorem eq_or_le_of_gateReads (hq : R.IsLawful q) (hlit : ∀ x ∈ P, q x = w x) (hC : w C ≠ ⊥)
    (hCG : w C ≤ q G) {e : D.below (D.gradedIndex G)} (h : GateReads R G C P w e) :
    (q e = w e ∧ w e < w C) ∨ (w C ≤ q e ∧ w C ≤ w e) := by
  obtain ⟨g, σ, hw, hgN, heq⟩ := hq.exists_gateWitness G
  have hG : q G ≠ ⊥ := fun h ↦ hC (le_bot_iff.mp (h ▸ hCG))
  have hbot : w e = ⊥ → min (q e) (q G) = ⊥ → q e = w e ∧ w e < w C := fun hwe hm ↦
    ⟨(min_eq_bot.mp hm).resolve_right hG |>.trans hwe.symm, hwe ▸ bot_lt_iff_ne_bot.mpr hC⟩
  cases h with
  | bot hwe hrow =>
    exact .inl (hbot hwe (by rw [heq e, hrow, hw.map_bot, min_eq_left bot_le]))
  | botAnchor z hz hwz hwe hrow =>
    have hσz : σ (R.row G z) = ⊥ := by
      have hz' := heq z
      rw [hlit z hz, hwz, min_eq_left bot_le] at hz'
      exact (min_eq_bot.mp hz'.symm).resolve_right hG
    have hσe : σ (R.row G e) = ⊥ := le_bot_iff.mp (hσz ▸ hw.monotone hrow)
    exact .inl (hbot hwe (by rw [heq e, hσe, min_eq_left bot_le]))
  | ref z hz i hi hwe hrow =>
    have hz' : min (σ (R.row G z)) (q G) = min (w z) (q G) := by rw [← heq z, hlit z hz]
    have h' := hw.min_apply_visibilityReplace (hq.orderly G) hgN hz' hi
    rw [← hrow, ← hwe, ← heq e] at h'
    exact eq_or_le_of_min_eq hCG h'
  | top z hz hzC heC hrow =>
    refine .inr ⟨?_, heC⟩
    calc w C ≤ min (w z) (q G) := le_min hzC hCG
      _ = min (σ (R.row G z)) (q G) := by rw [← hlit z hz, heq z]
      _ ≤ min (σ (R.row G e)) (q G) := min_le_min_right _ (hw.monotone hrow)
      _ = min (q e) (q G) := (heq e).symm
      _ ≤ q e := min_le_left _ _

/-- A donor cell read by the gate's row with display label below `w C` has its display label. -/
theorem eq_of_gateReads_of_lt (hq : R.IsLawful q) (hlit : ∀ x ∈ P, q x = w x) (hC : w C ≠ ⊥)
    (hCG : w C ≤ q G) {e : D.below (D.gradedIndex G)} (h : GateReads R G C P w e)
    (hlt : w e < w C) : q e = w e :=
  (hq.eq_or_le_of_gateReads hlit hC hCG h).elim And.left fun h ↦ absurd h.2 hlt.not_ge

/-- A donor cell read by the gate's row with display label at least `w C` has a value at least
`w C`. -/
theorem cap_le_of_gateReads_of_le (hq : R.IsLawful q) (hlit : ∀ x ∈ P, q x = w x)
    (hC : w C ≠ ⊥) (hCG : w C ≤ q G) {e : D.below (D.gradedIndex G)}
    (h : GateReads R G C P w e) (hle : w C ≤ w e) : w C ≤ q e :=
  (hq.eq_or_le_of_gateReads hlit hC hCG h).elim (fun h ↦ absurd hle h.2.not_ge) And.left

/-- A donor cell read by the gate's row agrees with its display label below `w C`. -/
theorem min_eq_of_gateReads (hq : R.IsLawful q) (hlit : ∀ x ∈ P, q x = w x) (hC : w C ≠ ⊥)
    (hCG : w C ≤ q G) {e : D.below (D.gradedIndex G)} (h : GateReads R G C P w e) :
    min (q e) (w C) = min (w e) (w C) := by
  rcases hq.eq_or_le_of_gateReads hlit hC hCG h with ⟨h, -⟩ | ⟨h₁, h₂⟩
  · rw [h]
  · rw [min_eq_right h₁, min_eq_right h₂]

end IsLawful

/-- **The gate inequality from the twin–gate coupling.**  If the scope of `C` lies in that of
`G`, their grades agree, and the twins of `G` read `G` at least as `C` (`TwinsReadGate`), then
`q C ≤ q G` for every lawful labelling `q`.  Availability gives a cell `u` with the graded index
of `G` and `q C ≤ q u`; if `u` is a twin, locality at `u` reads `C` at most as `G` with one
witness, at equal grades.  Nothing is assumed about the values of `q` at the twins. -/
theorem cap_le_gate_of_twinsReadGate (hq : R.IsLawful q) (hCG : D.scope C ⊆ D.scope G)
    (hgr : D.grade C = D.grade G) (htw : R.TwinsReadGate G C) : q C ≤ q G := by
  obtain ⟨u, hu, hle⟩ := hq.availability C G hCG hgr
  rcases eq_or_ne u G with rfl | huG
  · exact hle
  have hC : C ∈ D.below (D.gradedIndex u) := by
    rw [CellScheme.mem_below, hu]; exact (D.gradedIndex_le_iff).mpr ⟨hCG, hgr.le⟩
  have hG : G ∈ D.below (D.gradedIndex u) := by rw [CellScheme.mem_below, hu]
  obtain ⟨g, σ, hw, heq⟩ := hq.locality u
  have hC' : min (q C) (q u) = min (σ (R.row u ⟨C, hC⟩)) (g (D.grade C)) := heq ⟨C, hC⟩
  have hG' : min (q G) (q u) = min (σ (R.row u ⟨G, hG⟩)) (g (D.grade G)) := heq ⟨G, hG⟩
  rw [min_eq_left hle] at hC'
  calc q C = min (σ (R.row u ⟨C, hC⟩)) (g (D.grade C)) := hC'
    _ ≤ min (σ (R.row u ⟨G, hG⟩)) (g (D.grade G)) := by
        rw [hgr]; exact min_le_min_right _ (hw.monotone (htw u hC hG hu huG))
    _ = min (q G) (q u) := hG'.symm
    _ ≤ q G := min_le_left _ _

/-- **Gate recovery from the gate inequality alone**: the twin hypothesis of `IsGate.recover`
enters only through `w C ≤ q G`.  A lawful labelling literally `w` on the private cells with
`w C ≤ q G` agrees with the display on every donor cell below `w C`. -/
theorem IsGate.recover_of_cap_le_gate (hgate : R.IsGate G C P Q w) (hq : R.IsLawful q)
    (hlit : ∀ x ∈ P, q x = w x) (hCG : w C ≤ q G) :
    ∀ e ∈ Q, min (q e) (w C) = min (w e) (w C) := by
  intro e he
  by_cases heP : e ∈ P
  · rw [hlit e heP]
  · exact hq.min_eq_of_gateReads hlit hgate.cap_ne_bot hCG (hgate.reads e he heP)

namespace IsGate

variable (hgate : R.IsGate G C P Q w) (hq : R.IsLawful q) (hlit : ∀ x ∈ P, q x = w x)
  (htwin : ∀ t, D.gradedIndex t = D.gradedIndex G → t ≠ G → q t = ⊥)
include hgate hq hlit htwin

/-- The gate inequality for gate data: `w C ≤ q G`. -/
theorem cap_le_gate : w C ≤ q G :=
  hlit C hgate.cap_mem ▸ hq.cap_le_gate hgate.scope_cap_subset hgate.grade_cap htwin

/-- The gate is not bottom. -/
theorem gate_ne_bot : q G ≠ ⊥ :=
  fun h ↦ hgate.cap_ne_bot (le_bot_iff.mp (h ▸ hgate.cap_le_gate hq hlit htwin))

/-- The outcome at every donor cell: its display label, which lies below `w C`, or a value at
least `w C`, as is its display label. -/
theorem eq_or_le (e : ι) (he : e ∈ Q) :
    (q e = w e ∧ w e < w C) ∨ (w C ≤ q e ∧ w C ≤ w e) := by
  by_cases heP : e ∈ P
  · rw [hlit e heP]
    exact (lt_or_ge (w e) (w C)).imp (⟨rfl, ·⟩) fun h ↦ ⟨h, h⟩
  · exact hq.eq_or_le_of_gateReads hlit hgate.cap_ne_bot (hgate.cap_le_gate hq hlit htwin)
      (hgate.reads e he heP)

/-- **Gate recovery.**  A lawful labelling `q` that is literally the display `w` on the private
cells and is bottom at every twin of the gate has `w C ≤ q G`, and agrees with the display on
every donor cell below the label `w C` of the private cap. -/
theorem recover : w C ≤ q G ∧ ∀ e ∈ Q, min (q e) (w C) = min (w e) (w C) :=
  ⟨hgate.cap_le_gate hq hlit htwin,
    hgate.recover_of_cap_le_gate hq hlit (hgate.cap_le_gate hq hlit htwin)⟩

/-- **Exact recovery below the private cap**: a donor cell with display label below `w C` has its
display label. -/
theorem eq_of_lt_cap {e : ι} (he : e ∈ Q) (hlt : w e < w C) : q e = w e :=
  (hgate.eq_or_le hq hlit htwin e he).elim And.left fun h ↦ absurd h.2 hlt.not_ge

/-- **Donor labels above the private cap** come back only as values at least `w C`. -/
theorem cap_le_of_cap_le {e : ι} (he : e ∈ Q) (hle : w C ≤ w e) : w C ≤ q e :=
  (hgate.eq_or_le hq hlit htwin e he).elim (fun h ↦ absurd hle h.2.not_ge) And.left

/-- **A private cap labelled `⊤`** recovers every donor label exactly, the formal top included. -/
theorem eq_of_cap_eq_top (hC : w C = ⊤) {e : ι} (he : e ∈ Q) : q e = w e := by
  rcases hgate.eq_or_le hq hlit htwin e he with ⟨h, -⟩ | ⟨h₁, h₂⟩
  · exact h
  · rw [hC, top_le_iff] at h₁ h₂
    rw [h₁, h₂]

end IsGate

/-- **Gate recovery for a gate without twins** (U): the literal private face alone suffices. -/
theorem IsGate.recover_of_unique (hgate : R.IsGate G C P Q w) (hq : R.IsLawful q)
    (hlit : ∀ x ∈ P, q x = w x) (huniq : ∀ t, D.gradedIndex t = D.gradedIndex G → t = G) :
    w C ≤ q G ∧ ∀ e ∈ Q, min (q e) (w C) = min (w e) (w C) :=
  hgate.recover hq hlit fun t ht htG ↦ absurd (huniq t ht) htG

/-- **Gate recovery for a gate whose row is bottom at its twins** (T): a literal private face and a
gate that is not bottom suffice. -/
theorem IsGate.recover_of_row_twin (hgate : R.IsGate G C P Q w) (hq : R.IsLawful q)
    (hlit : ∀ x ∈ P, q x = w x)
    (hrow : ∀ t (ht : D.gradedIndex t = D.gradedIndex G), t ≠ G → R.row G ⟨t, ht.le⟩ = ⊥)
    (hG : q G ≠ ⊥) : w C ≤ q G ∧ ∀ e ∈ Q, min (q e) (w C) = min (w e) (w C) :=
  hgate.recover hq hlit fun t ht htG ↦ hq.eq_bot_of_row_eq_bot hG (hrow t ht htG)

/-- **Gate recovery with the twin–gate coupling**: when the twins of the gate read the gate at
least as the cap (`TwinsReadGate`), a lawful labelling literally `w` on the private cells has
`w C ≤ q G` and agrees with the display on every donor cell below `w C`.  Nothing is assumed about
the values of `q` at the twins. -/
theorem IsGate.recover_of_twinsReadGate (hgate : R.IsGate G C P Q w) (hq : R.IsLawful q)
    (hlit : ∀ x ∈ P, q x = w x) (htw : R.TwinsReadGate G C) :
    w C ≤ q G ∧ ∀ e ∈ Q, min (q e) (w C) = min (w e) (w C) := by
  have hCG : w C ≤ q G := hlit C hgate.cap_mem ▸
    cap_le_gate_of_twinsReadGate hq hgate.scope_cap_subset hgate.grade_cap htw
  exact ⟨hCG, hgate.recover_of_cap_le_gate hq hlit hCG⟩

/-! ### Readers -/

section Readers

variable {K : ι} {S : Set ι}

/-- The row of `G` **reads only `S`** at its graded index: it is `⊥` at every other cell of the
graded index of `G` that is not in `S`. -/
def ReadsOnly (R : D.Rows.{u}) (G : ι) (S : Set ι) : Prop :=
  ∀ t (ht : D.gradedIndex t = D.gradedIndex G), t ≠ G → t ∉ S → R.row G ⟨t, ht.le⟩ = ⊥

/-- A cell `K` of the graded index of `G` that the row of `G` reads at least as `G` itself is at
least `G` in every labelling `q` satisfying the locality at `G`. -/
theorem le_of_row_self_le_of_locality
    (hl : TransformsTo (fun d : D.below (D.gradedIndex G) ↦ D.grade d) (R.row G)
      (fun d ↦ min (q d) (q G)))
    (hKG : D.gradedIndex K = D.gradedIndex G)
    (hrow : R.row G ⟨G, D.mem_below_gradedIndex G⟩ ≤ R.row G ⟨K, hKG.le⟩) : q G ≤ q K := by
  have h := hl.le_of_le (d := ⟨G, D.mem_below_gradedIndex G⟩) (d' := ⟨K, hKG.le⟩) hrow
    (congrArg Prod.snd hKG).le
  simp only [min_self] at h
  exact h.trans (min_le_left _ _)

namespace IsLawful

/-- A cell `K` of the graded index of `G` that the row of `G` reads at least as `G` itself is at
least `G` in every lawful labelling. -/
theorem le_of_row_self_le (hq : R.IsLawful q) (hKG : D.gradedIndex K = D.gradedIndex G)
    (hrow : R.row G ⟨G, D.mem_below_gradedIndex G⟩ ≤ R.row G ⟨K, hKG.le⟩) : q G ≤ q K :=
  le_of_row_self_le_of_locality (hq.locality G) hKG hrow

/-- **Availability reaches a member of `S`.**  Let the row of `G` read only `S` at its graded
index, and read some `K ∈ S` of that graded index at least as `G` itself.  In a lawful labelling
not `⊥` at `G`, every cell `C` with scope in that of `G` and of the grade of `G` lies below some
member of `S` of the graded index of `G`. -/
theorem exists_mem_le_of_readsOnly (hq : R.IsLawful q) (honly : R.ReadsOnly G S) (hK : K ∈ S)
    (hKG : D.gradedIndex K = D.gradedIndex G)
    (hrow : R.row G ⟨G, D.mem_below_gradedIndex G⟩ ≤ R.row G ⟨K, hKG.le⟩) (hG : q G ≠ ⊥)
    (hCG : D.scope C ⊆ D.scope G) (hgr : D.grade C = D.grade G) :
    ∃ u ∈ S, D.gradedIndex u = D.gradedIndex G ∧ q C ≤ q u := by
  obtain ⟨u, hu, hle⟩ := hq.availability C G hCG hgr
  by_cases huG : u = G
  · subst huG
    exact ⟨K, hK, hKG, hle.trans (hq.le_of_row_self_le hKG hrow)⟩
  by_cases huS : u ∈ S
  · exact ⟨u, huS, hu, hle⟩
  · have h0 : q u = ⊥ := hq.eq_bot_of_row_eq_bot (t := ⟨u, hu.le⟩) hG (honly u hu huG huS)
    exact ⟨K, hK, hKG, (hle.trans h0.le).trans bot_le⟩

/-- **Recovery through the readers.**  Let the row of `G` read only `S` at its graded index, and
read some `K ∈ S` of that graded index at least as `G` itself, and let every member of `S` be a
gate for the private cap `C`, the private cells `P`, the donor cells `Q`, and the display `w`.  A
lawful labelling `q`, literally `w` on `P` and not `⊥` at `G`, has a member `u` of `S` with
`w C ≤ q u`, and agrees with `w` on every donor cell below `w C`.  Nothing is assumed about the
values of `q` at the twins of `G`. -/
theorem recover_of_readsOnly (hq : R.IsLawful q) (honly : R.ReadsOnly G S)
    (hS : ∀ u ∈ S, R.IsGate u C P Q w) (hK : K ∈ S) (hKG : D.gradedIndex K = D.gradedIndex G)
    (hrow : R.row G ⟨G, D.mem_below_gradedIndex G⟩ ≤ R.row G ⟨K, hKG.le⟩)
    (hlit : ∀ x ∈ P, q x = w x) (hG : q G ≠ ⊥) :
    ∃ u ∈ S, w C ≤ q u ∧ ∀ e ∈ Q, min (q e) (w C) = min (w e) (w C) := by
  have hgK := hS K hK
  have hCG : D.scope C ⊆ D.scope G :=
    hgK.scope_cap_subset.trans (congrArg Prod.fst hKG).le
  have hgr : D.grade C = D.grade G := hgK.grade_cap.trans (congrArg Prod.snd hKG)
  obtain ⟨u, hu, -, hle⟩ := hq.exists_mem_le_of_readsOnly honly hK hKG hrow hG hCG hgr
  rw [hlit C hgK.cap_mem] at hle
  exact ⟨u, hu, hle, (hS u hu).recover_of_cap_le_gate hq hlit hle⟩

/-- **A reading through an anchor, transported.**  If the row of `K` reads `e` as `vr_N` of its
reading of `z`, `N` the grade of `K`, then every lawful labelling `q` labels `e` as `vr_N` of its
own label at `z`, up to its label at `K`: one witness at `K` commutes with the replacement below
`q K` (`Label.IsWitness.min_apply_visibilityReplace`). -/
theorem min_eq_visibilityReplace_of_row_eq (hq : R.IsLawful q) {z e : D.below (D.gradedIndex K)}
    {i : ℕ} (hi : i ≤ D.grade K)
    (hrow : R.row K e = visibilityReplace (D.grade K) i (R.row K z)) :
    min (q e) (q K) = min (visibilityReplace (D.grade K) i (q z)) (q K) := by
  obtain ⟨g, σ, hw, hgN, heq⟩ := hq.exists_gateWitness K
  have hz' : min (σ (R.row K z)) (q K) = min (q z) (q K) := (heq z).symm
  have h' := hw.min_apply_visibilityReplace (hq.orderly K) hgN hz' hi
  rwa [← hrow, ← heq e] at h'

end IsLawful

/-- **A dominating cell orders what it dominates.**  Let `r` be lawful below the graded index `Y`
of a cell `K` and let `K` dominate every cell of graded index `Y`.  If `r` orders two cells `A`,
`B` of the grade of `Y`, with scopes inside that of `Y`, strictly, `r B < r A`, then the row of
`K` orders them strictly the same way: availability puts `A` below a cell of graded index `Y`,
hence below `K`, and locality at `K`, at equal grades, reads `A` and `B` with one witness. -/
theorem row_lt_of_le_dominant {Y : Finset α × ℕ} (hKY : D.gradedIndex K = Y)
    {r : ι → Label.{u}} (hr : R.IsLawfulBelow Y (fun d ↦ r d))
    (hdom : ∀ t, D.gradedIndex t = Y → r t ≤ r K) {A B : ι} (hsA : D.scope A ⊆ Y.1)
    (hgA : D.grade A = Y.2) (hsB : D.scope B ⊆ Y.1) (hgB : D.grade B = Y.2) (hAB : r B < r A) :
    R.row K ⟨B, by rw [CellScheme.mem_below, hKY]; exact (D.gradedIndex_le_iff).mpr ⟨hsB, hgB.le⟩⟩
      < R.row K
        ⟨A, by rw [CellScheme.mem_below, hKY]; exact (D.gradedIndex_le_iff).mpr ⟨hsA, hgA.le⟩⟩ := by
  obtain ⟨-, hl, ha⟩ := isLawfulBelow_iff_forall.mp hr
  have hKmem : K ∈ D.below Y := by rw [CellScheme.mem_below, hKY]
  have hsK : D.scope K = Y.1 := congrArg Prod.fst hKY
  have hgK : D.grade K = Y.2 := congrArg Prod.snd hKY
  have hAK : r A ≤ r K := by
    obtain ⟨u, hu, hle⟩ := ha A K hKmem (hsK ▸ hsA) (hgK ▸ hgA)
    exact hle.trans (hdom u (hu.trans hKY))
  by_contra hnot
  rw [not_lt] at hnot
  have h := (hl K hKmem).le_of_le
    (d := ⟨A, by rw [CellScheme.mem_below, hKY]; exact (D.gradedIndex_le_iff).mpr ⟨hsA, hgA.le⟩⟩)
    (d' := ⟨B, by rw [CellScheme.mem_below, hKY]; exact (D.gradedIndex_le_iff).mpr ⟨hsB, hgB.le⟩⟩)
    hnot (by simp only; rw [hgA, hgB])
  simp only at h
  rw [min_eq_left hAK] at h
  exact absurd (h.trans (min_le_left _ _)) (not_le.mpr hAB)

/-- **A gate whose row reads only one ceiling makes it dominant.**  Let `r` be lawful below the
graded index `Y` of `G`, not `⊥` at `G`, and let the row of `G` be `⊥` at every cell of graded
index `Y` other than `G` and `K`, and read `K` at least as `G`.  Then `K` dominates every cell of
graded index `Y`. -/
theorem IsLawfulBelow.le_of_readsOnly_singleton {Y : Finset α × ℕ} (hGY : D.gradedIndex G = Y)
    (hKG : D.gradedIndex K = D.gradedIndex G) {r : ι → Label.{u}}
    (hr : R.IsLawfulBelow Y (fun d ↦ r d)) (honly : R.ReadsOnly G {K})
    (hrow : R.row G ⟨G, D.mem_below_gradedIndex G⟩ ≤ R.row G ⟨K, hKG.le⟩) (hG : r G ≠ ⊥) :
    ∀ t, D.gradedIndex t = Y → r t ≤ r K := by
  obtain ⟨-, hl, -⟩ := isLawfulBelow_iff_forall.mp hr
  have hGmem : G ∈ D.below Y := by rw [CellScheme.mem_below, hGY]
  have hGK : r G ≤ r K := le_of_row_self_le_of_locality (hl G hGmem) hKG hrow
  intro t ht
  by_cases htG : t = G
  · exact htG ▸ hGK
  by_cases htK : t = K
  · exact htK ▸ le_rfl
  have ht' : D.gradedIndex t = D.gradedIndex G := ht.trans hGY.symm
  have h0 := (hl G hGmem).eq_bot (d := ⟨t, ht'.le⟩) (honly t ht' htG htK)
  exact ((min_eq_bot.mp h0).resolve_right hG).le.trans bot_le

end Readers

end VaughtConjecture.CellScheme.Rows

namespace VaughtConjecture.CellScheme.Rows.IsLawful

open Finset Label

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {G C : ι} {P : Set ι}
  {w q : ι → Label.{u}}

/-- **A reading carries `⊥` from the anchors.**  Let `q` be lawful with `q G ≠ ⊥`, and let the
row of the gate `G` read a donor cell `e` whose display label is neither `⊥` nor at least that of
the cap `C`.  If `q` is `⊥` at every private cell `z` whose display label `w z` is sent to `w e` by
a visibility replacement `vr_N(·, i)`, `i ≤ N` (`N` the grade of `G`), then `q e = ⊥`: the one
witness at the gate commutes with the replacement below `q G`. -/
theorem eq_bot_of_gateReads (hq : R.IsLawful q) (hG : q G ≠ ⊥)
    {e : D.below (D.gradedIndex G)} (h : GateReads R G C P w e) (hwe : w e ≠ ⊥)
    (hCe : ¬ w C ≤ w e)
    (hz : ∀ z : D.below (D.gradedIndex G), z.1 ∈ P → ∀ i ≤ D.grade G,
      w e = visibilityReplace (D.grade G) i (w z) → q z = ⊥) : q e = ⊥ := by
  obtain ⟨g, σ, hw, hgN, heq⟩ := hq.exists_gateWitness G
  cases h with
  | bot hwe' _ => exact absurd hwe' hwe
  | botAnchor _ _ _ hwe' _ => exact absurd hwe' hwe
  | top _ _ _ heC _ => exact absurd heC hCe
  | ref z hzP i hi hwe' hrow =>
    have hz' : min (σ (R.row G z)) (q G) = min (q z) (q G) := (heq z).symm
    have h' := hw.min_apply_visibilityReplace (hq.orderly G) hgN hz' hi
    rw [← hrow, ← heq e, hz z hzP i hi hwe', visibilityReplace_bot, min_eq_left bot_le] at h'
    exact (min_eq_bot.mp h').resolve_right hG

/-- **A reading keeps `⊥` away from the donor cells.**  Let `q` be lawful with `q G ≠ ⊥`, and let
the row of the gate `G` read a donor cell `e` whose display label is not `⊥`.  If `q` is not `⊥`
at any private cell `z` that can serve the reading of `e` (as an anchor, `w e = vr_N(w z, i)` with
`i ≤ N`, or as a private cell labelled at least the cap `C` when `e` is), then `q e ≠ ⊥`. -/
theorem ne_bot_of_gateReads (hq : R.IsLawful q) (hG : q G ≠ ⊥)
    {e : D.below (D.gradedIndex G)} (h : GateReads R G C P w e) (hwe : w e ≠ ⊥)
    (hz : ∀ z : D.below (D.gradedIndex G), z.1 ∈ P →
      ((∃ i ≤ D.grade G, w e = visibilityReplace (D.grade G) i (w z)) ∨
        (w C ≤ w z ∧ w C ≤ w e)) → q z ≠ ⊥) : q e ≠ ⊥ := by
  obtain ⟨g, σ, hw, hgN, heq⟩ := hq.exists_gateWitness G
  have hmin : ∀ x : D.below (D.gradedIndex G), min (q x) (q G) ≠ ⊥ → q x ≠ ⊥ :=
    fun x hx hqx ↦ hx (by rw [hqx, min_eq_left bot_le])
  cases h with
  | bot hwe' _ => exact absurd hwe' hwe
  | botAnchor _ _ _ hwe' _ => exact absurd hwe' hwe
  | ref z hzP i hi hwe' hrow =>
    have hz' : min (σ (R.row G z)) (q G) = min (q z) (q G) := (heq z).symm
    have h' := hw.min_apply_visibilityReplace (hq.orderly G) hgN hz' hi
    rw [← hrow, ← heq e] at h'
    refine hmin e ?_
    rw [h']
    exact fun h0 ↦ (min_eq_bot.mp h0).elim
      (fun h1 ↦ hz z hzP (.inl ⟨i, hi, hwe'⟩) (visibilityReplace_eq_bot_iff.mp h1)) hG
  | top z hzP hzC heC hrow =>
    refine hmin e fun h0 ↦ ?_
    have hle : min (q z) (q G) ≤ min (q e) (q G) := by
      rw [heq z, heq e]; exact min_le_min_right _ (hw.monotone hrow)
    rw [h0, le_bot_iff] at hle
    exact (min_eq_bot.mp hle).elim (hz z hzP (.inr ⟨hzC, heC⟩)) hG


/-- **An anchor reading does not force the gate below a cap that the gate exceeds.**  Let `q` be
lawful, `c ≤ q G` a cap self-visible at the grade `N` of the gate `G`, and let the row of `G` read
a donor cell `e` as `vr_N` of its reading of an anchor `z`.  Then every labelling `q'` that agrees
with `q` capped at `c` at `z` and at `e` satisfies the reading at the gate value `c`:
`min (q' e) c = min (vr_N(q' z, i)) c`.  So in a lift at the cap `c` the anchor readings are
consistent with a gate lowered to `c`; whether the whole locality at the gate holds there is the
joint lawfulness of the lift, not addressed here. -/
theorem min_eq_visibilityReplace_of_min_eq (hq : R.IsLawful q)
    {z e : D.below (D.gradedIndex G)} {i : ℕ} (hi : i ≤ D.grade G)
    (hrow : R.row G e = visibilityReplace (D.grade G) i (R.row G z)) {c : Label.{u}}
    (hc : IsSelfVisible (D.grade G) c) (hcG : c ≤ q G) {q' : ι → Label.{u}}
    (hz : min (q' z) c = min (q z) c) (he : min (q' e) c = min (q e) c) :
    min (q' e) c = min (visibilityReplace (D.grade G) i (q' z)) c := by
  obtain ⟨g, σ, hw, hgN, heq⟩ := hq.exists_gateWitness G
  have hz' : min (σ (R.row G z)) (q G) = min (q z) (q G) := (heq z).symm
  have h' := hw.min_apply_visibilityReplace (hq.orderly G) hgN hz' hi
  rw [← hrow, ← heq e] at h'
  -- Cap the reading at `c ≤ q G`.
  have hcap : min (q e) c = min (visibilityReplace (D.grade G) i (q z)) c := by
    rw [← min_eq_right hcG, ← min_assoc, h', min_assoc]
  rw [he, hcap, ← visibilityReplace_min_of_isSelfVisible hi hc, ← hz,
    visibilityReplace_min_of_isSelfVisible hi hc]

end VaughtConjecture.CellScheme.Rows.IsLawful

end

-- VaughtConjecture.Extension.GatedExtension
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Basic
-- import VaughtConjecture.Extension.Gate
-- import VaughtConjecture.Stage.Legal

/-!
# Gated extensions

Roadmap, Layer 3, 3.2 (the ordinary construction (R1): one occurrence over the private tuple with
the display's bottom pattern) and the vocabulary of Layer 3 (private context, private cap, display,
gate); the stage-level form of the gate data of `VaughtConjecture.Extension.Gate`.

**Setting.**  A legal stage type `P` on `n` points (the type of the private context), a face
`f : Fin m ↪ Fin n` of `P` (the root), and a stage type `d` on `m + 1` points (the donor, the root
followed by a new point).  The scheme to be realized lives on `n + 1` points, the new point being
the last; its **private face** is taken along `Fin.castSuccEmb` and its **donor face** along
`extendByLast f`, the face `f` followed by the new point.  The **new cells** of the donor are its
cells whose scope contains its last point.

* A **gated extension** of `P` over `f` with donor `d` (`StageType.GatedExtension P f d`) is a
  legal stage type, the **display**, on `n + 1` points whose two faces are literally `P` and `d`
  (the display of the roadmap is the labelling of the constructed scheme; here it is that scheme
  with that labelling, as a stage type),
  together with two cells: the **gate**, of graded index `(univ, n)` (full scope, grade the private
  arity `n`), and the **cap**, of graded index `(univ.map Fin.castSuccEmb, n)` (the private cap,
  full scope on the private points).  The other cells of graded index `(univ, n)`, the **twins** of
  the gate, are labelled `⊥` in the display, and the row of the gate reads every new donor cell as
  in `CellScheme.Rows.IsGate`, the private cells being those visible through `Fin.castSuccEmb` and
  the donor cells those visible through `extendByLast f`.  The display labels the gate at least as
  the cap, so not `⊥` (`GatedExtension.cap_le_gate`, `GatedExtension.label_gate_ne_bot`): the
  display has the bottom pattern that gate recovery reads.
* The donor is **anchored** in `P` below a cell `C` (`StageType.IsAnchored P C d`) when every
  new donor cell whose label is neither `⊥` nor at least `P.label C` is labelled
  `vr_n(P.label z, i)` (`Label.visibilityReplace n i`) for some cell `z` of `P` (its **anchor**)
  and some `i ≤ n`.  The anchor may be self-visible at `n`, and `i = n` is allowed; an anchor whose
  label is not self-visible at `n` (`¬ Label.IsSelfVisible n (P.label z)`) is a **proper anchor**.
  When `C` has grade `n`, as in `HasGatedPinnedExtensions`, its label is self-visible at `n`, so
  the anchor of a donor label below `P.label C` is itself labelled below `P.label C`
  (`Label.le_visibilityReplace_of_le`).  This is exactly what the readings of the gate force: a
  gated extension whose cap carries the label of `C` has an anchored donor
  (`GatedExtension.isAnchored`).
* The **gated pinned extension property** at stage `α` (`StageType.HasGatedPinnedExtensions α`)
  asks for a gated extension, with cap labelled as a given non-bottom cell `C` of graded index
  `(univ, n)` of `P`, for every legal `P`, every face `f` of `P` with restriction `p`, and every
  legal one-point coface `d` of `p` anchored in `P` below `C`, when `m + 1 < n`.

`HasGatedPinnedExtensions` is a universal hypothesis, in the pattern of
`StageType.HasCoatomExtensions`, and it is **false at every stage**
(`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`, in
`VaughtConjecture.Extension.GatedExtensionCounterexample`).  The legal private type
`GatedExtensionCounterexample.P α` on two points, with two cells of full scope and full grade
ordered oppositely by two lawful labellings in the cap ball of its labelling at `2`, has no gated
extension, whatever the face and the donor (`GatedExtensionCounterexample.isEmpty_gatedExtension`):
in every legal one-point extension of it, every cell of graded index `(univ, 2)` has a twin not
labelled `⊥` (`GatedExtensionCounterexample.exists_twin_label_ne_bot`).  The capped lifts that
bountifulness asks for keep the twins at `⊥`, so availability makes the gate dominate both cells,
and the one witness of the gate cannot read both orders.  The definition is kept to state that
refutation.  The structure `GatedExtension` is inhabited, for a private type with a unique cell of
full scope and full grade (`StageType.GatedExtension.instance_two_zero`), and the statements about
a given gated extension, here and in `VaughtConjecture.Realization.GateRecovery`, stand.

**The coupled gate.**  A **coupled gated extension** (`StageType.CoupledGatedExtension`) has the
same data with the clause on the twins replaced by a condition on the rows of the display: every
twin `t` of the gate `G` reads `G` at least as it reads the cap `C`, `row t C ≤ row t G`
(`CellScheme.Rows.TwinsReadGate`).  Then the gate is at least the cap in every lawful labelling of
the rows of the display (`CoupledGatedExtension.cap_le_gate`), by availability and locality alone,
so the display does not label the gate `⊥` (`CoupledGatedExtension.label_gate_ne_bot`), and the
readings of the gate still force anchoring (`CoupledGatedExtension.isAnchored`).  The **coupled
gated pinned extension property** (`StageType.HasCoupledGatedPinnedExtensions α`) asks for a coupled
gated extension for the same inputs.  It is a named hypothesis, and it is **false at every stage
above `1`** (`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`): at a
private type with a proper anchor below the cap, the readings of the gate carry a lawful private
labelling that drops the anchor and keeps the cap to a labelling of the donor face that the donor's
rows forbid (`StageType.CoupledGatedExtension.carriesBottoms`).  The definition is kept to state
that refutation; no theorem is stated under it, and the instances cited next state its body at fixed
inputs.  It holds at the input that refutes the gated pinned extension property: over the empty
root, with the donor `P α|{0}` and the cap `3`, the private type `GatedExtensionCounterexample.P α`
has a coupled gated extension
(`CoupledGateExamples.exists_coupledGatedExtension_comap_g₁`), whose gate has a twin not labelled
`⊥` (`CoupledGateExamples.exists_coupledGatedExtension`; the display labels it `⊤`).  Every legal
one-point extension of `P α` has such a twin
(`GatedExtensionCounterexample.exists_twin_label_ne_bot`).  It also holds at `P α` with the donor
labelled `⊤` (`CoupledGateInstance.coupledGatedPinnedExtension_donor`).  **Cap lowering**, stated in
the docstring of `StageType.HasCoupledGatedPinnedExtensions`, is a requirement of the construction
at the lifts from faces containing the new point; the refutation does not use it.

**Readings in the own block.**  The row of a cell `C` **reads a label `l` in its own block**
(`StageType.ReadsInOwnBlock`) when it reads some cell below `C` labelled `l` in the block of its
reading of `C` itself; a lawful labelling that keeps `C` keeps such a cell
(`StageType.ReadsInOwnBlock.exists_ne_bot`).  The anchoring and the bottom transport condition are
also stated at a grade `k` (`StageType.IsAnchoredAt`, `StageType.CarriesBottomsAt`; at `k = n`
they are `IsAnchored` and `CarriesBottoms`), and the condition at `k` holds at a cap of graded
index `(univ, k)` that reads an anchor of every donor label below it in its own block
(`StageType.carriesBottomsAt_of_readsInOwnBlock`; at the arity,
`StageType.carriesBottoms_of_row_mem_block`).  This serves only anchors in one block: two labels
read in the own block, strictly below the label of `C` and not self-visible at its grade, are
visibility replacements of each other (`StageType.eq_visibilityReplace_of_readsInOwnBlock`).

**Several gates.**  A **per-block coupled gated extension**
(`StageType.PerBlockCoupledGatedExtension P f d k`) has `k` gates, each with its own cap, a private
cell of a given graded index, its own twin–gate coupling, and the readings of the donor cells whose
labels lie in a given set; cap and gate of each pair have equal grades, as the clauses of
`CellScheme.Rows.IsGate` ask.  A coupled gated extension is one with one gate, whose cap has graded
index `(univ, n)` and reads every label (`StageType.CoupledGatedExtension.toPerBlock`).  It is the
display of the per-block design of `VaughtConjecture.Realization.PerBlockCarrying`.  Beside
`StageType.CarriesBottoms` lie the condition at a grade `k` (`StageType.CarriesBottomsAt`) and the
per-block condition (`StageType.CarriesBottomsPerBlock`), which every per-block coupled gated
extension forces (`StageType.PerBlockCoupledGatedExtension.carriesBottomsPerBlock`); for one cap of
graded index `(univ, k)` reading every label the per-block condition is the condition at `k`
(`StageType.carriesBottomsPerBlock_one_iff_at`), and at `k = n` it is `CarriesBottoms`
(`StageType.carriesBottomsPerBlock_one_iff`), through which
`StageType.CoupledGatedExtension.carriesBottoms` is derived.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n m : ℕ}

/-- A **gated extension** of a stage type `P` on `n` points over the face `f`, with donor
`d` on `m + 1` points: a legal **display** on `n + 1` points whose faces along `Fin.castSuccEmb`
and `extendByLast f` are literally `P` and `d`, with a **gate** of graded index `(univ, n)` whose
twins are labelled `⊥` and whose row reads the new donor cells against the **cap**, of graded index
`(univ.map Fin.castSuccEmb, n)`. -/
structure GatedExtension (P : StageType.{u} α n) (f : Fin m ↪ Fin n)
    (d : StageType.{u} α (m + 1)) where
  /-- The display. -/
  display : StageType.{u} α (n + 1)
  /-- The display is legal. -/
  isLegal : display.IsLegal
  /-- The private face of the display is literally `P`. -/
  restrictFace_castSuccEmb : restrictFace Fin.castSuccEmb display = some P
  /-- The donor face of the display is literally `d`. -/
  restrictFace_extendByLast : restrictFace (extendByLast f) display = some d
  /-- The gate. -/
  gate : Fin display.card
  /-- The cap, the private cap seen in the display. -/
  cap : Fin display.card
  /-- The gate has full scope and grade `n`. -/
  gradedIndex_gate : display.toCellScheme.gradedIndex gate = (univ, n)
  /-- The cap has full scope on the private points and grade `n`. -/
  gradedIndex_cap : display.toCellScheme.gradedIndex cap = (univ.map Fin.castSuccEmb, n)
  /-- The twins of the gate are labelled `⊥` in the display. -/
  label_twin : ∀ t, display.toCellScheme.gradedIndex t = (univ, n) → t ≠ gate →
    display.label t = ⊥
  /-- The gate data: the row of the gate reads every new donor cell. -/
  isGate : display.rows.IsGate gate cap (display.toCellScheme.visible (Set.range Fin.castSuccEmb))
    (display.toCellScheme.visible (Set.range (extendByLast f))) display.label

/-- The donor `d` is **anchored** in `P` below the cell `C`: every new donor cell whose label is
neither `⊥` nor at least that of `C` is labelled `vr_n(P.label z, i)` for an anchor `z` of `P`
and some `i ≤ n`. -/
def IsAnchored (P : StageType.{u} α n) (C : Fin P.card) (d : StageType.{u} α (m + 1)) : Prop :=
  ∀ j : Fin d.card, Fin.last m ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ → d.label j < P.label C →
    ∃ z : Fin P.card, ∃ i ≤ n, d.label j = visibilityReplace n i (P.label z)

/-- **Donors without proper new labels are anchored**: if every new cell of the donor `d` (a cell
whose scope contains the new point) is labelled `⊥` or `⊤`, then `d` is anchored in every `P` below
every cell `C`; no anchor is needed. -/
theorem isAnchored_of_forall_label_eq_bot_or_top
    (P : StageType.{u} α n) (C : Fin P.card) {d : StageType.{u} α (m + 1)}
    (hd : ∀ j, Fin.last m ∈ d.toCellScheme.scope j → d.label j = ⊥ ∨ d.label j = ⊤) :
    IsAnchored P C d := by
  intro j hj hbot hlt
  rcases hd j hj with h | h
  · exact absurd h hbot
  · exact absurd (h ▸ hlt) not_top_lt

variable (α) in
/-- The **gated pinned extension property** at stage `α`: for every legal `P` on `n` points, every
face `f` of `P` with restriction `p`, every legal one-point coface `d` of `p`, and every cell `C` of
`P` of graded index `(univ, n)` not labelled `⊥` below which `d` is anchored, if `m + 1 < n` there
is a gated extension of `P` over `f` with donor `d` whose cap carries the label of `C`.

This universal hypothesis is false at every stage
(`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`): it fails at `n = 2` over the empty
root with a donor whose new cell is labelled `⊥`, for a private type with two cells of full scope
and full grade ordered oppositely by two lawful labellings in the cap ball of its labelling at `2`
(`GatedExtensionCounterexample.P α`); the labels `⊥` of the twins of the gate are incompatible
with the bountifulness of the display. -/
def HasGatedPinnedExtensions : Prop :=
  ∀ {n m : ℕ} (P : StageType.{u} α n) (f : Fin m ↪ Fin n) (p : StageType.{u} α m)
    (d : StageType.{u} α (m + 1)) (C : Fin P.card),
    P.IsLegal → restrictFace f P = some p → d.IsLegal → restrictFace Fin.castSuccEmb d = some p →
    P.toCellScheme.gradedIndex C = (univ, n) → P.label C ≠ ⊥ → m + 1 < n → IsAnchored P C d →
    ∃ E : GatedExtension P f d, E.display.label E.cap = P.label C

namespace GatedExtension

variable {P : StageType.{u} α n} {f : Fin m ↪ Fin n} {d : StageType.{u} α (m + 1)}
  (E : GatedExtension P f d)

/-- The gate has grade `n`. -/
theorem grade_gate : E.display.toCellScheme.grade E.gate = n :=
  congrArg Prod.snd E.gradedIndex_gate

/-- The display labels the gate at least as the cap: the gate inequality for the display. -/
theorem cap_le_gate : E.display.label E.cap ≤ E.display.label E.gate :=
  E.isGate.cap_le_gate E.display.isLawful (fun _ _ ↦ rfl) fun t ht htG ↦
    E.label_twin t (ht.trans E.gradedIndex_gate) htG

/-- The display does not label the gate `⊥`. -/
theorem label_gate_ne_bot : E.display.label E.gate ≠ ⊥ :=
  E.isGate.gate_ne_bot E.display.isLawful (fun _ _ ↦ rfl) fun t ht htG ↦
    E.label_twin t (ht.trans E.gradedIndex_gate) htG

end GatedExtension

/-- A **coupled gated extension** of a stage type `P` on `n` points over the face `f`, with donor
`d` on `m + 1` points: a gated extension (`GatedExtension`) in which the twins of the gate are not
required to be labelled `⊥`; instead the rows of the display couple them to the gate: every twin
reads the gate at least as it reads the cap (`CellScheme.Rows.TwinsReadGate`). -/
structure CoupledGatedExtension (P : StageType.{u} α n) (f : Fin m ↪ Fin n)
    (d : StageType.{u} α (m + 1)) where
  /-- The display. -/
  display : StageType.{u} α (n + 1)
  /-- The display is legal. -/
  isLegal : display.IsLegal
  /-- The private face of the display is literally `P`. -/
  restrictFace_castSuccEmb : restrictFace Fin.castSuccEmb display = some P
  /-- The donor face of the display is literally `d`. -/
  restrictFace_extendByLast : restrictFace (extendByLast f) display = some d
  /-- The gate. -/
  gate : Fin display.card
  /-- The cap, the private cap seen in the display. -/
  cap : Fin display.card
  /-- The gate has full scope and grade `n`. -/
  gradedIndex_gate : display.toCellScheme.gradedIndex gate = (univ, n)
  /-- The cap has full scope on the private points and grade `n`. -/
  gradedIndex_cap : display.toCellScheme.gradedIndex cap = (univ.map Fin.castSuccEmb, n)
  /-- The twins of the gate read the gate at least as the cap. -/
  twinsReadGate : display.rows.TwinsReadGate gate cap
  /-- The gate data: the row of the gate reads every new donor cell. -/
  isGate : display.rows.IsGate gate cap (display.toCellScheme.visible (Set.range Fin.castSuccEmb))
    (display.toCellScheme.visible (Set.range (extendByLast f))) display.label

variable (α) in
/-- The **coupled gated pinned extension property** at stage `α`: the gated pinned extension
property (`HasGatedPinnedExtensions`) with coupled gated extensions in place of gated extensions.
For every legal `P` on `n` points, every face `f` of `P` with restriction `p`, every legal
one-point coface `d` of `p`, and every cell `C` of `P` of graded index `(univ, n)` not labelled
`⊥` below which `d` is anchored, if `m + 1 < n` there is a coupled gated extension of `P` over `f`
with donor `d` whose cap carries the label of `C`.

This is a **named hypothesis, and it is false at every stage above `1`**
(`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`, at a private type with a
proper anchor below the cap; `StageType.CoupledGatedExtension.carriesBottoms`).  It holds at the
input at which `HasGatedPinnedExtensions` is refuted, the private type
`GatedExtensionCounterexample.P α` over the empty root with the donor `P α|{0}` and the cap `3`
(`CoupledGateExamples.exists_coupledGatedExtension_comap_g₁`).  **Cap lowering (CL)**, below, is a
requirement of the construction that the refutation does not use.  In every lawful labelling of the
display the gate dominates the cap, so a lift from a coatom `(F ∪ {y}, n)` (`F` a face of `n - 1`
private points containing the root, `y` the new point) whose prescriptions at a donor cell and at
its anchor force the gate below a label `v` also forces the private cap below `v`.  The statement to
be decided is: for the private type `P`, a face `F` of `n - 1` points, a cap `c` self-visible at
`n`, a labelling `p` lawful below `(F, n - 1)` in the cap ball of the labelling of `P` at `c`, and a
label `v ≥ c` self-visible at `n`, some lawful labelling of `P` extends `p`, lies in that cap ball,
and is at most `v` at `C`.  (CL) is the uniform form of that requirement, over every `p` and every
`v ≥ c`; it is a strengthening, not shown necessary for the property and not shown sufficient for
it.  A failure of (CL) refutes the coupled design only at a pair `(p, v)` that a forcing
prescription from an anchored legal donor actually realizes.  The case of a donor labelled `⊤` on
`P α`, which exercises it, is compiled (`CoupledGateInstance.coupledGatedPinnedExtension_donor`). -/
def HasCoupledGatedPinnedExtensions : Prop :=
  ∀ {n m : ℕ} (P : StageType.{u} α n) (f : Fin m ↪ Fin n) (p : StageType.{u} α m)
    (d : StageType.{u} α (m + 1)) (C : Fin P.card),
    P.IsLegal → restrictFace f P = some p → d.IsLegal → restrictFace Fin.castSuccEmb d = some p →
    P.toCellScheme.gradedIndex C = (univ, n) → P.label C ≠ ⊥ → m + 1 < n → IsAnchored P C d →
    ∃ E : CoupledGatedExtension P f d, E.display.label E.cap = P.label C

namespace CoupledGatedExtension

variable {P : StageType.{u} α n} {f : Fin m ↪ Fin n} {d : StageType.{u} α (m + 1)}
  (E : CoupledGatedExtension P f d)

/-- The gate has grade `n`. -/
theorem grade_gate : E.display.toCellScheme.grade E.gate = n :=
  congrArg Prod.snd E.gradedIndex_gate

/-- **The gate inequality for every lawful labelling of the rows of the display**, the display's
own labelling, the lifts that bountifulness asks for, and the realized types alike. -/
theorem cap_le_gate {q : Fin E.display.card → Label.{u}}
    (hq : E.display.rows.IsLawful q) : q E.cap ≤ q E.gate :=
  CellScheme.Rows.cap_le_gate_of_twinsReadGate hq E.isGate.scope_cap_subset E.isGate.grade_cap
    E.twinsReadGate

/-- The display labels the gate at least as the cap, so not `⊥`. -/
theorem label_gate_ne_bot : E.display.label E.gate ≠ ⊥ := fun h ↦
  E.isGate.cap_ne_bot (le_bot_iff.mp (h ▸ E.cap_le_gate E.display.isLawful))

end CoupledGatedExtension

/-- A **per-block coupled gated extension** of `P` on `n` points over the face `f`, with donor `d`
on `m + 1` points and `k` gates: a legal display on `n + 1` points whose two faces are literally
`P` and `d`, with, for each `t : Fin k`, a gate `gate t` and a cap `cap t`, a private cell of
graded index `capIndex t` in `P`; the twins of each gate read it at least as its cap
(`CellScheme.Rows.TwinsReadGate`), and the row of each gate reads, against its cap, the donor cells
whose labels lie in `readLabels t` (`CellScheme.Rows.IsGate`, whose clauses ask that cap and gate
have equal grades and nested scopes).  A coupled gated extension is the case of one gate, with the
gate and cap of graded index `(univ, n)` (`CoupledGatedExtension.gradedIndex_gate`) and every label
read (`CoupledGatedExtension.toPerBlock`).  Only the clauses that the per-block bottom transport
condition uses are stated
(`PerBlockCoupledGatedExtension.carriesBottomsPerBlock`); no universal extension property for it
is stated. -/
structure PerBlockCoupledGatedExtension (P : StageType.{u} α n) (f : Fin m ↪ Fin n)
    (d : StageType.{u} α (m + 1)) (k : ℕ) where
  /-- The display. -/
  display : StageType.{u} α (n + 1)
  /-- The display is legal. -/
  isLegal : display.IsLegal
  /-- The private face of the display is literally `P`. -/
  restrictFace_castSuccEmb : restrictFace Fin.castSuccEmb display = some P
  /-- The donor face of the display is literally `d`. -/
  restrictFace_extendByLast : restrictFace (extendByLast f) display = some d
  /-- The gates. -/
  gate : Fin k → Fin display.card
  /-- The caps, private cells of the display. -/
  cap : Fin k → Fin display.card
  /-- The graded index of each cap in the private type. -/
  capIndex : Fin k → Finset (Fin n) × ℕ
  /-- Each cap has the graded index `capIndex t` of the private type, on the private points. -/
  gradedIndex_cap : ∀ t, display.toCellScheme.gradedIndex (cap t) =
    ((capIndex t).1.map Fin.castSuccEmb, (capIndex t).2)
  /-- The labels of the donor cells that each gate reads. -/
  readLabels : Fin k → Set Label.{u}
  /-- The twins of each gate read the gate at least as its cap. -/
  twinsReadGate : ∀ t, display.rows.TwinsReadGate (gate t) (cap t)
  /-- The gate data: the row of each gate reads every donor cell whose label it reads. -/
  isGate : ∀ t, display.rows.IsGate (gate t) (cap t)
    (display.toCellScheme.visible (Set.range Fin.castSuccEmb))
    {e | e ∈ display.toCellScheme.visible (Set.range (extendByLast f)) ∧
      display.label e ∈ readLabels t} display.label

/-- **A coupled gated extension is a per-block one with one gate**: its gate and its cap, of graded
index `(univ, n)`, with every donor label read. -/
def CoupledGatedExtension.toPerBlock {P : StageType.{u} α n} {f : Fin m ↪ Fin n}
    {d : StageType.{u} α (m + 1)} (E : CoupledGatedExtension P f d) :
    PerBlockCoupledGatedExtension P f d 1 where
  display := E.display
  isLegal := E.isLegal
  restrictFace_castSuccEmb := E.restrictFace_castSuccEmb
  restrictFace_extendByLast := E.restrictFace_extendByLast
  gate _ := E.gate
  cap _ := E.cap
  capIndex _ := (univ, n)
  gradedIndex_cap _ := E.gradedIndex_cap
  readLabels _ := Set.univ
  twinsReadGate _ := E.twinsReadGate
  isGate _ := by simpa only [Set.mem_univ, and_true, Set.ofPred_mem_eq] using E.isGate

/-- **The readings of a gate force anchoring**, for a display `Q` with literal faces `P` and `d`:
if the row of a cell `G` of grade `n` reads every new donor cell against a cap `C'` labelled as the
cell `C` of `P`, the donor is anchored in `P` below `C`. -/
theorem isAnchored_of_isGate {P : StageType.{u} α n} {f : Fin m ↪ Fin n}
    {d : StageType.{u} α (m + 1)} {Q : StageType.{u} α (n + 1)} {G C' : Fin Q.card}
    (hP : restrictFace Fin.castSuccEmb Q = some P) (hd : restrictFace (extendByLast f) Q = some d)
    (hG : Q.toCellScheme.grade G = n)
    (hgate : Q.rows.IsGate G C' (Q.toCellScheme.visible (Set.range Fin.castSuccEmb))
      (Q.toCellScheme.visible (Set.range (extendByLast f))) Q.label)
    {C : Fin P.card} (hC : Q.label C' = P.label C) : IsAnchored P C d := by
  obtain ⟨hfP, rfl⟩ := (restrictFace_eq_some_iff _ _).mp hP
  obtain ⟨hfd, rfl⟩ := (restrictFace_eq_some_iff _ _).mp hd
  intro j hj hne hlt
  set e := Q.cellMap (extendByLast f) j
  have heQ : e ∈ Q.toCellScheme.visible (Set.range (extendByLast f)) :=
    Scheme.mem_visibleCells.mp (Q.cellMap_mem _ j)
  have heP : e ∉ Q.toCellScheme.visible (Set.range Fin.castSuccEmb) := fun h ↦ by
    -- The scope of a cell of the donor face is the preimage of the scope of its cell
    -- (`Scheme.comap_scope`, by definition).
    have hj' : Fin.last m ∈ (Q.toCellScheme.scope e).preimage (extendByLast f)
        (extendByLast f).injective.injOn := hj
    have hlast : Fin.last n ∈ Q.toCellScheme.scope e := by
      simpa using mem_preimage.mp hj'
    obtain ⟨i, hi⟩ := h hlast
    exact (Fin.castSucc_lt_last i).ne hi
  have hlt' : Q.label e < Q.label C' := hC ▸ hlt
  cases hgate.reads e heQ heP with
  | bot hwe _ => exact absurd hwe hne
  | botAnchor _ _ _ hwe _ => exact absurd hwe hne
  | top _ _ _ heC _ => exact absurd heC hlt'.not_ge
  | ref z hz i hi hwe _ =>
    have hz' : z.1 ∈ Set.range (Q.cellMap Fin.castSuccEmb) := by
      rw [Scheme.range_cellMap, mem_coe, Scheme.mem_visibleCells]
      exact hz
    obtain ⟨z', hz'⟩ := hz'
    refine ⟨z', i, hG ▸ hi, ?_⟩
    -- The labels of the faces `d` and `P` are the labels of their cells (`comap_label`).
    change Q.label e = visibilityReplace n i (Q.label (Q.cellMap Fin.castSuccEmb z'))
    rw [hz']
    rw [hG] at hwe
    exact hwe

/-- **A gated extension has an anchored donor**: the donor of a gated extension whose cap carries
the label of a cell `C` of `P` is anchored in `P` below `C`.  So the anchoring hypothesis of
`HasGatedPinnedExtensions` is necessary for its conclusion. -/
theorem GatedExtension.isAnchored {P : StageType.{u} α n} {f : Fin m ↪ Fin n}
    {d : StageType.{u} α (m + 1)} (E : GatedExtension P f d) {C : Fin P.card}
    (hC : E.display.label E.cap = P.label C) : IsAnchored P C d :=
  isAnchored_of_isGate E.restrictFace_castSuccEmb E.restrictFace_extendByLast E.grade_gate
    E.isGate hC

/-- **A coupled gated extension has an anchored donor**: the donor of a coupled gated extension
whose cap carries the label of a cell `C` of `P` is anchored in `P` below `C`.  So the anchoring
hypothesis of `HasCoupledGatedPinnedExtensions` is necessary for its conclusion. -/
theorem CoupledGatedExtension.isAnchored {P : StageType.{u} α n} {f : Fin m ↪ Fin n}
    {d : StageType.{u} α (m + 1)} (E : CoupledGatedExtension P f d) {C : Fin P.card}
    (hC : E.display.label E.cap = P.label C) : IsAnchored P C d :=
  isAnchored_of_isGate E.restrictFace_castSuccEmb E.restrictFace_extendByLast E.grade_gate
    E.isGate hC

end StageType

end VaughtConjecture

namespace VaughtConjecture.StageType

open Finset Label

variable {α : Ordinal.{u}} {n m : ℕ}

/-! ### The bottom transport condition -/

/-- The **bottom transport condition** for a private type `P` on `n` points, a one-point donor `d`
(on `m + 1` points, the last one new) and a cap label `c`: every lawful labelling `a` of `P` that
is not `⊥` at the cells of `P` of graded index `(univ, n)` labelled `c` has a lawful labelling `ρ`
of `d` such that, at every new donor cell `j` (one whose scope contains the new point) not
labelled `⊥`,
* `ρ j = ⊥` if `d.label j` is not at least `c` and `a` is `⊥` at every cell `i` of `P` with
  `d.label j = vr_n(P.label i, k)` for some `k ≤ n` (every possible anchor of `j`);
* `ρ j ≠ ⊥` if `a` is not `⊥` at any cell `i` of `P` that is a possible anchor of `j` or is
  labelled at least `c` when `j` is.

Every coupled gated extension forces it (`CoupledGatedExtension.carriesBottoms`). -/
def CarriesBottoms (P : StageType.{u} α n) (d : StageType.{u} α (m + 1)) (c : Label.{u}) :
    Prop :=
  ∀ a : Fin P.card → Label.{u}, P.rows.IsLawful a →
    (∀ i, P.toCellScheme.gradedIndex i = (univ, n) → P.label i = c → a i ≠ ⊥) →
    ∃ ρ : Fin d.card → Label.{u}, d.rows.IsLawful ρ ∧
      ∀ j, Fin.last m ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ →
        (¬ c ≤ d.label j →
          (∀ i, ∀ k ≤ n, d.label j = visibilityReplace n k (P.label i) → a i = ⊥) → ρ j = ⊥) ∧
        ((∀ i, ((∃ k ≤ n, d.label j = visibilityReplace n k (P.label i)) ∨
            (c ≤ P.label i ∧ c ≤ d.label j)) → a i ≠ ⊥) → ρ j ≠ ⊥)

/-- **The bottom transport condition holds without donor labels strictly below the cap**: if every
new donor cell is labelled `⊥` or at least `c`, the labelling of `d` itself meets the condition.
So the condition can fail only through a donor label strictly between `⊥` and `c`, which an
anchored donor reads through an anchor. -/
theorem carriesBottoms_of_forall_label {P : StageType.{u} α n} {d : StageType.{u} α (m + 1)}
    {c : Label.{u}}
    (hd : ∀ j, Fin.last m ∈ d.toCellScheme.scope j → d.label j = ⊥ ∨ c ≤ d.label j) :
    CarriesBottoms P d c := fun _ _ _ ↦
  ⟨d.label, d.isLawful, fun j hj hne ↦
    ⟨fun hlt _ ↦ ((hd j hj).resolve_left hne |> hlt).elim, fun _ ↦ hne⟩⟩

/-! ### Readings in the cap's own block, at a given grade -/

/-- The row of a cell `C` of `P` **reads a cell labelled `l` in its own block**: some cell `z`
below `C`, labelled `l`, is read by the row of `C` in the block `[μ, μ + ω)` (`μ` zero or a limit)
of its reading of `C` itself. -/
def ReadsInOwnBlock (P : StageType.{u} α n) (C : Fin P.card) (l : Label.{u}) : Prop :=
  ∃ z, ∃ hz : z ∈ P.toCellScheme.below (P.toCellScheme.gradedIndex C), P.label z = l ∧
    ∃ μ : Ordinal.{u}, Order.IsSuccPrelimit μ ∧ ∃ i i' : ℕ,
      P.rows.row C ⟨z, hz⟩ = ((μ + i : Ordinal.{u}) : Label.{u}) ∧
      P.rows.row C ⟨C, P.toCellScheme.mem_below_gradedIndex C⟩ =
        ((μ + i' : Ordinal.{u}) : Label.{u})

/-- A lawful labelling not `⊥` at `C` is not `⊥` at a cell that the row of `C` reads, labelled
`l`, in its own block (`CellScheme.Rows.IsLawful.ne_bot_of_row_mem_block`). -/
theorem ReadsInOwnBlock.exists_ne_bot {P : StageType.{u} α n} {C : Fin P.card} {l : Label.{u}}
    (h : P.ReadsInOwnBlock C l) {a : Fin P.card → Label.{u}} (ha : P.rows.IsLawful a)
    (hC : a C ≠ ⊥) : ∃ z, P.label z = l ∧ a z ≠ ⊥ := by
  obtain ⟨z, hz, hzl, μ, hμ, i, i', hrz, hrC⟩ := h
  exact ⟨z, hzl, ha.ne_bot_of_row_mem_block hz hμ hrz hrC hC⟩

/-- **A face keeps its readings in the own block**: if `p` is the face of `q` along `f`, every
cell `C` of `p` is a cell of `q` with the label and the grade of `C` that reads, in its own block,
every label that `C` reads in its own block (the rows of a face are the rows of its cells). -/
theorem exists_readsInOwnBlock_of_restrictFace {p : StageType.{u} α m} {q : StageType.{u} α n}
    {f : Fin m ↪ Fin n} (h : restrictFace f q = some p) (C : Fin p.card) :
    ∃ C' : Fin q.card, q.label C' = p.label C ∧
      q.toCellScheme.grade C' = p.toCellScheme.grade C ∧
      ∀ l, p.ReadsInOwnBlock C l → q.ReadsInOwnBlock C' l := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff _ _).mp h
  refine ⟨q.cellMap f C, rfl, rfl, fun l ⟨z, hz, hzl, μ, hμ, i, i', hrz, hrC⟩ ↦
    ⟨q.cellMap f z, ((q.toScheme.isLowerEmbedding_comap f).le_iff z C).mpr hz, hzl, μ, hμ, i, i',
      hrz, hrC⟩⟩

/-- **The self-reading of a cell labelled beyond a label that it reads in its own block**: let the
row of `C` read, in its own block `[μ, μ + ω)`, the label `l` of a cell `z` below it at the finite
part `i` and `C` itself at the finite part `i'`, with `l` below the label of `C` and not
self-visible at the grade `K` of `C`.  If `i' ≤ K`, the label of `C` is at most `vr_K(l, i')`,
that is, within the block of `l`.  So a cap labelled beyond the block of a label that it reads in
its own block reads itself at a finite part above its grade.  The proof uses the locality clause
of the lawfulness of the labels of `P` at `C`: its witness sends the reading of `z` to `l` and
commutes with visibility replacement at `K`. -/
theorem label_le_of_readsInOwnBlock {P : StageType.{u} α n} {C : Fin P.card} {l : Label.{u}}
    (h : P.ReadsInOwnBlock C l) (hl : l < P.label C)
    (hv : ¬ IsSelfVisible (P.toCellScheme.grade C) l) :
    ∃ z, ∃ hz : z ∈ P.toCellScheme.below (P.toCellScheme.gradedIndex C), P.label z = l ∧
      ∃ μ : Ordinal.{u}, Order.IsSuccPrelimit μ ∧ ∃ i i' : ℕ,
      P.rows.row C ⟨z, hz⟩ = ((μ + i : Ordinal.{u}) : Label.{u}) ∧
      P.rows.row C ⟨C, P.toCellScheme.mem_below_gradedIndex C⟩ =
        ((μ + i' : Ordinal.{u}) : Label.{u}) ∧
      (i' ≤ P.toCellScheme.grade C →
        P.label C ≤ visibilityReplace (P.toCellScheme.grade C) i' l) := by
  obtain ⟨z, hz, hzl, μ, hμ, i, i', hrz, hrC⟩ := h
  refine ⟨z, hz, hzl, μ, hμ, i, i', hrz, hrC, fun hi' ↦ ?_⟩
  obtain ⟨g, σ, hw, heq⟩ := P.isLawful.locality C
  set K := P.toCellScheme.grade C
  have hCg : P.label C ≤ g K := by
    have := heq ⟨C, P.toCellScheme.mem_below_gradedIndex C⟩
    simp only [min_self] at this
    rw [this]; exact min_le_right _ _
  have hCσ : P.label C ≤ σ ((μ + i' : Ordinal.{u}) : Label.{u}) := by
    have := heq ⟨C, P.toCellScheme.mem_below_gradedIndex C⟩
    simp only [min_self] at this
    rw [this, ← hrC]; exact min_le_left _ _
  have hσz : σ ((μ + i : Ordinal.{u}) : Label.{u}) = l := by
    have hgy : g K ≤ g (P.toCellScheme.grade z) :=
      hw.antitone ((CellScheme.mem_below _).mp hz).2
    have := heq ⟨z, hz⟩
    simp only [hzl, min_eq_left hl.le] at this
    rcases min_eq_iff.mp this.symm with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [← hrz]; exact h1
    · exact absurd (h1 ▸ hl.trans_le (hCg.trans hgy)) (lt_irrefl _)
  have hiK : i < K := by
    by_contra hKk
    have hc := hw.visibilityReplace_comm ((μ + i : Ordinal.{u}) : Label.{u}) K
      (hσz ▸ hl.le.trans hCg) K le_rfl
    rw [isSelfVisible_coe_add hμ (not_lt.mp hKk), hσz] at hc
    exact hv hc.symm
  have hc := hw.visibilityReplace_comm ((μ + i : Ordinal.{u}) : Label.{u}) K
    (hσz ▸ hl.le.trans hCg) i' hi'
  rw [visibilityReplace_coe_add_natCast hμ hiK i', hσz] at hc
  exact hCσ.trans_eq hc

/-- The donor `d` is **anchored at the grade `k`** in `P` below the cell `C`: every new donor cell
whose label is neither `⊥` nor at least that of `C` is labelled `vr_k(P.label z, i)` for a cell
`z` of `P` and some `i ≤ k`.  At `k = n` this is `IsAnchored` (`isAnchoredAt_iff`); a design with
the gate at grade `k` reads the donor through visibility replacement at `k`. -/
def IsAnchoredAt (P : StageType.{u} α n) (C : Fin P.card) (k : ℕ)
    (d : StageType.{u} α (m + 1)) : Prop :=
  ∀ j : Fin d.card, Fin.last m ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ → d.label j < P.label C →
    ∃ z : Fin P.card, ∃ i ≤ k, d.label j = visibilityReplace k i (P.label z)

/-- Anchoring at the arity is `IsAnchored`. -/
theorem isAnchoredAt_iff {P : StageType.{u} α n} {C : Fin P.card} {d : StageType.{u} α (m + 1)} :
    IsAnchoredAt P C n d ↔ IsAnchored P C d :=
  Iff.rfl

/-- The **bottom transport condition at the grade `k`**: `CarriesBottoms` with the cells of graded
index `(univ, k)` labelled `c` in place of those of graded index `(univ, n)`, and visibility
replacement at `k` in place of `n`.  At `k = n` it is `CarriesBottoms` (`carriesBottomsAt_iff`).
It is the per-block condition for one cap of graded index `(univ, k)` reading every label
(`carriesBottomsPerBlock_one_iff_at`), so a per-block coupled gated extension with one such gate
forces it (`PerBlockCoupledGatedExtension.carriesBottomsPerBlock`). -/
def CarriesBottomsAt (P : StageType.{u} α n) (d : StageType.{u} α (m + 1)) (c : Label.{u})
    (k : ℕ) : Prop :=
  ∀ a : Fin P.card → Label.{u}, P.rows.IsLawful a →
    (∀ i, P.toCellScheme.gradedIndex i = (univ, k) → P.label i = c → a i ≠ ⊥) →
    ∃ ρ : Fin d.card → Label.{u}, d.rows.IsLawful ρ ∧
      ∀ j, Fin.last m ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ →
        (¬ c ≤ d.label j →
          (∀ i, ∀ k' ≤ k, d.label j = visibilityReplace k k' (P.label i) → a i = ⊥) → ρ j = ⊥) ∧
        ((∀ i, ((∃ k' ≤ k, d.label j = visibilityReplace k k' (P.label i)) ∨
            (c ≤ P.label i ∧ c ≤ d.label j)) → a i ≠ ⊥) → ρ j ≠ ⊥)

/-- The bottom transport condition at the arity is `CarriesBottoms`. -/
theorem carriesBottomsAt_iff {P : StageType.{u} α n} {d : StageType.{u} α (m + 1)}
    {c : Label.{u}} : CarriesBottomsAt P d c n ↔ CarriesBottoms P d c :=
  Iff.rfl

/-- **The bottom transport condition at the grade `k` holds at a cap that reads the donor's
anchors in its own block**: let `C` be a cell of graded index `(univ, k)` of `P`, and suppose
every new donor label neither `⊥` nor at least the label of `C` is `vr_k(l, k')`, `k' ≤ k`, for a
label `l` that the row of `C` reads in its own block.
Then a lawful labelling of `P` not `⊥` at `C` is not `⊥` at a cell labelled `l`, which is a
possible anchor, and the labelling of the donor itself meets the condition.  At `k = n` this is
`carriesBottoms_of_row_mem_block`, with the anchor given by its label. -/
theorem carriesBottomsAt_of_readsInOwnBlock {P : StageType.{u} α n}
    {d : StageType.{u} α (m + 1)} {C : Fin P.card} {k : ℕ}
    (hC : P.toCellScheme.gradedIndex C = (univ, k))
    (hread : ∀ j, Fin.last m ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ → d.label j < P.label C →
      ∃ l, (∃ k' ≤ k, d.label j = visibilityReplace k k' l) ∧ P.ReadsInOwnBlock C l) :
    CarriesBottomsAt P d (P.label C) k := by
  intro a ha hcap
  refine ⟨d.label, d.isLawful, fun j hj hne ↦ ⟨fun hlt hdrop ↦ ?_, fun _ ↦ hne⟩⟩
  obtain ⟨l, ⟨k', hk', hjl⟩, hl⟩ := hread j hj hne (lt_of_not_ge hlt)
  obtain ⟨z, hzl, hz⟩ := hl.exists_ne_bot ha (hcap C hC rfl)
  exact (hz (hdrop z k' hk' (hzl ▸ hjl))).elim

/-! ### The bottom transport condition at the arity, from readings in the own block -/

/-- **The bottom transport condition holds when the cap reads an anchor of every donor label below
it in its own block.**  Let `C` be a cell of `P` of graded index `(univ, n)`, and suppose every new
donor cell labelled neither `⊥` nor at least the label of `C` has an anchor `z`
(`d.label j = vr_n(P.label z, k)`, `k ≤ n`) that the row of `C` reads in the block of its reading
of `C` itself.  Then a lawful labelling of `P` not `⊥` at `C` is not `⊥` at that anchor
(`CellScheme.Rows.IsLawful.ne_bot_of_row_mem_block`), and the labelling of `d` itself meets the
condition.  The private type of `CoupledGatedExtensionCounterexample` fails the hypothesis: its cap
reads the anchor `z₁` at `1` and itself at `ω + 2`. -/
theorem carriesBottoms_of_row_mem_block {P : StageType.{u} α n} {d : StageType.{u} α (m + 1)}
    {C : Fin P.card} (hC : P.toCellScheme.gradedIndex C = (univ, n))
    (hblock : ∀ j, Fin.last m ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ →
      d.label j < P.label C →
      ∃ z, ∃ hz : z ∈ P.toCellScheme.below (P.toCellScheme.gradedIndex C), ∃ k ≤ n,
        d.label j = visibilityReplace n k (P.label z) ∧ ∃ μ : Ordinal.{u},
          Order.IsSuccPrelimit μ ∧ ∃ i i' : ℕ,
            P.rows.row C ⟨z, hz⟩ = ((μ + i : Ordinal.{u}) : Label.{u}) ∧
            P.rows.row C ⟨C, P.toCellScheme.mem_below_gradedIndex C⟩ =
              ((μ + i' : Ordinal.{u}) : Label.{u})) :
    CarriesBottoms P d (P.label C) :=
  -- the anchor `z` is a cell labelled `P.label z` that the row of `C` reads in its own block
  carriesBottomsAt_iff.mp <| carriesBottomsAt_of_readsInOwnBlock hC fun j hj hne hlt ↦ by
    obtain ⟨z, hz, k, hk, hzk, μ, hμ, i, i', hrz, hrC⟩ := hblock j hj hne hlt
    exact ⟨P.label z, ⟨k, hk, hzk⟩, z, hz, rfl, μ, hμ, i, i', hrz, hrC⟩

/-! ### Readings in the own block lie in one block -/

/-- **Readings in the own block lie in one block**: if the row of a cell `C` reads, in its own
block, cells labelled `l` and `l'`, both labels strictly below the label of `C` and neither
self-visible at the grade `K` of `C`, then `l'` is a visibility replacement `vr_K(l, j)` of `l`
for some `j ≤ K`; in particular `l` and `l'` lie in one block.  The locality witness at `C` sends
each reading below the label of `C` to the label read; a reading with finite part at least `K`
would make that label self-visible at `K`, and commutation with visibility replacement at the
finite part of the second reading gives `l'`.  So the own-block mechanism
(`carriesBottoms_of_row_mem_block`, `carriesBottomsAt_of_readsInOwnBlock`) serves anchors below
the cap and not self-visible at its grade only within one block.  The labels `⊥` and `⊤` are
self-visible at every grade, so the premises concern ordinal labels. -/
theorem eq_visibilityReplace_of_readsInOwnBlock {P : StageType.{u} α n} {C : Fin P.card}
    {l l' : Label.{u}} (h : P.ReadsInOwnBlock C l) (h' : P.ReadsInOwnBlock C l')
    (hl : l < P.label C) (hl' : l' < P.label C)
    (hv : ¬ IsSelfVisible (P.toCellScheme.grade C) l)
    (hv' : ¬ IsSelfVisible (P.toCellScheme.grade C) l') :
    ∃ j ≤ P.toCellScheme.grade C, l' = visibilityReplace (P.toCellScheme.grade C) j l := by
  obtain ⟨z, hz, hzl, μ, hμ, i, i₀, hrz, hrC⟩ := h
  obtain ⟨z', hz', hzl', μ', hμ', j, j₀, hrz', hrC'⟩ := h'
  -- the block start of an ordinal label is unique (`Label.add_natCast_eq_add_natCast_iff`)
  obtain rfl : μ = μ' := ((add_natCast_eq_add_natCast_iff hμ hμ').mp
    (WithTop.coe_injective (WithBot.coe_injective (hrC.symm.trans hrC')))).1
  obtain ⟨g, σ, hw, heq⟩ := P.isLawful.locality C
  set K := P.toCellScheme.grade C
  have hCg : P.label C ≤ g K := by
    have := heq ⟨C, P.toCellScheme.mem_below_gradedIndex C⟩
    simp only [min_self] at this
    rw [this]; exact min_le_right _ _
  -- the shifter sends the reading of a cell below `C` with label below `C` to its label
  have hσ : ∀ (y : Fin P.card) (hy : y ∈ P.toCellScheme.below (P.toCellScheme.gradedIndex C)),
      P.label y < P.label C → σ (P.rows.row C ⟨y, hy⟩) = P.label y := by
    intro y hy hlt
    have hgy : g K ≤ g (P.toCellScheme.grade y) :=
      hw.antitone ((CellScheme.mem_below _).mp hy).2
    have := heq ⟨y, hy⟩
    simp only [min_eq_left hlt.le] at this
    rcases min_eq_iff.mp this.symm with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd (h1 ▸ hlt.trans_le (hCg.trans hgy)) (lt_irrefl _)
  have hσz : σ ((μ + i : Ordinal.{u}) : Label.{u}) = l := by rw [← hrz, hσ z hz (hzl ▸ hl), hzl]
  have hσz' : σ ((μ + j : Ordinal.{u}) : Label.{u}) = l' := by
    rw [← hrz', hσ z' hz' (hzl' ▸ hl'), hzl']
  -- a reading at a finite part at least `K` would make the label self-visible at `K`
  have hfin : ∀ (k : ℕ) (m : Label.{u}), σ ((μ + k : Ordinal.{u}) : Label.{u}) = m →
      m < P.label C → ¬ IsSelfVisible K m → k < K := by
    intro k m hk hm hvm
    by_contra hKk
    have hc := hw.visibilityReplace_comm ((μ + k : Ordinal.{u}) : Label.{u}) K
      (hk ▸ hm.le.trans hCg) K le_rfl
    rw [isSelfVisible_coe_add hμ (not_lt.mp hKk), hk] at hc
    exact hvm hc.symm
  have hi : i < K := hfin i l hσz hl hv
  have hj : j < K := hfin j l' hσz' hl' hv'
  have hc := hw.visibilityReplace_comm ((μ + i : Ordinal.{u}) : Label.{u}) K
    (hσz ▸ hl.le.trans hCg) j hj.le
  rw [visibilityReplace_coe_add_natCast hμ hi j, hσz', hσz] at hc
  exact ⟨j, hj.le, hc⟩


/-! ### The bottom transport condition for several caps -/

/-- The **per-block bottom transport condition** for a private type `P` on `n` points, a one-point
donor `d` on `m + 1` points, and `k` caps given by their graded indices `X t` and labels `c t`,
each with a set `L t` of donor labels that it reads: every lawful labelling `a` of `P` has one
lawful labelling `ρ` of `d` such that, for every `t` at which `a` is not `⊥` at the cells of `P` of
graded index `X t` labelled `c t`, at every new donor cell `j` not labelled `⊥` with label in
`L t`, the two clauses of `CarriesBottoms` hold with the cap label `c t` and visibility replacement
at the grade of `X t`.  With one cap of graded index `(univ, n)` reading every label it is
`CarriesBottoms` (`carriesBottomsPerBlock_one_iff`).  Every per-block coupled gated extension
forces it (`PerBlockCoupledGatedExtension.carriesBottomsPerBlock`). -/
def CarriesBottomsPerBlock (P : StageType.{u} α n) (d : StageType.{u} α (m + 1)) {k : ℕ}
    (X : Fin k → Finset (Fin n) × ℕ) (c : Fin k → Label.{u}) (L : Fin k → Set Label.{u}) :
    Prop :=
  ∀ a : Fin P.card → Label.{u}, P.rows.IsLawful a →
    ∃ ρ : Fin d.card → Label.{u}, d.rows.IsLawful ρ ∧ ∀ t,
      (∀ i, P.toCellScheme.gradedIndex i = X t → P.label i = c t → a i ≠ ⊥) →
      ∀ j, Fin.last m ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ → d.label j ∈ L t →
        (¬ c t ≤ d.label j →
          (∀ i, ∀ k' ≤ (X t).2, d.label j = visibilityReplace (X t).2 k' (P.label i) →
            a i = ⊥) → ρ j = ⊥) ∧
        ((∀ i, ((∃ k' ≤ (X t).2, d.label j = visibilityReplace (X t).2 k' (P.label i)) ∨
            (c t ≤ P.label i ∧ c t ≤ d.label j)) → a i ≠ ⊥) → ρ j ≠ ⊥)

/-- **One cap of full scope and grade `k` reading every label: the bottom transport condition at
the grade `k`** (`CarriesBottomsAt`).  Forward, take the one cap; backward, where the private
labelling drops the cap the labelling of the donor itself serves.  At `k = n` it is
`carriesBottomsPerBlock_one_iff`. -/
theorem carriesBottomsPerBlock_one_iff_at {P : StageType.{u} α n}
    {d : StageType.{u} α (m + 1)} {c : Label.{u}} {k : ℕ} :
    CarriesBottomsPerBlock P d (fun _ : Fin 1 ↦ ((univ : Finset (Fin n)), k)) (fun _ ↦ c)
      (fun _ ↦ Set.univ) ↔ CarriesBottomsAt P d c k := by
  constructor
  · intro h a ha hcap
    obtain ⟨ρ, hρ, hj⟩ := h a ha
    exact ⟨ρ, hρ, fun j hj' hne ↦ hj 0 hcap j hj' hne trivial⟩
  · intro h a ha
    by_cases hcap : ∀ i, P.toCellScheme.gradedIndex i = (univ, k) → P.label i = c → a i ≠ ⊥
    · obtain ⟨ρ, hρ, hj⟩ := h a ha hcap
      exact ⟨ρ, hρ, fun _ _ j hj' hne _ ↦ hj j hj' hne⟩
    · exact ⟨d.label, d.isLawful, fun _ h ↦ absurd h hcap⟩

/-- **One cap of full scope and full grade reading every label: the bottom transport
condition.**  The case `k = n` of `carriesBottomsPerBlock_one_iff_at`, through
`carriesBottomsAt_iff`. -/
theorem carriesBottomsPerBlock_one_iff {P : StageType.{u} α n} {d : StageType.{u} α (m + 1)}
    {c : Label.{u}} :
    CarriesBottomsPerBlock P d (fun _ : Fin 1 ↦ ((univ : Finset (Fin n)), n)) (fun _ ↦ c)
      (fun _ ↦ Set.univ) ↔ CarriesBottoms P d c :=
  carriesBottomsPerBlock_one_iff_at.trans carriesBottomsAt_iff

/-- **The per-block condition holds at caps that read their anchors in their own block**: let
`C t` be cells of `P`, and suppose that every new donor label `l ∈ L t`, neither `⊥` nor at least
the label of `C t`, is `vr_K(l', k')`, `k' ≤ K` the grade of `C t`, for a label `l'` that the row
of `C t` reads in its own block (`ReadsInOwnBlock`).  Then a lawful labelling of `P` not `⊥` at
`C t` is not `⊥` at a cell labelled `l'`, a possible anchor, and the labelling of the donor itself
meets the condition.  By `eq_visibilityReplace_of_readsInOwnBlock`, the labels `l'` that one cap
reads in this way, below its label and not self-visible at its grade, lie in one block. -/
theorem carriesBottomsPerBlock_of_readsInOwnBlock {P : StageType.{u} α n}
    {d : StageType.{u} α (m + 1)} {k : ℕ} {C : Fin k → Fin P.card} {L : Fin k → Set Label.{u}}
    (hread : ∀ t j, Fin.last m ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ → d.label j ∈ L t →
      d.label j < P.label (C t) →
      ∃ l, (∃ k' ≤ P.toCellScheme.grade (C t),
        d.label j = visibilityReplace (P.toCellScheme.grade (C t)) k' l) ∧
        P.ReadsInOwnBlock (C t) l) :
    CarriesBottomsPerBlock P d (fun t ↦ P.toCellScheme.gradedIndex (C t)) (fun t ↦ P.label (C t))
      L := by
  intro a ha
  refine ⟨d.label, d.isLawful, fun t hcap j hj hne hL ↦ ⟨fun hlt hdrop ↦ ?_, fun _ ↦ hne⟩⟩
  obtain ⟨l, ⟨k', hk', hjl⟩, hl⟩ := hread t j hj hne hL (lt_of_not_ge hlt)
  obtain ⟨z, hzl, hz⟩ := hl.exists_ne_bot ha (hcap (C t) rfl rfl)
  exact (hz (hdrop z k' hk' (hzl ▸ hjl))).elim

namespace PerBlockCoupledGatedExtension

variable {P : StageType.{u} α n} {f : Fin m ↪ Fin n} {d : StageType.{u} α (m + 1)} {k : ℕ}
  (E : PerBlockCoupledGatedExtension P f d k)

/-- **Every per-block coupled gated extension forces the per-block bottom transport condition**
for its private type, its donor, and its caps with the labels they read.  A lawful labelling of
`P` extends to a lawful labelling `r` of the display (bountifulness at the cap `⊥`); where `r` is
not `⊥` at the cap of `t`, it is not `⊥` at the gate of `t` (the twin–gate coupling), and the
readings of that gate carry `⊥` from the anchors (`CellScheme.Rows.IsLawful.eq_bot_of_gateReads`,
`CellScheme.Rows.IsLawful.ne_bot_of_gateReads`); the donor face of `r` is one labelling of `d` for
all gates at once.  With one gate it gives `CoupledGatedExtension.carriesBottoms`. -/
theorem carriesBottomsPerBlock :
    CarriesBottomsPerBlock P d E.capIndex (fun t ↦ E.display.label (E.cap t)) E.readLabels := by
  obtain ⟨hfP, hP⟩ := (restrictFace_eq_some_iff _ _).mp E.restrictFace_castSuccEmb
  obtain ⟨hfd, hd⟩ := (restrictFace_eq_some_iff _ _).mp E.restrictFace_extendByLast
  suffices key : CarriesBottomsPerBlock (E.display.comap Fin.castSuccEmb hfP)
      (E.display.comap (extendByLast f) hfd) E.capIndex (fun t ↦ E.display.label (E.cap t))
      E.readLabels by
    rw [hP, hd] at key; exact key
  intro a ha
  obtain ⟨r, hr, -, hra⟩ := Scheme.IsLegal.exists_isLawful_extend E.isLegal hfP
    (isSelfVisible_bot (n + 1)) ha CellScheme.Rows.isLawful_const_bot
    fun _ ↦ by simp only [min_bot_right]
  -- The private cells are the cells of the private face.
  have hpriv : ∀ z ∈ E.display.toCellScheme.visible (Set.range Fin.castSuccEmb),
      ∃ i, E.display.toScheme.cellMap Fin.castSuccEmb i = z := fun z hz ↦ by
    have : z ∈ Set.range (E.display.toScheme.cellMap Fin.castSuccEmb) := by
      rw [Scheme.range_cellMap, mem_coe, Scheme.mem_visibleCells]; exact hz
    exact this
  refine ⟨fun j ↦ r (E.display.toScheme.cellMap (extendByLast f) j),
    hr.comap (E.display.toScheme.isLowerEmbedding_comap _), fun t hcapa j hj hjb hjL ↦ ?_⟩
  -- The cap of `t` is the private cell of graded index `capIndex t` labelled as it.
  have hcap : r (E.cap t) ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hpriv (E.cap t) (E.isGate t).cap_mem
    have hgi : (E.display.comap Fin.castSuccEmb hfP).toCellScheme.gradedIndex i =
        E.capIndex t := by
      have h := E.display.toScheme.map_comap_gradedIndex Fin.castSuccEmb i
      rw [hi, E.gradedIndex_cap t] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Prod.ext ((Finset.map_injective _) h1) h2
    rw [← hi, hra i]
    refine hcapa i hgi ?_
    -- The labels of the private face are those of its cells (`comap_label`, by definition).
    change E.display.label (E.display.toScheme.cellMap Fin.castSuccEmb i) = _
    rw [hi]
  have hG : r (E.gate t) ≠ ⊥ := fun h ↦ hcap (le_bot_iff.mp (h ▸
    CellScheme.Rows.cap_le_gate_of_twinsReadGate hr (E.isGate t).scope_cap_subset
      (E.isGate t).grade_cap (E.twinsReadGate t)))
  have hgr : E.display.toCellScheme.grade (E.gate t) = (E.capIndex t).2 :=
    (E.isGate t).grade_cap.symm.trans (congrArg Prod.snd (E.gradedIndex_cap t))
  set e := E.display.toScheme.cellMap (extendByLast f) j
  have he : e ∈ E.display.toCellScheme.visible (Set.range (extendByLast f)) :=
    Scheme.mem_visibleCells.mp (E.display.toScheme.cellMap_mem _ j)
  have hnew : Fin.last n ∈ E.display.toCellScheme.scope e := by
    -- The scope of a cell of the donor face is the preimage of the scope of its cell
    -- (`Scheme.comap_scope`, by definition).
    have hj' : Fin.last m ∈ (E.display.toCellScheme.scope e).preimage (extendByLast f)
        (extendByLast f).injective.injOn := hj
    simpa using mem_preimage.mp hj'
  have hle : E.display.label e = (E.display.comap (extendByLast f) hfd).label j := rfl
  have heP : e ∉ E.display.toCellScheme.visible (Set.range Fin.castSuccEmb) := fun h ↦ by
    obtain ⟨i, hi⟩ := h hnew
    exact (Fin.castSucc_lt_last i).ne hi
  have hreads := (E.isGate t).reads e ⟨he, hle ▸ hjL⟩ heP
  refine ⟨fun hCe hanc ↦ hr.eq_bot_of_gateReads hG hreads (hle ▸ hjb) (hle ▸ hCe)
      fun z hz i hi hez ↦ ?_,
    fun hanc ↦ hr.ne_bot_of_gateReads hG hreads (hle ▸ hjb) fun z hz hez ↦ ?_⟩
  · obtain ⟨i', hi'⟩ := hpriv z.1 hz
    rw [← hi', hra i']
    rw [hgr, ← hi'] at hez
    rw [hgr] at hi
    exact hanc i' i hi hez
  · obtain ⟨i', hi'⟩ := hpriv z.1 hz
    rw [← hi', hra i']
    rw [hgr, ← hi'] at hez
    exact hanc i' hez

end PerBlockCoupledGatedExtension

namespace CoupledGatedExtension

variable {P : StageType.{u} α n} {f : Fin m ↪ Fin n} {d : StageType.{u} α (m + 1)}
  (E : CoupledGatedExtension P f d)

/-- A cell of the display whose scope contains the new point is not a private cell. -/
private theorem not_mem_visible_castSuccEmb {e : Fin E.display.card}
    (he : Fin.last n ∈ E.display.toCellScheme.scope e) :
    e ∉ E.display.toCellScheme.visible (Set.range Fin.castSuccEmb) := fun h ↦ by
  obtain ⟨i, hi⟩ := h he
  exact (Fin.castSucc_lt_last i).ne hi

/-- **The gate carries `⊥` from the anchors to a donor cell.**  Let `r` be a lawful labelling of
the display that is not `⊥` at the cap, and `e` a donor cell containing the new point, labelled
neither `⊥` nor at least the cap in the display.  If `r` is `⊥` at every private cell whose label
is sent to the label of `e` by a visibility replacement `vr_n(·, i)`, `i ≤ n`, then `r e = ⊥`. -/
theorem eq_bot_of_isLawful {r : Fin E.display.card → Label.{u}}
    (hr : E.display.rows.IsLawful r) (hcap : r E.cap ≠ ⊥) {e : Fin E.display.card}
    (he : e ∈ E.display.toCellScheme.visible (Set.range (extendByLast f)))
    (hnew : Fin.last n ∈ E.display.toCellScheme.scope e) (hwe : E.display.label e ≠ ⊥)
    (hCe : ¬ E.display.label E.cap ≤ E.display.label e)
    (hz : ∀ z ∈ E.display.toCellScheme.visible (Set.range Fin.castSuccEmb), ∀ i ≤ n,
      E.display.label e = visibilityReplace n i (E.display.label z) → r z = ⊥) : r e = ⊥ := by
  have hG : r E.gate ≠ ⊥ := fun h ↦ hcap (le_bot_iff.mp (h ▸ E.cap_le_gate hr))
  have hgr := E.grade_gate
  exact hr.eq_bot_of_gateReads hG (E.isGate.reads e he (E.not_mem_visible_castSuccEmb hnew))
    hwe hCe fun z hzP i hi hez ↦ hz z hzP i (by rwa [hgr] at hi) (by rwa [hgr] at hez)

/-- **The gate keeps `⊥` away from a donor cell.**  Let `r` be a lawful labelling of the display
that is not `⊥` at the cap, and `e` a donor cell containing the new point, not labelled `⊥` in the
display.  If `r` is not `⊥` at any private cell whose label is sent to the label of `e` by a
visibility replacement `vr_n(·, i)`, `i ≤ n`, nor at any private cell labelled at least the cap
when `e` is, then `r e ≠ ⊥`. -/
theorem ne_bot_of_isLawful {r : Fin E.display.card → Label.{u}}
    (hr : E.display.rows.IsLawful r) (hcap : r E.cap ≠ ⊥) {e : Fin E.display.card}
    (he : e ∈ E.display.toCellScheme.visible (Set.range (extendByLast f)))
    (hnew : Fin.last n ∈ E.display.toCellScheme.scope e) (hwe : E.display.label e ≠ ⊥)
    (hz : ∀ z ∈ E.display.toCellScheme.visible (Set.range Fin.castSuccEmb),
      ((∃ i ≤ n, E.display.label e = visibilityReplace n i (E.display.label z)) ∨
        (E.display.label E.cap ≤ E.display.label z ∧
          E.display.label E.cap ≤ E.display.label e)) → r z ≠ ⊥) : r e ≠ ⊥ := by
  have hG : r E.gate ≠ ⊥ := fun h ↦ hcap (le_bot_iff.mp (h ▸ E.cap_le_gate hr))
  have hgr := E.grade_gate
  refine hr.ne_bot_of_gateReads hG (E.isGate.reads e he (E.not_mem_visible_castSuccEmb hnew))
    hwe fun z hzP h ↦ hz z hzP ?_
  rcases h with ⟨i, hi, hez⟩ | h
  · exact .inl ⟨i, by rwa [hgr] at hi, by rwa [hgr] at hez⟩
  · exact .inr h

/-- **Every coupled gated extension forces the bottom transport condition** for its private type,
its donor and the label of its cap: it is the per-block extension with its one gate
(`toPerBlock`), whose condition (`PerBlockCoupledGatedExtension.carriesBottomsPerBlock`) is, for
one cap of full scope and full grade reading every label, the bottom transport condition
(`carriesBottomsPerBlock_one_iff`).  A lawful labelling of `P` extends to a lawful labelling `r`
of the display (bountifulness from the private face at the cap `⊥`); `r` is not `⊥` at the cap,
hence not at the gate (`cap_le_gate`); the donor face of `r` is lawful for `d`, and the readings of
the gate carry `⊥` from the anchors (`CellScheme.Rows.IsLawful.eq_bot_of_gateReads`,
`CellScheme.Rows.IsLawful.ne_bot_of_gateReads`). -/
theorem carriesBottoms {c : Label.{u}} (hc : E.display.label E.cap = c) :
    CarriesBottoms P d c :=
  hc ▸ carriesBottomsPerBlock_one_iff.mp E.toPerBlock.carriesBottomsPerBlock

end CoupledGatedExtension

end VaughtConjecture.StageType

end

-- VaughtConjecture.Realization.PrivateContext
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.GatedExtension
-- import VaughtConjecture.Realization.Model

/-!
# The private context of the ordinary construction

Roadmap, Layer 3 (the private context of a receiving construction, with its private cap and its
reference cells); semantic contract, item 5 (the uniformity and high-arity-dominance clauses).

Let `R` be a model at stage `α`, let `x` be an occurrence of `R` (the **root**) on `m` points, and
let `d` be a stage type on `m + 1` points (the **donor**).  A **block** is an interval
`[μ, μ + ω)` of ordinals whose **block start** `μ` is zero or a limit; every ordinal `o` lies in
exactly one block, that of `μ = ω * (o / ω)`, as `μ + i` with `i = o % ω` its finite part.  The
**private context** of the ordinary construction is an occurrence `y` of `R`, on `n` points,
containing the root as a literal face, `f.trans y.tuple = x.tuple` for an embedding `f` of
coordinates, with

* a **private cap**: a cell `C` of `y` of full scope and full grade, graded index `(univ, n)`,
  labelled above a requested floor `γ`;
* for each proper label `μ + i` of the donor, a **reference cell** `z` of `y` (the roadmap's word;
  the anchoring condition of the gated extension calls it an **anchor** of the donor label, and
  this sense is unrelated to the anchor of the definition of hollowness).  It is labelled `μ + k`
  in the same block, with finite part `k < n`.  So its label is not self-visible at the threshold
  `n`, and visibility replacement at `n` with value `i` turns it into the donor label
  (`Label.visibilityReplace_coe_add_natCast`, `Label.not_isSelfVisible_coe_add_natCast`).  It is
  labelled strictly below the private cap;
* arity `n` above `m + 1` and above a requested bound `N₀`.

This is stronger than the anchoring condition of the gated extension, which asks, for each
non-bottom label of a new donor cell below the private cap, only for some cell `z` and some
`i ≤ n` with the donor label equal to `vr_n(i, label z)`, with no condition on `z`
(`VaughtConjecture.Realization.PrivateContextExamples`).

`IsModel.exists_privateContext` acquires the private context from the uniformity and
high-arity-dominance clauses alone ([Kni26, Definition 3.2.1], clauses 4(b) and 4(c)), with
`γ < α` the only hypothesis on the stage: neither generalized saturation, nor a marker, nor a
reference cell for the block of a cutoff is used.  The construction is in three steps.

* **Reference cells by uniformity** (`IsModel.exists_extend_uniformity`).  For a list of block
  starts below the stage, one uniformity step per block adds a point and a cell labelled in that
  block.  Labels of a literal face are labels of the larger occurrence
  (`Occurrence.exists_label_eq_of_trans_eq`), so the reference cells survive every later
  extension.  Their finite parts lie below a natural number `K`, and their labels are at most an
  ordinal `B < α` with `γ ≤ B`.
* **Padding by dominance** (`IsModel.exists_extend_dominance`).  Repeated dominance steps at the
  floor `B` raise the arity past `m + 1`, `N₀`, `K`, and the finite parts of the donor's labels,
  so the finite parts of the reference cells stay below the threshold.
* **The cap from the last step.**  The last dominance step gives a cell of grade equal to the new
  arity labelled above `B`; a cell of full grade has full scope
  (`StageType.gradedIndex_eq_univ_of_grade_eq`).

There is no reindexing: the root and the earlier occurrences are faces along existential
embeddings `f` with the tuple equation, and the literal face is the face map
(`Occurrence.restrictFace_eq_some_of_trans_eq`).  The block starts are those of the donor's
proper labels; a bottom or top label contributes the block start `0`, whose reference cell is not
used.  Uniformity at `0` needs `0 < α`, which follows from `γ < α`.

**The anchoring corollary** (`IsModel.exists_privateContext_isAnchored`) restates the private
context in the form of the anchoring condition of a gated extension (`StageType.IsAnchored`): a
non-bottom label of a new donor cell below the private cap is not the formal top, hence an
ordinal, and its reference cell is an anchor.  Of the clauses of a model it uses uniformity,
high-arity dominance, and exact consistency (for the literal face of the root).

This is the acquisition of the private context of the ordinary construction (R1) only.  The
gated scheme and the recovery of the donor from the gate are not here.  Finite-cut receiving for
all models, (R1) itself, is open: the universal gated extension hypothesis
`StageType.HasGatedPinnedExtensions` fails at every stage
(`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`), and the route through the coupled
gate needs the coupled gated pinned extension property, a named hypothesis that is false at every
stage above `1` (`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`).
Whether models acquire private contexts that satisfy the bottom transport condition
forced by every coupled gated extension (`Realization.AcquiresCarryingContexts`, in
`VaughtConjecture.Realization.CarryingContext`) is open; the conclusions here do not give it.
Nothing here concerns uniqueness or coherence of the context, or exact projected receiving.

## References

The private context is that of [Kni26, Lemma 8.1.1], clauses 3 and 4; the proof of that lemma
cites high-arity dominance as clause 4(a) of [Kni26, Definition 3.2.1], where it is clause 4(c).
Only the private cap and the reference cells of the donor's blocks are produced here; the marker
and the reference cell of the block of the cutoff, which `roadmap/README.md` also lists, are not.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u v

namespace VaughtConjecture

open Finset Label
open scoped Ordinal

namespace Realization

variable {α : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} α M}

/-! ### Reference cells by uniformity -/

variable (hR : R.IsModel)
include hR

/-- **Reference cells by uniformity**: for a list `L` of block starts (ordinals that are zero or
limits) below the stage, an occurrence `y` containing `x` as a literal face along `f` with, for
every `μ ∈ L`, a reference cell: a cell labelled `μ + k` with finite part `k < K`.  These labels
are at most an ordinal `B < α` with `γ ≤ B`, for a given `γ < α`.  One uniformity step is taken
per block. -/
theorem IsModel.exists_extend_uniformity (x : R.Occurrence) {γ : Ordinal.{u}} (hγ : γ < α)
    (L : List Ordinal.{u}) (hL : ∀ μ ∈ L, Order.IsSuccPrelimit μ ∧ μ < α) :
    ∃ (y : R.Occurrence) (f : Fin x.arity ↪ Fin y.arity) (K : ℕ) (B : Ordinal.{u}),
      f.trans y.tuple = x.tuple ∧ γ ≤ B ∧ B < α ∧
        ∀ μ ∈ L, ∃ z, ∃ k < K,
          y.type.label z = ((μ + k : Ordinal.{u}) : Label.{u}) ∧ μ + k ≤ B := by
  induction L generalizing x with
  | nil => exact ⟨x, Function.Embedding.refl _, 0, γ, rfl, le_rfl, hγ, by simp⟩
  | cons μ L ih =>
    obtain ⟨hμ, hμα⟩ := hL μ List.mem_cons_self
    obtain ⟨u, hu, q, ⟨c, hc₁, hc₂⟩, he⟩ := hR.uniformity x μ hμ hμα
    obtain ⟨o, ho, hco⟩ : ∃ o < α, (o : Label.{u}) = q.label c := by
      rcases atStage_iff.mp (q.atStage c) with h | h | h
      · exact absurd hc₁ (by simp [h])
      · exact h
      · exact absurd hc₂ (by simp [h])
    rw [← hco] at hc₁ hc₂
    obtain ⟨k, rfl⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0
      (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hc₁))
      (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hc₂))
    obtain ⟨y, f, K, B, hf, hγB, hBα, hanc⟩ :=
      ih ⟨_, u, q, he⟩ fun ν hν ↦ hL ν (List.mem_cons_of_mem _ hν)
    obtain ⟨z, hz⟩ := Occurrence.exists_label_eq_of_trans_eq hR.isConsistent hf c
    refine ⟨y, Fin.castSuccEmb.trans f, K + k + 1, max B (μ + k), ?_, le_max_of_le_left hγB,
      max_lt hBα ho, fun ν hν ↦ ?_⟩
    · rw [Function.Embedding.trans_assoc, hf, ← hu]
    rcases List.mem_cons.mp hν with rfl | hν
    · exact ⟨z, k, by omega, hz.trans hco.symm, le_max_right _ _⟩
    · obtain ⟨z', k', hk', hz', hB⟩ := hanc ν hν
      exact ⟨z', k', by omega, hz', le_max_of_le_left hB⟩

/-! ### Padding by dominance -/

/-- **Padding by dominance**: an extension `y` of `x` on `k + 1` more points with a cell of full
scope and full grade, graded index `(univ, y.arity)`, labelled above `γ < α`.  It is taken from
the last of `k + 1` dominance steps. -/
theorem IsModel.exists_extend_dominance (x : R.Occurrence) {γ : Ordinal.{u}} (hγ : γ < α)
    (k : ℕ) :
    ∃ (y : R.Occurrence) (f : Fin x.arity ↪ Fin y.arity), f.trans y.tuple = x.tuple ∧
      y.arity = x.arity + (k + 1) ∧ ∃ C : Fin y.type.card,
        y.type.toCellScheme.gradedIndex C = (univ, y.arity) ∧ (γ : Label.{u}) < y.type.label C := by
  have step (x : R.Occurrence) : ∃ (y : R.Occurrence) (f : Fin x.arity ↪ Fin y.arity),
      f.trans y.tuple = x.tuple ∧ y.arity = x.arity + 1 ∧ ∃ C : Fin y.type.card,
        y.type.toCellScheme.gradedIndex C = (univ, y.arity) ∧
          (γ : Label.{u}) < y.type.label C := by
    obtain ⟨u, hu, q, ⟨C, hC, hγC⟩, he⟩ := hR.dominance x γ hγ
    exact ⟨⟨_, u, q, he⟩, Fin.castSuccEmb, hu, rfl, C,
      StageType.gradedIndex_eq_univ_of_grade_eq q hC, hγC⟩
  induction k with
  | zero => exact step x
  | succ k ih =>
    obtain ⟨y', f', hf', hy', -⟩ := ih
    obtain ⟨y, g, hg, hy, hC⟩ := step y'
    exact ⟨y, f'.trans g, by rw [Function.Embedding.trans_assoc, hg, hf'], by omega, hC⟩

/-! ### Reference cells for the blocks of a donor -/

/-- **Reference cells for the blocks of a donor**, from uniformity and padding by dominance: over
an occurrence `x` and for a donor `d` (on any number `m` of points; it enters only through its
labels), an occurrence `y` containing `x` as a literal face along `f`, of arity above
`x.arity + 1 + N₀`, a floor `B` with `γ ≤ B < α`, a cell `C` of graded index `(univ, y.arity)`
labelled above `B`, and for each cell `j` of `d` a block start `μ j` (zero or a limit) such that
every ordinal label of `d` at `j` is `μ j + i` with `i < y.arity`, and a reference cell of the type
of `y` labelled `μ j + k`, `k < y.arity`, at most `B`.  The reference cells are taken by
uniformity at the block starts (`IsModel.exists_extend_uniformity`); the arity is raised past
their finite parts and those of the donor's labels by dominance at the floor `B`
(`IsModel.exists_extend_dominance`), whose last step gives `C`. -/
theorem IsModel.exists_referenceCells (x : R.Occurrence) {m : ℕ} (d : StageType.{u} α m)
    {γ : Ordinal.{u}} (hγ : γ < α) (N₀ : ℕ) :
    ∃ (y : R.Occurrence) (f : Fin x.arity ↪ Fin y.arity) (C : Fin y.type.card) (B : Ordinal.{u})
      (μ : Fin d.card → Ordinal.{u}),
      f.trans y.tuple = x.tuple ∧ x.arity + 1 + N₀ < y.arity ∧ γ ≤ B ∧ B < α ∧
        y.type.toCellScheme.gradedIndex C = (univ, y.arity) ∧ (B : Label.{u}) < y.type.label C ∧
        (∀ j, Order.IsSuccPrelimit (μ j) ∧
          ∀ o : Ordinal.{u}, d.label j = o → ∃ i < y.arity, o = μ j + i) ∧
        ∀ j, ∃ z, ∃ k < y.arity,
          y.type.label z = ((μ j + k : Ordinal.{u}) : Label.{u}) ∧ μ j + k ≤ B := by
  -- the block start and a bound on the finite part of each label of the donor
  have hblock (j : Fin d.card) : ∃ μ : Ordinal.{u}, (Order.IsSuccPrelimit μ ∧ μ < α) ∧
      ∃ D : ℕ, ∀ o : Ordinal.{u}, d.label j = o → ∃ i < D, o = μ + i := by
    rcases atStage_iff.mp (d.atStage j) with h | ⟨o, ho, h⟩ | h
    · exact ⟨0, ⟨Ordinal.isSuccPrelimit_zero, zero_le.trans_lt hγ⟩, 0,
        fun o ho ↦ by simp [h] at ho⟩
    · obtain ⟨i, hi⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0
        (Ordinal.mul_div_le o ω) (Ordinal.lt_mul_div_add o Ordinal.omega0_ne_zero)
      refine ⟨ω * (o / ω), ⟨Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _),
        (Ordinal.mul_div_le o ω).trans_lt ho⟩, i + 1, fun o' ho' ↦ ⟨i, i.lt_succ_self, ?_⟩⟩
      rw [← h] at ho'
      exact (WithTop.coe_injective (WithBot.coe_injective ho')).symm.trans hi
    · exact ⟨0, ⟨Ordinal.isSuccPrelimit_zero, zero_le.trans_lt hγ⟩, 0,
        fun o ho ↦ by simp [h] at ho⟩
  choose μ hμ D hD using hblock
  obtain ⟨y₁, f₁, K, B, hf₁, hγB, hBα, hanc⟩ :=
    hR.exists_extend_uniformity x hγ (List.ofFn μ) fun ν hν ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hν
      exact hμ j
  obtain ⟨y, f₂, hf₂, hy, C, hC, hBC⟩ :=
    hR.exists_extend_dominance y₁ hBα (x.arity + 1 + N₀ + K + univ.sup D)
  refine ⟨y, f₁.trans f₂, C, B, μ, by rw [Function.Embedding.trans_assoc, hf₂, hf₁], by omega,
    hγB, hBα, hC, hBC, fun j ↦ ⟨(hμ j).1, fun o ho ↦ ?_⟩, fun j ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hD j o ho
    have hDj : D j ≤ univ.sup D := le_sup (mem_univ j)
    exact ⟨i, by omega, rfl⟩
  · obtain ⟨z₁, k, hk, hz₁, hkB⟩ := hanc (μ j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨z, hz⟩ := Occurrence.exists_label_eq_of_trans_eq hR.isConsistent hf₂ z₁
    exact ⟨z, k, by omega, hz.trans hz₁, hkB⟩

/-! ### The private context -/

/-- **The private context of the ordinary construction**, from the uniformity and dominance
clauses alone: over an occurrence `x` and for a donor `d` (on `x.arity + 1` points in the ordinary
construction; the donor enters only through its labels, so any number `m` of points is allowed),
an occurrence `y` containing `x` as a literal face along `f`, of arity above `x.arity + 1` and at
least `N₀`, with a private cap `C` of graded index `(univ, y.arity)` labelled above `γ < α`, and
for every proper donor label a reference cell `z`: the donor label is the visibility replacement at
the threshold `y.arity` of the label of `z` with a value `i < y.arity`, that label is not
self-visible at the threshold, and it lies strictly below the label of the cap.

The reference cells are taken by uniformity at the block starts of the donor's labels, the arity
is raised past their finite parts by dominance at a floor above the reference cells and `γ`, and
the cap comes from the last dominance step (`IsModel.exists_referenceCells`).  The only hypothesis
on the stage is `γ < α`. -/
theorem IsModel.exists_privateContext (x : R.Occurrence) {m : ℕ} (d : StageType.{u} α m)
    {γ : Ordinal.{u}} (hγ : γ < α) (N₀ : ℕ) :
    ∃ (y : R.Occurrence) (f : Fin x.arity ↪ Fin y.arity) (C : Fin y.type.card),
      f.trans y.tuple = x.tuple ∧ x.arity + 1 < y.arity ∧ N₀ ≤ y.arity ∧
        y.type.toCellScheme.gradedIndex C = (univ, y.arity) ∧
        (γ : Label.{u}) < y.type.label C ∧
        ∀ (j : Fin d.card) (o : Ordinal.{u}), d.label j = o →
          ∃ z, ∃ i < y.arity, d.label j = visibilityReplace y.arity i (y.type.label z) ∧
            ¬ IsSelfVisible y.arity (y.type.label z) ∧ y.type.label z < y.type.label C := by
  obtain ⟨y, f, C, B, μ, hf, hn, hγB, -, hC, hBC, hμ, href⟩ := hR.exists_referenceCells x d hγ N₀
  refine ⟨y, f, C, hf, by omega, by omega, hC,
    lt_of_le_of_lt (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hγB)) hBC, fun j o ho ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := (hμ j).2 o ho
  obtain ⟨z, k, hk, hz, hkB⟩ := href j
  refine ⟨z, i, hi, ?_, ?_, ?_⟩ <;> rw [hz]
  · rw [ho, visibilityReplace_coe_add_natCast (hμ j).1 hk]
  · exact not_isSelfVisible_coe_add_natCast (hμ j).1 hk
  · exact lt_of_le_of_lt (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hkB)) hBC

/-- **The private context, anchored**: over an occurrence `x` and for a donor `d` (on
`x.arity + 1` points in the ordinary construction, on any positive number `m + 1` of points here),
an occurrence `y` containing `x` as a literal face along `f` (with its type restricting along `f`
to that of `x`), of arity above `x.arity + 1`, with a cell `C` of graded index `(univ, y.arity)`
labelled above `γ < α`, below which `d` is anchored in the type of `y`.  Only the uniformity,
high-arity-dominance, and exact-consistency clauses are used. -/
theorem IsModel.exists_privateContext_isAnchored (x : R.Occurrence) {m : ℕ}
    (d : StageType.{u} α (m + 1)) {γ : Ordinal.{u}} (hγ : γ < α) :
    ∃ (y : R.Occurrence) (f : Fin x.arity ↪ Fin y.arity) (C : Fin y.type.card),
      f.trans y.tuple = x.tuple ∧ StageType.restrictFace f y.type = some x.type ∧
        x.arity + 1 < y.arity ∧ y.type.toCellScheme.gradedIndex C = (univ, y.arity) ∧
        (γ : Label.{u}) < y.type.label C ∧ StageType.IsAnchored y.type C d := by
  obtain ⟨y, f, C, hf, hn, -, hC, hγC, hanc⟩ := hR.exists_privateContext x d hγ 0
  refine ⟨y, f, C, hf, Occurrence.restrictFace_eq_some_of_trans_eq hR.isConsistent hf, hn, hC,
    hγC, fun j _ hbot hlt ↦ ?_⟩
  induction hj : d.label j using recBotCoeTop with
  | bot => exact absurd hj hbot
  | coe o =>
    obtain ⟨z, i, hi, he, -, -⟩ := hanc j o hj
    exact ⟨z, i, hi.le, hj ▸ he⟩
  | top => exact absurd (hj ▸ hlt) not_top_lt

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.AnchoredDetermination
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactReceiving
-- import VaughtConjecture.Realization.CapToModel
-- import VaughtConjecture.Realization.PrivateContext

/-!
# Determination over anchored contexts: acquisition holds, determination fails

Roadmap, Layer 3 ((R2) and (R3) of the table of 3.4, exact residual and exact hollow-growth
receiving; the private context of 3.3); semantic contract, items 5 and 8.

`VaughtConjecture.Continuation.ExactReceiving` reduces (R2) and (R3), given (R1) for every model at
every limit stage, to receiving at the one-point cofaces in which the root is not a rigid core, and
reduces that to an acquisition statement about models and a determination statement about stage
types, for a predicate `P` on acquired contexts that it leaves undefined.  This file fixes the
predicate suggested by the private context of the ordinary construction, proves acquisition for it
from modelhood, and refutes determination for it.  The refutation is of this predicate, not of
(R2) or (R3).

**Templates with a donor.**  The private context is acquired for a given donor
(`Realization.IsModel.exists_privateContext` takes the donor as input), so the predicate takes the
donor: `P t' h d` for a context `t'` on `k` points, a face `h : Fin n ↪ Fin k` (the root), and a
one-point coface `d` of the root.

* **Donor acquisition** (`Realization.DonorAcquisition Q P`), a statement about models: in every
  model at a limit stage satisfying `Q`, every cover `c` of a stage type `t` and every one-point
  coface `d` of `t` give a cover `c'` of some `t'` along some `h` (`c' ∘ h = c`) with `P t' h d`.
* **Cutoff determination with a donor** (`Realization.CutoffDonorDetermination P`), a statement
  about stage types: at a limit stage, over every legal `t'` with face `t` along `h` and every
  legal one-point coface `d` of `t` in which the root is not a rigid core, if `P t' h d` then `d`
  is determined over `t'` along `h` within the receiving family, at a permitted cutoff, of some
  coface of `t'` (`StageType.IsDeterminedWithin`).

Given (R1) for every model at every limit stage (in the universes of the conclusion; stronger in
stage range than `Expansion.FiniteCutReceiving`, which covers the limit stages below `ω₁` in
universe `0` and does not supply it), (R2) follows from donor acquisition in the models with no
globally rigid core and cutoff determination with a donor
(`Realization.residualReceiving_of_cutoffDonorDetermination`), and (R3) for a predicate `H` from
donor acquisition in the models satisfying `H` with unbounded growth and the same determination
(`Realization.hollowReceiving_of_cutoffDonorDetermination`).  The rigid cofaces come from (R1);
determination is asked only at the cofaces in which the root is not a rigid core, and for every top
grade, so in the residual case it asks more than (R2) needs.  These are templates: they are
reductions only for a predicate for which both hypotheses are proved, and none is known.

**The anchored context.**  A stage type `t'` on `k` points is an **anchored context** for a
one-point type `d` on `n + 1` points (`StageType.IsAnchoredContext`) when `n + 1 < k` and `t'` has
a cell `C` of graded index `(univ, k)` (a **private cap**) labelled above every label of `d` other
than `⊤`, below which `d` is anchored (`StageType.IsAnchored`): every label of a new cell of `d`
that is neither `⊥` nor `⊤` is a visibility replacement at the threshold `k` of the label of a cell
of `t'`, its anchor.  So every proper label of a new cell of the donor is obtained from a label of
the context.

**Acquisition holds, from modelhood** (`Realization.IsModel.exists_isAnchoredContext`,
`Realization.donorAcquisition_isAnchoredContext`, for every `Q`): the anchored private context
(`Realization.IsModel.exists_privateContext_isAnchored`) with its floor above every proper label of
the donor.  It corresponds to the context of [Kni26, Lemma 8.1.1], clauses 3 (the anchors) and 4
(the private cap), where the cell of clause 4 is labelled above the labels of the donor other than
`⊤` (the lemma labels it `⊤` when the characteristic arity is infinite).  By label class:

* proper labels: the anchors are the reference cells, from uniformity, clause 4(b) of modelhood
  ([Kni26, Definition 3.2.1, clause 4(b)]);
* the private cap: from high-arity dominance, clause 4(c) ([Kni26, Definition 3.2.1,
  clause 4(c)]); it is a cell labelled above a requested floor, not necessarily `⊤`;
* `⊥`: anchoring asks nothing of a label `⊥`, and no clause is used;
* `⊤`: no clause of modelhood is used, and the context need not contain `⊤`.

Exact consistency is used by the private context.  Neither generalized saturation, nor the bottom
pattern, nor the absence of a rigid core, nor any growth hypothesis is used.

**Determination fails** (`AnchoredDeterminationCounterexample.not_cutoffDonorDetermination`): at
every limit stage, over the empty root, with the donor on one point whose only cell is an apex
labelled `⊤` (the root is not a rigid core in it), the legal two-point context obtained by capping
a legal type with a cell of graded index `(univ, 2)` is an anchored context, and over it the donor
is determined neither within the receiving family of any coface at any permitted cutoff nor within
the stage types on the scheme of any coface.  The context
is top-free, and nothing in a top-free context forces a top.  What fails is the class `⊤`.
Determination at a cutoff persists at every larger cutoff
(`StageType.IsDeterminedWithin.receivingFamily_of_le`), and at a cutoff above every label of the
coface other than `⊤` the members of its receiving family agree with it at every cell not labelled
`⊤` (the definition of the receiving family).  So in the cutoff form the labels `⊥` and the proper
labels, the anchors included, are fixed by the cutoff, and determination concerns only the top
cells.  The reading of the proper labels of the donor against their anchors by a gate (the gated
extensions of `VaughtConjecture.Extension.GatedExtension`, whose universal form fails,
`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`) is not needed in this form.

**The obstruction: without an available private top no new top is forced.**  Let `D'` be a stage
type on `k + 1` points with face `t'` along the initial segment.  A **private top available to a new
cell** of `D'` (`StageType.HasAvailablePrivateTop`) is a cell labelled `⊤` whose scope avoids the
new point and lies in the scope of a cell of the same grade containing it; by availability some
cell of that graded index is then labelled `⊤`.  If `D'` has none, capping the new cells (those
whose scope contains the new point) at an ordinal above every proper label and the cutoff keeps
the labels lawful (`StageType.capThrough`, `CellScheme.Rows.IsLawful.min_const_of_mem_scope`):
locality at a new cell is capped, and locality at a private cell is unchanged.  The capped type is
in the receiving family of `D'` and has face `t'`, so no one-point type with a new cell labelled
`⊤` is determined over `t'` within the receiving family of `D'` at any permitted cutoff
(`StageType.not_isDeterminedWithin_receivingFamily_of_not_hasAvailablePrivateTop`), nor within the
stage types on its scheme.  A coface in which the root is not a rigid core has a new cell labelled
`⊤` (`StageType.exists_new_top_of_not_isRigidCoreIn`).

**What a predicate must have.**

* *Necessary* (`Realization.CutoffDonorDetermination.exists_hasAvailablePrivateTop`): if cutoff
  determination with a donor holds for `P`, then over every legal `t'` with `P t' h d` at a
  non-rigid coface `d`, some coface `D'` of `t'` has face `d` along `h` followed by the new point
  and a private top available to a new cell; in particular `t'` is not top-free
  (`Realization.CutoffDonorDetermination.not_isTopFree`).  The private cells of `D'` are the cells
  of `t'`.  For a realization with top-grade supremum `K` every cell labelled `⊤` of the type of a
  cover has grade at most `K` (`Realization.Covers.label_ne_top_of_topGradeSup_eq`).  So,
  combining the two informally (no single statement is compiled), in the residual case the
  available top is a cell of grade at most `K` of an acquired context, and the private cap, of
  grade the arity of the context, is not it once the arity exceeds `K`.
* *Sufficient* (`StageType.isDeterminedWithin_receivingFamily_of_isRigidCoreIn_castSucc`): if
  some legal coface `D'` of `t'` has face `d` along `h` followed by the new point and the private
  face is a rigid core of `D'`, then `d` is determined over `t'` along `h` within the receiving
  family of `D'` at a cutoff above its proper labels; so cutoff determination with a donor holds for
  the predicate asking for such a coface (`Realization.cutoffDonorDetermination_isRigidContext`).
  This is the rigid-core instance along `h`; it moves the whole content into acquisition, which is
  not proved for it, so it is a diagnosis, not a reduction.

`VaughtConjecture.Continuation.AvailableTopDetermination` builds the necessary condition into the
predicate (the anchored context with a top), proves acquisition for it under the coatom extension
property, refutes determination for it, and sharpens the necessary condition: at a limit stage,
over a legal context, the top grade of the context must be at least the grade of every new top of
the non-rigid donor.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Finset Label

variable {α : Ordinal.{u}} {n k : ℕ}

namespace StageType

/-! ### Available private tops -/

/-- A point other than the last lies in the initial segment. -/
private theorem mem_range_castSuccEmb {x : Fin (k + 1)} (hx : x ≠ Fin.last k) :
    x ∈ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)) :=
  Fin.exists_castSucc_eq.mpr hx

/-- A cell whose scope avoids the last point is visible through the initial segment. -/
private theorem mem_visibleCells_castSuccEmb {D : StageType.{u} α (k + 1)} {s : Fin D.card}
    (hs : Fin.last k ∉ D.toCellScheme.scope s) : s ∈ D.visibleCells Fin.castSuccEmb :=
  Scheme.mem_visibleCells.mpr fun _ hx ↦ mem_range_castSuccEmb fun h ↦ hs (h ▸ hx)

/-- A stage type `D` on `k + 1` points has a **private top available to a new cell**: a cell
labelled `⊤` whose scope avoids the new (last) point and lies in the scope of a cell of the same
grade containing it. -/
def HasAvailablePrivateTop (D : StageType.{u} α (k + 1)) : Prop :=
  ∃ s s', D.toCellScheme.scope s ⊆ D.toCellScheme.scope s' ∧
    D.toCellScheme.grade s = D.toCellScheme.grade s' ∧ Fin.last k ∉ D.toCellScheme.scope s ∧
      Fin.last k ∈ D.toCellScheme.scope s' ∧ D.label s = ⊤

/-- **Over a top-free private face no private top is available**: a cell whose scope avoids the
new point is a cell of the face along the initial segment. -/
theorem not_hasAvailablePrivateTop_of_isTopFree {t' : StageType.{u} α k}
    {D' : StageType.{u} α (k + 1)} (hD' : restrictFace Fin.castSuccEmb D' = some t')
    (ht' : t'.IsTopFree) : ¬ D'.HasAvailablePrivateTop := by
  rintro ⟨s, -, -, -, hs, -, htop⟩
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D' _).mp hD'
  have hmem : s ∈ Set.range (D'.cellMap Fin.castSuccEmb) := by
    rw [Scheme.range_cellMap]
    exact mem_visibleCells_castSuccEmb hs
  obtain ⟨i, rfl⟩ := hmem
  exact ht' i htop

/-- **A non-rigid coface has a new top**: if the root of a one-point type `d` is not a rigid core
of it, some cell of `d` whose scope contains the new point is labelled `⊤`.  A top cell missing
from an admissible top support containing the top cells of the root is not a cell of the root. -/
theorem exists_new_top_of_not_isRigidCoreIn {d : StageType.{u} α (n + 1)}
    (hnr : ¬ d.IsRigidCoreIn Fin.castSuccEmb) :
    ∃ j, Fin.last n ∈ d.toCellScheme.scope j ∧ d.label j = ⊤ := by
  simp only [IsRigidCoreIn, not_forall] at hnr
  obtain ⟨H, -, hcore, j, hj, hjH⟩ := hnr
  exact ⟨j, by_contra fun hl ↦ hjH (hcore j (mem_visibleCells_castSuccEmb hl) hj), hj⟩

/-! ### Capping the new cells -/

/-- **No determination without an available private top.**  At a limit stage, let `D'` have face
`t'` along the initial segment and no private top available to a new cell, and let `d` have a new
cell labelled `⊤`.  Then for every `h` and every permitted cutoff `δ`, `d` is not determined over
`t'` along `h` within the receiving family of `D'` at `δ`.  Capping the new cells of `D'` at an
ordinal above `δ` and above every proper label of `D'` is lawful (`StageType.capThrough`), keeps
the face `t'` and the receiving family, and lowers the top of `d` to an ordinal. -/
theorem not_isDeterminedWithin_receivingFamily_of_not_hasAvailablePrivateTop
    (hα : Order.IsSuccLimit α) {t' : StageType.{u} α k} {D' : StageType.{u} α (k + 1)}
    (hD' : restrictFace Fin.castSuccEmb D' = some t') (hav : ¬ D'.HasAvailablePrivateTop)
    {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)}
    (hd : ∃ j, Fin.last n ∈ d.toCellScheme.scope j ∧ d.label j = ⊤) {δ : Label.{u}}
    (hδ : IsPermittedCutoff α δ) :
    ¬ IsDeterminedWithin (receivingFamily D' δ) t' h d := by
  intro hdet
  obtain ⟨o₀, ho₀, rfl⟩ := isPermittedCutoff_iff.mp hδ
  obtain ⟨o, hoα, ho⟩ := D'.exists_label_le hα.bot_lt
  obtain ⟨c, hoc, hcα, hc⟩ := exists_lt_lt_isSelfVisible hα.isSuccPrelimit (max_lt hoα ho₀) (k + 1)
  have hoc' : ((o : Ordinal.{u}) : Label.{u}) ≤ c := by
    exact_mod_cast (le_max_left o o₀).trans hoc.le
  have ho₀c : ((o₀ : Ordinal.{u}) : Label.{u}) ≤ c := by
    exact_mod_cast (le_max_right o o₀).trans hoc.le
  set q := D'.capThrough (Fin.last k) c hc hcα fun s s' h₁ h₂ h₃ h₄ ↦
    (ho s fun htop ↦ hav ⟨s, s', h₁, h₂, h₃, h₄, htop⟩).trans hoc'
  have hq : q ∈ receivingFamily D' o₀ := by
    refine ⟨rfl, fun i j hij ↦ ?_⟩
    obtain rfl : i = j := Fin.ext hij
    -- unfold the label of `q` at `i` (`StageType.capThrough_label`) inside the cutoff
    change min (if Fin.last k ∈ D'.toCellScheme.scope i then min (D'.label i) c else D'.label i)
      _ = _
    split_ifs
    · rw [min_assoc, min_eq_right ho₀c]
    · rfl
  have hqt : restrictFace Fin.castSuccEmb q = some t' := by
    rw [restrictFace_capThrough fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne hi]
    exact hD'
  obtain ⟨j, hjs, hjt⟩ := hd
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D' _).mp
    (hdet D' (self_mem_receivingFamily D' _) hD')
  obtain ⟨hf', hq'⟩ := (restrictFace_eq_some_iff q _).mp (hdet q hq hqt)
  -- the cell of `D'` under `j` contains the new point and is labelled `⊤`
  have hlast : Fin.last k ∈ D'.toCellScheme.scope (D'.cellMap (extendByLast h) j) := by
    have hm := Scheme.map_comap_scope D'.toScheme (extendByLast h) j
    rw [← hm, ← extendByLast_last h]
    exact mem_map_of_mem _ hjs
  set x := D'.cellMap (extendByLast h) j
  have hl := label_congr hq' (i := j) (j := j) rfl
  -- `q` has the scheme of `D'`, so its cell under `j` is `x`; unfold its label there, and the
  -- label of `d` at `j` as that of `D'` at `x`
  change (if Fin.last k ∈ D'.toCellScheme.scope x then min (D'.label x) c else D'.label x) =
    D'.label x at hl
  change D'.label x = ⊤ at hjt
  simp only [hlast, ↓reduceIte, hjt, min_top_left] at hl
  exact WithBot.coe_injective.ne WithTop.coe_ne_top hl

/-- **No determination by a scheme without an available private top**: under the hypotheses of
`not_isDeterminedWithin_receivingFamily_of_not_hasAvailablePrivateTop`, `d` is not determined
within the stage types on the scheme of `D'` either, which contain its receiving families. -/
theorem not_isDeterminedWithin_saturationFamily_of_not_hasAvailablePrivateTop
    (hα : Order.IsSuccLimit α) {t' : StageType.{u} α k} {D' : StageType.{u} α (k + 1)}
    (hD' : restrictFace Fin.castSuccEmb D' = some t') (hav : ¬ D'.HasAvailablePrivateTop)
    {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)}
    (hd : ∃ j, Fin.last n ∈ d.toCellScheme.scope j ∧ d.label j = ⊤) :
    ¬ IsDeterminedWithin (saturationFamily D'.toScheme) t' h d := fun hdet ↦
  not_isDeterminedWithin_receivingFamily_of_not_hasAvailablePrivateTop hα hD' hav hd
    (isPermittedCutoff_iff.mpr ⟨0, hα.bot_lt, rfl⟩)
    (hdet.mono (receivingFamily_subset_saturationFamily (d := D') rfl _))

/-! ### A rigid context determines -/

/-- A **rigid context** for `d` along `h`: some legal coface of `t'` has face `d` along `h`
followed by the new point, and the private face is a rigid core of it. -/
def IsRigidContext (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (d : StageType.{u} α (n + 1)) :
    Prop :=
  ∃ D' ∈ t'.cofaces, restrictFace (extendByLast h) D' = some d ∧
    D'.IsRigidCoreIn Fin.castSuccEmb

/-! ### The anchored context -/

/-- A stage type `t'` on `k` points is an **anchored context** for a one-point type `d` on `n + 1`
points: `n + 1 < k`, and some cell `C` of `t'` of graded index `(univ, k)`, labelled above every
label of `d` other than `⊤`, has `d` anchored below it (`StageType.IsAnchored`). -/
def IsAnchoredContext (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1)) : Prop :=
  n + 1 < k ∧ ∃ C : Fin t'.card, t'.toCellScheme.gradedIndex C = (univ, k) ∧
    (∀ j, d.label j ≠ ⊤ → d.label j < t'.label C) ∧ IsAnchored t' C d

end StageType

namespace Realization

variable {M : Type w} {R : Realization.{u, w} α M}

/-! ### Templates with a donor -/

/-- **Donor acquisition** for a predicate `P` on contexts and donors, in the models satisfying
`Q`: in every model at a limit stage satisfying `Q`, every cover `c` of a stage type `t` and every
one-point coface `d` of `t` give a cover `c'` of some `t'` along some `h` (`c' ∘ h = c`) with
`P t' h d`.  A statement about models. -/
structure DonorAcquisition (Q : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop)
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop) : Prop where
  /-- Every cover and donor give a cover of an acquired context. -/
  exists_context ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ :
    Order.IsSuccLimit α → R.IsModel → Q R →
      ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c → ∀ d ∈ t.cofaces,
        ∃ (k : ℕ) (t' : StageType.{u} α k) (c' : Fin k → M) (h : Fin n ↪ Fin k),
          R.Covers t' c' ∧ c' ∘ h = c ∧ P t' h d

/-- **Cutoff determination with a donor** for `P`, a statement about stage types: at a limit
stage, over every legal `t'` with face `t` along `h`, every legal one-point coface `d` of `t` in
which the root is not a rigid core, with `P t' h d`, is determined over `t'` along `h` within the
receiving family, at a permitted cutoff, of some coface of `t'`. -/
structure CutoffDonorDetermination (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k →
    (Fin n ↪ Fin k) → StageType.{u} α (n + 1) → Prop) : Prop where
  /-- Every non-rigid coface with an acquired context is determined at a cutoff. -/
  exists_coface ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
    (d : StageType.{u} α (n + 1)) :
    Order.IsSuccLimit α → t'.IsLegal → P t' h d → ∀ t : StageType.{u} α n,
      StageType.restrictFace h t' = some t → d ∈ t.cofaces →
        ¬ d.IsRigidCoreIn Fin.castSuccEmb →
          ∃ D' ∈ t'.cofaces, ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
            StageType.IsDeterminedWithin (StageType.receivingFamily D' δ) t' h d

/-- **Receiving at a non-rigid coface from an acquired context and cutoff determination**: in a
model with finite-cut receiving at a limit stage, a cover of an acquired context `t'` with
`P t' h d` over the cover `c` of `t`, together with cutoff determination with a donor for `P`,
realizes the non-rigid coface `d` over `c`. -/
theorem exists_covers_snoc_of_cutoffDonorDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop}
    (hdet : CutoffDonorDetermination.{u} P) (hα : Order.IsSuccLimit α) (hR : R.IsModel)
    (hrec : R.HasFiniteCutReceiving) {t : StageType.{u} α n} {c : Fin n → M} (hc : R.Covers t c)
    {d : StageType.{u} α (n + 1)} (hd : d ∈ t.cofaces) (hnr : ¬ d.IsRigidCoreIn Fin.castSuccEmb)
    (hctx : ∃ (k : ℕ) (t' : StageType.{u} α k) (c' : Fin k → M) (h : Fin n ↪ Fin k),
      R.Covers t' c' ∧ c' ∘ h = c ∧ P t' h d) :
    ∃ y : M, R.Covers d (Fin.snoc c y) := by
  obtain ⟨k, t', c', h, hc', hcc', hP⟩ := hctx
  obtain ⟨D', hD', δ, hδ, hdet'⟩ := hdet.exists_coface t' h d hα (hR.isLegal _ _ hc'.eval_eq) hP t
    (restrictFace_of_covers hR.isConsistent hc hc' hcc') hd hnr
  rw [← hcc']
  exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
    (hrec.realizesOver_receivingFamily hc' hD' hδ) hdet'

/-- **(R2) from (R1), donor acquisition, and cutoff determination with a donor**, for any `P`.
(R1) is assumed for every model at every limit stage, in the universes of the conclusion: stronger
in stage range than `Expansion.FiniteCutReceiving` (limit stages below `ω₁`, universe `0`), which
does not supply it.  A template: no predicate is known for which both hypotheses hold. -/
theorem residualReceiving_of_cutoffDonorDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop}
    (hrec : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving)
    (hacq : DonorAcquisition.{u, w} (fun {α} {M} R ↦ ¬ ∃ (k : ℕ) (p : StageType.{u} α k)
      (c : Fin k → M), R.Covers p c ∧ R.IsGloballyRigidCore c) P)
    (hdet : CutoffDonorDetermination.{u} P) : ResidualReceiving.{u, w} :=
  ResidualReceiving.of_not_isRigidCoreIn hrec fun _ _ _ _ hα hR hcore _ _ t c hc d hd _ hnr ↦
    exists_covers_snoc_of_cutoffDonorDetermination hdet hα hR (hrec hα hR) hc hd hnr
      (hacq.exists_context hα hR hcore t c hc d hd)

/-- **(R3) from (R1), donor acquisition, and cutoff determination with a donor**, for any `P` and
any predicate `H` on models (for instance `Realization.IsCoverHollowAtBlock`, or its restriction
`Realization.IsCoverHollowWithoutRigidCoreAtBlock` in `Continuation/RestrictedHollow`).  (R1) is
assumed for every model at every limit stage, in the universes of the conclusion: stronger in stage
range than
`Expansion.FiniteCutReceiving` (limit stages below `ω₁`, universe `0`), which does not supply it.
A template: no predicate is known for which both hypotheses hold. -/
theorem hollowReceiving_of_cutoffDonorDetermination
    {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop}
    (hrec : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving)
    (hacq : DonorAcquisition.{u, w} (fun R ↦ H R ∧ R.topGradeSup = ⊤) P)
    (hdet : CutoffDonorDetermination.{u} P) : HollowReceiving.{u, w} H :=
  HollowReceiving.of_not_isRigidCoreIn hrec fun _ _ _ hα hR hH htop _ t c hc d hd hnr ↦
    exists_covers_snoc_of_cutoffDonorDetermination hdet hα hR (hrec hα hR) hc hd hnr
      (hacq.exists_context hα hR ⟨hH, htop⟩ t c hc d hd)

/-! ### What determination needs -/

/-- **Determination needs an available private top**: if cutoff determination with a donor holds
for `P` at a limit stage, then over every legal `t'` with face `t` along `h`, and every legal
non-rigid one-point coface `d` of `t` with `P t' h d`, some coface `D'` of `t'` has face `d` along
`h` followed by the new point and a private top available to a new cell. -/
theorem CutoffDonorDetermination.exists_hasAvailablePrivateTop
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop}
    (hdet : CutoffDonorDetermination.{u} P) (hα : Order.IsSuccLimit α) {t' : StageType.{u} α k}
    (ht' : t'.IsLegal) {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)} (hP : P t' h d)
    {t : StageType.{u} α n} (ht : StageType.restrictFace h t' = some t) (hd : d ∈ t.cofaces)
    (hnr : ¬ d.IsRigidCoreIn Fin.castSuccEmb) :
    ∃ D' ∈ t'.cofaces, StageType.restrictFace (extendByLast h) D' = some d ∧
      D'.HasAvailablePrivateTop := by
  obtain ⟨D', hD', δ, hδ, hdet'⟩ := hdet.exists_coface t' h d hα ht' hP t ht hd hnr
  refine ⟨D', hD', hdet' D' (StageType.self_mem_receivingFamily D' δ) hD'.2, by_contra fun hav ↦ ?_⟩
  exact StageType.not_isDeterminedWithin_receivingFamily_of_not_hasAvailablePrivateTop hα hD'.2
    hav (StageType.exists_new_top_of_not_isRigidCoreIn hnr) hδ hdet'

/-- **Determination needs a top in the context**: under cutoff determination with a donor for `P`,
a legal `t'` with `P t' h d` at a non-rigid coface `d` of its face along `h` is not top-free. -/
theorem CutoffDonorDetermination.not_isTopFree
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop}
    (hdet : CutoffDonorDetermination.{u} P) (hα : Order.IsSuccLimit α) {t' : StageType.{u} α k}
    (ht' : t'.IsLegal) {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)} (hP : P t' h d)
    {t : StageType.{u} α n} (ht : StageType.restrictFace h t' = some t) (hd : d ∈ t.cofaces)
    (hnr : ¬ d.IsRigidCoreIn Fin.castSuccEmb) : ¬ t'.IsTopFree := fun htf ↦
  let ⟨_, hD', _, hav⟩ := hdet.exists_hasAvailablePrivateTop hα ht' hP ht hd hnr
  StageType.not_hasAvailablePrivateTop_of_isTopFree hD'.2 htf hav

/-- **Cutoff determination with a donor holds for rigid contexts**
(`StageType.IsRigidContext`): the rigid-core instance along a face, at a cutoff above every
label of the coface other than `⊤`.  A diagnosis, not a reduction: acquisition of rigid contexts
is not proved. -/
theorem cutoffDonorDetermination_isRigidContext :
    CutoffDonorDetermination.{u} fun t' h d ↦ t'.IsRigidContext h d where
  exists_coface _ _ _ t' h d hα _ hP _ _ _ _ := by
    obtain ⟨D', hD', hD'd, hrig⟩ := hP
    obtain ⟨δ, hδα, hδ⟩ := D'.exists_lt_forall_label_lt hα
    exact ⟨D', hD', δ, isPermittedCutoff_iff.mpr ⟨δ, hδα, rfl⟩,
      StageType.isDeterminedWithin_receivingFamily_of_isRigidCoreIn_castSucc hD'.1 hD'.2 hD'd
        hrig hδ⟩

/-- **For a realization with top-grade supremum `K`, a cell of grade above `K` of the type of a
cover is not `⊤`.**  No modelhood is assumed.  So in the residual case the private cap of an
acquired context, of grade the arity of the context, is a proper label or `⊥` once that arity
exceeds `K`. -/
theorem Covers.label_ne_top_of_topGradeSup_eq {t' : StageType.{u} α k} {c' : Fin k → M}
    (hc' : R.Covers t' c') {K : ℕ} (hK : R.topGradeSup = K) {j : Fin t'.card}
    (hj : K < t'.toCellScheme.grade j) : t'.label j ≠ ⊤ := fun htop ↦ by
  have hle : t'.topGrade ≤ K := by
    have := (⟨k, ⟨c', hc'.injective⟩, t', hc'.eval_eq⟩ : R.Occurrence).topGrade_le_topGradeSup
    rw [hK] at this
    exact_mod_cast this
  exact absurd ((StageType.grade_le_topGrade htop).trans hle) hj.not_ge

/-! ### Acquisition of anchored contexts -/

/-- **Acquisition of an anchored context**: in a model at a nonzero stage, every cover `c` of `t`
and every one-point type `d` over it give a cover `c'` of an anchored context `t'` for `d` along
some `h` with `c' ∘ h = c`.  The anchored private context
(`Realization.IsModel.exists_privateContext_isAnchored`) at a floor above every label of `d` other
than `⊤`; it uses uniformity, high-arity dominance, and exact consistency. -/
theorem IsModel.exists_isAnchoredContext (hR : R.IsModel) (hα : 0 < α)
    {t : StageType.{u} α n} {c : Fin n → M} (hc : R.Covers t c) (d : StageType.{u} α (n + 1)) :
    ∃ (k : ℕ) (t' : StageType.{u} α k) (c' : Fin k → M) (h : Fin n ↪ Fin k),
      R.Covers t' c' ∧ c' ∘ h = c ∧ t'.IsAnchoredContext d := by
  obtain ⟨o, hoα, ho⟩ := d.exists_label_le hα
  obtain ⟨y, f, C, hf, -, hn, hC, hoC, hanc⟩ :=
    hR.exists_privateContext_isAnchored ⟨n, ⟨c, hc.injective⟩, t, hc.eval_eq⟩ d hoα
  refine ⟨y.arity, y.type, y.tuple, f, covers_of_eval _ y.eval_tuple, ?_, hn, C, hC,
    fun j hj ↦ (ho j hj).trans_lt hoC, hanc⟩
  funext i
  exact DFunLike.congr_fun hf i

/-- **Donor acquisition holds for anchored contexts**, in the models satisfying any `Q`: modelhood
alone suffices. -/
theorem donorAcquisition_isAnchoredContext
    (Q : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop) :
    DonorAcquisition.{u, w} Q fun t' _ d ↦ t'.IsAnchoredContext d where
  exists_context _ _ _ hα hR _ _ _ _ hc d _ := hR.exists_isAnchoredContext hα.bot_lt hc d

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Extension.FamilyCofaces
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Apex
-- import VaughtConjecture.Extension.PinnedExtension
-- import VaughtConjecture.Realization.Families
-- import VaughtConjecture.Stage.Cap

/-!
# Nonempty uniformity and dominance instances from coatom extensions

Roadmap, Layer 3, 3.4 (the cap-to-model theorem, and the apex of row 6 of the table); semantic
contract, item 5 (the four unchanged extension families).

At a stage `α` that is zero or a limit, for a legal stage type `p` on `n` points and `γ < α`:

* **uniformity** [Kni26, Lemma 4.4.2] (`StageType.nonempty_cofaces_inter_uniformityFamily`): some
  coface of `p` has a label in `[γ, γ + ω)`, under the coatom extension property
  `StageType.HasCoatomExtensions α`.  No hypothesis on `γ` is used.
* **high-arity dominance** [Kni26, Lemma 4.4.3]
  (`StageType.nonempty_cofaces_inter_dominanceFamily`): some coface of `p` has a label above `γ`
  at a cell of grade `n + 1`, under the coatom extension property with apex
  `StageType.HasApexCoatomExtensions α`.

Neither uses top-freeness of `p`.

**The donor.**  A legal stage type on one point with a single cell, of grade `1`, carrying any
label `c < α` self-visible at `1` (`StageType.exists_onePoint_label`).  It is the cell-less stage
type on one point, legal below the full grade, with the apex added (`StageType.addApex`), a cell
labelled `⊤`, and then capped at `c` ([Kni26, Lemma 2.5.8],
`CellScheme.Rows.IsLawful.min_const_of_isSelfVisible`).  The one-point scheme with the bottom rows
(`Scheme.onePoint`) does not do: a cell whose row is bottom at itself has the bottom label in every
lawful section (`CellScheme.Rows.IsLawful.eq_bot_of_row_self_eq_bot`), so the one-point extension
`StageType.exists_extension` gives no control over labels.

The same construction is exposed as a definition: the one-point apex type
(`StageType.onePointApex`) capped at `c` (`StageType.cap`), whose scheme is the same for every `c`
and whose single cell carries the label `c` (`StageType.onePointApex_cap_label`).

**Uniformity.**  The exact pinned extension (`StageType.exists_pinned_extension`) of `p` over the
empty face, with the donor of a label `c ∈ (γ, γ + ω)`, is a coface of `p` whose face along the new
point is the donor, so it has the label `c`.

**Dominance.**  The plain coatom extension property gives no control over the label of a cell of
full grade.  The exact pinned extension with apex (`StageType.exists_pinned_extension_apex`) is
the induction of `StageType.exists_pinned_extension` with the apex form of the coatom extension at
its last step; the apex is a cell of full scope and grade `n + 1` whose label is the largest,
hence at least the label `c > γ` of the donor.  The apex survives the final reindexing along a
bijection of points (`StageType.exists_apex_of_reindex`).  For `n = 0` the donor is itself the
coface.

**The coface instances.**  With the amalgam over the empty face, which is the same pinned
extension of `p` over the empty face read along the last point, these give the coface instances
`StageType.HasNonemptyCofaceInstances α` under the coatom extension property with apex
(`StageType.HasNonemptyCofaceInstances.of_hasApexCoatomExtensions`).

## Placement

This file belongs to Layer 3, 3.4, of `roadmap/README.md`.

## References

The nonemptiness of the uniformity and dominance instances is [Kni26, Lemmas 4.4.2 and 4.4.3];
the coatom extension with apex is [Kni26, Corollary 4.3.22]; capping is [Kni26, Lemma 2.5.8].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ}

/-! ### A one-point stage type with a prescribed label -/

/-- The scheme on one point with no cells: legal below the full grade, since every graded face has
a positive grade. -/
def cellless : Scheme.{u} 1 where
  card := 0
  toCellScheme := ⟨univ, Geometry.intervalPlan univ, Fin.elim0, Fin.elim0⟩
  rows := CellScheme.Rows.bot _

theorem isLegalBelowFullGrade_cellless : cellless.{u}.IsLegalBelowFullGrade where
  isWellFormed := ⟨rfl, ⟨inferInstance, Geometry.isPlan_intervalPlan _, fun d ↦ d.elim0⟩⟩
  isCoded s := s.elim0
  isConsistent := CellScheme.Rows.isConsistent_bot
  isBountiful := CellScheme.Rows.isBountiful_bot
  grade_lt d := d.elim0
  exists_gradedIndex_eq _ hX hX1 := absurd hX.2.1 (by omega)

/-- **The one-point apex type**: the cell-less stage type on one point (legal below the full
grade), with the apex added (`StageType.addApex`), a single cell of full scope and grade `1`
labelled with the formal top.  Its scheme does not depend on any label. -/
noncomputable def onePointApex : StageType.{u} α 1 :=
  StageType.addApex (t := ⟨cellless, fun _ ↦ ⊥, isLegalBelowFullGrade_cellless.isWellFormed,
    isLegalBelowFullGrade_cellless.isCoded, CellScheme.Rows.isLawful_const_bot,
    fun _ ↦ atStage_bot⟩) isLegalBelowFullGrade_cellless one_pos

/-- The one-point apex type has a single cell. -/
@[simp] theorem card_onePointApex : (onePointApex (α := α)).card = 1 :=
  rfl

/-- The one-point apex type is legal. -/
theorem isLegal_onePointApex : (onePointApex (α := α)).IsLegal :=
  isLegal_addApex _ one_pos

/-- The single cell of the one-point apex type has grade `1`. -/
theorem onePointApex_grade (i : Fin (onePointApex (α := α)).card) :
    (onePointApex (α := α)).toCellScheme.grade i = 1 := by
  obtain rfl : i = Fin.last _ := Fin.ext (Nat.lt_one_iff.mp i.2)
  exact Scheme.appendFullCellScheme_grade_last _ _

/-- The single cell of the one-point apex type is labelled with the formal top. -/
@[simp] theorem onePointApex_label (i : Fin (onePointApex (α := α)).card) :
    (onePointApex (α := α)).label i = ⊤ := by
  obtain rfl : i = Fin.last _ := Fin.ext (Nat.lt_one_iff.mp i.2)
  exact addApex_label_last _ _

/-- **The one-point apex type capped at `c`**, for `c < α` self-visible at `1`: the scheme of the
one-point apex type with its single cell labelled `c` (`StageType.cap`). -/
@[simp] theorem onePointApex_cap_label {c : Ordinal.{u}} (hc : IsSelfVisible 1 (c : Label.{u}))
    (hcα : c < α) (i : Fin ((onePointApex (α := α)).cap c hc hcα).card) :
    ((onePointApex (α := α)).cap c hc hcα).label i = c :=
  -- the cell of the capped type is the cell of the apex type (`StageType.cap_toScheme`)
  (congrArg (min · (c : Label.{u})) (onePointApex_label (α := α) i)).trans (min_top_left _)

/-- **A legal one-point stage type with a prescribed label**: for `c < α` self-visible at `1`,
some legal stage type on one point has a cell of grade `1` labelled `c`. -/
theorem exists_onePoint_label {c : Ordinal.{u}} (hc : IsSelfVisible 1 (c : Label.{u}))
    (hcα : c < α) :
    ∃ d : StageType.{u} α 1, d.IsLegal ∧ ∃ i, d.toCellScheme.grade i = 1 ∧ d.label i = c := by
  set t0 : StageType.{u} α 1 := ⟨cellless, fun _ ↦ ⊥, isLegalBelowFullGrade_cellless.isWellFormed,
    isLegalBelowFullGrade_cellless.isCoded, CellScheme.Rows.isLawful_const_bot,
    fun _ ↦ atStage_bot⟩
  set t := t0.addApex isLegalBelowFullGrade_cellless one_pos
  have hgr (d : Fin t.card) : t.toCellScheme.grade d ≤ 1 :=
    (t.isWellFormed.isWellFormed.grade_le_card d).trans ((card_le_univ _).trans_eq (by simp))
  refine ⟨⟨t.toScheme, fun d ↦ min (t.label d) c, t.isWellFormed, t.isCoded,
    t.isLawful.min_const_of_isSelfVisible hgr hc, fun _ ↦ .inl ((min_le_right _ _).trans_lt ?_)⟩,
    isLegal_addApex _ one_pos, Fin.last _, Scheme.appendFullCellScheme_grade_last _ _, ?_⟩
  · exact_mod_cast hcα
  · -- the label of the capped type at the apex is `min ⊤ c`
    change min (t.label (Fin.last _)) _ = _
    rw [addApex_label_last, min_top_left]

/-- A legal stage type on one point is a coface of the stage type on no points. -/
theorem mem_cofaces_of_zero {p : StageType.{u} α 0} {d : StageType.{u} α 1} (hd : d.IsLegal) :
    d ∈ p.cofaces := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (d.isSome_restrictFace_of_zero Fin.castSuccEmb)
  exact ⟨hd, hq.trans (congrArg some (eq_of_zero q p))⟩

/-- A face of a stage type carries its labels and grades on cells of the stage type. -/
theorem exists_label_eq_of_restrictFace_eq {Q : StageType.{u} α n} {g : Fin m ↪ Fin n}
    {d : StageType.{u} α m} (h : restrictFace g Q = some d) (i : Fin d.card) :
    ∃ j, Q.label j = d.label i ∧ Q.toCellScheme.grade j = d.toCellScheme.grade i := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff Q g).mp h
  exact ⟨Q.cellMap g i, rfl, rfl⟩

/-- The pinned extension over the empty face of a one-point donor `d`: a coface of `p` with the
labels of `d`. -/
private theorem exists_pinned_extension_empty (hext : HasCoatomExtensions.{u} α)
    {p : StageType.{u} α n} (hp : p.IsLegal) {d : StageType.{u} α 1} (hd : d.IsLegal) :
    ∃ Q ∈ p.cofaces, restrictFace (extendByLast Function.Embedding.ofIsEmpty) Q = some d := by
  obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp
    (p.isSome_restrictFace_of_zero (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin n))
  obtain ⟨Q, hQ, hQp, hQd⟩ := exists_pinned_extension hext hp hp0 hd (mem_cofaces_of_zero hd).2
  exact ⟨Q, ⟨hQ, hQp⟩, hQd⟩

/-! ### Uniformity -/

/-- **Nonempty uniformity instances** [Kni26, Lemma 4.4.2]: under the coatom extension property at
a stage `α` that is zero or a limit, for `γ < α`, some coface of a legal stage type has a label in
`[γ, γ + ω)`.  The donor is the one-point stage type with a label in `(γ, γ + ω)` self-visible at
`1`. -/
theorem nonempty_cofaces_inter_uniformityFamily (hext : HasCoatomExtensions.{u} α)
    (hα : Order.IsSuccPrelimit α) {p : StageType.{u} α n} (hp : p.IsLegal) {γ : Ordinal.{u}}
    (hγα : γ < α) : (p.cofaces ∩ uniformityFamily γ).Nonempty := by
  obtain ⟨c, hγc, hcγ, hc⟩ := exists_lt_lt_isSelfVisible
    (Ordinal.isSuccLimit_add γ Ordinal.isSuccLimit_omega0).isSuccPrelimit
    (lt_add_of_pos_right γ Ordinal.omega0_pos) 1
  obtain ⟨d, hd, i, -, hdi⟩ :=
    exists_onePoint_label hc (hcγ.trans_le (Ordinal.add_omega0_le_of_isSuccPrelimit hα hγα))
  obtain ⟨Q, hQ, hQd⟩ := exists_pinned_extension_empty hext hp hd
  obtain ⟨j, hj, -⟩ := exists_label_eq_of_restrictFace_eq hQd i
  exact ⟨Q, hQ, j, by rw [hj, hdi]; exact_mod_cast hγc.le, by rw [hj, hdi]; exact_mod_cast hcγ⟩

/-! ### The pinned extension with apex -/

/-- **The apex survives reindexing**: if a reindexing of `t` along a bijection of points has a cell
of full scope and grade `j` carrying the largest label, so does `t`. -/
theorem exists_apex_of_reindex {t : StageType.{u} α k} (e : Fin k ≃ Fin k) {j : ℕ}
    (h : ∃ a, (t.reindex e).toCellScheme.gradedIndex a = (univ, j) ∧
      ∀ b, (t.reindex e).label b ≤ (t.reindex e).label a) :
    ∃ a, t.toCellScheme.gradedIndex a = (univ, j) ∧ ∀ b, t.label b ≤ t.label a := by
  obtain ⟨a, ha, hmax⟩ := h
  refine ⟨t.cellMap e.toEmbedding a, ?_, fun b ↦ ?_⟩
  · rw [← t.toScheme.map_comap_gradedIndex e.toEmbedding a]
    -- the scheme of `t.reindex e` is the restriction of the scheme of `t` along `e`
    change Prod.map _ id ((t.reindex e).toCellScheme.gradedIndex a) = _
    rw [ha]
    simp
  · obtain ⟨b, rfl⟩ := t.toScheme.surjective_cellMap_equiv e b
    exact hmax b

/-- **The exact pinned extension with apex** (row 6 of the table of Layer 3, 3.4, with the apex of
[Kni26, Corollary 4.3.22]): under the coatom extension property with apex, over a closed face `f`
of a legal `P` that is not onto, the one-point pinned extension of `P` exact over `f` can be taken
with a cell of full scope and full grade `n + 1` carrying the largest label.  The induction of
`exists_pinned_extension`, with the apex form at the last coatom step; the apex is carried through
the final reindexing (`exists_apex_of_reindex`). -/
theorem exists_pinned_extension_apex (hext : HasApexCoatomExtensions.{u} α)
    {P : StageType.{u} α n} (hP : P.IsLegal) {f : Fin m ↪ Fin n} {p : StageType.{u} α m}
    {d : StageType.{u} α (m + 1)} (hPf : restrictFace f P = some p) (hd : d.IsLegal)
    (hdp : restrictFace Fin.castSuccEmb d = some p) (hf : ¬ Function.Surjective f) :
    ∃ Q : StageType.{u} α (n + 1), Q.IsLegal ∧ restrictFace Fin.castSuccEmb Q = some P ∧
      restrictFace (extendByLast f) Q = some d ∧
      ∃ a, Q.toCellScheme.gradedIndex a = (univ, n + 1) ∧ ∀ e, Q.label e ≤ Q.label a := by
  induction hk : n - m using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    subst hk
    -- A point `x` outside the face whose addition keeps the face closed, as in
    -- `exists_pinned_extension`.
    have hfP : univ.map f ∈ P.toCellScheme.faces := ((restrictFace_eq_some_iff P f).mp hPf).1
    have hplan := P.isWellFormed.isWellFormed.isPlan
    rw [P.isWellFormed.ground_eq] at hplan
    have hne : univ.map f ≠ univ := fun he ↦ hf fun y ↦ by
      have hy : y ∈ univ.map f := he ▸ mem_univ y
      simpa using hy
    obtain ⟨x, hx, hxP⟩ := hplan.exists_insert_mem hfP hne
    have hx' : x ∉ Set.range f := fun ⟨i, hi⟩ ↦ hx (by simp [← hi])
    set f' := Fin.Embedding.snoc f hx'
    have hff' : Fin.castSuccEmb.trans f' = f := Fin.Embedding.init_snoc f hx'
    have hf'P : univ.map f' ∈ P.toCellScheme.faces := by rwa [Fin.Embedding.univ_map_snoc]
    have hPf' : restrictFace f' P = some (P.comap f' hf'P) := restrictFace_of_mem P f' hf'P
    have hp'p : restrictFace Fin.castSuccEmb (P.comap f' hf'P) = some p := by
      rw [restrictFace_trans P f' _ hPf', hff', hPf]
    have hface {Q : StageType.{u} α (n + 1)} {t : StageType.{u} α (m + 2)}
        (hQt : restrictFace (extendByLast f') Q = some t)
        (htd : restrictFace (extendByLast Fin.castSuccEmb) t = some d) :
        restrictFace (extendByLast f) Q = some d := by
      rw [← hff', ← extendByLast_trans, ← restrictFace_trans Q _ _ hQt, htd]
    by_cases hsurj : Function.Surjective f'
    · -- The last coatom step, in the apex form.
      obtain ⟨t, ht, htp', htd, hapex⟩ :=
        hext m _ d p (hP.restrictFace f' hPf') hd hp'p hdp
      obtain ⟨Q, hQ, hQP, hQt⟩ := exists_pinned_extension_of_surjective hsurj hPf' ht htp'
      refine ⟨Q, hQ, hQP, hface hQt htd, ?_⟩
      obtain rfl : n = m + 1 := le_antisymm
        (by simpa using Fintype.card_le_of_surjective f' hsurj)
        (by simpa using Fintype.card_le_of_embedding f')
      set E := Equiv.ofBijective (extendByLast f')
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(extendByLast f').injective, rfl⟩)
      have hE : E.toEmbedding = extendByLast f' := Function.Embedding.ext fun _ ↦ rfl
      have hQE : Q.reindex E = t := by
        have h := restrictFace_equiv Q E
        rw [hE, hQt] at h
        exact (Option.some_injective _ h).symm
      exact exists_apex_of_reindex E (hQE ▸ hapex)
    · obtain ⟨t, ht, htp', htd⟩ :=
        hext.hasCoatomExtensions m _ d p (hP.restrictFace f' hPf') hd hp'p hdp
      have hmn : m < n := by
        refine lt_of_le_of_ne (by simpa using Fintype.card_le_of_embedding f) fun he ↦ hf ?_
        exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [he]⟩).2
      obtain ⟨Q, hQ, hQP, hQt, hapex⟩ := ih (n - (m + 1)) (by omega) hPf' ht htp' hsurj rfl
      exact ⟨Q, hQ, hQP, hface hQt htd, hapex⟩

/-! ### Dominance -/

/-- **Nonempty dominance instances** [Kni26, Lemma 4.4.3]: under the coatom extension property
with apex at a stage `α` that is zero or a limit, for `γ < α`, some coface of a legal stage type on
`n` points has a label above `γ` at a cell of grade `n + 1`: the apex of the pinned extension of a
donor with a label in `(γ, α)` self-visible at `1`. -/
theorem nonempty_cofaces_inter_dominanceFamily (hext : HasApexCoatomExtensions.{u} α)
    (hα : Order.IsSuccPrelimit α) {p : StageType.{u} α n} (hp : p.IsLegal) {γ : Ordinal.{u}}
    (hγα : γ < α) : (p.cofaces ∩ dominanceFamily γ).Nonempty := by
  obtain ⟨c, hγc, hcα, hc⟩ := exists_lt_lt_isSelfVisible hα hγα 1
  obtain ⟨d, hd, i, hgi, hdi⟩ := exists_onePoint_label hc hcα
  have hγd : (γ : Label.{u}) < d.label i := by rw [hdi]; exact_mod_cast hγc
  cases n with
  | zero => exact ⟨d, mem_cofaces_of_zero hd, i, hgi, hγd⟩
  | succ n =>
    obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp
      (p.isSome_restrictFace_of_zero (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin (n + 1)))
    obtain ⟨Q, hQ, hQp, hQd, a, ha, hmax⟩ := exists_pinned_extension_apex hext hp hp0 hd
      (mem_cofaces_of_zero hd).2 fun h ↦ (h 0).elim fun j ↦ j.elim0
    obtain ⟨j, hj, -⟩ := exists_label_eq_of_restrictFace_eq hQd i
    exact ⟨Q, ⟨hQ, hQp⟩, a, congrArg Prod.snd ha, hγd.trans_le (hj ▸ hmax j)⟩

/-! ### The coface instances -/

/-- **The coface instances from the coatom extension property with apex**, at a stage that is zero
or a limit: the amalgam over the empty face is the pinned extension over the empty face, read along
the last point, and the uniformity and dominance instances are
`nonempty_cofaces_inter_uniformityFamily` and `nonempty_cofaces_inter_dominanceFamily`. -/
theorem HasNonemptyCofaceInstances.of_hasApexCoatomExtensions (hext : HasApexCoatomExtensions.{u} α)
    (hα : Order.IsSuccPrelimit α) : HasNonemptyCofaceInstances α where
  exists_amalgam_empty n _ _ hP hd := by
    obtain ⟨Q, hQ, hQd⟩ := exists_pinned_extension_empty hext.hasCoatomExtensions hP hd
    have he : Fin.natAddEmb n = extendByLast (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin n) :=
      Function.Embedding.ext fun i ↦ by
        obtain rfl : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        rw [extendByLast_last]
        rfl
    exact ⟨Q, hQ, he ▸ hQd⟩
  uniformity _ _ hp _ _ hγ :=
    nonempty_cofaces_inter_uniformityFamily hext.hasCoatomExtensions hα hp hγ
  dominance _ _ hp _ hγ := nonempty_cofaces_inter_dominanceFamily hext hα hp hγ

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.ExactReceivingExamples
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactReceiving
-- import VaughtConjecture.Extension.FamilyCofaces

/-!
# Examples: exact residual and hollow receiving

Checks for `VaughtConjecture.Continuation.ExactReceiving`.

* **Determination needs an acquired context.**  With the predicate `P` always true, cutoff
  determination and scheme determination both fail, already at the smallest instance: the root on
  no points (the empty root), and the one-point donor `apexPoint`, the stage type on one point
  whose only cell is an apex labelled `⊤` (`StageType.addApex` over the one-point scheme with no
  cells, `StageType.cellless`).  Its cap is a top-free stage type on the same scheme with the same
  (empty) root.  So the acquisition statements are where the hypotheses on the model are used.
* **The residual statement at `K = 0` is vacuous**: in a model at a limit stage, top-grade
  supremum `0` makes the empty tuple a globally rigid core.
* **The hollow statement at a model with exact receiving of all legal donors** holds, by the exact
  reformulation.  An ultrahomogeneous structure whose age is the age of legal charts has exact
  receiving of all legal donors (`exactReceivingWithin_reconstruct_of_legalAge`,
  `ClassicalLimit/LegalAge`), so the conclusion of (R3) holds for it.  Such a structure exists at a
  countable block stage, with a reconstruction that is a model, conditional on the coatom extension
  property with apex there (`exists_saturated_reconstruct`, `MainTheorem/SameLevelMaximal`), which
  is compiled in this repository (theorem named), `StageType.hasApexCoatomExtensions_blockStage`;
  its unbounded top-grade growth is not proved.
* **Under (R3), a globally rigid core of a cover-hollow model with unbounded growth is rigid in
  every legal donor over its type.**
* **The rigid-core instance**: top-free one-point cofaces are received exactly under finite-cut
  receiving at a limit stage.
-/

universe u w

namespace VaughtConjecture

open Finset StageType Realization

namespace ExactReceivingExamples

/-- The stage type on one point with no cells, at any stage and universe. -/
def celllessTypeAt (α : Ordinal.{u}) : StageType.{u} α 1 :=
  ⟨cellless, fun _ ↦ ⊥, isLegalBelowFullGrade_cellless.isWellFormed,
    isLegalBelowFullGrade_cellless.isCoded, CellScheme.Rows.isLawful_const_bot,
    fun _ ↦ Label.atStage_bot⟩

/-- The one-point type whose only cell is an apex of grade `1`, labelled `⊤`, at any stage. -/
noncomputable def apexPointAt (α : Ordinal.{u}) : StageType.{u} α 1 :=
  (celllessTypeAt α).addApex isLegalBelowFullGrade_cellless one_pos

/-- The apex point is legal at every stage. -/
theorem isLegal_apexPointAt (α : Ordinal.{u}) : (apexPointAt α).IsLegal :=
  isLegal_addApex _ one_pos

/-- The apex point is not top-free at any stage: its cell is labelled `⊤`. -/
theorem not_isTopFree_apexPointAt (α : Ordinal.{u}) : ¬ (apexPointAt α).IsTopFree :=
  fun h ↦ h (Fin.last _) (addApex_label_last _ one_pos)

/-- **The apex point**: the stage type at `ω` on one point whose only cell is an apex of grade
`1`, labelled `⊤`. -/
noncomputable def apexPoint : StageType.{0} Ordinal.omega0 1 :=
  apexPointAt Ordinal.omega0

/-- The apex point is legal. -/
theorem isLegal_apexPoint : apexPoint.IsLegal :=
  isLegal_apexPointAt Ordinal.omega0

/-- The apex point is not top-free: its cell is labelled `⊤`. -/
theorem not_isTopFree_apexPoint : ¬ apexPoint.IsTopFree :=
  not_isTopFree_apexPointAt Ordinal.omega0

/-- The top grade of the apex point is at most `1`. -/
theorem topGrade_apexPoint_le : apexPoint.topGrade ≤ 1 :=
  topGrade_le_iff.mpr fun i _ ↦
    (apexPoint.isWellFormed.isWellFormed.grade_le_card i).trans
      ((card_le_univ _).trans_eq (by simp))

/-- The root of the apex point: its face on no points. -/
theorem exists_root_apexPoint : ∃ t : StageType.{0} Ordinal.omega0 0,
    restrictFace Fin.castSuccEmb apexPoint = some t :=
  Option.isSome_iff_exists.mp (apexPoint.isSome_restrictFace_of_zero Fin.castSuccEmb)

/-- **Cutoff determination fails without an acquired context**: with `P` always true, at `ω`,
the empty root, `K = 1`, and the apex point. -/
example : ¬ CutoffDetermination.{0} (fun _ _ _ ↦ True) := by
  intro h
  obtain ⟨t, ht⟩ := exists_root_apexPoint
  obtain ⟨D', hD', δ, hδ, hdet⟩ := h.exists_coface (K := 1) t (Function.Embedding.refl _)
    Ordinal.isSuccLimit_omega0 (isLegal_apexPoint.restrictFace _ ht) trivial t (restrictFace_refl t)
    apexPoint ⟨isLegal_apexPoint, ht⟩ topGrade_apexPoint_le
  exact not_isDeterminedWithin_receivingFamily_of_isTopFree Ordinal.isSuccLimit_omega0
    (isTopFree_of_zero t) ht not_isTopFree_apexPoint hD'.2 hδ hdet

/-- **Scheme determination fails without an acquired context**: with `P` always true, at `ω`,
the empty root, and the apex point. -/
example : ¬ SchemeDetermination.{0} (fun _ _ ↦ True) := by
  intro h
  obtain ⟨t, ht⟩ := exists_root_apexPoint
  obtain ⟨D', hD', hdet⟩ := h.exists_coface t (Function.Embedding.refl _)
    Ordinal.isSuccLimit_omega0 (isLegal_apexPoint.restrictFace _ ht) trivial t (restrictFace_refl t)
    apexPoint ⟨isLegal_apexPoint, ht⟩
  exact not_isDeterminedWithin_saturationFamily_of_isTopFree Ordinal.isSuccLimit_omega0
    (isTopFree_of_zero t) ht not_isTopFree_apexPoint hD'.2 hdet

end ExactReceivingExamples

variable {α : Ordinal.{u}} {M : Type w} {R : Realization.{u, w} α M}

/-- **The residual statement at `K = 0` is vacuous**: a model at a limit stage with top-grade
supremum `0` has a globally rigid core, the empty tuple. -/
example (hα : Order.IsSuccLimit α) (hR : R.IsModel) (h0 : R.topGradeSup = 0) :
    ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c := by
  obtain ⟨p, hp⟩ := hR.exists_covers_zero
  exact ⟨0, p, ![], hp, (hR.isGloballyRigidCore_empty_iff hα).mpr h0⟩

/-- **The conclusion of (R3) at a model with exact receiving of all legal donors**: over every
cover, every one-point coface is received exactly. -/
example (h : R.ExactReceivingWithin fun _ ↦ {D | D.IsLegal}) {n : ℕ} {t : StageType.{u} α n}
    {c : Fin n → M} (hc : R.Covers t c) {D : StageType.{u} α (n + 1)} (hD : D ∈ t.cofaces) :
    ∃ u : Fin (n + 1) → M, R.Covers D u ∧ u ∘ Fin.castSucc = c :=
  h t c hc D Fin.castSuccEmb hD.1 hD.2

/-- **Under (R3), a globally rigid core is rigid in every legal donor over its type**, in a model
at a limit stage satisfying `H` with unbounded growth. -/
example {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    (hhol : HollowReceiving.{u, w} H) (hα : Order.IsSuccLimit α) (hR : R.IsModel) (hH : H R)
    (htop : R.topGradeSup = ⊤) {n m : ℕ} {t : StageType.{u} α n} {c : Fin n → M}
    (hc : R.Covers t c) (hcore : R.IsGloballyRigidCore c) {D : StageType.{u} α m}
    {g : Fin n ↪ Fin m} (hD : D.IsLegal) (hg : restrictFace g D = some t) : D.IsRigidCoreIn g :=
  hhol.isRigidCoreIn hα hR hH htop hc hcore hD hg

/-- **The rigid-core instance**: under finite-cut receiving at a limit stage, a top-free one-point
coface of the type of a cover is received exactly. -/
example (hR : R.IsConsistent) (hα : Order.IsSuccLimit α) (hrec : R.HasFiniteCutReceiving)
    {n : ℕ} {t : StageType.{u} α n} {c : Fin n → M} (hc : R.Covers t c)
    {d : StageType.{u} α (n + 1)} (hd : d ∈ t.cofaces) (htf : d.IsTopFree) :
    ∃ y : M, R.Covers d (Fin.snoc c y) :=
  exists_covers_snoc_of_isRigidCoreIn hR hα hrec hc hd (isRigidCoreIn_of_isTopFree htf _)

/-- **(R2) and (R3) as exact receiving within ages** (exact reformulations). -/
example : ResidualReceiving.{u, w} ↔
    ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ ⦃K : ℕ⦄,
      Order.IsSuccLimit α → R.IsModel →
      (¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
        R.IsGloballyRigidCore c) →
      R.topGradeSup = K → R.ExactReceivingWithin fun _ ↦ {D | D.IsLegal ∧ D.topGrade ≤ K} :=
  residualReceiving_iff

end VaughtConjecture

end

-- VaughtConjecture.Extension.UnionFillCounterexample
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fin.VecNotation
-- import Mathlib.Tactic.FinCases
-- import VaughtConjecture.Extension.Apex
-- import VaughtConjecture.Extension.Seed
-- import VaughtConjecture.Extension.CanonicalCode
-- import VaughtConjecture.Geometry.IntervalPlan
-- import VaughtConjecture.Label.StepWitness

/-!
# A legal seed on which the union fill fails

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.6 (the recursion on the grade; here the negative
example for the step from the grade `j` to `j + 1`); semantic contract, items 2–4.

The **union fill** on the other coatom `D = univ.erase y` over a face `E` at the grade `j + 1`
(`UnionFill`, stated verbatim below) asks that a labelling lawful below `(E, j + 1)` and below
`(D, j)`, agreeing with a lawful `a` capped at a short positive cap `h` on their union, extend,
unchanged on the union, to one lawful below `(D, j + 1)` agreeing with `a` capped at `h`.  This
module shows that it fails, as a statement about every seed, for a legal seed on four points at
the grade `2` (`not_unionFill_seed`).  So the step from the grade `j` to `j + 1` of the tower
(module `VaughtConjecture.Extension.Tower`) is built on the two-face lift `2FL(j)`, which chooses
one labelling of the lower layers respecting both coatoms at once, not on the union fill.  That
hypothesis fails for some seeds too, at `j = 2` (module
`VaughtConjecture.Extension.TwoFaceLiftCounterexample`); where the old cells of the grade `j + 1`
are dead (`⊥` in every labelling lawful below a coatom), the step fills the other coatom by `⊥` at
its cells of the grade `j + 1` instead (module `VaughtConjecture.Extension.DeadCellStep`).

**The legal type `T`** (`T`, `isLegal_T`).  The scheme `S` on three points has the interval plan
(faces `∅, {0}, {1}, {2}, {0, 1}, {1, 2}, univ`) and exactly one cell at every graded face of
grade at most `2`:

| cell  | 0   | 1   | 2   | 3      | 4      | 5    | 6      | 7      | 8    |
|-------|-----|-----|-----|--------|--------|------|--------|--------|------|
| scope | {0} | {1} | {2} | {0, 1} | {1, 2} | univ | {0, 1} | {1, 2} | univ |
| grade | 1   | 1   | 1   | 1      | 1      | 1    | 2      | 2      | 2    |
| live  |     |     | ✓   |        | ✓      | ✓    | ✓      |        | ✓    |

The row of a *live* cell is the ordinal `2` (`rowValue`) at every live cell below it and `⊥` at
every other cell; the row of a cell that is not live is constantly `⊥`.  So the row of the cell
at `(univ, 2)` has equal entries at the cell at `({0, 1}, 2)` and at the cell at `({2}, 1)`: a
row of the coatom coupling a cell of the common face at the grade `2` to a cell of grade `1` off
it.  The type `T` is `S` with the apex added (`StageType.addApex`).

**The lawful labellings** (`isLawfulBelow_iff`).  Below every pair, a labelling is lawful exactly
when it agrees there with `labelling A F` (the cells that are not live `⊥`, the live cells of
grade `1` labelled `A`, those of grade `2` labelled `F`) for some `A` self-visible at `1` and `F`
self-visible at `2` with `F ≤ A`.  Necessity is availability and locality at the unique cells;
sufficiency is the witness at each live cell whose shifter sends `⊥` to `⊥` and every other label
to `⊤` (`Label.topShifter`, module `VaughtConjecture.Label.StepWitness`).  Every pair then lifts
capped to every larger one (`cappedLift_all`), so `S` is legal below the full grade and `T` is
legal.

**The failure** (`not_unionFill_seed`).  The seed of `T` with itself along its face `{0, 1}` has
coatoms `{0, 1, 2}` and `{0, 1, 3}` and common face `{0, 1}`.  Take `y` the point `2`, so that
`D = {0, 1, 3}`, `E = {0, 1}`, `j = 1` and the cap `h = 2`.  The ambient is `labelling 2 2`; the
labelling `labelling 2 ⊤` is lawful below `(E, 2)` and below `(D, 1)` and agrees with it capped at
`2` everywhere.  A lawful extension below `(D, 2)` would have `F = ⊤ ≤ A = 2`.

**What this shows.**  It refutes the union fill as a universal statement about seeds, so no step
may assume it for every seed.  It does not refute the completion below the full grade, and it does
not make every conditional instance vacuous: the union fill still holds on particular seeds and
grades, for instance whenever the common face carries no cell of the grade (the lift within the
face of the tower's top grade).

The labelling `labelling 2 ⊤` of the failure is not lawful below the coatom `({0, 1, 3}, 2)`
(`not_isLawfulBelow_pairLabelling_top`): it is not a prescription of the two-face lift `2FL(1)`,
which holds for this seed (`Seed.twoFaceLift_one`).

## Placement

Checkpoint 2.6 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.UnionFillCounterexample

open Finset Label CellScheme

/-! ### The scheme on three points -/

/-- The scopes of the nine cells. -/
def cellScope : Fin 9 → Finset (Fin 3) :=
  ![{0}, {1}, {2}, {0, 1}, {1, 2}, univ, {0, 1}, {1, 2}, univ]

/-- The grades of the nine cells. -/
def cellGrade : Fin 9 → ℕ := ![1, 1, 1, 1, 1, 1, 2, 2, 2]

/-- The live cells. -/
def live : Fin 9 → Bool := ![false, false, true, false, true, true, true, false, true]

/-- The cell scheme on three points with the interval plan. -/
def cells : CellScheme (Fin 9) (Fin 3) := ⟨univ, Geometry.intervalPlan univ, cellScope, cellGrade⟩

/-- The row value at the live cells: the ordinal `2`. -/
noncomputable abbrev rowValue : Label.{u} := gridPoint 2 0

/-- The rows: the row value between live cells, `⊥` otherwise. -/
noncomputable def rows : cells.Rows.{u} :=
  ⟨fun s t ↦ if live s = true ∧ live t.1 = true then rowValue else ⊥⟩

/-- The scheme on three points. -/
noncomputable def S : Scheme.{u} 3 := ⟨9, cells, rows⟩

/-- The labelling with `⊥` at the cells that are not live, `A` at the live cells of grade `1`,
and `F` at the live cells of grade `2`. -/
noncomputable def labelling (A F : Label.{u}) (d : Fin 9) : Label.{u} :=
  if live d = true then (if cellGrade d = 1 then A else F) else ⊥

/-- The graded index of a cell is its scope and grade. -/
theorem gradedIndex_cells (d : Fin 9) : cells.gradedIndex d = (cellScope d, cellGrade d) := rfl

/-- Distinct cells have distinct graded indices. -/
theorem gradedIndex_injective : Function.Injective cells.gradedIndex := by
  intro a b h
  rw [gradedIndex_cells, gradedIndex_cells] at h
  revert a b; decide +kernel

/-- A live cell below a live cell has the same grade, or grade `1` below grade `2`. -/
private theorem live_le_live : ∀ s d : Fin 9, live s = true → live d = true →
    cells.gradedIndex d ≤ cells.gradedIndex s →
      cellGrade d = cellGrade s ∨ (cellGrade d = 1 ∧ cellGrade s = 2) := by
  simp only [gradedIndex_cells, Prod.mk_le_mk]; decide +kernel

/-- The live cells are closed upward under inclusion of scopes at the same grade. -/
private theorem live_up : ∀ s t : Fin 9, live s = true → cellScope s ⊆ cellScope t →
    cellGrade s = cellGrade t → live t = true := by decide +kernel

private theorem grade_eq_one_or_two (d : Fin 9) : cellGrade d = 1 ∨ cellGrade d = 2 := by
  revert d; decide +kernel

/-! ### The labellings `labelling A F` are lawful -/

private theorem isSelfVisible_labelling {A F : Label.{u}} (hA : IsSelfVisible 1 A)
    (hF : IsSelfVisible 2 F) (d : Fin 9) : IsSelfVisible (cellGrade d) (labelling A F d) := by
  unfold labelling
  rcases grade_eq_one_or_two d with h | h
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

/-- **`labelling A F` is lawful** when `A` is self-visible at `1`, `F` at `2`, and `F ≤ A`. -/
theorem isLawful_labelling {A F : Label.{u}} (hA : IsSelfVisible 1 A) (hF : IsSelfVisible 2 F)
    (hFA : F ≤ A) : rows.IsLawful (labelling A F) where
  orderly d := isSelfVisible_labelling hA hF d
  locality s := by
    by_cases hs : live s = true
    · refine ⟨constStepSuppressor (cellGrade s) (labelling A F s), topShifter,
        isWitness_topShifter (antitone_constStepSuppressor _ _)
          (isSelfVisible_constStepSuppressor (isSelfVisible_labelling hA hF s)), fun d ↦ ?_⟩
      have hds : cells.gradedIndex d.1 ≤ cells.gradedIndex s := d.2
      have hgd : cellGrade d.1 ≤ cellGrade s := hds.2
      -- The row of `s` at `d`, unfolded.
      change min (labelling A F d.1) (labelling A F s) =
        min (topShifter (if live s = true ∧ live d.1 = true then rowValue else ⊥))
          (constStepSuppressor _ _ (cellGrade d.1))
      by_cases hd : live d.1 = true
      · rw [ite_eq_left ⟨hs, hd⟩, topShifter, ite_eq_right (gridPoint_ne_bot 2 0),
          constStepSuppressor, ite_eq_left hgd, min_top_left, min_eq_right]
        rcases live_le_live s d.1 hs hd hds with h | ⟨h1, h2⟩
        · simp [labelling, hs, hd, h]
        · simp [labelling, hs, hd, h1, h2, hFA]
      · have : labelling A F d.1 = ⊥ := by simp [labelling, hd]
        rw [this, ite_eq_right (fun h ↦ hd h.2), topShifter, ite_eq_left rfl]
        simp
    · have : labelling A F s = ⊥ := by simp [labelling, hs]
      simp only [this, min_bot_right]
      exact TransformsTo.bot _ _
  availability s t hst hg := by
    refine ⟨t, rfl, ?_⟩
    by_cases hs : live s = true
    · have ht := live_up s t hs hst hg
      have hg' : cellGrade s = cellGrade t := hg
      simp [labelling, hs, ht, hg']
    · simp [labelling, hs]

/-! ### Cell facts -/

private theorem labelling_dead {A F : Label.{u}} {d : Fin 9} (hd : live d = false) :
    labelling A F d = ⊥ := by
  simp [labelling, hd]

private theorem labelling_one {A F : Label.{u}} {d : Fin 9} (hd : live d = true)
    (hg : cellGrade d = 1) : labelling A F d = A := by
  simp [labelling, hd, hg]

private theorem labelling_two {A F : Label.{u}} {d : Fin 9} (hd : live d = true)
    (hg : cellGrade d = 2) : labelling A F d = F := by
  simp [labelling, hd, hg]

/-- Every live cell of grade `1` lies above the cell `2`, at `({2}, 1)`. -/
private theorem two_le_of_grade_one : ∀ d : Fin 9, live d = true → cellGrade d = 1 →
    cells.gradedIndex 2 ≤ cells.gradedIndex d := by
  simp only [gradedIndex_cells, Prod.mk_le_mk]; decide +kernel

/-- Every live cell of grade `2` lies above the cell `6`, at `({0, 1}, 2)`. -/
private theorem six_le_of_grade_two : ∀ d : Fin 9, live d = true → cellGrade d = 2 →
    cells.gradedIndex 6 ≤ cells.gradedIndex d := by
  simp only [gradedIndex_cells, Prod.mk_le_mk]; decide +kernel

private theorem mem_below_of_le {Z : Finset (Fin 3) × ℕ} {d e : Fin 9} (hd : d ∈ cells.below Z)
    (h : cells.gradedIndex e ≤ cells.gradedIndex d) : e ∈ cells.below Z := le_trans h hd

/-- A pair above the cells `2` and `6` lies above the cell `8`, at `(univ, 2)`. -/
private theorem eight_mem {Z : Finset (Fin 3) × ℕ} (h2 : (2 : Fin 9) ∈ cells.below Z)
    (h6 : (6 : Fin 9) ∈ cells.below Z) : (8 : Fin 9) ∈ cells.below Z := by
  refine ⟨fun z _ ↦ ?_, h6.2⟩
  have h2' : cellScope 2 ⊆ Z.1 := h2.1
  have h6' : cellScope 6 ⊆ Z.1 := h6.1
  fin_cases z
  · exact h6' (by decide)
  · exact h6' (by decide)
  · exact h2' (by decide)

private theorem live_cases (d : Fin 9) :
    live d = false ∨ (live d = true ∧ cellGrade d = 1) ∨ (live d = true ∧ cellGrade d = 2) := by
  revert d; decide

/-! ### The lawful labellings below a pair -/

/-- **The lawful labellings below a pair** are the restrictions of the labellings
`labelling A F` with `A` self-visible at `1`, `F` self-visible at `2`, and `F ≤ A`. -/
theorem isLawfulBelow_iff {Y : Finset (Fin 3) × ℕ} {x : Fin 9 → Label.{u}} :
    rows.IsLawfulBelow Y (fun d ↦ x d) ↔ ∃ A F : Label.{u}, IsSelfVisible 1 A ∧
      IsSelfVisible 2 F ∧ F ≤ A ∧ ∀ d ∈ cells.below Y, x d = labelling A F d := by
  classical
  constructor
  · intro hx
    obtain ⟨ho, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hx
    have hdead : ∀ d ∈ cells.below Y, live d = false → x d = ⊥ := by
      intro d hd hdl
      have := (hl d hd).eq_bot (d := ⟨d, cells.mem_below_gradedIndex d⟩)
        (by simp [rows, hdl])
      simpa using this
    have hloc : ∀ s ∈ cells.below Y, ∀ d, live s = true → live d = true →
        cells.gradedIndex d ≤ cells.gradedIndex s → x s ≤ x d := by
      intro s hs d hsl hdl hds
      have := (hl s hs).le_of_le (d := ⟨s, cells.mem_below_gradedIndex s⟩) (d' := ⟨d, hds⟩)
        (by simp [rows, hsl, hdl]) hds.2
      simp only [min_self] at this
      exact this.trans (min_le_left _ _)
    have havail : ∀ s t, t ∈ cells.below Y → cellScope s ⊆ cellScope t →
        cellGrade s = cellGrade t → x s ≤ x t := by
      intro s t ht hst hg
      obtain ⟨u, hu, hle⟩ := ha s t ht hst hg
      rwa [gradedIndex_injective hu] at hle
    have hA : IsSelfVisible 1 (if (2 : Fin 9) ∈ cells.below Y then x 2 else ⊤) := by
      split_ifs with h2
      · exact ho 2 h2
      · exact isSelfVisible_top 1
    have hF : IsSelfVisible 2 (if (6 : Fin 9) ∈ cells.below Y then x 6 else ⊥) := by
      split_ifs with h6
      · exact ho 6 h6
      · exact isSelfVisible_bot 2
    refine ⟨_, _, hA, hF, ?_, fun d hd ↦ ?_⟩
    · split_ifs with h6 h2 h2
      · have h8 := eight_mem h2 h6
        exact (havail 6 8 h8 (by decide) rfl).trans
          (hloc 8 h8 2 rfl rfl (by simp only [gradedIndex_cells, Prod.mk_le_mk]; decide))
      · exact le_top
      · exact bot_le
      · exact bot_le
    · rcases live_cases d with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
      · rw [labelling_dead hdl, hdead d hd hdl]
      · have h2 : (2 : Fin 9) ∈ cells.below Y := mem_below_of_le hd (two_le_of_grade_one d hdl hg)
        rw [labelling_one hdl hg, ite_eq_left h2]
        refine le_antisymm (hloc d hd 2 hdl rfl (two_le_of_grade_one d hdl hg)) ?_
        exact havail 2 d hd (two_le_of_grade_one d hdl hg).1 (hg ▸ rfl)
      · have h6 : (6 : Fin 9) ∈ cells.below Y :=
          mem_below_of_le hd (six_le_of_grade_two d hdl hg)
        rw [labelling_two hdl hg, ite_eq_left h6]
        refine le_antisymm (hloc d hd 6 hdl rfl (six_le_of_grade_two d hdl hg)) ?_
        exact havail 6 d hd (six_le_of_grade_two d hdl hg).1 (hg ▸ rfl)
  · rintro ⟨A, F, hA, hF, hFA, hx⟩
    have := (isLawful_labelling hA hF hFA).isLawfulBelow Y
    convert this using 1
    funext d
    exact hx d d.2

/-! ### Bountifulness: every pair lifts capped to every larger pair -/

/-- **Every pair lifts capped to every larger pair.**  For a prescription `labelling Ap Fp` below
`X` and an ambient `labelling Aq Fq` below `Y`, the lift is `labelling A' F'` with `A' = Ap` if
the cell `2` lies below `X`, and otherwise `Aq` below the cap and `⊤` above it; and `F' = Fp` if
the cell `6` lies below `X`, and otherwise `Fq` capped at the cap (or `⊥` below the grade `2`). -/
theorem cappedLift_all {X Y : Finset (Fin 3) × ℕ} (h : X ≤ Y) : rows.CappedLift.{u} h := by
  classical
  refine (Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨Ap, Fp, hAp, hFp, hFAp, hpx⟩ :=
    isLawfulBelow_iff.mp (Rows.isLawfulBelow_extendBot.mpr hp)
  obtain ⟨Aq, Fq, hAq, hFq, hFAq, hqx⟩ :=
    isLawfulBelow_iff.mp (Rows.isLawfulBelow_extendBot.mpr hq)
  have hpd (d : cells.below X) : p d = labelling Ap Fp d := by
    rw [← hpx d d.2, Rows.extendBot_of_mem p d.2]
  have hqd (d : cells.below Y) : q d = labelling Aq Fq d := by
    rw [← hqx d d.2, Rows.extendBot_of_mem q d.2]
  -- The capped agreement at the cells `2` and `6`, when they lie below `X`.
  have hcap2 (h2 : (2 : Fin 9) ∈ cells.below X) : min Aq c = min Ap c := by
    have := hpq ⟨2, h2⟩
    rwa [hqd, hpd] at this
  have hcap6 (h6 : (6 : Fin 9) ∈ cells.below X) : min Fq c = min Fp c := by
    have := hpq ⟨6, h6⟩
    rwa [hqd, hpd] at this
  set A' : Label.{u} := if (2 : Fin 9) ∈ cells.below X then Ap else (if Aq < c then Aq else ⊤)
    with hA'
  set F' : Label.{u} :=
    if (6 : Fin 9) ∈ cells.below X then Fp else (if 2 ≤ Y.2 then min Fq c else ⊥) with hF'
  have hSA : IsSelfVisible 1 A' := by
    rw [hA']; split_ifs
    · exact hAp
    · exact hAq
    · exact isSelfVisible_top 1
  have hSF : IsSelfVisible 2 F' := by
    rw [hF']; split_ifs with _ hY
    · exact hFp
    · exact hFq.min (hc.mono hY)
    · exact isSelfVisible_bot 2
  have hFA : F' ≤ A' := by
    rw [hA', hF']
    by_cases h6 : (6 : Fin 9) ∈ cells.below X
    · rw [ite_eq_left h6]
      by_cases h2 : (2 : Fin 9) ∈ cells.below X
      · rw [ite_eq_left h2]; exact hFAp
      · rw [ite_eq_right h2]
        by_cases hlt : Aq < c
        · rw [ite_eq_left hlt]
          have : Fp = Fq := eq_of_min_eq_of_lt (hcap6 h6) (hFAq.trans_lt hlt)
          rw [this]; exact hFAq
        · rw [ite_eq_right hlt]; exact le_top
    · rw [ite_eq_right h6]
      by_cases hY : 2 ≤ Y.2
      · rw [ite_eq_left hY]
        by_cases h2 : (2 : Fin 9) ∈ cells.below X
        · rw [ite_eq_left h2]
          exact (min_le_min_right c hFAq).trans ((hcap2 h2).le.trans (min_le_left _ _))
        · rw [ite_eq_right h2]
          by_cases hlt : Aq < c
          · rw [ite_eq_left hlt]; exact (min_le_left _ _).trans hFAq
          · rw [ite_eq_right hlt]; exact le_top
      · rw [ite_eq_right hY]; exact bot_le
  refine ⟨fun d ↦ labelling A' F' d,
    isLawfulBelow_iff.mpr ⟨A', F', hSA, hSF, hFA, fun _ _ ↦ rfl⟩, fun d ↦ ?_, fun d ↦ ?_⟩
  · -- The capped agreement with the ambient.
    rw [hqd]
    -- both labellings read at the underlying cell `d.1`
    change min (labelling A' F' d.1) c = min (labelling Aq Fq d.1) c
    rcases live_cases d.1 with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · rw [labelling_dead hdl, labelling_dead hdl]
    · rw [labelling_one hdl hg, labelling_one hdl hg, hA']
      split_ifs with h2 hlt
      · exact (hcap2 h2).symm
      · rfl
      · rw [min_top_left, min_eq_right (not_lt.mp hlt)]
    · rw [labelling_two hdl hg, labelling_two hdl hg, hF']
      have hY : 2 ≤ Y.2 := hg ▸ d.2.2
      split_ifs with h6
      · exact (hcap6 h6).symm
      · rw [min_assoc, min_self]
  · -- The restriction to the prescription.
    rw [hpd]
    -- both labellings read at the underlying cell `d.1`
    change labelling A' F' d.1 = labelling Ap Fp d.1
    rcases live_cases d.1 with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · rw [labelling_dead hdl, labelling_dead hdl]
    · have h2 : (2 : Fin 9) ∈ cells.below X :=
        mem_below_of_le d.2 (two_le_of_grade_one d.1 hdl hg)
      rw [labelling_one hdl hg, labelling_one hdl hg, hA', ite_eq_left h2]
    · have h6 : (6 : Fin 9) ∈ cells.below X :=
        mem_below_of_le d.2 (six_le_of_grade_two d.1 hdl hg)
      rw [labelling_two hdl hg, labelling_two hdl hg, hF', ite_eq_left h6]

/-- The rows of `S` are bountiful. -/
theorem isBountiful_rows : rows.{u}.IsBountiful := fun _ _ _ _ h ↦ cappedLift_all h

/-! ### Legality -/

private theorem isSelfVisible_rowValue (k : ℕ) (hk : k ≤ 2) :
    IsSelfVisible k (rowValue : Label.{u}) :=
  (isSelfVisible_gridPoint 2 0).mono hk

/-- The rows of `S` are consistent: every row is a labelling `labelling A F`. -/
theorem isConsistent_rows : rows.{u}.IsConsistent := by
  intro s
  have hA : IsSelfVisible 1 (if live s = true then (rowValue : Label.{u}) else ⊥) := by
    split_ifs
    · exact isSelfVisible_rowValue 1 (by omega)
    · exact isSelfVisible_bot 1
  have hF : IsSelfVisible 2 (if live s = true then (rowValue : Label.{u}) else ⊥) := by
    split_ifs
    · exact isSelfVisible_rowValue 2 le_rfl
    · exact isSelfVisible_bot 2
  have := (isLawfulBelow_iff (Y := cells.gradedIndex s)
    (x := fun d ↦ if live s = true ∧ live d = true then (rowValue : Label.{u}) else ⊥)).mpr
    ⟨_, _, hA, hF, le_rfl, fun d _ ↦ ?_⟩
  · exact this
  · rcases live_cases d with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · simp [labelling_dead hdl, hdl]
    · rw [labelling_one hdl hg]; by_cases hs : live s = true <;> simp [hs, hdl]
    · rw [labelling_two hdl hg]; by_cases hs : live s = true <;> simp [hs, hdl]

/-- `S` is well formed. -/
theorem isWellFormed_S : S.{u}.IsWellFormed where
  ground_eq := rfl
  isWellFormed := ⟨inferInstance, Geometry.isPlan_intervalPlan univ, fun d ↦ by
    simp only [mem_gradedFaces]
    revert d; decide +kernel⟩

/-- `S` is coded: its row values are `2` and `⊥`. -/
theorem isCoded_S : S.{u}.IsCoded := by
  intro s t
  -- The row of `s` at `t`, unfolded.
  change (if live s = true ∧ live t.1 = true then (rowValue : Label.{u}) else ⊥) < _
  split_ifs
  · exact gridPoint_lt_omega0_sq 2 0
  · exact WithBot.bot_lt_coe _

private theorem complete_below : ∀ B ∈ Geometry.intervalPlan (univ : Finset (Fin 3)), ∀ k < 3,
    0 < k → k ≤ #B → ∃ d : Fin 9, cellScope d = B ∧ cellGrade d = k := by
  decide +kernel

/-- **`S` is legal below the full grade.** -/
theorem isLegalBelowFullGrade_S : S.{u}.IsLegalBelowFullGrade where
  isWellFormed := isWellFormed_S
  isCoded := isCoded_S
  isConsistent := isConsistent_rows
  isBountiful := isBountiful_rows
  grade_lt d := (by decide : ∀ d : Fin 9, cellGrade d < 3) d
  exists_gradedIndex_eq X hX hX3 := by
    obtain ⟨d, hd1, hd2⟩ := complete_below X.1 hX.1 X.2 hX3 hX.2.1 hX.2.2
    exact ⟨d, Prod.ext hd1 hd2⟩

/-- The stage type of `S` with every label `⊥`. -/
noncomputable def T₀ (α : Ordinal.{u}) : StageType.{u} α 3 where
  toScheme := S
  label _ := ⊥
  isWellFormed := isWellFormed_S
  isCoded := isCoded_S
  isLawful := Rows.isLawful_const_bot
  atStage _ := atStage_bot

/-- **The legal type on three points**: `S` with the apex added. -/
noncomputable def T (α : Ordinal.{u}) : StageType.{u} α 3 :=
  (T₀ α).addApex isLegalBelowFullGrade_S (by omega)

/-- **`T` is legal**, at every stage. -/
theorem isLegal_T (α : Ordinal.{u}) : (T α).IsLegal :=
  StageType.isLegal_addApex _ _

/-! ### Lawfulness in `T` -/

section InT

variable {α : Ordinal.{u}}

/-- The cells of `S` keep their graded indices in `T`. -/
theorem gradedIndex_T_castSucc (d : Fin 9) :
    (T α).toCellScheme.gradedIndex (Fin.castSucc d) = cells.gradedIndex d :=
  Scheme.appendFullCellScheme_gradedIndex_castSucc S 3 d

/-- The apex of `T` has graded index `(univ, 3)`. -/
theorem gradedIndex_T_last :
    (T α).toCellScheme.gradedIndex (Fin.last 9) = ((univ : Finset (Fin 3)), 3) :=
  Scheme.appendFullCellScheme_gradedIndex_last S 3

private theorem cases_T (i : Fin (T α).card) :
    i = Fin.last 9 ∨ ∃ d : Fin 9, i = Fin.castSucc d := by
  -- The cells of `T` are those of `S` and the apex.
  change Fin (9 + 1) at i
  induction i using Fin.lastCases with
  | last => exact .inl rfl
  | cast d => exact .inr ⟨d, rfl⟩

/-- Below a pair not above the apex, lawfulness in `T` is lawfulness in `S`. -/
theorem isLawfulBelow_T_iff {X : Finset (Fin 3) × ℕ}
    (hX : ¬ ((univ : Finset (Fin 3)), 3) ≤ X) {w : Fin (T α).card → Label.{u}} :
    (T α).rows.IsLawfulBelow X (fun d ↦ w d) ↔
      rows.IsLawfulBelow X (fun d ↦ w (Fin.castSucc d.1)) :=
  Scheme.isLawfulBelow_appendFullCell_iff (h := isLegalBelowFullGrade_S.not_le) hX

private theorem not_univ_three_le {k : ℕ} (hk : k < 3) {B : Finset (Fin 3)} :
    ¬ ((univ : Finset (Fin 3)), 3) ≤ (B, k) := fun h ↦ absurd h.2 (by simpa using hk)

end InT

/-! ### The seed of `T` with itself -/

section SeedLevel

variable {α : Ordinal.{u}}

/-- The **union fill** of `I.amalgam` on the coatom `univ.erase y` over a face `E` at the grade
`j + 1`, stated verbatim: at every cap `h` self-visible and short at `j + 1` with `⊥ < h`, along
every `a` lawful below `(univ.erase y, j + 1)`, every labelling `w` lawful below `(E, j + 1)` and
below `(univ.erase y, j)` that agrees with `a` capped at `h` on the union of the two extends,
unchanged on the union, to one lawful below `(univ.erase y, j + 1)` that agrees with `a` capped at
`h` everywhere.  It is refuted as a universal statement by `not_unionFill_seed`. -/
def UnionFill {m : ℕ} (I : Seed.{u} α m) (y : Fin (m + 2)) (E : Finset (Fin (m + 2))) (j : ℕ) :
    Prop :=
  ∀ h : Label.{u}, IsSelfVisible (j + 1) h → IsShort (j + 1) h → ⊥ < h →
  ∀ a : Fin I.amalgam.card → Label.{u},
    I.amalgam.rows.IsLawfulBelow (univ.erase y, j + 1) (fun d ↦ a d) →
  ∀ w : Fin I.amalgam.card → Label.{u},
    I.amalgam.rows.IsLawfulBelow (E, j + 1) (fun d ↦ w d) →
    I.amalgam.rows.IsLawfulBelow (univ.erase y, j) (fun d ↦ w d) →
    (∀ d, d ∈ I.amalgam.toCellScheme.below (E, j + 1) ∨
      d ∈ I.amalgam.toCellScheme.below (univ.erase y, j) → min (w d) h = min (a d) h) →
    ∃ v : I.amalgam.toCellScheme.below (univ.erase y, j + 1) → Label.{u},
      I.amalgam.rows.IsLawfulBelow (univ.erase y, j + 1) v ∧
      (∀ d : I.amalgam.toCellScheme.below (univ.erase y, j + 1),
        (d : Fin I.amalgam.card) ∈ I.amalgam.toCellScheme.below (E, j + 1) ∨
          (d : Fin I.amalgam.card) ∈ I.amalgam.toCellScheme.below (univ.erase y, j) →
            v d = w d) ∧
      ∀ d, min (v d) h = min (a d) h

/-- The face `{0, 1}` of `T` is a face. -/
theorem face_mem_T : univ.map (Coatom.face 2) ∈ (T α).toCellScheme.faces := by
  -- The faces of `T` are those of the interval plan.
  change univ.map (Coatom.face 2) ∈ Geometry.intervalPlan univ
  decide +kernel

/-- The face of `T` on `{0, 1}`. -/
noncomputable def faceT (α : Ordinal.{u}) : StageType.{u} α 2 :=
  (T α).comap (Coatom.face 2) face_mem_T

/-- The face of `T` along `Coatom.face 2` is `faceT`. -/
theorem restrictFace_T : StageType.restrictFace (Coatom.face 2) (T α) = some (faceT α) :=
  StageType.restrictFace_of_mem _ _ face_mem_T

/-- **The seed of `T` with itself** on four points: the coatoms `{0, 1, 2}` and `{0, 1, 3}`, with
common face `{0, 1}`. -/
noncomputable def seed (α : Ordinal.{u}) : Seed.{u} α 2 :=
  Seed.ofCoatoms (isLegal_T α) (isLegal_T α) restrictFace_T restrictFace_T

/-- The graded indices of the live cells, carried to `Fin 4` along `Coatom.right 2`. -/
def livePairs : Finset (Finset (Fin 4) × ℕ) :=
  {({3}, 1), ({1, 3}, 1), ({0, 1, 3}, 1), ({0, 1}, 2), ({0, 1, 3}, 2)}

/-- The labelling `labelling A F` read off graded indices in `Fin 4`. -/
noncomputable def pairLabelling (A F : Label.{u}) (X : Finset (Fin 4) × ℕ) : Label.{u} :=
  if X ∈ livePairs then (if X.2 = 1 then A else F) else ⊥

private theorem mem_livePairs_iff : ∀ d : Fin 9,
    (Prod.map (Finset.map (Coatom.right 2)) id (cells.gradedIndex d) ∈ livePairs ↔
      live d = true) := by
  decide +kernel

private theorem pairLabelling_map (A F : Label.{u}) (d : Fin 9) :
    pairLabelling A F (Prod.map (Finset.map (Coatom.right 2)) id (cells.gradedIndex d)) =
      labelling A F d := by
  unfold pairLabelling labelling
  by_cases hl : live d = true
  · rw [ite_eq_left ((mem_livePairs_iff d).mpr hl), ite_eq_left hl]; rfl
  · rw [ite_eq_right (mt (mem_livePairs_iff d).mp hl), ite_eq_right hl]

/-- A labelling of `T` agreeing below `X` with `pairLabelling A F` read along `Coatom.right 2` is
lawful below `X`. -/
private theorem isLawfulBelow_of_eq_pairLabelling {A F : Label.{u}} (hA : IsSelfVisible 1 A)
    (hF : IsSelfVisible 2 F) (hFA : F ≤ A) {X : Finset (Fin 3) × ℕ}
    (hX : ¬ ((univ : Finset (Fin 3)), 3) ≤ X) (x : Fin (T α).toScheme.card → Label.{u})
    (hx : ∀ i ∈ (T α).toScheme.toCellScheme.below X, x i = pairLabelling A F
      (Prod.map (Finset.map (Coatom.right 2)) id ((T α).toScheme.toCellScheme.gradedIndex i))) :
    (T α).toScheme.rows.IsLawfulBelow X (fun i ↦ x i) := by
  refine (isLawfulBelow_T_iff hX).mpr ?_
  convert (isLawful_labelling hA hF hFA).isLawfulBelow X using 1
  funext d
  refine (hx _ ?_).trans ?_
  · -- The graded index of a cell of `S` in `T`.
    change (T α).toCellScheme.gradedIndex (Fin.castSucc d.1) ≤ X
    rw [gradedIndex_T_castSucc]
    exact d.2
  · rw [gradedIndex_T_castSucc]
    exact pairLabelling_map A F d.1

/-- **The coupling in `T`**: below `(univ, 2)` the label of the cell at `({0, 1}, 2)` is at most
that of the cell at `({2}, 1)`. -/
private theorem le_of_isLawfulBelow_two (x : Fin (T α).toScheme.card → Label.{u})
    (hx : (T α).toScheme.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun i ↦ x i))
    (i j : Fin (T α).toScheme.card)
    (hi : (T α).toScheme.toCellScheme.gradedIndex i = (({0, 1} : Finset (Fin 3)), 2))
    (hj : (T α).toScheme.toCellScheme.gradedIndex j = (({2} : Finset (Fin 3)), 1)) :
    x i ≤ x j := by
  have hx' := (isLawfulBelow_T_iff (α := α) (w := x) (not_univ_three_le (by omega))).mp hx
  obtain ⟨A, F, -, -, hFA, hAF⟩ :=
    (isLawfulBelow_iff (x := fun e ↦ x (Fin.castSucc e))).mp hx'
  rcases cases_T (α := α) i with rfl | ⟨d, rfl⟩
  · exact absurd (gradedIndex_T_last (α := α) ▸ hi) (by decide)
  rcases cases_T (α := α) j with rfl | ⟨e, rfl⟩
  · exact absurd (gradedIndex_T_last (α := α) ▸ hj) (by decide)
  have hd : d = 6 := gradedIndex_injective (((gradedIndex_T_castSucc (α := α) d).symm.trans
    hi).trans rfl)
  have he : e = 2 := gradedIndex_injective (((gradedIndex_T_castSucc (α := α) e).symm.trans
    hj).trans rfl)
  subst hd he
  have h6 := hAF (6 : Fin 9) ⟨subset_univ _, le_rfl⟩
  have h2 := hAF (2 : Fin 9) ⟨subset_univ _, by decide⟩
  rw [labelling_two rfl rfl] at h6
  rw [labelling_one rfl rfl] at h2
  exact h6.trans_le (hFA.trans_eq h2.symm)

/-- The face of the amalgam of `seed α` along `Coatom.right 2` is `T`, as a scheme. -/
private theorem comap_seed_right :
    (seed α).amalgam.toScheme.comap (Coatom.right 2) = (T α).toScheme := by
  obtain ⟨hf, he⟩ := (StageType.restrictFace_eq_some_iff _ _).mp (seed α).restrictFace_right
  exact congrArg StageType.toScheme he

private theorem map_right_commonFace :
    ({0, 1} : Finset (Fin 3)).map (Coatom.right 2) = ({0, 1} : Finset (Fin 4)) := by
  decide +kernel

private theorem pairLabelling_commonFace (A F : Label.{u}) {X : Finset (Fin 4) × ℕ}
    (hX : X ≤ (({0, 1} : Finset (Fin 4)), 2)) : pairLabelling A F X = pairLabelling ⊤ F X := by
  unfold pairLabelling
  by_cases hl : X ∈ livePairs
  · rw [ite_eq_left hl, ite_eq_left hl]
    by_cases h1 : X.2 = 1
    · exfalso
      have key : ∀ Y ∈ livePairs, Y.2 = 1 → (3 : Fin 4) ∈ Y.1 := by decide
      exact absurd (hX.1 (key X hl h1)) (by decide)
    · rw [ite_eq_right h1, ite_eq_right h1]
  · rw [ite_eq_right hl, ite_eq_right hl]

private theorem pairLabelling_one (A F : Label.{u}) {X : Finset (Fin 4) × ℕ} (hX : X.2 ≤ 1) :
    pairLabelling A F X = pairLabelling A ⊥ X := by
  unfold pairLabelling
  by_cases hl : X ∈ livePairs
  · rw [ite_eq_left hl, ite_eq_left hl]
    have key : ∀ Y ∈ livePairs, 1 ≤ Y.2 := by decide
    rw [ite_eq_left (le_antisymm hX (key X hl)), ite_eq_left (le_antisymm hX (key X hl))]
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- **The union fill fails for the seed of `T` with itself**, on the coatom `{0, 1, 3}` (`y` the
point `2`), over the common face `{0, 1}`, at the grade `2` (`j = 1`), at the cap `2`: the
ambient `labelling 2 2` and the labelling `labelling 2 ⊤`, read along the second coatom, satisfy
its hypotheses, and a lawful extension below `({0, 1, 3}, 2)` would have `⊤ ≤ 2` by the coupling
row of the cell at `({0, 1, 3}, 2)`. -/
theorem not_unionFill_seed :
    ¬ UnionFill (seed α) (Fin.castSucc (Fin.last 2)) ({0, 1} : Finset (Fin 4)) 1 := by
  classical
  intro hU
  set Am := (seed α).amalgam with hAm
  have heq : Am.toScheme.comap (Coatom.right 2) = (T α).toScheme := comap_seed_right
  have hv1 : IsSelfVisible 1 (rowValue : Label.{u}) := isSelfVisible_rowValue 1 (by omega)
  have hv2 : IsSelfVisible 2 (rowValue : Label.{u}) := isSelfVisible_rowValue 2 le_rfl
  have hvtop : ¬ (⊤ : Label.{u}) ≤ rowValue := fun h ↦ gridPoint_ne_top 2 0 (top_le_iff.mp h)
  -- The graded indices of the amalgam along the second coatom.
  have hgi (i : Fin (Am.toScheme.comap (Coatom.right 2)).card) :
      Am.toCellScheme.gradedIndex (Am.toScheme.cellMap (Coatom.right 2) i) =
        Prod.map (Finset.map (Coatom.right 2)) id
          ((Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i) :=
    (Am.toScheme.map_comap_gradedIndex (Coatom.right 2) i).symm
  -- The facts about `T`, carried to the face of the amalgam.
  have hlaw : ∀ {A F : Label.{u}}, IsSelfVisible 1 A → IsSelfVisible 2 F → F ≤ A →
      ∀ {X : Finset (Fin 3) × ℕ}, ¬ ((univ : Finset (Fin 3)), 3) ≤ X →
      ∀ x : Fin (Am.toScheme.comap (Coatom.right 2)).card → Label.{u},
      (∀ i ∈ (Am.toScheme.comap (Coatom.right 2)).toCellScheme.below X, x i = pairLabelling A F
        (Prod.map (Finset.map (Coatom.right 2)) id
          ((Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i))) →
      (Am.toScheme.comap (Coatom.right 2)).rows.IsLawfulBelow X (fun i ↦ x i) := by
    rw [heq]; exact fun hA hF hFA _ hX x hx ↦ isLawfulBelow_of_eq_pairLabelling hA hF hFA hX x hx
  have hcoupling : ∀ x : Fin (Am.toScheme.comap (Coatom.right 2)).card → Label.{u},
      (Am.toScheme.comap (Coatom.right 2)).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2)
        (fun i ↦ x i) →
      ∀ i j, (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i =
          (({0, 1} : Finset (Fin 3)), 2) →
        (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex j =
          (({2} : Finset (Fin 3)), 1) → x i ≤ x j := by
    rw [heq]; exact le_of_isLawfulBelow_two
  have h6ex : ∃ i : Fin (Am.toScheme.comap (Coatom.right 2)).card,
      (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i =
        (({0, 1} : Finset (Fin 3)), 2) := by
    rw [heq]; exact ⟨Fin.castSucc (6 : Fin 9), gradedIndex_T_castSucc 6⟩
  have h2ex : ∃ i : Fin (Am.toScheme.comap (Coatom.right 2)).card,
      (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i =
        (({2} : Finset (Fin 3)), 1) := by
    rw [heq]; exact ⟨Fin.castSucc (2 : Fin 9), gradedIndex_T_castSucc 2⟩
  obtain ⟨i6, hi6⟩ := h6ex
  obtain ⟨i2, hi2⟩ := h2ex
  have hpair2 : Prod.map (Finset.map (Coatom.right 2)) id ((univ : Finset (Fin 3)), 2) =
      (univ.erase (Fin.castSucc (Fin.last 2)), 1 + 1) := Prod.ext Coatom.univ_map_right rfl
  have hpair1 : Prod.map (Finset.map (Coatom.right 2)) id ((univ : Finset (Fin 3)), 1) =
      (univ.erase (Fin.castSucc (Fin.last 2)), 1) := Prod.ext Coatom.univ_map_right rfl
  have hpairE : Prod.map (Finset.map (Coatom.right 2)) id (({0, 1} : Finset (Fin 3)), 2) =
      (({0, 1} : Finset (Fin 4)), 1 + 1) := Prod.ext map_right_commonFace rfl
  -- The ambient and the labelling on the union, read off graded indices.
  let a : Fin Am.card → Label.{u} := fun d ↦ pairLabelling rowValue rowValue
    (Am.toCellScheme.gradedIndex d)
  let w : Fin Am.card → Label.{u} := fun d ↦ pairLabelling rowValue ⊤
    (Am.toCellScheme.gradedIndex d)
  have ha : Am.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 2)), 1 + 1)
      (fun d ↦ a d) := by
    have := (Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme (Coatom.right 2)
      ((univ : Finset (Fin 3)), 2) a).mp
      (hlaw hv1 hv2 le_rfl (not_univ_three_le (by omega))
        (fun i ↦ a (Am.toScheme.cellMap (Coatom.right 2) i)) fun i _ ↦ by
          -- `a` read at the image of the cell `i` under the cell map
          change pairLabelling rowValue rowValue
            (Am.toCellScheme.gradedIndex (Am.toScheme.cellMap (Coatom.right 2) i)) = _
          rw [hgi])
    rwa [hpair2] at this
  have hwE : Am.rows.IsLawfulBelow (({0, 1} : Finset (Fin 4)), 1 + 1) (fun d ↦ w d) := by
    have := (Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme (Coatom.right 2)
      (({0, 1} : Finset (Fin 3)), 2) w).mp
      (hlaw (A := ⊤) (F := ⊤) (isSelfVisible_top 1) (isSelfVisible_top 2) le_rfl
        (not_univ_three_le (by omega)) (fun i ↦ w (Am.toScheme.cellMap (Coatom.right 2) i))
        fun i hi ↦ by
          -- `w` read at the image of the cell `i` under the cell map
          change pairLabelling rowValue ⊤
            (Am.toCellScheme.gradedIndex (Am.toScheme.cellMap (Coatom.right 2) i)) = _
          rw [hgi]
          refine pairLabelling_commonFace rowValue ⊤ ?_
          have hi' : (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i ≤
              (({0, 1} : Finset (Fin 3)), 2) := hi
          exact ⟨by rw [← map_right_commonFace]; exact Finset.map_subset_map.mpr hi'.1, hi'.2⟩)
    rwa [hpairE] at this
  have hwD : Am.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 2)), 1)
      (fun d ↦ w d) := by
    have := (Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme (Coatom.right 2)
      ((univ : Finset (Fin 3)), 1) w).mp
      (hlaw (A := rowValue) (F := ⊥) hv1 (isSelfVisible_bot 2) bot_le
        (not_univ_three_le (by omega)) (fun i ↦ w (Am.toScheme.cellMap (Coatom.right 2) i))
        fun i hi ↦ by
          -- `w` read at the image of the cell `i` under the cell map
          change pairLabelling rowValue ⊤
            (Am.toCellScheme.gradedIndex (Am.toScheme.cellMap (Coatom.right 2) i)) = _
          rw [hgi]
          exact pairLabelling_one rowValue ⊤ hi.2)
    rwa [hpair1] at this
  have hcap : ∀ d, d ∈ Am.toCellScheme.below (({0, 1} : Finset (Fin 4)), 1 + 1) ∨
      d ∈ Am.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 2)), 1) →
      min (w d) rowValue = min (a d) rowValue := by
    intro d _
    -- `w` and `a` are `pairLabelling` read at the graded index of `d`
    change min (pairLabelling rowValue ⊤ _) rowValue = min (pairLabelling rowValue rowValue _) _
    unfold pairLabelling
    split_ifs <;> simp
  obtain ⟨x, hx, hxw, -⟩ := hU rowValue hv2 (isShort_gridPoint 2 0)
    (bot_lt_iff_ne_bot.mpr (gridPoint_ne_bot 2 0)) a ha w hwE hwD hcap
  -- Read `x` at the cells at `({0, 1}, 2)` and `({3}, 1)`, and compare them.
  set d6 := Am.toScheme.cellMap (Coatom.right 2) i6
  set d2 := Am.toScheme.cellMap (Coatom.right 2) i2
  have hd6 : Am.toCellScheme.gradedIndex d6 = (({0, 1} : Finset (Fin 4)), 2) := by
    rw [hgi, hi6]; exact Prod.ext map_right_commonFace rfl
  have hmap2 : ({2} : Finset (Fin 3)).map (Coatom.right 2) = ({3} : Finset (Fin 4)) := by
    decide +kernel
  have hd2 : Am.toCellScheme.gradedIndex d2 = (({3} : Finset (Fin 4)), 1) := by
    rw [hgi, hi2]; exact Prod.ext hmap2 rfl
  have hd6Y : d6 ∈ Am.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 2)), 1 + 1) := by
    -- membership below a pair is `≤` on graded indices
    change Am.toCellScheme.gradedIndex d6 ≤ _
    rw [hd6]
    exact ⟨by decide, le_rfl⟩
  have hd2Y : d2 ∈ Am.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 2)), 1 + 1) := by
    -- membership below a pair is `≤` on graded indices
    change Am.toCellScheme.gradedIndex d2 ≤ _
    rw [hd2]
    exact ⟨by decide, by omega⟩
  have hd6E : d6 ∈ Am.toCellScheme.below (({0, 1} : Finset (Fin 4)), 1 + 1) := by
    -- membership below a pair is `≤` on graded indices
    change Am.toCellScheme.gradedIndex d6 ≤ _
    rw [hd6]
  have hd2D : d2 ∈ Am.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 2)), 1) := by
    -- membership below a pair is `≤` on graded indices
    change Am.toCellScheme.gradedIndex d2 ≤ _
    rw [hd2]
    exact ⟨by decide, le_rfl⟩
  have hx6 : x ⟨d6, hd6Y⟩ = ⊤ := by
    rw [hxw ⟨d6, hd6Y⟩ (Or.inl hd6E)]
    -- the prescription `w` read at the cell `d6`
    change pairLabelling rowValue ⊤ (Am.toCellScheme.gradedIndex d6) = ⊤
    rw [hd6]
    unfold pairLabelling
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]
  have hx2 : x ⟨d2, hd2Y⟩ = rowValue := by
    rw [hxw ⟨d2, hd2Y⟩ (Or.inr hd2D)]
    -- the prescription `w` read at the cell `d2`
    change pairLabelling rowValue ⊤ (Am.toCellScheme.gradedIndex d2) = rowValue
    rw [hd2]
    unfold pairLabelling
    rw [ite_eq_left (by decide), ite_eq_left rfl]
  have hxx := (Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme (Coatom.right 2)
    ((univ : Finset (Fin 3)), 2) (Rows.extendBot _ x)).mpr (by
      rw [hpair2]
      exact Rows.isLawfulBelow_extendBot.mpr hx)
  have hle : Rows.extendBot _ x d6 ≤ Rows.extendBot _ x d2 :=
    hcoupling (fun i ↦ Rows.extendBot _ x (Am.toScheme.cellMap (Coatom.right 2) i)) hxx i6 i2
      hi6 hi2
  rw [Rows.extendBot_of_mem x hd6Y, Rows.extendBot_of_mem x hd2Y, hx6, hx2] at hle
  exact hvtop hle

/-- **The labelling of the failure is not lawful below the coatom `({0, 1, 3}, 2)`**: read along
the second coatom it is `labelling 2 ⊤`, and the coupling row of the cell at `({0, 1, 3}, 2)` asks
`⊤ ≤ 2`.  So it is not a prescription of the two-face lift `2FL(1)`, which asks lawfulness below
both coatoms at the grade `2`; the constraint `F ≤ A` that defeats the union fill is part of that
hypothesis. -/
theorem not_isLawfulBelow_pairLabelling_top :
    ¬ (seed α).amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 2)), 2)
      (fun d ↦ pairLabelling rowValue ⊤ ((seed α).amalgam.toCellScheme.gradedIndex d)) := by
  classical
  intro hw
  set Am := (seed α).amalgam
  have heq : Am.toScheme.comap (Coatom.right 2) = (T α).toScheme := comap_seed_right
  have hgi (i : Fin (Am.toScheme.comap (Coatom.right 2)).card) :
      Am.toCellScheme.gradedIndex (Am.toScheme.cellMap (Coatom.right 2) i) =
        Prod.map (Finset.map (Coatom.right 2)) id
          ((Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i) :=
    (Am.toScheme.map_comap_gradedIndex (Coatom.right 2) i).symm
  have hcoupling : ∀ x : Fin (Am.toScheme.comap (Coatom.right 2)).card → Label.{u},
      (Am.toScheme.comap (Coatom.right 2)).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2)
        (fun i ↦ x i) →
      ∀ i j, (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i =
          (({0, 1} : Finset (Fin 3)), 2) →
        (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex j =
          (({2} : Finset (Fin 3)), 1) → x i ≤ x j := by
    rw [heq]; exact le_of_isLawfulBelow_two
  obtain ⟨i6, hi6⟩ : ∃ i : Fin (Am.toScheme.comap (Coatom.right 2)).card,
      (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i =
        (({0, 1} : Finset (Fin 3)), 2) := by
    rw [heq]; exact ⟨Fin.castSucc (6 : Fin 9), gradedIndex_T_castSucc 6⟩
  obtain ⟨i2, hi2⟩ : ∃ i : Fin (Am.toScheme.comap (Coatom.right 2)).card,
      (Am.toScheme.comap (Coatom.right 2)).toCellScheme.gradedIndex i =
        (({2} : Finset (Fin 3)), 1) := by
    rw [heq]; exact ⟨Fin.castSucc (2 : Fin 9), gradedIndex_T_castSucc 2⟩
  have hpair2 : Prod.map (Finset.map (Coatom.right 2)) id ((univ : Finset (Fin 3)), 2) =
      (univ.erase (Fin.castSucc (Fin.last 2)), 2) := Prod.ext Coatom.univ_map_right rfl
  let w : Fin Am.card → Label.{u} := fun d ↦ pairLabelling rowValue ⊤
    (Am.toCellScheme.gradedIndex d)
  have hw' : Am.rows.IsLawfulBelow
      (Prod.map (Finset.map (Coatom.right 2)) id ((univ : Finset (Fin 3)), 2)) (fun d ↦ w d) := by
    rw [hpair2]; exact hw
  have hle : w (Am.toScheme.cellMap (Coatom.right 2) i6) ≤
      w (Am.toScheme.cellMap (Coatom.right 2) i2) :=
    hcoupling (fun i ↦ w (Am.toScheme.cellMap (Coatom.right 2) i))
      ((Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme (Coatom.right 2)
        ((univ : Finset (Fin 3)), 2) w).mpr hw') i6 i2 hi6 hi2
  -- `w` read at the images of the cells `i6` and `i2` under the cell map
  change pairLabelling rowValue ⊤
      (Am.toCellScheme.gradedIndex (Am.toScheme.cellMap (Coatom.right 2) i6)) ≤
    pairLabelling rowValue ⊤
      (Am.toCellScheme.gradedIndex (Am.toScheme.cellMap (Coatom.right 2) i2)) at hle
  have hmap2 : ({2} : Finset (Fin 3)).map (Coatom.right 2) = ({3} : Finset (Fin 4)) := by
    decide +kernel
  rw [hgi, hgi, hi6, hi2, Prod.map_apply, Prod.map_apply, map_right_commonFace, hmap2] at hle
  unfold pairLabelling at hle
  rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hle
  exact gridPoint_ne_top 2 0 (top_le_iff.mp (hle.trans_eq (ite_eq_left rfl)))

end SeedLevel

end VaughtConjecture.UnionFillCounterexample

end

-- VaughtConjecture.Extension.GatedExtensionCounterexample
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fin.VecNotation
-- import Mathlib.Tactic.FinCases
-- import VaughtConjecture.Extension.GatedExtension
-- import VaughtConjecture.Extension.UnionFillCounterexample

/-!
# The gated pinned extension property fails at every stage

Roadmap, Layer 3, 3.2 (the ordinary construction (R1): the display and its gate) and 3.4, row
(R1); the gated extensions of `VaughtConjecture.Extension.GatedExtension`.

**The theorem** (`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`).  The gated pinned
extension property `StageType.HasGatedPinnedExtensions α` is false at every stage `α`, `ω`
included.  The input that defeats it is the smallest one the property allows: private arity
`n = 2`, the empty root (`m = 0`), and a donor whose new cell is labelled `⊥`, so that anchoring
holds vacuously (`StageType.isAnchored_of_forall_label_eq_bot_or_top`).  The failure is in the
legality of the display, not in the readings of the gate: of the clauses of a gated extension only
the legality of the display, its literal private face, the graded index of the gate, and the
labels `⊥` of the twins are used.

**The obstruction at the level of cell schemes** (`not_cappedLift_of_opposite`).  Let `w` be
lawful below a graded face `Y` and `⊥` at every cell of graded index `Y` other than a cell `G` of
that graded index, let `c ≠ ⊥` be a cap self-visible at the grade of `Y`, and let `C₁`, `C₂` be
cells below `X ≤ Y` with scopes inside that of `Y` and of the grade of `Y`.  If two labellings
lawful below `X`, both agreeing with `w` capped at `c`, order `C₁` and `C₂` oppositely, the rows
do not lift capped from `X` to `Y`.  A lift of either labelling into the cap ball of `w` at `c`
keeps every twin of `G` at `⊥`, since `min (r t) c = min ⊥ c = ⊥` and `c ≠ ⊥`; availability then
makes the gate dominate the larger of the two cells, and locality at `G`, at equal grades, forces
the row of `G` to order the two cells as the labelling does (`row_lt_of_cappedLift`).  One row
cannot order them both ways.

**The private type `P`** (`P`, `isLegal_P`).  On two points with the interval plan:

| cell  | 0   | 1   | 2    | 3 (`C₁`) | 4 (`C₂`) |
|-------|-----|-----|------|----------|----------|
| scope | {0} | {1} | univ | univ     | univ     |
| grade | 1   | 1   | 1    | 2        | 2        |

The cells of grade `1` are dead (their rows are `⊥`).  The row of `C₁` reads `(C₁, C₂)` as
`(3, 2)` and the row of `C₂` as `(2, 3)`; both read the dead cells as `⊥`.  The labelling
`labelling a b` is `⊥` at the dead cells, `a` at `C₁` and `b` at `C₂`; it is lawful for
`(a, b)` among `(3, 2)`, `(2, 3)`, `(⊤, ⊤)`, `(⊤, 2)` and `(2, ⊤)`, by the identity, the top
shifter with a constant step suppressor (`Label.topShifter`), and the collapse above `3`
(`TransformsTo.collapse`).  The rows are those of `labelling 3 2`, `labelling 2 3` and `⊥`, so
they are consistent; below a pair of grade `1` every lawful labelling is `⊥`, and a pair of grade
`2` is the whole set, so the rows are bountiful.  `P α` carries `labelling ⊤ ⊤`, at every stage.
The labellings `labelling ⊤ 2` and `labelling 2 ⊤` lie in the cap ball of `labelling ⊤ ⊤` at `2`
and order `C₁` and `C₂` oppositely.

**The stronger form** (`exists_twin_label_ne_bot`, `not_subsingleton_label_ne_bot`).  Let `Q` be
a legal stage type on three points whose face along `Fin.castSuccEmb` is literally `P α`.  Every
cell of `Q` of graded index `(univ, 2)` has a twin (another cell of that graded index) not
labelled `⊥`; so `Q` has at least two cells of graded index `(univ, 2)` not labelled `⊥`.  The two
labellings of `P` transfer to labellings lawful below `(univ.map Fin.castSuccEmb, 2)` in `Q`
(`Scheme.isLawfulBelow_comap_cellMap_iff`), and bountifulness of `Q` from that pair to
`(univ, 2)` contradicts the obstruction.  A gated extension labels the twins of its gate `⊥`
(`StageType.GatedExtension.label_twin`), so no gated extension of `P` exists, over any face, with
any donor (`isEmpty_gatedExtension`).

**What this does not refute.**  This refutes the universal gated extension hypothesis
`StageType.HasGatedPinnedExtensions`, not finite-cut receiving.  The structure
`StageType.GatedExtension` is inhabited: over the empty root, the display is `D₀.addApex`, the
scheme `S` on three points of `VaughtConjecture.Extension.UnionFillCounterexample`, labelled
`labelling ⊤ F`, with the apex added; the private type is its face `{0, 1}` and the donor its face
`{2}`, the gate is the cell at `(univ, 2)`, which has no twins, and the cap is the cell at
`({0, 1}, 2)` (`StageType.GatedExtension.instance_two_zero`); every hypothesis of the gated pinned
extension property holds for this input.  Gate recovery
(`VaughtConjecture.Realization.GateRecovery`), a statement about a given gated extension, and the
private context (`VaughtConjecture.Realization.PrivateContext`) stand.  Finite-cut receiving for all
models, (R1) of the table of Layer 3, is open in general; its form for the top-free witnesses
(`hasFiniteCutReceiving_reconstruct`) and the forms derived from finite-cut receiving are
unaffected.  The coupled gate replaces the labels `⊥` of the twins in the display by a condition on
rows, that every twin reads the gate at least as it reads the cap (`CellScheme.Rows.TwinsReadGate`),
which bounds the cap by the gate in every lawful labelling by availability and locality alone
(`CellScheme.Rows.cap_le_gate_of_twinsReadGate`).  At the input used here such a display is legal
(`CoupledGateExamples.exists_coupledGatedExtension_comap_g₁`); the coupled gated pinned extension
property (`StageType.HasCoupledGatedPinnedExtensions`) is false at every stage above `1`, at another
input (`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`).  The private
context of [Kni26, Lemma 8.1.1] also carries a marker, not used by the gated extension; its role
there is to be compared with this obstruction (prospective).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.GatedExtensionCounterexample

open Finset Label CellScheme

/-! ### The obstruction at the level of cell schemes -/

section Obstruction

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}}

/-- **A capped lift orders the gate's row**: if the rows lift capped from `X` to `Y` at a cap
`c ≠ ⊥`, `w` is `⊥` at every twin of a cell `G` of graded index `Y`, and a labelling `p` lawful
below `X` and agreeing with `w` capped at `c` labels `B` below `A` (two cells below `X` of the
grade of `Y`, with scopes inside that of `Y`), then the row of `G` reads `B` below `A`. -/
theorem row_lt_of_cappedLift {X Y : Finset α × ℕ} (hXY : X ≤ Y) (hlift : R.CappedLift hXY)
    {G : ι} (hG : D.gradedIndex G = Y) {w : ι → Label.{u}} (hw : R.IsLawfulBelow Y (fun d ↦ w d))
    (htwin : ∀ t, D.gradedIndex t = Y → t ≠ G → w t = ⊥) {c : Label.{u}}
    (hc : IsSelfVisible Y.2 c) (hc0 : c ≠ ⊥) {A B : ι} (hA : A ∈ D.below X) (hB : B ∈ D.below X)
    (hsA : D.scope A ⊆ Y.1) (hgA : D.grade A = Y.2) (hsB : D.scope B ⊆ Y.1)
    (hgB : D.grade B = Y.2) {p : ι → Label.{u}} (hp : R.IsLawfulBelow X (fun d ↦ p d))
    (hpc : ∀ d ∈ D.below X, min (w d) c = min (p d) c) (hAB : p B < p A) :
    R.row G ⟨B, by rw [hG]; exact (D.gradedIndex_le_iff).mpr ⟨hsB, hgB.le⟩⟩ <
      R.row G ⟨A, by rw [hG]; exact (D.gradedIndex_le_iff).mpr ⟨hsA, hgA.le⟩⟩ := by
  obtain ⟨q', hq', hcap, hres⟩ := (Rows.cappedLift_iff_forall_exists hXY).mp hlift c hc
    (fun d ↦ p d) (fun d ↦ w d) hp hw fun d ↦ hpc d d.2
  have hr : R.IsLawfulBelow Y (fun d ↦ Rows.extendBot Y q' d) :=
    Rows.isLawfulBelow_extendBot.mpr hq'
  have hrp : ∀ d (hd : d ∈ D.below X), Rows.extendBot Y q' d = p d := fun d hd ↦ by
    rw [Rows.extendBot_of_mem q' (D.below_mono hXY hd)]; exact hres ⟨d, hd⟩
  have hrw : ∀ d (hd : d ∈ D.below Y), min (Rows.extendBot Y q' d) c = min (w d) c :=
    fun d hd ↦ by rw [Rows.extendBot_of_mem q' hd]; exact hcap ⟨d, hd⟩
  obtain ⟨-, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hr
  have hGY : G ∈ D.below Y := by
    rw [CellScheme.mem_below, hG]
  have hsG : D.scope G = Y.1 := congrArg Prod.fst hG
  have hgG : D.grade G = Y.2 := congrArg Prod.snd hG
  -- The gate dominates `A`: the twins stay `⊥` in the lift.
  have hAG : Rows.extendBot Y q' A ≤ Rows.extendBot Y q' G := by
    obtain ⟨u, hu, hle⟩ := ha A G hGY (hsG ▸ hsA) (hgG ▸ hgA)
    rcases eq_or_ne u G with rfl | huG
    · exact hle
    · have huY : D.gradedIndex u = Y := hu.trans hG
      have hu' : u ∈ D.below Y := by rw [CellScheme.mem_below, huY]
      have h0 : min (Rows.extendBot Y q' u) c = ⊥ := by
        rw [hrw u hu', htwin u huY huG, min_eq_left bot_le]
      have hru : Rows.extendBot Y q' u = ⊥ := (min_eq_bot.mp h0).resolve_right hc0
      have : p A = ⊥ := by rw [← hrp A hA]; exact le_bot_iff.mp (hru ▸ hle)
      exact absurd (this ▸ hAB) not_lt_bot
  by_contra hnot
  rw [not_lt] at hnot
  have := (hl G hGY).le_of_le
    (d := ⟨A, by rw [hG]; exact (D.gradedIndex_le_iff).mpr ⟨hsA, hgA.le⟩⟩)
    (d' := ⟨B, by rw [hG]; exact (D.gradedIndex_le_iff).mpr ⟨hsB, hgB.le⟩⟩) hnot
    (by simp only; rw [hgA, hgB])
  simp only at this
  rw [min_eq_left hAG] at this
  have hAB' : p A ≤ p B := by
    rw [← hrp A hA, ← hrp B hB]; exact this.trans (min_le_left _ _)
  exact absurd hAB' (not_le.mpr hAB)

/-- **The obstruction.**  The rows do not lift capped from `X` to `Y` at a cap `c ≠ ⊥`
self-visible at the grade of `Y` when a labelling `w`, lawful below `Y`, is `⊥` at every twin of
a cell `G` of graded index `Y`, and two cells `C₁`, `C₂` below `X`, of the grade of `Y` and with
scopes inside that of `Y`, are ordered oppositely by two labellings lawful below `X` that agree
with `w` capped at `c`. -/
theorem not_cappedLift_of_opposite {X Y : Finset α × ℕ} (hXY : X ≤ Y)
    {G : ι} (hG : D.gradedIndex G = Y) {w : ι → Label.{u}} (hw : R.IsLawfulBelow Y (fun d ↦ w d))
    (htwin : ∀ t, D.gradedIndex t = Y → t ≠ G → w t = ⊥) {c : Label.{u}}
    (hc : IsSelfVisible Y.2 c) (hc0 : c ≠ ⊥) {C₁ C₂ : ι} (h₁ : C₁ ∈ D.below X)
    (h₂ : C₂ ∈ D.below X) (hs₁ : D.scope C₁ ⊆ Y.1) (hg₁ : D.grade C₁ = Y.2)
    (hs₂ : D.scope C₂ ⊆ Y.1) (hg₂ : D.grade C₂ = Y.2) {p p' : ι → Label.{u}}
    (hp : R.IsLawfulBelow X (fun d ↦ p d)) (hp' : R.IsLawfulBelow X (fun d ↦ p' d))
    (hpc : ∀ d ∈ D.below X, min (w d) c = min (p d) c)
    (hp'c : ∀ d ∈ D.below X, min (w d) c = min (p' d) c)
    (h12 : p C₂ < p C₁) (h21 : p' C₁ < p' C₂) : ¬ R.CappedLift hXY := fun hlift ↦
  lt_asymm
    (row_lt_of_cappedLift hXY hlift hG hw htwin hc hc0 h₁ h₂ hs₁ hg₁ hs₂ hg₂ hp hpc h12)
    (row_lt_of_cappedLift hXY hlift hG hw htwin hc hc0 h₂ h₁ hs₂ hg₂ hs₁ hg₁ hp' hp'c h21)

end Obstruction

/-! ### A legal type on two points whose two full cells lawful labellings order either way -/

/-- The scopes of the five cells: `{0}`, `{1}` and `univ` at grade `1`, and the two full cells. -/
def cellScope : Fin 5 → Finset (Fin 2) := ![{0}, {1}, univ, univ, univ]

/-- The grades of the five cells. -/
def cellGrade : Fin 5 → ℕ := ![1, 1, 1, 2, 2]

/-- The cell scheme on two points with the interval plan. -/
def cells : CellScheme (Fin 5) (Fin 2) := ⟨univ, Geometry.intervalPlan univ, cellScope, cellGrade⟩

/-- The row values: the row of `3` reads `(3, 2)` at the full cells, the row of `4` reads
`(2, 3)`, and every other entry is `⊥`. -/
private noncomputable def rowValue (s t : Fin 5) : Label.{u} :=
  if s = 3 then ![⊥, ⊥, ⊥, ((3 : ℕ) : Label.{u}), ((2 : ℕ) : Label.{u})] t
  else if s = 4 then ![⊥, ⊥, ⊥, ((2 : ℕ) : Label.{u}), ((3 : ℕ) : Label.{u})] t else ⊥

/-- The rows. -/
noncomputable def rows : cells.Rows.{u} := ⟨fun s t ↦ rowValue s t.1⟩

/-- The scheme on two points. -/
noncomputable def S : Scheme.{u} 2 := ⟨5, cells, rows⟩

/-- The labelling with `a` at the full cell `3`, `b` at the full cell `4`, and `⊥` at the dead
cells. -/
noncomputable def labelling (a b : Label.{u}) : Fin 5 → Label.{u} := ![⊥, ⊥, ⊥, a, b]

/-- The graded index of a cell is its scope and grade. -/
theorem gradedIndex_cells (d : Fin 5) : cells.gradedIndex d = (cellScope d, cellGrade d) := rfl

/-- The lawful labellings `labelling a b`, given the localities at the two full cells. -/
private theorem isLawful_labelling_of {a b : Label.{u}} (ha : IsSelfVisible 2 a)
    (hb : IsSelfVisible 2 b)
    (h3 : TransformsTo (fun d : cells.below (cells.gradedIndex 3) ↦ cells.grade d) (rows.row 3)
      (fun d ↦ min (labelling a b d) a))
    (h4 : TransformsTo (fun d : cells.below (cells.gradedIndex 4) ↦ cells.grade d) (rows.row 4)
      (fun d ↦ min (labelling a b d) b)) : rows.{u}.IsLawful (labelling a b) where
  orderly d := by
    fin_cases d <;> first | exact isSelfVisible_bot _ | exact ha | exact hb
  locality s := by
    fin_cases s
    · simpa [labelling] using TransformsTo.bot _ (rows.row 0)
    · simpa [labelling] using TransformsTo.bot _ (rows.row 1)
    · simpa [labelling] using TransformsTo.bot _ (rows.row 2)
    · simpa [labelling] using h3
    · simpa [labelling] using h4
  availability s t hst hg := by
    by_cases hs : s = 3 ∨ s = 4
    · refine ⟨s, ?_, le_rfl⟩
      have hg' : cellGrade s = cellGrade t := hg
      rw [gradedIndex_cells, gradedIndex_cells]
      rcases hs with rfl | rfl <;> fin_cases t <;> simp_all [cellGrade, cellScope]
    · refine ⟨t, rfl, ?_⟩
      push Not at hs
      fin_cases s <;> simp_all [labelling]

private theorem not_three_le_two : ¬ (3 : Label.{u}) ≤ 2 := by
  have h := (natCast_label_lt.{u} (n := 2) (m := 3)).mpr (by decide)
  simp only [Nat.cast_ofNat] at h
  exact not_le.mpr h

private theorem natCast_two_lt_top : ((2 : ℕ) : Label.{u}) < ⊤ := by
  rw [← WithBot.coe_natCast, ← WithTop.coe_natCast]
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)

private theorem isSelfVisible_two_two : IsSelfVisible 2 ((2 : ℕ) : Label.{u}) := by simp

private theorem isSelfVisible_two_three : IsSelfVisible 2 ((3 : ℕ) : Label.{u}) := by simp

private theorem natCast_two_ne_bot : ((2 : ℕ) : Label.{u}) ≠ ⊥ := by
  rw [← WithBot.coe_natCast]; exact WithBot.coe_ne_bot

private theorem row_three (d : cells.below (cells.gradedIndex 3)) :
    rows.{u}.row 3 d = ![⊥, ⊥, ⊥, ((3 : ℕ) : Label.{u}), ((2 : ℕ) : Label.{u})] d.1 := by
  simp [rows, rowValue]

private theorem row_four (d : cells.below (cells.gradedIndex 4)) :
    rows.{u}.row 4 d = ![⊥, ⊥, ⊥, ((2 : ℕ) : Label.{u}), ((3 : ℕ) : Label.{u})] d.1 := by
  simp [rows, rowValue]

/-- The top shifter with a constant step suppressor at `v` reads the row of a full cell as `v` at
both full cells. -/
private theorem transformsTo_topShifter (s : Fin 5) (hs : s = 3 ∨ s = 4) {v : Label.{u}}
    (hv : IsSelfVisible 2 v) :
    TransformsTo (fun d : cells.below (cells.gradedIndex s) ↦ cells.grade d) (rows.{u}.row s)
      (fun d ↦ labelling v v d.1) := by
  refine ⟨constStepSuppressor 2 v, topShifter,
    isWitness_topShifter (antitone_constStepSuppressor _ _)
      (isSelfVisible_constStepSuppressor hv), fun d ↦ ?_⟩
  obtain ⟨d, -⟩ := d
  rcases hs with rfl | rfl <;> fin_cases d <;>
    simp [rows, rowValue, labelling, topShifter, constStepSuppressor, cells, cellGrade]

/-- The identity reads a row as itself. -/
private theorem transformsTo_refl (s : Fin 5) :
    TransformsTo (fun d : cells.below (cells.gradedIndex s) ↦ cells.grade d) (rows.{u}.row s)
      (rows.row s) :=
  TransformsTo.refl _ _

/-- The collapse above `3` reads the row of `3` as `(⊤, 2)`. -/
private theorem transformsTo_collapse_three :
    TransformsTo (fun d : cells.below (cells.gradedIndex 3) ↦ cells.grade d) (rows.{u}.row 3)
      (fun d ↦ labelling ⊤ ((2 : ℕ) : Label.{u}) d.1) := by
  have h := (transformsTo_refl.{u} 3).collapse (β := 0) (N := 3) (K := 2)
    Order.isSuccPrelimit_bot
    (fun d ↦ by obtain ⟨d, -⟩ := d; fin_cases d <;> simp [cells, cellGrade]) (by omega)
  convert h using 2 with d
  obtain ⟨d, -⟩ := d
  simp only [Function.comp_apply, row_three]
  fin_cases d <;>
    simp [labelling, Label.collapse, Label.reduce, not_three_le_two.{u}]

/-- The collapse above `3` reads the row of `4` as `(2, ⊤)`. -/
private theorem transformsTo_collapse_four :
    TransformsTo (fun d : cells.below (cells.gradedIndex 4) ↦ cells.grade d) (rows.{u}.row 4)
      (fun d ↦ labelling ((2 : ℕ) : Label.{u}) ⊤ d.1) := by
  have h := (transformsTo_refl.{u} 4).collapse (β := 0) (N := 3) (K := 2)
    Order.isSuccPrelimit_bot
    (fun d ↦ by obtain ⟨d, -⟩ := d; fin_cases d <;> simp [cells, cellGrade]) (by omega)
  convert h using 2 with d
  obtain ⟨d, -⟩ := d
  simp only [Function.comp_apply, row_four]
  fin_cases d <;>
    simp [labelling, Label.collapse, Label.reduce, not_three_le_two.{u}]

/-- The identity reads the row of `3` as `(3, 2)`. -/
private theorem transformsTo_refl_three :
    TransformsTo (fun d : cells.below (cells.gradedIndex 3) ↦ cells.grade d) (rows.{u}.row 3)
      (fun d ↦ labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u}) d.1) := by
  convert transformsTo_refl.{u} 3 using 2 with d; rw [row_three]; rfl

/-- The identity reads the row of `4` as `(2, 3)`. -/
private theorem transformsTo_refl_four :
    TransformsTo (fun d : cells.below (cells.gradedIndex 4) ↦ cells.grade d) (rows.{u}.row 4)
      (fun d ↦ labelling ((2 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) d.1) := by
  convert transformsTo_refl.{u} 4 using 2 with d; rw [row_four]; rfl

private theorem min_labelling_left (a b : Label.{u}) :
    (fun d : Fin 5 ↦ min (labelling a b d) a) = labelling a (min b a) := by
  funext d; fin_cases d <;> simp [labelling]

private theorem min_labelling_right (a b : Label.{u}) :
    (fun d : Fin 5 ↦ min (labelling a b d) b) = labelling (min a b) b := by
  funext d; fin_cases d <;> simp [labelling]

private theorem isLawful_labelling_of' {a b : Label.{u}} (ha : IsSelfVisible 2 a)
    (hb : IsSelfVisible 2 b)
    (h3 : TransformsTo (fun d : cells.below (cells.gradedIndex 3) ↦ cells.grade d) (rows.row 3)
      (fun d ↦ labelling a (min b a) d.1))
    (h4 : TransformsTo (fun d : cells.below (cells.gradedIndex 4) ↦ cells.grade d) (rows.row 4)
      (fun d ↦ labelling (min a b) b d.1)) : rows.{u}.IsLawful (labelling a b) := by
  refine isLawful_labelling_of ha hb ?_ ?_
  · have := congrFun (min_labelling_left a b); simpa [this] using h3
  · have := congrFun (min_labelling_right a b); simpa [this] using h4

/-- `labelling 3 2` is lawful. -/
theorem isLawful_labelling_three_two :
    rows.{u}.IsLawful (labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u})) := by
  refine isLawful_labelling_of' isSelfVisible_two_three isSelfVisible_two_two ?_ ?_
  · rw [min_eq_left (natCast_label_le.mpr (by decide : 2 ≤ 3))]; exact transformsTo_refl_three
  · rw [min_eq_right (natCast_label_le.mpr (by decide : 2 ≤ 3))]
    exact transformsTo_topShifter 4 (.inr rfl) isSelfVisible_two_two

/-- `labelling 2 3` is lawful. -/
theorem isLawful_labelling_two_three :
    rows.{u}.IsLawful (labelling ((2 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u})) := by
  refine isLawful_labelling_of' isSelfVisible_two_two isSelfVisible_two_three ?_ ?_
  · rw [min_eq_right (natCast_label_le.mpr (by decide : 2 ≤ 3))]
    exact transformsTo_topShifter 3 (.inl rfl) isSelfVisible_two_two
  · rw [min_eq_left (natCast_label_le.mpr (by decide : 2 ≤ 3))]; exact transformsTo_refl_four

/-- `labelling ⊤ ⊤` is lawful. -/
theorem isLawful_labelling_top_top : rows.{u}.IsLawful (labelling (⊤ : Label.{u}) ⊤) := by
  refine isLawful_labelling_of' (isSelfVisible_top 2) (isSelfVisible_top 2) ?_ ?_
  · rw [min_self]; exact transformsTo_topShifter 3 (.inl rfl) (isSelfVisible_top 2)
  · rw [min_self]; exact transformsTo_topShifter 4 (.inr rfl) (isSelfVisible_top 2)

/-- `labelling ⊤ 2` is lawful. -/
theorem isLawful_labelling_top_two :
    rows.{u}.IsLawful (labelling (⊤ : Label.{u}) ((2 : ℕ) : Label.{u})) := by
  refine isLawful_labelling_of' (isSelfVisible_top 2) isSelfVisible_two_two ?_ ?_
  · rw [min_eq_left le_top]; exact transformsTo_collapse_three
  · rw [min_eq_right le_top]; exact transformsTo_topShifter 4 (.inr rfl) isSelfVisible_two_two

/-- `labelling 2 ⊤` is lawful. -/
theorem isLawful_labelling_two_top :
    rows.{u}.IsLawful (labelling ((2 : ℕ) : Label.{u}) (⊤ : Label.{u})) := by
  refine isLawful_labelling_of' isSelfVisible_two_two (isSelfVisible_top 2) ?_ ?_
  · rw [min_eq_right le_top]; exact transformsTo_topShifter 3 (.inl rfl) isSelfVisible_two_two
  · rw [min_eq_left le_top]; exact transformsTo_collapse_four

/-! ### Legality of the type on two points -/

/-- The scheme on two points is well formed. -/
theorem isWellFormed_S : S.{u}.IsWellFormed where
  ground_eq := rfl
  isWellFormed := ⟨inferInstance, Geometry.isPlan_intervalPlan univ, fun d ↦ by
    simp only [mem_gradedFaces]
    revert d; decide +kernel⟩

private theorem rowValue_lt (s t : Fin 5) :
    rowValue.{u} s t < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) := by
  have h2 := natCast_label_lt_omega0_sq.{u} 2
  have h3 := natCast_label_lt_omega0_sq.{u} 3
  have hbot : (⊥ : Label.{u}) < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) :=
    WithBot.bot_lt_coe _
  fin_cases s <;> fin_cases t <;> first | exact hbot | exact h2 | exact h3

/-- The scheme on two points is coded. -/
theorem isCoded_S : S.{u}.IsCoded := fun s t ↦ rowValue_lt s t.1

/-- **The rows are consistent**: they are `labelling 3 2`, `labelling 2 3`, and `⊥`. -/
theorem isConsistent_rows : rows.{u}.IsConsistent := by
  intro s
  have hrow : ∀ s : Fin 5, (fun t : cells.below (cells.gradedIndex s) ↦ rows.{u}.row s t) =
      fun t ↦ (if s = 3 then labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u})
        else if s = 4 then labelling ((2 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u})
        else fun _ ↦ ⊥) t.1 := by
    intro s; funext t
    -- The entries of the rows are the row values (`rows`, by definition).
    change rowValue s t.1 = _
    unfold rowValue labelling
    split_ifs <;> rfl
  -- Consistency at `s`: the row of `s` is lawful below its graded index (`IsConsistent`).
  change rows.IsLawfulBelow _ (fun t ↦ rows.row s t)
  rw [hrow s]
  split_ifs
  · exact isLawful_labelling_three_two.isLawfulBelow _
  · exact isLawful_labelling_two_three.isLawfulBelow _
  · exact Rows.isLawfulBelow_const_bot _

/-- Below a pair of grade `1`, every lawful labelling is `⊥`. -/
private theorem eq_bot_of_grade_one {X : Finset (Fin 2) × ℕ} (hX : X.2 = 1)
    {x : Fin 5 → Label.{u}} (hx : rows.IsLawfulBelow X (fun d ↦ x d)) (d : Fin 5)
    (hd : d ∈ cells.below X) : x d = ⊥ := by
  obtain ⟨-, hl, -⟩ := Rows.isLawfulBelow_iff_forall.mp hx
  have hgd : cellGrade d ≤ 1 := hX ▸ hd.2
  have hd3 : d ≠ 3 ∧ d ≠ 4 := by
    constructor <;> rintro rfl <;> simp [cellGrade] at hgd
  have := (hl d hd).eq_bot (d := ⟨d, cells.mem_below_gradedIndex d⟩) (by
    -- The diagonal entry of the row of `d` is `rowValue d d` (`rows`, by definition).
    change rowValue d d = ⊥
    unfold rowValue
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd3.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hd3.2)])
  simpa using this

/-- **The rows are bountiful**: below a pair of grade `1` every lawful labelling is `⊥`, and a
pair of grade `2` is the whole set. -/
theorem isBountiful_rows : rows.{u}.IsBountiful := by
  refine Rows.isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY h ↦ ?_
  have hcard : #X.1 ≤ 2 := (card_le_univ _).trans_eq (by simp)
  have hX2 : X.2 = 1 ∨ X.2 = 2 := by
    have h1 := hX.2.1; have h2 := hX.2.2
    omega
  rcases hX2 with h1 | h2
  · refine (Rows.cappedLift_iff_forall_exists _).mpr fun c _ p q hp hq _ ↦ ?_
    refine ⟨q, hq, fun _ ↦ rfl, fun d ↦ ?_⟩
    have hq' : rows.IsLawfulBelow (Y.1, X.2) (fun d ↦ Rows.extendBot (Y.1, X.2) q d) :=
      Rows.isLawfulBelow_extendBot.mpr hq
    have hp' : rows.IsLawfulBelow X (fun d ↦ Rows.extendBot X p d) :=
      Rows.isLawfulBelow_extendBot.mpr hp
    have hd' : d.1 ∈ cells.below (Y.1, X.2) :=
      cells.below_mono (show X ≤ (Y.1, X.2) from ⟨h.1, le_rfl⟩) d.2
    have e1 := eq_bot_of_grade_one (X := (Y.1, X.2)) h1 hq' d.1 hd'
    have e2 := eq_bot_of_grade_one h1 hp' d.1 d.2
    rw [Rows.extendBot_of_mem _ hd'] at e1
    rw [Rows.extendBot_of_mem _ d.2] at e2
    exact e1.trans e2.symm
  · -- At grade `2` the face is the whole set.
    have hX1 : X.1 = univ := by
      apply eq_univ_of_card
      have h2' := hX.2.2
      simp only [Fintype.card_fin]; omega
    have hY1 : Y.1 = univ := eq_univ_of_forall fun x ↦ h.1 (hX1 ▸ mem_univ x)
    obtain ⟨X1, X2⟩ := X
    obtain ⟨Y1, Y2⟩ := Y
    simp only at hX1 hY1 h2
    subst hX1 hY1 h2
    exact Rows.cappedLift_refl _

private theorem exists_cell_of_mem_intervalPlan :
    ∀ B ∈ Geometry.intervalPlan (univ : Finset (Fin 2)), ∀ k ≤ 2,
      0 < k → k ≤ #B → ∃ d : Fin 5, cellScope d = B ∧ cellGrade d = k := by
  decide +kernel

/-- The cell scheme on two points is complete. -/
theorem isComplete_cells : cells.IsComplete := by
  intro X hX
  obtain ⟨d, hd1, hd2⟩ := exists_cell_of_mem_intervalPlan X.1 hX.1 X.2
    (hX.2.2.trans ((card_le_univ _).trans_eq (by simp))) hX.2.1 hX.2.2
  exact ⟨d, Prod.ext hd1 hd2⟩

private theorem atStage_labelling_top_top {α : Ordinal.{u}} (d : Fin 5) :
    AtStage α (labelling (⊤ : Label.{u}) ⊤ d) := by
  fin_cases d <;> simp [labelling, atStage_top, atStage_bot]

/-- **The private type**: the type on two points labelled `⊤` at both full cells. -/
noncomputable def P (α : Ordinal.{u}) : StageType.{u} α 2 where
  toScheme := S
  label := labelling ⊤ ⊤
  isWellFormed := isWellFormed_S
  isCoded := isCoded_S
  isLawful := isLawful_labelling_top_top
  atStage d := atStage_labelling_top_top d

/-- **The private type is legal.** -/
theorem isLegal_P (α : Ordinal.{u}) : (P α).IsLegal :=
  StageType.isLegal_iff.mpr ⟨isConsistent_rows, isBountiful_rows, isComplete_cells⟩

/-! ### The refutation -/

/-- Two cells of full scope and full grade of a stage type on two points, ordered oppositely by
two lawful labellings in the cap ball of its labelling at `2`. -/
private def HasOppositeCells {α : Ordinal.{u}} (T : StageType.{u} α 2) : Prop :=
  ∃ (C₁ C₂ : Fin T.card) (p p' : Fin T.card → Label.{u}),
    T.toCellScheme.gradedIndex C₁ = (univ, 2) ∧ T.toCellScheme.gradedIndex C₂ = (univ, 2) ∧
    T.rows.IsLawful p ∧ T.rows.IsLawful p' ∧
    (∀ i, min (T.label i) ((2 : ℕ) : Label.{u}) = min (p i) ((2 : ℕ) : Label.{u})) ∧
    (∀ i, min (T.label i) ((2 : ℕ) : Label.{u}) = min (p' i) ((2 : ℕ) : Label.{u})) ∧
    p C₂ < p C₁ ∧ p' C₁ < p' C₂

private theorem capBall_top_two (i : Fin 5) :
    min (labelling (⊤ : Label.{u}) ⊤ i) ((2 : ℕ) : Label.{u}) =
      min (labelling ⊤ ((2 : ℕ) : Label.{u}) i) ((2 : ℕ) : Label.{u}) := by
  fin_cases i <;> simp [labelling]

private theorem capBall_two_top (i : Fin 5) :
    min (labelling (⊤ : Label.{u}) ⊤ i) ((2 : ℕ) : Label.{u}) =
      min (labelling ((2 : ℕ) : Label.{u}) ⊤ i) ((2 : ℕ) : Label.{u}) := by
  fin_cases i <;> simp [labelling]

/-- The private type has two full cells ordered oppositely by `labelling ⊤ 2` and
`labelling 2 ⊤`, both in the cap ball of `labelling ⊤ ⊤` at `2`. -/
private theorem hasOppositeCells_P (α : Ordinal.{u}) : HasOppositeCells (P α) :=
  ⟨(3 : Fin 5), (4 : Fin 5), labelling ⊤ ((2 : ℕ) : Label.{u}), labelling ((2 : ℕ) : Label.{u}) ⊤,
    rfl, rfl, isLawful_labelling_top_two, isLawful_labelling_two_top,
    capBall_top_two, capBall_two_top,
    natCast_two_lt_top, natCast_two_lt_top⟩

/-- **Every cell of graded index `(univ, 2)` has a twin not labelled `⊥`**, in every legal stage
type on three points whose face along `Fin.castSuccEmb` is literally the private type `P α`. -/
theorem exists_twin_label_ne_bot {α : Ordinal.{u}} (Q : StageType.{u} α 3) (hQ : Q.IsLegal)
    (hQP : StageType.restrictFace Fin.castSuccEmb Q = some (P α)) (G : Fin Q.card)
    (hG : Q.toCellScheme.gradedIndex G = (univ, 2)) :
    ∃ t, Q.toCellScheme.gradedIndex t = (univ, 2) ∧ t ≠ G ∧ Q.label t ≠ ⊥ := by
  by_contra htwin
  push Not at htwin
  obtain ⟨hfQ, hQP⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hQP
  set Q' := Q.comap Fin.castSuccEmb hfQ with hQ'
  obtain ⟨C₁, C₂, p, p', hC₁, hC₂, hp, hp', hpc, hp'c, h12, h21⟩ : HasOppositeCells Q' := by
    rw [hQP]; exact hasOppositeCells_P α
  let φ := Q.toScheme.cellMap Fin.castSuccEmb
  -- The two labellings, extended by `⊥` to all cells of `Q`.
  let x : Fin Q.card → Label.{u} := Function.extend φ p fun _ ↦ ⊥
  let x' : Fin Q.card → Label.{u} := Function.extend φ p' fun _ ↦ ⊥
  have hxφ : ∀ i, x (φ i) = p i := fun i ↦ φ.injective.extend_apply _ _ i
  have hx'φ : ∀ i, x' (φ i) = p' i := fun i ↦ φ.injective.extend_apply _ _ i
  let X : Finset (Fin 3) × ℕ := (univ.map Fin.castSuccEmb, 2)
  let Y : Finset (Fin 3) × ℕ := (univ, 2)
  have hlaw : ∀ (y : Fin Q.card → Label.{u}) (q : Fin Q'.card → Label.{u}),
      (∀ i, y (φ i) = q i) → Q'.rows.IsLawful q → Q.rows.IsLawfulBelow X (fun d ↦ y d) :=
    fun y q hyq hq ↦ by
      refine (Q.toScheme.isLawfulBelow_comap_cellMap_iff Fin.castSuccEmb (univ, 2) y).mp ?_
      have h : (Q.toScheme.comap Fin.castSuccEmb).rows.IsLawfulBelow (univ, 2)
          (fun i ↦ q i.1) := hq.isLawfulBelow (univ, 2)
      have heq : (fun i : (Q.toScheme.comap Fin.castSuccEmb).toCellScheme.below (univ, 2) ↦
          y (Q.toScheme.cellMap Fin.castSuccEmb i)) = fun i ↦ q i.1 :=
        funext fun i ↦ hyq i.1
      rw [heq]; exact h
  have hX : X ∈ Q.toCellScheme.gradedFaces := ⟨hfQ, Nat.two_pos, by simp [X]⟩
  have hY : Y ∈ Q.toCellScheme.gradedFaces := ⟨Q.univ_mem_faces, Nat.two_pos, by simp [Y]⟩
  have hXY : X ≤ Y := ⟨subset_univ _, le_rfl⟩
  have hgi : ∀ i, Q'.toCellScheme.gradedIndex i = (univ, 2) →
      Q.toCellScheme.gradedIndex (φ i) = X := fun i hi ↦ by
    rw [← Q.toScheme.map_comap_gradedIndex Fin.castSuccEmb i]
    -- `Q'` is the face of `Q` along `Fin.castSuccEmb`, by definition.
    change Prod.map (Finset.map Fin.castSuccEmb) id (Q'.toCellScheme.gradedIndex i) = X
    rw [hi]; rfl
  have hmem : ∀ i, Q'.toCellScheme.gradedIndex i = (univ, 2) →
      φ i ∈ Q.toCellScheme.below X := fun i hi ↦ by
    rw [CellScheme.mem_below, hgi i hi]
  have hcap : ∀ (y : Fin Q.card → Label.{u}) (q : Fin Q'.card → Label.{u}),
      (∀ i, y (φ i) = q i) →
      (∀ i, min (Q'.label i) ((2 : ℕ) : Label.{u}) = min (q i) ((2 : ℕ) : Label.{u})) →
      ∀ d ∈ Q.toCellScheme.below X, min (Q.label d) ((2 : ℕ) : Label.{u}) =
        min (y d) ((2 : ℕ) : Label.{u}) := fun y q hyq hq d hd ↦ by
    have hvis : d ∈ Q.toScheme.visibleCells Fin.castSuccEmb := by
      rw [Scheme.mem_visibleCells]
      have : Q.toCellScheme.scope d ⊆ univ.map Fin.castSuccEmb := hd.1
      intro z hz
      obtain ⟨a, -, rfl⟩ := mem_map.mp (this (mem_coe.mp hz))
      exact ⟨a, rfl⟩
    obtain ⟨i, rfl⟩ : d ∈ Set.range φ := by
      rw [Scheme.range_cellMap]; exact mem_coe.mpr hvis
    rw [hyq i]; exact hq i
  exact not_cappedLift_of_opposite hXY hG (Q.isLawful.isLawfulBelow Y) htwin
    (c := ((2 : ℕ) : Label.{u})) isSelfVisible_two_two natCast_two_ne_bot (hmem C₁ hC₁)
    (hmem C₂ hC₂) (subset_univ _) (congrArg Prod.snd (hgi C₁ hC₁)) (subset_univ _)
    (congrArg Prod.snd (hgi C₂ hC₂)) (hlaw x p hxφ hp) (hlaw x' p' hx'φ hp')
    (hcap x p hxφ hpc) (hcap x' p' hx'φ hp'c)
    ((hxφ C₂).trans_lt (h12.trans_eq (hxφ C₁).symm))
    ((hx'φ C₁).trans_lt (h21.trans_eq (hx'φ C₂).symm)) (hQ.isBountiful hX hY hXY)

/-- **At least two cells of graded index `(univ, 2)` are not labelled `⊥`** in every legal stage
type on three points whose face along `Fin.castSuccEmb` is literally the private type `P α`. -/
theorem not_subsingleton_label_ne_bot {α : Ordinal.{u}} (Q : StageType.{u} α 3)
    (hQ : Q.IsLegal) (hQP : StageType.restrictFace Fin.castSuccEmb Q = some (P α)) :
    ¬ {t | Q.toCellScheme.gradedIndex t = (univ, 2) ∧ Q.label t ≠ ⊥}.Subsingleton := by
  intro hsub
  obtain ⟨G₀, hG₀⟩ := hQ.isComplete (univ, 2) ⟨Q.univ_mem_faces, Nat.two_pos, by simp⟩
  by_cases hne : ∃ G, Q.toCellScheme.gradedIndex G = (univ, 2) ∧ Q.label G ≠ ⊥
  · obtain ⟨G, hG, hGne⟩ := hne
    obtain ⟨t, ht, htG, htne⟩ := exists_twin_label_ne_bot Q hQ hQP G hG
    exact htG (hsub ⟨ht, htne⟩ ⟨hG, hGne⟩)
  · obtain ⟨t, ht, -, htne⟩ := exists_twin_label_ne_bot Q hQ hQP G₀ hG₀
    exact hne ⟨t, ht, htne⟩

/-- **The private type has no gated extension**, over any face and with any donor: the display of
a gated extension labels the twins of its gate `⊥`. -/
theorem isEmpty_gatedExtension {α : Ordinal.{u}} {m : ℕ} (f : Fin m ↪ Fin 2)
    (d : StageType.{u} α (m + 1)) : IsEmpty (StageType.GatedExtension (P α) f d) :=
  ⟨fun E ↦ by
    obtain ⟨t, ht, htG, hne⟩ := exists_twin_label_ne_bot E.display E.isLegal
      E.restrictFace_castSuccEmb E.gate E.gradedIndex_gate
    exact hne (E.label_twin t ht htG)⟩

/-- The labels of `P` at the cells whose scope lies in `{0}` are `⊥`. -/
private theorem labelling_eq_bot_of_scope (x : Fin 5) (hx : cellScope x ⊆ {0}) :
    labelling (⊤ : Label.{u}) ⊤ x = ⊥ := by
  have h1 : cellScope x = univ → False := fun hy ↦ by
    have := hx (hy ▸ mem_univ (1 : Fin 2)); simp at this
  fin_cases x
  · rfl
  · rfl
  · rfl
  · exact (h1 rfl).elim
  · exact (h1 rfl).elim

/-- **The gated pinned extension property fails at every stage.**  It is applied to the private
type `P α`, the empty root, the face `{0}` of `P α` as donor (its new cell is labelled `⊥`, so it
is anchored), and the cell `3` as cap; the display of the gated extension it gives labels the
twins of its gate `⊥`, against `exists_twin_label_ne_bot` (`isEmpty_gatedExtension`). -/
theorem not_hasGatedPinnedExtensions (α : Ordinal.{u}) :
    ¬ StageType.HasGatedPinnedExtensions.{u} α := by
  intro hg
  let f : Fin 0 ↪ Fin 2 := ⟨Fin.elim0, fun a ↦ a.elim0⟩
  let g₁ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  have hf : univ.map f ∈ (P α).toCellScheme.faces := by
    -- The faces of `P α` are the interval plan of `univ` (`cells`, by definition).
    change _ ∈ Geometry.intervalPlan univ; decide +kernel
  have hg₁ : univ.map g₁ ∈ (P α).toCellScheme.faces := by
    -- The faces of `P α` are the interval plan of `univ` (`cells`, by definition).
    change _ ∈ Geometry.intervalPlan univ; decide +kernel
  have hd : ((P α).comap g₁ hg₁).IsLegal := (isLegal_P α).comap g₁ hg₁
  have hdp : StageType.restrictFace Fin.castSuccEmb ((P α).comap g₁ hg₁) =
      some ((P α).comap f hf) := by
    rw [StageType.restrictFace_trans _ _ _ (StageType.restrictFace_of_mem _ _ hg₁)]
    have : Fin.castSuccEmb.trans g₁ = f := Function.Embedding.ext fun i ↦ i.elim0
    rw [this]; exact StageType.restrictFace_of_mem _ _ hf
  have hanc : (P α).IsAnchored (3 : Fin 5) ((P α).comap g₁ hg₁) := by
    refine StageType.isAnchored_of_forall_label_eq_bot_or_top _ _ fun j _ ↦ .inl ?_
    -- The labels of the face are those of its cells in `P α` (`comap_label`).
    change (P α).label ((P α).cellMap g₁ j) = ⊥
    have hj := (P α).cellMap_mem g₁ j
    rw [Scheme.mem_visibleCells] at hj
    refine labelling_eq_bot_of_scope _ fun y hy ↦ ?_
    obtain ⟨i, hi⟩ := hj (mem_coe.mpr hy)
    rw [← hi]; exact mem_singleton_self _
  -- The label of the cap `3` in `P α` is `labelling ⊤ ⊤ 3` (`P`, by definition).
  obtain ⟨E, -⟩ := hg (P α) f ((P α).comap f hf) ((P α).comap g₁ hg₁) (3 : Fin 5) (isLegal_P α)
    (StageType.restrictFace_of_mem _ _ hf) hd hdp rfl
    (by change labelling ⊤ ⊤ 3 ≠ ⊥; simp [labelling]) (by omega) hanc
  exact (isEmpty_gatedExtension f _).false E

end VaughtConjecture.GatedExtensionCounterexample

/-! ### An inhabited gated extension -/

namespace VaughtConjecture.GatedExtensionExample

open Finset Label CellScheme UnionFillCounterexample StageType

variable {α : Ordinal.{u}} {F : Label.{u}}

/-- The type on three points of `UnionFillCounterexample` below the full grade, labelled
`labelling ⊤ F`. -/
private noncomputable def D₀ (α : Ordinal.{u}) (F : Label.{u}) (hF : IsSelfVisible 2 F)
    (hFα : AtStage α F) : StageType.{u} α 3 where
  toScheme := S
  label := labelling ⊤ F
  isWellFormed := isWellFormed_S
  isCoded := isCoded_S
  isLawful := isLawful_labelling (isSelfVisible_top 1) hF le_top
  atStage d := by
    unfold labelling
    split_ifs
    · exact atStage_top
    · exact hFα
    · exact atStage_bot

variable (hF : IsSelfVisible 2 F) (hFα : AtStage α F)

/-- The display: `D₀` with the apex added. -/
private noncomputable def Q : StageType.{u} α 3 :=
  (D₀ α F hF hFα).addApex isLegalBelowFullGrade_S (by omega)

/-- The display is legal. -/
private theorem isLegal_Q : (Q hF hFα).IsLegal := StageType.isLegal_addApex _ _

/-- The cells of the display below the apex, those of `D₀`. -/
private noncomputable def oldCell (d : Fin 9) : Fin (Q hF hFα).card := Fin.castSucc d

/-- The apex of the display. -/
private noncomputable def apexCell : Fin (Q hF hFα).card := Fin.last 9

private theorem faces_Q : (Q hF hFα).toCellScheme.faces = Geometry.intervalPlan univ := rfl

private theorem gradedIndex_oldCell (d : Fin 9) :
    (Q hF hFα).toCellScheme.gradedIndex (oldCell hF hFα d) = cells.gradedIndex d :=
  Scheme.appendFullCellScheme_gradedIndex_castSucc S 3 d

private theorem gradedIndex_apexCell :
    (Q hF hFα).toCellScheme.gradedIndex (apexCell hF hFα) = ((univ : Finset (Fin 3)), 3) :=
  Scheme.appendFullCellScheme_gradedIndex_last S 3

private theorem scope_oldCell (d : Fin 9) :
    (Q hF hFα).toCellScheme.scope (oldCell hF hFα d) = cellScope d :=
  Scheme.appendFullCellScheme_scope_castSucc S 3 d

private theorem scope_apexCell : (Q hF hFα).toCellScheme.scope (apexCell hF hFα) = univ :=
  Scheme.appendFullCellScheme_scope_last S 3

private theorem label_oldCell (d : Fin 9) :
    (Q hF hFα).label (oldCell hF hFα d) = labelling ⊤ F d :=
  addApex_label_castSucc (t := D₀ α F hF hFα) isLegalBelowFullGrade_S (by omega) d

private theorem cases_Q (i : Fin (Q hF hFα).card) :
    i = apexCell hF hFα ∨ ∃ d : Fin 9, i = oldCell hF hFα d := by
  -- The cells of the display are those of `D₀` and the apex (`addApex`, by definition).
  change Fin ((D₀ α F hF hFα).toScheme.card + 1) at i
  induction i using Fin.lastCases with
  | last => exact .inl rfl
  | cast d => exact .inr ⟨d, rfl⟩

/-- The row of an old cell at an old cell is the row of `S`. -/
private theorem row_oldCell (s : Fin 9) (t : (Q hF hFα).toCellScheme.below
      ((Q hF hFα).toCellScheme.gradedIndex (oldCell hF hFα s))) (d : Fin 9)
    (ht : t.1 = oldCell hF hFα d) :
    (Q hF hFα).rows.row (oldCell hF hFα s) t =
      if live s = true ∧ live d = true then rowValue else ⊥ := by
  obtain ⟨t, ht'⟩ := t
  subst ht
  -- The rows of `addApex` at an old cell, unfolded (`Scheme.appendFullCell`, by definition).
  change (if hs : Fin.castSucc s = Fin.last _ then _ else _) = _
  exact (dite_eq_right_of_eq_false (eq_false (Fin.castSucc_ne_last s))).trans rfl

private theorem mem_faces_castSuccEmb :
    univ.map (Fin.castSuccEmb : Fin 2 ↪ Fin 3) ∈ (Q hF hFα).toCellScheme.faces := by
  rw [faces_Q]; decide +kernel

/-- The empty root. -/
def emptyRoot : Fin 0 ↪ Fin 2 := ⟨Fin.elim0, fun a ↦ a.elim0⟩

private theorem univ_map_extendByLast_f :
    univ.map (extendByLast emptyRoot) = ({2} : Finset (Fin 3)) := by
  rw [univ_map_extendByLast]; decide +kernel

private theorem mem_faces_extendByLast :
    univ.map (extendByLast emptyRoot) ∈ (Q hF hFα).toCellScheme.faces := by
  rw [univ_map_extendByLast_f, faces_Q]; decide +kernel

/-- The private type: the face `{0, 1}` of the display. -/
private noncomputable def P : StageType.{u} α 2 :=
  (Q hF hFα).comap Fin.castSuccEmb (mem_faces_castSuccEmb hF hFα)

/-- The donor: the face `{2}` of the display. -/
private noncomputable def d : StageType.{u} α 1 :=
  (Q hF hFα).comap (extendByLast emptyRoot) (mem_faces_extendByLast hF hFα)

private theorem mem_faces_emptyRoot : univ.map emptyRoot ∈ (P hF hFα).toCellScheme.faces := by
  rw [P, map_univ_mem_comap_faces_iff, faces_Q]; decide +kernel

/-- The type of the root, on no points. -/
private noncomputable def p : StageType.{u} α 0 :=
  (P hF hFα).comap emptyRoot (mem_faces_emptyRoot hF hFα)

private theorem restrictFace_P : restrictFace Fin.castSuccEmb (Q hF hFα) = some (P hF hFα) :=
  restrictFace_of_mem _ _ _

private theorem restrictFace_d :
    restrictFace (extendByLast emptyRoot) (Q hF hFα) = some (d hF hFα) :=
  restrictFace_of_mem _ _ _

private theorem restrictFace_p : restrictFace emptyRoot (P hF hFα) = some (p hF hFα) :=
  restrictFace_of_mem _ _ _

private theorem restrictFace_d_castSuccEmb :
    restrictFace Fin.castSuccEmb (d hF hFα) = some (p hF hFα) := by
  rw [restrictFace_trans _ _ _ (restrictFace_d hF hFα), castSuccEmb_trans_extendByLast,
    ← restrictFace_trans _ _ _ (restrictFace_P hF hFα), restrictFace_p]

/-- The cells visible through the private face are the old cells with scope in `{0, 1}`. -/
private theorem mem_visible_castSuccEmb (d : Fin 9) :
    oldCell hF hFα d ∈
        (Q hF hFα).toCellScheme.visible (Set.range (Fin.castSuccEmb : Fin 2 ↪ Fin 3)) ↔
      cellScope d ⊆ {0, 1} := by
  -- Visibility is containment of the scope (`CellScheme.visible`, by definition).
  change ((Q hF hFα).toCellScheme.scope (oldCell hF hFα d) : Set (Fin 3)) ⊆ _ ↔ _
  rw [scope_oldCell]
  have : Set.range (Fin.castSuccEmb : Fin 2 ↪ Fin 3) =
      (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp [Fin.ext_iff]
  rw [this, coe_subset]

/-- The only cell visible through the donor face is the cell `2`. -/
private theorem eq_of_mem_visible_extendByLast (e : Fin (Q hF hFα).card)
    (he : e ∈ (Q hF hFα).toCellScheme.visible (Set.range (extendByLast emptyRoot))) :
    e = oldCell hF hFα 2 := by
  have hr : Set.range (extendByLast emptyRoot) = (({2} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [← univ_map_extendByLast_f]; simp
  -- Visibility is containment of the scope (`CellScheme.visible`, by definition).
  change ((Q hF hFα).toCellScheme.scope e : Set (Fin 3)) ⊆ _ at he
  rw [hr, coe_subset] at he
  rcases cases_Q hF hFα e with rfl | ⟨d, rfl⟩
  · rw [scope_apexCell] at he
    exact absurd (he (mem_univ 0)) (by decide)
  · rw [scope_oldCell] at he
    congr 1
    revert d; decide +kernel

/-- The gated extension of the private type over the empty root with the donor `{2}`: the gate is
the cell at `(univ, 2)`, which has no twins, and the cap is the cell at `({0, 1}, 2)`. -/
private noncomputable def E (hF0 : F ≠ ⊥) : GatedExtension (P hF hFα) emptyRoot (d hF hFα) where
  display := Q hF hFα
  isLegal := isLegal_Q hF hFα
  restrictFace_castSuccEmb := restrictFace_P hF hFα
  restrictFace_extendByLast := restrictFace_d hF hFα
  gate := oldCell hF hFα 8
  cap := oldCell hF hFα 6
  gradedIndex_gate := by rw [gradedIndex_oldCell]; rfl
  gradedIndex_cap := by rw [gradedIndex_oldCell, gradedIndex_cells]; decide +kernel
  label_twin t ht htG := by
    rcases cases_Q hF hFα t with rfl | ⟨e, rfl⟩
    · rw [gradedIndex_apexCell] at ht
      exact absurd (congrArg Prod.snd ht) (by decide)
    · rw [gradedIndex_oldCell] at ht
      have : e = 8 := gradedIndex_injective (ht.trans rfl)
      exact absurd (congrArg (oldCell hF hFα) this) htG
  isGate :=
    { cap_mem := (mem_visible_castSuccEmb hF hFα 6).mpr (by decide)
      scope_cap_subset := by rw [scope_oldCell, scope_oldCell]; exact subset_univ _
      grade_cap := rfl
      cap_ne_bot := by
        rw [label_oldCell]
        simpa [labelling, live, cellGrade] using hF0
      le_gate := fun e he ↦ by
        rw [eq_of_mem_visible_extendByLast hF hFα e he, gradedIndex_oldCell,
          gradedIndex_oldCell]
        simp only [gradedIndex_cells, Prod.mk_le_mk]; decide
      reads := fun e he hnot ↦ by
        obtain rfl := eq_of_mem_visible_extendByLast hF hFα e he
        refine .top ⟨oldCell hF hFα 6, by
            -- Membership below the gate compares graded indices (`CellScheme.below`).
            change (Q hF hFα).toCellScheme.gradedIndex (oldCell hF hFα 6) ≤
              (Q hF hFα).toCellScheme.gradedIndex (oldCell hF hFα 8)
            rw [gradedIndex_oldCell, gradedIndex_oldCell]
            simp only [gradedIndex_cells, Prod.mk_le_mk]; decide⟩
          ((mem_visible_castSuccEmb hF hFα 6).mpr (by decide)) le_rfl ?_ ?_
        · rw [label_oldCell hF hFα 2]; simp [labelling, live, cellGrade]
        · rw [row_oldCell hF hFα 8 _ 6 rfl, row_oldCell hF hFα 8 _ 2 rfl]
          simp [live] }

/-- The gate of `E` has no twins. -/
private theorem eq_gate_of_gradedIndex (hF0 : F ≠ ⊥) (t : Fin (Q hF hFα).card)
    (ht : (Q hF hFα).toCellScheme.gradedIndex t = (univ, 2)) : t = (E hF hFα hF0).gate := by
  rcases cases_Q hF hFα t with rfl | ⟨e, rfl⟩
  · rw [gradedIndex_apexCell] at ht
    exact absurd (congrArg Prod.snd ht) (by decide)
  · rw [gradedIndex_oldCell] at ht
    exact congrArg (oldCell hF hFα) (gradedIndex_injective (ht.trans rfl))

end VaughtConjecture.GatedExtensionExample

namespace VaughtConjecture.StageType

open Finset Label GatedExtensionExample

/-- **The structure of a gated extension is inhabited** at private arity `2` over the empty root:
for every label `F ≠ ⊥` self-visible at `2` and at the stage `α`, there are a legal private type
`P` on two points, the type `p` of the empty root, a legal donor `d` on one point, and a cell `C`
of `P` of graded index `(univ, 2)` not labelled `⊥`, below which `d` is anchored, so that every
hypothesis of the gated pinned extension property holds for them, and a gated extension of `P`
over the empty root with donor `d` whose cap carries the label of `C` and whose gate has no
twins.  Here `P` has a unique cell of graded index `(univ, 2)`.  The private type
`GatedExtensionCounterexample.P α`, whose two such cells are ordered oppositely by two lawful
labellings in the cap ball of its labelling at `2`, has no gated extension
(`GatedExtensionCounterexample.isEmpty_gatedExtension`). -/
theorem GatedExtension.instance_two_zero {α : Ordinal.{u}} {F : Label.{u}}
    (hF : IsSelfVisible 2 F) (hFα : AtStage α F) (hF0 : F ≠ ⊥) :
    ∃ (P : StageType.{u} α 2) (p : StageType.{u} α 0) (d : StageType.{u} α 1) (C : Fin P.card),
      P.IsLegal ∧ restrictFace emptyRoot P = some p ∧ d.IsLegal ∧
      restrictFace Fin.castSuccEmb d = some p ∧ P.toCellScheme.gradedIndex C = (univ, 2) ∧
      P.label C ≠ ⊥ ∧ P.IsAnchored C d ∧
      ∃ E : GatedExtension P emptyRoot d, E.display.label E.cap = P.label C ∧
        ∀ t, E.display.toCellScheme.gradedIndex t = (univ, 2) → t = E.gate := by
  have h6 : oldCell hF hFα 6 ∈ Set.range ((Q hF hFα).cellMap Fin.castSuccEmb) := by
    rw [Scheme.range_cellMap, mem_coe, Scheme.mem_visibleCells]
    exact (mem_visible_castSuccEmb hF hFα 6).mpr (by decide)
  obtain ⟨C, hC⟩ := h6
  have hlab : (P hF hFα).label C = F := by
    -- The labels of the face `P` are those of its cells in the display (`comap_label`).
    change (Q hF hFα).label ((Q hF hFα).cellMap Fin.castSuccEmb C) = F
    rw [hC, label_oldCell]; simp [UnionFillCounterexample.labelling,
      UnionFillCounterexample.live, UnionFillCounterexample.cellGrade]
  refine ⟨P hF hFα, p hF hFα, d hF hFα, C,
    (isLegal_Q hF hFα).restrictFace _ (restrictFace_P hF hFα), restrictFace_p hF hFα,
    (isLegal_Q hF hFα).restrictFace _ (restrictFace_d hF hFα), restrictFace_d_castSuccEmb hF hFα,
    ?_, by rw [hlab]; exact hF0, ?_, E hF hFα hF0, ?_, eq_gate_of_gradedIndex hF hFα hF0⟩
  · -- The cap has full scope and grade `2` in the private type.
    have hsc : (P hF hFα).toCellScheme.scope C = univ := by
      -- The scope of a cell of `P` is the preimage of its scope in the display (`comap_scope`).
      change ((Q hF hFα).toCellScheme.scope ((Q hF hFα).cellMap Fin.castSuccEmb C)).preimage
        Fin.castSuccEmb (Fin.castSuccEmb.injective.injOn) = _
      rw [hC, scope_oldCell]
      ext x; fin_cases x <;> simp [UnionFillCounterexample.cellScope]
    have hgr : (P hF hFα).toCellScheme.grade C = 2 := by
      -- A cell of `P` has its grade in the display (`comap_grade`).
      change (Q hF hFα).toCellScheme.grade ((Q hF hFα).cellMap Fin.castSuccEmb C) = 2
      rw [hC]; rfl
    exact Prod.ext hsc hgr
  · -- Every donor label is `⊤`.
    refine isAnchored_of_forall_label_eq_bot_or_top _ _ fun j _ ↦ .inr ?_
    -- The labels of the donor are those of its cells in the display (`comap_label`).
    change (Q hF hFα).label ((Q hF hFα).cellMap (extendByLast emptyRoot) j) = ⊤
    have hj := (Q hF hFα).cellMap_mem (extendByLast emptyRoot) j
    rw [Scheme.mem_visibleCells] at hj
    rw [eq_of_mem_visible_extendByLast hF hFα _ hj, label_oldCell]
    simp [UnionFillCounterexample.labelling, UnionFillCounterexample.live,
      UnionFillCounterexample.cellGrade]
  · -- The cap of `E` is the old cell `6` of the display `Q` (`E`, by definition).
    change (Q hF hFα).label (oldCell hF hFα 6) = (P hF hFα).label C
    rw [hlab, label_oldCell]
    simp [UnionFillCounterexample.labelling, UnionFillCounterexample.live,
      UnionFillCounterexample.cellGrade]

end VaughtConjecture.StageType

end

-- VaughtConjecture.Continuation.AnchoredDeterminationCounterexample
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.AnchoredDetermination
-- import VaughtConjecture.Continuation.ExactReceivingExamples
-- import VaughtConjecture.Extension.GatedExtensionCounterexample

/-!
# Determination over anchored contexts fails

Roadmap, Layer 3 ((R2) and (R3) of the table of 3.4); the refuting instance for the anchored
context of `VaughtConjecture.Continuation.AnchoredDetermination`.

**The instance**, at every limit stage `α`:

* the **root** is the stage type on no points (the empty root);
* the **donor** (`AnchoredDeterminationCounterexample.donor α`) is the stage type on one point
  whose only cell is an apex of grade `1` labelled `⊤`, the apex added to the one-point scheme
  with no cells (`StageType.addApex`, `StageType.cellless`).  It is legal, a coface of the empty
  root, and not top-free, so the empty root is not a rigid core of it
  (`StageType.isRigidCoreIn_empty_iff_isTopFree`);
* the **context** (`AnchoredDeterminationCounterexample.context α`) is the legal two-point type
  `GatedExtensionCounterexample.P α`, whose cells `3` and `4` have graded index `(univ, 2)` and
  are labelled `⊤`, capped at an ordinal `c < α` self-visible at `2` (`StageType.cap`).  It is
  legal and top-free, and cell `3`, labelled `c`, is a private cap.  The donor's only label is `⊤`
  (`AnchoredDeterminationCounterexample.donor_label_eq_top`), so the label bound and the anchoring
  (`StageType.isAnchored_of_forall_label_eq_bot_or_top`) hold vacuously, and the context is an
  anchored context for the donor (`StageType.IsAnchoredContext`).  The instance uses only the
  clauses `n + 1 < k` and the existence of a cell of graded index `(univ, k)`.

Over this context, along the empty face, the donor is determined neither within the receiving
family of any coface at any permitted cutoff nor within the stage types on the scheme of any
coface (`AnchoredDeterminationCounterexample.exists_not_isDeterminedWithin`): the context is
top-free, so no private top is available to a new cell
(`StageType.not_hasAvailablePrivateTop_of_isTopFree`), and capping the new cells lowers the apex to
an ordinal (`StageType.not_isDeterminedWithin_receivingFamily_of_not_hasAvailablePrivateTop`).  So
cutoff determination with a donor fails for the anchored context
(`AnchoredDeterminationCounterexample.not_cutoffDonorDetermination`), while donor acquisition holds
for it in every model (`Realization.donorAcquisition_isAnchoredContext`).

The refuted statement is determination for this predicate; nothing here refutes (R2) or (R3).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.AnchoredDeterminationCounterexample

open Finset StageType Realization Label

variable (α : Ordinal.{u})

/-- The stage type on one point with no cells. -/
def celllessType : StageType.{u} α 1 :=
  ExactReceivingExamples.celllessTypeAt α

/-- **The donor**: the stage type on one point whose only cell is an apex of grade `1`, labelled
`⊤`. -/
noncomputable def donor : StageType.{u} α 1 :=
  ExactReceivingExamples.apexPointAt α

/-- The donor is legal. -/
theorem isLegal_donor : (donor α).IsLegal :=
  ExactReceivingExamples.isLegal_apexPointAt α

/-- The donor is not top-free: its apex is labelled `⊤`. -/
theorem not_isTopFree_donor : ¬ (donor α).IsTopFree :=
  ExactReceivingExamples.not_isTopFree_apexPointAt α

/-- The donor has exactly one cell, the apex, so its only label is `⊤`. -/
theorem donor_label_eq_top (j : Fin (donor α).card) : (donor α).label j = ⊤ := by
  obtain rfl : j = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
  exact addApex_label_last _ one_pos

/-- **The empty root is not a rigid core of the donor**, at a limit stage. -/
theorem not_isRigidCoreIn_donor (hα : Order.IsSuccLimit α) :
    ¬ (donor α).IsRigidCoreIn Fin.castSuccEmb :=
  fun h ↦ not_isTopFree_donor α
    ((isRigidCoreIn_empty_iff_isTopFree hα (isLegal_donor α) Fin.castSuccEmb).mp h)

/-- **The context**: the legal two-point type `GatedExtensionCounterexample.P α`, whose two cells of
graded index `(univ, 2)` are labelled `⊤`, capped at an ordinal `c < α` self-visible at `2`. -/
noncomputable def context {c : Ordinal.{u}} (hc : IsSelfVisible 2 (c : Label.{u})) (hcα : c < α) :
    StageType.{u} α 2 :=
  (GatedExtensionCounterexample.P α).cap c hc hcα

variable {α} {c : Ordinal.{u}} (hc : IsSelfVisible 2 (c : Label.{u})) (hcα : c < α)

/-- The context is legal. -/
theorem isLegal_context : (context α hc hcα).IsLegal :=
  isLegal_cap.mpr (GatedExtensionCounterexample.isLegal_P α)

/-- The context is top-free. -/
theorem isTopFree_context : (context α hc hcα).IsTopFree :=
  isTopFree_cap

/-- **The context is an anchored context for the donor**: its cell `3` has graded index
`(univ, 2)` (and is labelled `c`, by the cap).  The donor's only label is `⊤`
(`donor_label_eq_top`), so the label bound and the anchoring hold vacuously. -/
theorem isAnchoredContext_context : (context α hc hcα).IsAnchoredContext (donor α) :=
  -- the context has five cells (`GatedExtensionCounterexample.P`); cell `3` has graded index
  -- `(univ, 2)`
  ⟨by omega, ⟨3, by change 3 < 5; omega⟩, rfl, fun j hj ↦ absurd (donor_label_eq_top α j) hj,
    isAnchored_of_forall_label_eq_bot_or_top _ _ fun j _ ↦ .inr (donor_label_eq_top α j)⟩

/-- **The refuting instance**: at a limit stage, the context is a legal anchored context for the
donor whose face along the empty embedding is a stage type `t` on no points, the donor is a coface
of `t` in which the root is not a rigid core, and over the context along the empty face the donor
is determined neither within the receiving family of any coface at any permitted cutoff nor within
the stage types on the scheme of any coface. -/
theorem exists_not_isDeterminedWithin (hα : Order.IsSuccLimit α) :
    ∃ (t' : StageType.{u} α 2) (h : Fin 0 ↪ Fin 2) (t : StageType.{u} α 0),
      t'.IsLegal ∧ t'.IsAnchoredContext (donor α) ∧ restrictFace h t' = some t ∧
        donor α ∈ t.cofaces ∧ ¬ (donor α).IsRigidCoreIn Fin.castSuccEmb ∧
        ∀ D' : StageType.{u} α 3, restrictFace Fin.castSuccEmb D' = some t' →
          (∀ δ, IsPermittedCutoff α δ →
            ¬ IsDeterminedWithin (receivingFamily D' δ) t' h (donor α)) ∧
          ¬ IsDeterminedWithin (saturationFamily D'.toScheme) t' h (donor α) := by
  obtain ⟨c, -, hcα, hc⟩ := exists_lt_lt_isSelfVisible hα.isSuccPrelimit hα.bot_lt 2
  let h : Fin 0 ↪ Fin 2 := Function.Embedding.ofIsEmpty
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((context α hc hcα).isSome_restrictFace_of_zero h)
  have hnr := not_isRigidCoreIn_donor α hα
  refine ⟨context α hc hcα, h, t, isLegal_context hc hcα, isAnchoredContext_context hc hcα, ht,
    mem_cofaces_of_zero (isLegal_donor α), hnr, fun D' hD' ↦ ?_⟩
  have hav := not_hasAvailablePrivateTop_of_isTopFree hD' (isTopFree_context hc hcα)
  have htop := exists_new_top_of_not_isRigidCoreIn hnr
  exact ⟨fun _ hδ ↦ not_isDeterminedWithin_receivingFamily_of_not_hasAvailablePrivateTop hα hD'
    hav htop hδ, not_isDeterminedWithin_saturationFamily_of_not_hasAvailablePrivateTop hα hD' hav
    htop⟩

/-- **Cutoff determination with a donor fails for the anchored context**, already at `ω`, while
donor acquisition holds for it in every model (`Realization.donorAcquisition_isAnchoredContext`).
This refutes determination for this predicate only. -/
theorem not_cutoffDonorDetermination :
    ¬ CutoffDonorDetermination.{u} fun t' _ d ↦ t'.IsAnchoredContext d := by
  intro hdet
  obtain ⟨t', h, t, ht', hP, ht, hd, hnr, hno⟩ :=
    exists_not_isDeterminedWithin Ordinal.isSuccLimit_omega0.{u}
  obtain ⟨D', hD', δ, hδ, hdet'⟩ :=
    hdet.exists_coface t' h _ Ordinal.isSuccLimit_omega0 ht' hP t ht hd hnr
  exact (hno D' hD'.2).1 δ hδ hdet'

end VaughtConjecture.AnchoredDeterminationCounterexample

end
