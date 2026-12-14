-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.Gd535b871c3fd8
import AFKBatch.G348036b02106f
import AFKBatch.Gf4ea621f161c7
import AFKBatch.G2021fa9b6b506
import AFKBatch.G145c172bfe096


-- VaughtConjecture.Stage.MarkedCap
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Label.Band
-- import VaughtConjecture.Stage.Threshold
-- import VaughtConjecture.Stage.TopFree

/-!
# Marked caps: forced thresholds are read by the row of a top cap

Roadmap, Layer 3 ((R3) of the table of 3.4: the hollow context, with its private cap and
marker).  Everything here concerns labels and stage types only: no
realization and no model is involved.

Throughout, `β` is a limit stage and `α ≥ β + ω`; in the application `β = λ_ξ` and
`α = λ_{ξ+1}` are consecutive block stages.

**The splice of two witnesses** (`Label.TransformsTo.splice_bandMap`, compiled in this repository
(theorem named)) is in `Label/Band`; the band lift below uses it at every cell labelled `⊤`.

**Top caps and markers.**  A **top cap** of a stage type `q` (`StageType.IsTopCap`) is a cell of
full scope labelled `⊤` whose grade `N` is the largest grade of a cell labelled `⊤`; every cell
labelled `⊤` lies below it (`StageType.IsTopCap.mem_below`), and a legal stage type that is not
top-free has one (`StageType.exists_isTopCap`, from completeness and availability).  A **marker**
of a cell `c` (`StageType.IsMarker`) is a cell below `c` labelled `⊤` at which the row of `c`, read
with `Scheme.rowAt`, is least among the cells below `c` labelled `⊤`; every cell labelled `⊤` has
one (`StageType.exists_isMarker`, no hypothesis).

**The band lift** (`StageType.IsMarker.exists_lift`, compiled in this repository (theorem named)).
For a legal `q` at `β` with a top cap `c` of grade `N` and a marker `r`, the row of `c` reads `r`
at an ordinal `μ + j` (`μ` zero or a limit), and the labelling equal to `q` below `β` and to the
band map from `μ` to `β` at `N` of the row of `c` at the cells labelled `⊤` is a lawful lift of
`q` to `α`.  Order: the rows are orderly.  Availability at a cell labelled `⊤`: availability of
the row of `c` (lawful below `c` by consistency), whose cell is labelled `⊤` by locality of `q` at
`c`.  Locality at a cell `s` labelled `⊤`: the splice of locality of `q` at `s` with locality at
`s` of the row of `c`.  The other cells keep the laws of `q`.

**Forcing is read by the rows** (`StageType.IsMarker.le_grade_and_visibilityReplace_rowAt_le`,
`StageType.ForcesThreshold.le_grade_and_visibilityReplace_rowAt_le`, compiled in this repository
(theorem named)).  Cover-hollowness reads the provisional values of the tops through forcing
(every lift of a rooted cover); the hollow construction of the roadmap (Layer 3, 3.3: the private
cap and the marker labelled `⊤`, and the marker clause of `Correct`) reads them through the row of
a top cap, the **row reading**.  The implication holds: if `(q, f)` forces the threshold `L` at a
cell of the root labelled `⊤`, transported to the cell `e` of `q`, then for every top cap `c` of
grade `N` and every marker `r` of `c`, `L ≤ N` and
`visibilityReplace N L (q.rowAt c r) ≤ q.rowAt c e`.  The band lift has the label `β + min j' N`
at `e` when the row of `c` reads `e` in the block of the marker, at `μ + j'`, and `β + N`
otherwise; forcing `L` makes it at least `β + L`.  Where the inequality says something (the marker
read at `μ + j` with `j < N`), it gives `q.rowAt c e ≥ μ + L`.  When the forcing comes from the
order law or from the rows (`StageType.forcesThreshold_of_row_le_of_grade_le`), this already
follows from the minimality of the marker; the content of the statement lies in thresholds forced
by all lifts in some other way, which no compiled instance exhibits.

**The marked-cap context** (`StageType.IsMarkedCapContext`, defined in this repository; acquisition
proved, general determination open).  A stage type `t'` on `k` points is a marked-cap context along
`h : Fin n ↪ Fin k` when it has a top cap `c` of grade `N > n + 1` and a marker `r` of `c` with
`visibilityReplace N (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a` at every cell `a` of the root (visible
through `h`) labelled `⊤`.  The finite step from forcing is compiled: a legal rooted cover with a
top cap of grade above `n + 1` that forces `n + 1` at every cell of its root labelled `⊤` is a
marked-cap context (`StageType.isMarkedCapContext_of_forcesThreshold`).  A marked-cap context is
not top-free (`StageType.IsMarkedCapContext.not_isTopFree`), so a context on no points is not one
(`StageType.not_isMarkedCapContext_of_zero`), and neither is a context whose cells labelled `⊤`
have grades at most `n + 1` (`StageType.not_isMarkedCapContext_of_grade_le`).  The
statements with the top grade, the form at a cover-hollow realization, and the exclusion of the
determination counterexamples are in `VaughtConjecture.Continuation.MarkedCap`.

Acquisition (`Realization.HollowAcquisition` for this predicate) is proved
(`Realization.hollowAcquisition_isMarkedCapContext`, in
`VaughtConjecture.Continuation.MarkedCarrierAcquisition`).  Determination in general
(`Realization.SchemeDetermination` or `Realization.CutoffDetermination` for it) is open, and
nothing here proves (R3).

## Placement

This file belongs to Layer 1 of `roadmap/README.md`; the splice and its lemmas about the band map
are in `Label/Band`.

## References

The band map and the band rule are the post-composition in the proof of [Kni26, Lemma 5.3.5];
the transformation relation is [Kni26, Definition 2.3.9].
-/

universe u

namespace VaughtConjecture

open Finset Order
open scoped Ordinal

namespace Label

section Helper

variable {β : Ordinal.{u}}

/-- A label between an ordinal and a stage is an ordinal below the stage. -/
private theorem exists_coe_eq_of_le_of_lt {x : Label.{u}} {o : Ordinal.{u}}
    (h₀ : (o : Label.{u}) ≤ x) (h : x < β) : ∃ ν : Ordinal.{u}, x = ν ∧ ν < β := by
  induction x using recBotCoeTop with
  | bot => exact absurd h₀ (not_le.mpr (WithBot.bot_lt_coe _))
  | coe ν => exact ⟨ν, rfl, WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h)⟩
  | top => exact absurd h (not_lt.mpr le_top)

end Helper

end Label

namespace StageType

open Label

variable {α β : Ordinal.{u}} {m k n : ℕ} {q : StageType.{u} β m} {c r e : Fin q.card}

/-! ### Top caps and markers -/

/-- A **top cap** of `q`: a cell of full scope labelled `⊤` whose grade is at least the grade of
every cell labelled `⊤`, so that its grade is the largest grade of a cell labelled `⊤`. -/
def IsTopCap (q : StageType.{u} β m) (c : Fin q.card) : Prop :=
  q.toCellScheme.scope c = univ ∧ q.label c = ⊤ ∧
    ∀ x, q.label x = ⊤ → q.toCellScheme.grade x ≤ q.toCellScheme.grade c

/-- Every cell labelled `⊤` lies below a top cap. -/
theorem IsTopCap.mem_below (hc : q.IsTopCap c) {x : Fin q.card} (hx : q.label x = ⊤) :
    x ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex c) := by
  -- membership below `c` is the comparison of graded indices
  change q.toCellScheme.gradedIndex x ≤ q.toCellScheme.gradedIndex c
  exact Prod.mk_le_mk.mpr ⟨by rw [hc.1]; exact subset_univ _,
    hc.2.2 x hx⟩

/-- **No cell above a top cap is labelled `⊤`.** -/
theorem IsTopCap.label_ne_top_of_grade_lt (hc : q.IsTopCap c) {x : Fin q.card}
    (hx : q.toCellScheme.grade c < q.toCellScheme.grade x) : q.label x ≠ ⊤ :=
  fun h ↦ (hc.2.2 x h).not_gt hx

/-- **No cell of grade above a top cap is a top cap.** -/
theorem IsTopCap.not_isTopCap_of_grade_lt (hc : q.IsTopCap c) {x : Fin q.card}
    (hx : q.toCellScheme.grade c < q.toCellScheme.grade x) : ¬ q.IsTopCap x :=
  fun hx' ↦ hc.label_ne_top_of_grade_lt hx hx'.2.1

/-- **A legal stage type with a cell labelled `⊤` has a top cap**: completeness gives a cell of
full scope at the largest grade `K` of a cell labelled `⊤`, and availability gives one such cell
labelled `⊤`. -/
theorem exists_isTopCap (hq : q.IsLegal) (h : ¬ q.IsTopFree) : ∃ c, q.IsTopCap c := by
  classical
  set T := univ.filter fun d : Fin q.card ↦ q.label d = ⊤
  have hT : T.Nonempty := by
    obtain ⟨s, hs⟩ : ∃ s, q.label s = ⊤ := by
      by_contra h'
      exact h fun d hd ↦ h' ⟨d, hd⟩
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  obtain ⟨E, hE, hEmax⟩ := T.exists_max_image (fun d ↦ q.toCellScheme.grade d) hT
  have hEt : q.label E = ⊤ := (mem_filter.mp hE).2
  have hpos : 0 < q.toCellScheme.grade E := q.isWellFormed.isWellFormed.grade_pos E
  obtain ⟨D', hD'⟩ := hq.isComplete ((univ : Finset (Fin m)), q.toCellScheme.grade E)
    ⟨q.univ_mem_faces, hpos, by
      -- the second component of the pair is the grade, the first the whole ground set
      change q.toCellScheme.grade E ≤ #(Finset.univ : Finset (Fin m))
      rw [Finset.card_univ, Fintype.card_fin]
      exact q.grade_le E⟩
  have hD's : q.toCellScheme.scope D' = univ := congrArg Prod.fst hD'
  have hD'g : q.toCellScheme.grade D' = q.toCellScheme.grade E := congrArg Prod.snd hD'
  obtain ⟨C, hC, hEC⟩ := q.isLawful.availability E D' (hD's ▸ subset_univ _) hD'g.symm
  have hCi : q.toCellScheme.gradedIndex C = (univ, q.toCellScheme.grade E) := hC.trans hD'
  refine ⟨C, congrArg Prod.fst hCi, top_le_iff.mp (hEt ▸ hEC), fun x hx ↦ ?_⟩
  rw [show q.toCellScheme.grade C = q.toCellScheme.grade E from congrArg Prod.snd hCi]
  exact hEmax x (mem_filter.mpr ⟨mem_univ _, hx⟩)

/-- A **marker** of the cell `c`: a cell below `c` labelled `⊤` at which the row of `c` is least
among the cells below `c` labelled `⊤`. -/
def IsMarker (q : StageType.{u} β m) (c r : Fin q.card) : Prop :=
  q.label r = ⊤ ∧ r ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex c) ∧
    ∀ x, q.label x = ⊤ → x ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex c) →
      q.rowAt c r ≤ q.rowAt c x

/-- **Every cell labelled `⊤` has a marker**: the cells below it labelled `⊤` form a finite set
containing the cell itself, and the row takes a least value on it. -/
theorem exists_isMarker (hc : q.label c = ⊤) : ∃ r, q.IsMarker c r := by
  classical
  set S := univ.filter fun x : Fin q.card ↦
    q.label x = ⊤ ∧ x ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex c)
  have hS : S.Nonempty :=
    ⟨c, mem_filter.mpr ⟨mem_univ _, hc, q.toCellScheme.mem_below_gradedIndex c⟩⟩
  obtain ⟨r, hr, hmin⟩ := S.exists_min_image (q.rowAt c) hS
  obtain ⟨-, hrt, hrc⟩ := mem_filter.mp hr
  exact ⟨r, hrt, hrc, fun x hx hxc ↦ hmin x (mem_filter.mpr ⟨mem_univ _, hx, hxc⟩)⟩

/-! ### The band lift of the marker's block -/

/-- **The band lift.**  Let `β` be a limit, `β + ω ≤ α`, `q` a legal stage type at `β`, `c` a top
cap of `q` of grade `N`, and `r` a marker of `c`.  The entry of the row of `c` at `r` is `μ + j`
with `μ` zero or a limit, and some stage type at `α` reducing to `q` carries, at every cell `d`
labelled `⊤` in `q`, the band map from `μ` to `β` at `N` of the row of `c` read at `d`.

The labels below `β` are kept.  Order: the rows are orderly, and the band map keeps
self-visibility at the grades at most `N`.  Availability: at a cell labelled `⊤` it is
availability of the row of `c`, which is lawful below `c`; the cell it gives is labelled `⊤` by
locality of `q` at `c`.  Locality at a cell `s` labelled `⊤` is the splice
(`Label.TransformsTo.splice_bandMap`) of locality of `q` at `s` with locality at `s` of the row of
`c`; at the other cells it is locality of `q`. -/
theorem IsMarker.exists_lift (hβ : IsSuccLimit β) (hα : β + ω ≤ α) (hq : q.IsLegal)
    (hc : q.IsTopCap c) (hr : q.IsMarker c r) :
    ∃ (μ : Ordinal.{u}) (j : ℕ), IsSuccPrelimit μ ∧
      q.rowAt c r = ((μ + j : Ordinal.{u}) : Label.{u}) ∧
      ∃ Q : StageType.{u} α m, Q.reduce hβ.isSuccPrelimit = q ∧
        ∀ (d : Fin q.card) (d' : Fin Q.card), (d' : ℕ) = d → q.label d = ⊤ →
          Q.label d' = bandMap β μ (q.toCellScheme.grade c) (q.rowAt c d) := by
  classical
  have hβ' := hβ.isSuccPrelimit
  set N := q.toCellScheme.grade c
  obtain ⟨hrt, hrc, hrmin⟩ := hr
  -- the entry at the marker is an ordinal `μ + j`
  have hne_bot : q.rowAt c r ≠ ⊥ := by
    intro h
    rw [Scheme.rowAt_of_mem hrc] at h
    have := (q.isLawful.locality c).eq_bot (d := ⟨r, hrc⟩) h
    rw [hrt, hc.2.1, min_self] at this
    exact top_ne_bot this
  have hne_top : q.rowAt c r ≠ ⊤ := ((q.isCoded.rowAt_lt c r).trans_le le_top).ne
  obtain ⟨o, ho⟩ : ∃ o : Ordinal.{u}, q.rowAt c r = o := by
    induction h : q.rowAt c r using recBotCoeTop with
    | bot => exact absurd h hne_bot
    | coe o => exact ⟨o, rfl⟩
    | top => exact absurd h hne_top
  obtain ⟨μ, hμ, j, rfl⟩ := exists_eq_add_natCast_isSuccPrelimit o
  have hμle (d : Fin q.card) (hd : q.label d = ⊤) : (μ : Label.{u}) ≤ q.rowAt c d :=
    (ho ▸ coe_le_coe_add μ j).trans (hrmin d hd (hc.mem_below hd))
  have hband_ge (d : Fin q.card) (hd : q.label d = ⊤) :
      (β : Label.{u}) ≤ bandMap β μ N (q.rowAt c d) :=
    coe_le_bandMap ((WithBot.bot_lt_coe _).trans_le (hμle d hd)).ne'
  -- the labels of the lift
  set ℓ : Fin q.card → Label.{u} := fun d ↦
    if q.label d = ⊤ then bandMap β μ N (q.rowAt c d) else q.label d
  have hℓtop (d : Fin q.card) (hd : q.label d = ⊤) : ℓ d = bandMap β μ N (q.rowAt c d) :=
    ite_eq_left hd
  have hℓlow (d : Fin q.card) (hd : q.label d ≠ ⊤) : ℓ d = q.label d := ite_eq_right hd
  have hlt (d : Fin q.card) (hd : q.label d ≠ ⊤) : q.label d < β :=
    (q.atStage d).resolve_right hd
  have hlaw : q.rows.IsLawful ℓ := by
    refine ⟨fun d ↦ ?_, fun s ↦ ?_, fun s t hst hg ↦ ?_⟩
    · -- order
      by_cases hd : q.label d = ⊤
      · have hdc := hc.mem_below hd
        rw [hℓtop d hd]
        refine isSelfVisible_bandMap hβ' hμ (hc.2.2 d hd) (hμle d hd) ?_
        rw [Scheme.rowAt_of_mem hdc]
        exact hq.isConsistent.isOrderly c ⟨d, hdc⟩
      · rw [hℓlow d hd]
        exact q.isLawful.orderly d
    · -- locality
      by_cases hs : q.label s = ⊤
      · have hsc := hc.mem_below hs
        have hgs : q.toCellScheme.grade s ≤ N := hc.2.2 s hs
        have hcons := CellScheme.Rows.isLawfulBelow_iff.mp (hq.isConsistent c)
        have hbelow (x : Fin q.card)
            (hx : x ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex s)) :
            x ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex c) :=
          -- membership below a cell is the comparison of graded indices, which is transitive
          show q.toCellScheme.gradedIndex x ≤ q.toCellScheme.gradedIndex c from le_trans hx hsc
        have h₂ : TransformsTo
            (fun d : q.toCellScheme.below (q.toCellScheme.gradedIndex s) ↦
              q.toCellScheme.grade d)
            (q.rows.row s) (fun d : q.toCellScheme.below (q.toCellScheme.gradedIndex s) ↦
              min (q.rows.row c ⟨d.1, hbelow d.1 d.2⟩) (q.rows.row c ⟨s, hsc⟩)) :=
          (hcons.locality ⟨s, hsc⟩).reindex
            fun d : q.toCellScheme.below (q.toCellScheme.gradedIndex s) ↦
              ⟨⟨d.1, hbelow d.1 d.2⟩, d.2⟩
        refine TransformsTo.splice_bandMap hβ hμ
          (fun d : q.toCellScheme.below (q.toCellScheme.gradedIndex s) ↦ d.2.2.trans hgs)
          (q.isLawful.locality s) h₂ (fun d ↦ ?_) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
          (fun d hd ↦ ?_)
        · rw [hs, min_top_right]
          exact q.atStage d
        · rw [hs, min_top_right] at hd
          have h₁ := hμle d hd
          have h₂ := hμle s hs
          rw [Scheme.rowAt_of_mem (hbelow d.1 d.2)] at h₁
          rw [Scheme.rowAt_of_mem hsc] at h₂
          exact le_min h₁ h₂
        · rw [hs, min_top_right] at hd ⊢
          rw [hℓlow d.1 (hd.trans_le le_top).ne, hℓtop s hs]
          exact min_eq_left (hd.le.trans (hband_ge s hs))
        · rw [hs, min_top_right] at hd
          rw [hℓtop d.1 hd, hℓtop s hs, Scheme.rowAt_of_mem (hbelow d.1 d.2),
            Scheme.rowAt_of_mem hsc]
          exact ((monotone_bandMap β μ N).map_min).symm
      · have hfun : (fun d : q.toCellScheme.below (q.toCellScheme.gradedIndex s) ↦
            min (ℓ d) (ℓ s)) =
            fun d : q.toCellScheme.below (q.toCellScheme.gradedIndex s) ↦
              min (q.label d) (q.label s) := by
          funext d
          rw [hℓlow s hs]
          by_cases hd : q.label d = ⊤
          · rw [hℓtop d hd, hd, min_top_left,
              min_eq_right ((hlt s hs).le.trans (hband_ge d hd))]
          · rw [hℓlow d hd]
        rw [hfun]
        exact q.isLawful.locality s
    · -- availability
      by_cases hs : q.label s = ⊤
      · have hsc := hc.mem_below hs
        have htc : t ∈ q.toCellScheme.below (q.toCellScheme.gradedIndex c) := by
          -- membership below `c` is the comparison of graded indices
          change q.toCellScheme.gradedIndex t ≤ q.toCellScheme.gradedIndex c
          exact Prod.mk_le_mk.mpr ⟨by rw [hc.1]; exact subset_univ _,
            hg ▸ hc.2.2 s hs⟩
        obtain ⟨u, hu, hrow⟩ := (CellScheme.Rows.isLawfulBelow_iff.mp
          (hq.isConsistent c)).availability ⟨s, hsc⟩ ⟨t, htc⟩ hst hg
        have hu' : q.toCellScheme.gradedIndex u.1 = q.toCellScheme.gradedIndex t := hu
        have hug : q.toCellScheme.grade u.1 = q.toCellScheme.grade s :=
          (congrArg Prod.snd hu').trans hg.symm
        have hloc := (q.isLawful.locality c).le_of_le (d := ⟨s, hsc⟩) (d' := u) hrow hug.le
        have hut : q.label u.1 = ⊤ := by
          -- locality of `q` at `c`, read at the cells `s` and `u`
          change min (q.label s) (q.label c) ≤ min (q.label u.1) (q.label c) at hloc
          rw [hs, hc.2.1, min_self] at hloc
          exact top_le_iff.mp (hloc.trans (min_le_left _ _))
        refine ⟨u.1, hu', ?_⟩
        rw [hℓtop s hs, hℓtop u.1 hut, Scheme.rowAt_of_mem hsc, Scheme.rowAt_of_mem u.2]
        exact monotone_bandMap β μ N hrow
      · obtain ⟨u, hu, hle⟩ := q.isLawful.availability s t hst hg
        refine ⟨u, hu, ?_⟩
        rw [hℓlow s hs]
        by_cases hut : q.label u = ⊤
        · rw [hℓtop u hut]
          exact (hlt s hs).le.trans (hband_ge u hut)
        · rw [hℓlow u hut]
          exact hle
  have hNα : β + N < α :=
    ((add_lt_add_iff_left β).mpr (Ordinal.natCast_lt_omega0 N)).trans_le hα
  refine ⟨μ, j, hμ, ho, ⟨q.toScheme, ℓ, q.isWellFormed, q.isCoded, hlaw, fun d ↦ ?_⟩, ?_,
    fun d d' hdd' hd ↦ ?_⟩
  · -- every label of the lift occurs at `α`
    by_cases hd : q.label d = ⊤
    · rw [hℓtop d hd]
      exact .inl ((bandMap_le _).trans_lt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hNα)))
    · rw [hℓlow d hd]
      exact (q.atStage d).mono ((le_self_add.trans hα))
  · -- the lift reduces to `q`
    refine StageType.ext rfl fun i i' hii' ↦ ?_
    obtain rfl : i = i' := Fin.ext hii'
    -- the reduced label is the reduction of `ℓ i`
    change Label.reduce β (ℓ i) = q.label i
    by_cases hd : q.label i = ⊤
    · rw [hd, Label.reduce_of_le (by rw [hℓtop i hd]; exact hband_ge i hd)]
    · rw [hℓlow i hd, Label.reduce_of_lt (hlt i hd)]
  · -- the label of the lift at a cell labelled `⊤`
    obtain rfl : d' = d := Fin.ext hdd'
    exact hℓtop d' hd

/-- A cell of `q` transported from a cell of the root labelled `⊤` is labelled `⊤`. -/
theorem label_cellMap_eq_top {f : Fin k ↪ Fin m} {p : StageType.{u} β k}
    (hp : restrictFace f q = some p) {d : Fin p.card} (hd : p.label d = ⊤)
    (i : Fin (q.toScheme.comap f).card) (hi : (i : ℕ) = d) : q.label (q.cellMap f i) = ⊤ := by
  obtain ⟨hf, hqp⟩ := (restrictFace_eq_some_iff q f).mp hp
  -- the label of `q` at the transported cell is the label of the face at `i`
  change (q.comap f hf).label i = ⊤
  exact (label_congr hqp hi).trans hd

/-! ### Forcing is read by the row of a top cap -/

/-- **Thresholds bounded below in every lift are read by the row of a top cap.**  Let `β` be a
limit, `β + ω ≤ α`, `q` a legal stage type at `β`, `c` a top cap of `q` of grade `N`, `r` a marker
of `c`, and `e` a cell labelled `⊤`.  If every stage type at `α` reducing to `q` has a label at
least `β + L` at `e`, then `L ≤ N` and
`visibilityReplace N L (q.rowAt c r) ≤ q.rowAt c e`.

The band lift (`StageType.IsMarker.exists_lift`) has the label `β + min j' N` at `e` when the row
of `c` reads `e` in the block `[μ, μ + ω)` of the marker, at `μ + j'`, and `β + N` otherwise. -/
theorem IsMarker.le_grade_and_visibilityReplace_rowAt_le (hβ : IsSuccLimit β) (hα : β + ω ≤ α)
    (hq : q.IsLegal) (hc : q.IsTopCap c) (hr : q.IsMarker c r) (he : q.label e = ⊤) {L : ℕ}
    (hL : ∀ (Q : StageType.{u} α m) (e' : Fin Q.card), Q.reduce hβ.isSuccPrelimit = q →
      (e' : ℕ) = e → ((β + L : Ordinal.{u}) : Label.{u}) ≤ Q.label e') :
    L ≤ q.toCellScheme.grade c ∧
      visibilityReplace (q.toCellScheme.grade c) L (q.rowAt c r) ≤ q.rowAt c e := by
  obtain ⟨μ, j, hμ, hrj, Q, hQ, hQl⟩ := hr.exists_lift hβ hα hq hc
  set N := q.toCellScheme.grade c
  set e' : Fin Q.card :=
    ⟨e, lt_of_lt_of_eq e.2 (congrArg (fun t : StageType.{u} β m ↦ t.card) hQ).symm⟩
  have h := hL Q e' hQ rfl
  rw [hQl e e' rfl he] at h
  have hLN : L ≤ N := by
    have h' := h.trans (bandMap_le _)
    exact_mod_cast (add_le_add_iff_left β).mp (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp h'))
  refine ⟨hLN, ?_⟩
  have hre : q.rowAt c r ≤ q.rowAt c e := hr.2.2 e he (hc.mem_below he)
  rw [hrj] at hre ⊢
  have hblock (i : ℕ) : ((μ + i : Ordinal.{u}) : Label.{u}) < ((μ + ω : Ordinal.{u}) : Label.{u}) :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
      ((add_lt_add_iff_left μ).mpr (Ordinal.natCast_lt_omega0 i)))
  rw [visibilityReplace_coe_add hμ]
  by_cases hω : ((μ + ω : Ordinal.{u}) : Label.{u}) ≤ q.rowAt c e
  · split_ifs
    · exact ((hblock L).trans_le hω).le
    · exact ((hblock j).trans_le hω).le
  -- the row of `c` reads `e` at `μ + j'`
  obtain ⟨ν, hν, -⟩ := exists_coe_eq_of_le_of_lt ((coe_le_coe_add μ j).trans hre) (not_le.mp hω)
  have hν₁ : μ ≤ ν := by
    have := (coe_le_coe_add μ j).trans (hν ▸ hre)
    exact WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp this)
  have hν₂ : ν < μ + ω := by
    have := hν ▸ not_le.mp hω
    exact WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp this)
  obtain ⟨j', rfl⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0 hν₁ hν₂
  rw [hν] at hre h ⊢
  rw [bandMap_coe_add_natCast] at h
  have hLj' : L ≤ j' := by
    have h' := (add_le_add_iff_left β).mp (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp h))
    have : L ≤ min j' N := by exact_mod_cast h'
    exact this.trans (min_le_left _ _)
  have hjj' : j ≤ j' := by
    have h' := (add_le_add_iff_left μ).mp (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hre))
    exact_mod_cast h'
  split_ifs
  · exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
      ((add_le_add_iff_left μ).mpr (by exact_mod_cast hLj')))
  · exact hre

/-- **Forcing is read by the rows.**  Let `β` be a limit, `β + ω ≤ α`, `q` a legal stage
type at `β` restricting along `f` to a root `p`, `c` a top cap of `q` of grade `N`, and `r` a
marker of `c`.  If `(q, f)` forces the threshold `L` at a cell `d` of `p` labelled `⊤`, and `e` is
the cell of `q` transported from `d`, then `L ≤ N` and
`visibilityReplace N L (q.rowAt c r) ≤ q.rowAt c e`. -/
theorem ForcesThreshold.le_grade_and_visibilityReplace_rowAt_le (hβ : IsSuccLimit β)
    (hα : β + ω ≤ α) (hq : q.IsLegal) (hc : q.IsTopCap c) (hr : q.IsMarker c r) {f : Fin k ↪ Fin m}
    {p : StageType.{u} β k} {d : Fin p.card} {L : ℕ}
    (hforce : ForcesThreshold α hβ.isSuccPrelimit q f p d L) (hd : p.label d = ⊤)
    (he : ∀ i : Fin (q.toScheme.comap f).card, (i : ℕ) = d → q.cellMap f i = e) :
    L ≤ q.toCellScheme.grade c ∧
      visibilityReplace (q.toCellScheme.grade c) L (q.rowAt c r) ≤ q.rowAt c e := by
  obtain ⟨hf, hqp⟩ := (restrictFace_eq_some_iff q f).mp hforce.1
  have hcard : (q.comap f hf).card = p.card :=
    congrArg (fun s : StageType.{u} β k ↦ s.card) hqp
  set i₀ : Fin (q.comap f hf).card := ⟨d, lt_of_lt_of_eq d.2 hcard.symm⟩
  have hie : q.cellMap f i₀ = e := he i₀ rfl
  have hel : q.label e = ⊤ := by
    rw [← hie, ← comap_label q f hf i₀]
    exact (label_congr hqp rfl).trans hd
  refine hr.le_grade_and_visibilityReplace_rowAt_le hβ hα hq hc hel fun Q e' hQ he' ↦ ?_
  subst hQ
  have hf' : univ.map f ∈ Q.toCellScheme.faces := hf
  have h := hforce.2 Q (Q.comap f hf') rfl (restrictFace_of_mem Q f hf') i₀ rfl
  -- the label of the face of `Q` at `i₀` is the label of `Q` at the transported cell
  change ((β + L : Ordinal.{u}) : Label.{u}) ≤ Q.label (Q.cellMap f i₀) at h
  -- the cells of `Q` and of its reduction are the same, by position
  have hpos : Q.cellMap f i₀ = e' := Fin.ext (by rw [he']; exact congrArg Fin.val hie)
  rwa [hpos] at h

/-! ### The marked-cap context -/

/-- The data of a marked-cap context along `h` with top cap `c` and marker `r`
(`StageType.IsMarkedCapContext` is `∃ c r, t'.IsMarkedCapContextAt h c r`). -/
def IsMarkedCapContextAt (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (c r : Fin t'.card) :
    Prop :=
  t'.IsTopCap c ∧ t'.IsMarker c r ∧ n + 1 < t'.toCellScheme.grade c ∧
    ∀ a ∈ t'.visibleCells h, t'.label a = ⊤ →
      visibilityReplace (t'.toCellScheme.grade c) (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a

/-- A stage type `t'` on `k` points is a **marked-cap context** along `h : Fin n ↪ Fin k` when it
has a top cap `c` of grade `N > n + 1` with a marker `r`, and at every cell `a` of the root (a cell
visible through `h`) labelled `⊤` the row of `c` satisfies
`visibilityReplace N (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a`: that is,
`∃ c r, t'.IsMarkedCapContextAt h c r` (`StageType.isMarkedCapContext_iff_exists`).  The grade of
a top cap is the top grade of `t'`, the largest grade of a cell labelled `⊤`. -/
def IsMarkedCapContext (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) : Prop :=
  ∃ c r, t'.IsTopCap c ∧ t'.IsMarker c r ∧ n + 1 < t'.toCellScheme.grade c ∧
    ∀ a ∈ t'.visibleCells h, t'.label a = ⊤ →
      visibilityReplace (t'.toCellScheme.grade c) (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a

/-- A marked-cap context is the data of one at a top cap and a marker
(`StageType.IsMarkedCapContextAt`). -/
theorem isMarkedCapContext_iff_exists {t' : StageType.{u} α k} {h : Fin n ↪ Fin k} :
    t'.IsMarkedCapContext h ↔ ∃ c r, t'.IsMarkedCapContextAt h c r :=
  Iff.rfl

/-- **A marked-cap context is not top-free**: its top cap is labelled `⊤`. -/
theorem IsMarkedCapContext.not_isTopFree {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    (ht : t'.IsMarkedCapContext h) : ¬ t'.IsTopFree :=
  fun htf ↦ let ⟨c, _, hc, _⟩ := ht; htf c hc.2.1

/-- **The root of a marked-cap context is not onto**: its top cap has grade above `n + 1`, at most
the number `k` of points of the context, so `n < k`. -/
theorem IsMarkedCapContext.not_surjective {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    (ht : t'.IsMarkedCapContext h) :
    ¬ Function.Surjective h := by
  obtain ⟨c, -, -, -, hn, -⟩ := ht
  intro hs
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_surjective h hs
  have := t'.grade_le c
  omega

/-- A top-free stage type is a marked-cap context along no embedding. -/
theorem not_isMarkedCapContext_of_isTopFree {t' : StageType.{u} α k} (ht : t'.IsTopFree)
    (h : Fin n ↪ Fin k) : ¬ t'.IsMarkedCapContext h :=
  fun hm ↦ hm.not_isTopFree ht

/-- A stage type on no points is a marked-cap context along no embedding: it is top-free. -/
theorem not_isMarkedCapContext_of_zero (t : StageType.{u} α 0) (h : Fin n ↪ Fin 0) :
    ¬ t.IsMarkedCapContext h :=
  not_isMarkedCapContext_of_isTopFree (isTopFree_of_zero t) h

/-- **Over the empty root, a top cap of grade above `1` gives a marked-cap context**: no cell of
positive grade is visible through an embedding of no points, so the row inequality is vacuous. -/
theorem isMarkedCapContext_of_isTopCap_of_zero {t' : StageType.{u} α k} {c : Fin t'.card}
    (hc : t'.IsTopCap c) (h1 : 1 < t'.toCellScheme.grade c) (h : Fin 0 ↪ Fin k) :
    t'.IsMarkedCapContext h := by
  obtain ⟨r, hr⟩ := exists_isMarker hc.2.1
  refine ⟨c, r, hc, hr, h1, fun a ha _ ↦ absurd ?_ (Nat.lt_irrefl 0)⟩
  have hs : t'.toCellScheme.scope a = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz ↦ ?_
    obtain ⟨i, -⟩ := Scheme.mem_visibleCells.mp ha (Finset.mem_coe.mpr hz)
    exact i.elim0
  have hcard := t'.isWellFormed.isWellFormed.grade_le_card a
  rw [hs, Finset.card_empty] at hcard
  exact lt_of_lt_of_le (t'.isWellFormed.isWellFormed.grade_pos a) hcard

/-- **A context whose cells labelled `⊤` have grades at most `n + 1` is a marked-cap context along
no embedding of `n` points**: the grade of a top cap is the grade of a cell labelled `⊤`. -/
theorem not_isMarkedCapContext_of_grade_le {t' : StageType.{u} α k}
    (ht : ∀ x, t'.label x = ⊤ → t'.toCellScheme.grade x ≤ n + 1) (h : Fin n ↪ Fin k) :
    ¬ t'.IsMarkedCapContext h :=
  fun ⟨c, _, hc, _, hn, _⟩ ↦ (ht c hc.2.1).not_gt hn

/-- **Forcing at the root tops gives the row inequality at a given marker**: let `β` be a limit,
`β + ω ≤ α`, `q` a legal stage type at `β` restricting along `f : Fin n ↪ Fin m` to `p`, `c` a
top cap of `q` and `r` a marker of `c`.  If `(q, f)` forces `n + 1` at every cell of `p` labelled
`⊤`, then `visibilityReplace N (n + 1) (q.rowAt c r) ≤ q.rowAt c a` at every cell `a` of `q`
visible through `f` and labelled `⊤`. -/
theorem IsMarker.visibilityReplace_le_of_forcesThreshold (hβ : Order.IsSuccLimit β)
    (hα : β + ω ≤ α) (hq : q.IsLegal) {f : Fin n ↪ Fin m} {p : StageType.{u} β n}
    (hp : restrictFace f q = some p) (hc : q.IsTopCap c) (hr : q.IsMarker c r)
    (hforce : ∀ d : Fin p.card, p.label d = ⊤ →
      ForcesThreshold α hβ.isSuccPrelimit q f p d (n + 1)) :
    ∀ a ∈ q.visibleCells f, q.label a = ⊤ →
      visibilityReplace (q.toCellScheme.grade c) (n + 1) (q.rowAt c r) ≤ q.rowAt c a := by
  intro a ha hat
  obtain ⟨hf, hqp⟩ := (restrictFace_eq_some_iff q f).mp hp
  have hcard : (q.comap f hf).card = p.card :=
    congrArg (fun s : StageType.{u} β n ↦ s.card) hqp
  obtain ⟨i, rfl⟩ : a ∈ Set.range (q.cellMap f) := by
    rw [Scheme.range_cellMap]
    exact ha
  set d : Fin p.card := ⟨i, lt_of_lt_of_eq i.2 hcard⟩
  have hd : p.label d = ⊤ := by
    rw [← hat]
    exact (label_congr hqp.symm rfl).trans (comap_label q f hf i)
  exact (ForcesThreshold.le_grade_and_visibilityReplace_rowAt_le hβ hα hq hc hr (hforce d hd) hd
    fun i' hi' ↦ congrArg (q.cellMap f) (Fin.ext hi')).2

/-- **Forcing at the root gives a marked-cap context.**  Let `β` be a limit, `β + ω ≤ α`, `q` a
legal stage type at `β` restricting along `f : Fin n ↪ Fin m` to `p`, and `c` a top cap of `q` of
grade above `n + 1`.  If `(q, f)` forces the threshold `n + 1` at every cell of
`p` labelled `⊤`, then `q` is a marked-cap context along `f`, with any marker of `c`. -/
theorem isMarkedCapContext_of_forcesThreshold (hβ : IsSuccLimit β) (hα : β + ω ≤ α)
    (hq : q.IsLegal) {f : Fin n ↪ Fin m} {p : StageType.{u} β n}
    (hp : restrictFace f q = some p) (hc : q.IsTopCap c)
    (hn : n + 1 < q.toCellScheme.grade c)
    (hforce : ∀ d : Fin p.card, p.label d = ⊤ →
      ForcesThreshold α hβ.isSuccPrelimit q f p d (n + 1)) :
    q.IsMarkedCapContext f := by
  obtain ⟨r, hr⟩ := exists_isMarker hc.2.1
  exact ⟨c, r, hc, hr, hn,
    IsMarker.visibilityReplace_le_of_forcesThreshold hβ hα hq hp hc hr hforce⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.MarkedCap
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.AnchoredDeterminationCounterexample
-- import VaughtConjecture.Continuation.ExactReceivingExamples
-- import VaughtConjecture.Continuation.Hollow
-- import VaughtConjecture.Extension.GatedExtensionCounterexample
-- import VaughtConjecture.Stage.Cap
-- import VaughtConjecture.Stage.MarkedCap

/-!
# Marked caps at cover-hollow realizations

Roadmap, Layer 4 (cover-hollowness) and Layer 3 ((R3) of the table of 3.4); the marked-cap context
of `VaughtConjecture.Stage.MarkedCap` read with the top grade, at a cover-hollow realization, and
against the refuted determination statements.

**Top caps and the top grade.**  The grade of a top cap is the top grade
(`StageType.IsTopCap.grade_eq_topGrade`), and a top cap is a cell of graded index
`(univ, t'.topGrade)` labelled `⊤` (`StageType.isTopCap_iff`).  So a stage type `t'` is a marked-cap
context along `h : Fin n ↪ Fin k` exactly when `n + 1 < N` for its top grade `N` and some cell `c`
of graded index `(univ, N)` labelled `⊤` has a marker `r` with
`visibilityReplace N (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a` at every cell `a` of the root labelled
`⊤` (`StageType.isMarkedCapContext_iff`).  With reference cells for the proper labels of a donor
`d`, read below the top cap (`StageType.IsAnchored`), it is an **anchored marked-cap context**
(`StageType.IsAnchoredMarkedCapContext`, defined in this repository).

**Forcing is read by the rows at a cover-hollow realization**
(`Realization.IsCoverHollow.exists_forcesThreshold_rowAt`, compiled in this repository (theorem
named)).  Let `R` be cover-hollow at `λ_ξ` with legal types (a model has legal types,
`Realization.IsModel.hasLegalTypes`), `x` an occurrence, `a` a cell of its type labelled `⊤` (its
stable label is `⊤`, `Realization.isCoverHollow_iff_forall_stableLabel_eq_top`), and `L : ℕ`.
Cover-hollowness gives a rooted cover `(q, f)` compatible with `x` that forces `L` at `a`; `q` is
legal, it has a top cap with a marker, `L` is at most its top grade `N`, and for every top cap `c`
and every marker `r` of `c`, at the cell `e` of `q` transported from `a`,
`visibilityReplace N L (q.rowAt c r) ≤ q.rowAt c e`.  No hypothesis beyond legality is used: no
exact consistency, covering, receiving, growth, or forcing donors.  The cover depends on `L`; from
these local premises alone, a single cover of large top grade forcing `n + 1` at every top of a
root at once is not obtained here.  At a model that is cover-hollow at a block stage and has
unbounded growth, that synchronization is proved, using covering and the growth
(`Realization.IsModel.exists_synchronized`, compiled in this repository (theorem named),
`Continuation/MarkedCarrierAcquisition.lean`).

**The determination counterexamples are excluded**, each by an instance of a general exclusion
of `VaughtConjecture.Stage.MarkedCap` or of this file.

* The predicate always true (`ExactReceivingExamples`): the context is the empty root of the apex
  point, along the identity.  It is top-free, so it is not a marked-cap context
  (`MarkedCapExclusions.not_isMarkedCapContext_root_apexPoint`, compiled in this repository
  (theorem named)).
* The anchored context (`StageType.IsAnchoredContext`), refuted by
  `AnchoredDeterminationCounterexample.not_cutoffDonorDetermination`: its context
  `AnchoredDeterminationCounterexample.context α hc hcα` is the legal two-point type
  `GatedExtensionCounterexample.P α` capped at an ordinal `c < α` self-visible at `2`.  The capped
  type is top-free, so it is a marked-cap context along no embedding
  (`MarkedCapExclusions.not_isMarkedCapContext_cap_P`,
  `MarkedCapExclusions.not_isMarkedCapContext_anchoredContext`, compiled in this repository
  (theorem named)).
* The anchored context with a top (`StageType.IsAnchoredContextWithTop`), refuted by
  `AvailableTopDeterminationCounterexample.not_cutoffDonorDetermination`
  (`AvailableTopDeterminationCounterexample.exists_not_isDeterminedWithin`): its context, a
  private definition there, is `AvailableTopDeterminationCounterexample.topType α` on three points
  with its cells of grade at least `2` capped at an ordinal, over a root on one point along
  `AvailableTopDeterminationCounterexample.pointEmb`.  Its top grade is at most `1` (proved there
  as a private statement; argued here); a context of top grade at most `1` is not a marked-cap
  context over a root on one point
  (`MarkedCapExclusions.not_isMarkedCapContext_of_topGrade_le_one`, compiled in this repository
  (theorem named)): the clause `n + 1 < N` fails.

**An instance.**  The legal two-point type `GatedExtensionCounterexample.P α`, uncapped, is a
marked-cap context over the empty root (`MarkedCapExclusions.isMarkedCapContext_P`, compiled in
this repository (theorem named)): its cell of graded index `(univ, 2)` labelled `⊤` is a top cap of
grade `2`, and over the empty root the row inequality is vacuous
(`StageType.isMarkedCapContext_of_isTopCap_of_zero`).

**The apex of a type labelled `⊥`.**  Adding the apex to a type labelled `⊥` on `n` points gives
a marked-cap context along every embedding of `n'` points with `n' + 1 < n`, with the apex as top
cap and marker (`StageType.isMarkedCapContext_addApex`, compiled in this repository (theorem
named)).

Acquisition for the marked-cap context is proved
(`Realization.hollowAcquisition_isMarkedCapContext`, compiled in this repository (theorem named),
`Continuation/MarkedCarrierAcquisition.lean`).  Determination for the marked-cap context in general
remains open, and (R3) (`Realization.HollowReceiving`) is not proved through it ((R3) follows
instead from `StageType.hasLadderGrowthCarriersStableAtSeed_levels` through
`Realization.hollowReceiving_of_hasExactGrowthCarriers_pos`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Finset Label
open scoped Ordinal

namespace StageType

variable {α : Ordinal.{u}} {k n : ℕ} {t' : StageType.{u} α k} {c : Fin t'.card}

/-! ### Top caps and the top grade -/

/-- **The grade of a top cap is the top grade.** -/
theorem IsTopCap.grade_eq_topGrade (hc : t'.IsTopCap c) :
    t'.toCellScheme.grade c = t'.topGrade :=
  le_antisymm (grade_le_topGrade hc.2.1) (topGrade_le_iff.mpr hc.2.2)

/-- A top cap is exactly a cell of graded index `(univ, t'.topGrade)` labelled `⊤`. -/
theorem isTopCap_iff :
    t'.IsTopCap c ↔ t'.toCellScheme.gradedIndex c = (univ, t'.topGrade) ∧ t'.label c = ⊤ := by
  refine ⟨fun hc ↦ ⟨Prod.ext hc.1 hc.grade_eq_topGrade, hc.2.1⟩, fun ⟨hi, ht⟩ ↦
    ⟨congrArg Prod.fst hi, ht, fun x hx ↦ ?_⟩⟩
  rw [show t'.toCellScheme.grade c = t'.topGrade from congrArg Prod.snd hi]
  exact grade_le_topGrade hx

/-- **The marked-cap context in terms of the top grade**: a stage type `t'` is a marked-cap context
along `h : Fin n ↪ Fin k` exactly when `n + 1 < N` for its top grade `N`, and it has a cell `c` of
graded index `(univ, N)` labelled `⊤` with a marker `r` such that
`visibilityReplace N (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a` at every cell `a` of the root labelled
`⊤`. -/
theorem isMarkedCapContext_iff {h : Fin n ↪ Fin k} :
    t'.IsMarkedCapContext h ↔ n + 1 < t'.topGrade ∧
      ∃ c r, t'.toCellScheme.gradedIndex c = (univ, t'.topGrade) ∧ t'.label c = ⊤ ∧
        t'.IsMarker c r ∧ ∀ a ∈ t'.visibleCells h, t'.label a = ⊤ →
          visibilityReplace t'.topGrade (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a := by
  refine ⟨fun ⟨c, r, hc, hr, hn, ha⟩ ↦ ?_, fun ⟨hn, c, r, hi, ht, hr, ha⟩ ↦ ?_⟩
  · rw [hc.grade_eq_topGrade] at hn ha
    exact ⟨hn, c, r, (isTopCap_iff.mp hc).1, hc.2.1, hr, ha⟩
  · have hc : t'.IsTopCap c := isTopCap_iff.mpr ⟨hi, ht⟩
    refine ⟨c, r, hc, hr, ?_, ?_⟩
    · rwa [hc.grade_eq_topGrade]
    · rwa [hc.grade_eq_topGrade]

/-- A marked-cap context along an embedding of `n` points has top grade above `n + 1`. -/
theorem IsMarkedCapContext.lt_topGrade {h : Fin n ↪ Fin k} (ht : t'.IsMarkedCapContext h) :
    n + 1 < t'.topGrade :=
  (isMarkedCapContext_iff.mp ht).1

/-- **A stage type of top grade at most `n + 1` is a marked-cap context along no embedding of `n`
points.** -/
theorem not_isMarkedCapContext_of_topGrade_le (ht : t'.topGrade ≤ n + 1) (h : Fin n ↪ Fin k) :
    ¬ t'.IsMarkedCapContext h :=
  fun hm ↦ hm.lt_topGrade.not_ge ht

/-! ### Reference cells -/

/-- A stage type `t'` on `k` points is an **anchored marked-cap context** along `h` for a
one-point type `d` on `n + 1` points when it is a marked-cap context along `h` whose top cap `c`
anchors `d` (`StageType.IsAnchored`): every label of a new cell of `d` other than `⊥` and `⊤` is a
visibility replacement at the threshold `k` of the label of a cell of `t'`, a reference cell. -/
def IsAnchoredMarkedCapContext (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
    (d : StageType.{u} α (n + 1)) : Prop :=
  ∃ c r, t'.IsTopCap c ∧ t'.IsMarker c r ∧ n + 1 < t'.toCellScheme.grade c ∧
    (∀ a ∈ t'.visibleCells h, t'.label a = ⊤ →
      visibilityReplace (t'.toCellScheme.grade c) (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a) ∧
    t'.IsAnchored c d

/-- An anchored marked-cap context is a marked-cap context. -/
theorem IsAnchoredMarkedCapContext.isMarkedCapContext {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (ht : t'.IsAnchoredMarkedCapContext h d) :
    t'.IsMarkedCapContext h :=
  let ⟨c, r, hc, hr, hn, ha, _⟩ := ht
  ⟨c, r, hc, hr, hn, ha⟩

/-! ### The apex of a type labelled `⊥` -/

section Apex

variable {n : ℕ} {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade) (hn : 0 < n)

/-- **The apex of a type labelled `⊥` is a top cap and its own marker, and the type is a marked-cap
context along every embedding of `n'` points with `n' + 1 < n`.** -/
theorem isMarkedCapContext_addApex (hbot : ∀ d, t.label d = ⊥) {n' : ℕ} (h : Fin n' ↪ Fin n)
    (hn' : n' + 1 < n) :
    (t.addApex ht hn).IsTopCap (Fin.last _) ∧ (t.addApex ht hn).IsMarker (Fin.last _) (Fin.last _) ∧
      (t.addApex ht hn).IsMarkedCapContext h := by
  have hlab (x : Fin (t.addApex ht hn).card) (hx : (t.addApex ht hn).label x = ⊤) :
      x = Fin.last _ := by
    -- `t.addApex` has the cells of `t` and the apex
    change Fin (t.card + 1) at x
    induction x using Fin.lastCases with
    | last => rfl
    | cast d =>
      rw [addApex_label_castSucc, hbot d] at hx
      exact absurd hx bot_ne_top
  have hg : (t.addApex ht hn).toCellScheme.grade (Fin.last _) = n :=
    congrArg Prod.snd (addApex_gradedIndex_last ht hn)
  have hc : (t.addApex ht hn).IsTopCap (Fin.last _) :=
    ⟨addApex_scope_last ht hn, addApex_label_last ht hn, fun x _ ↦ by
      rw [hg]
      exact (t.addApex ht hn).grade_le x⟩
  have hr : (t.addApex ht hn).IsMarker (Fin.last _) (Fin.last _) :=
    ⟨addApex_label_last ht hn, (t.addApex ht hn).toCellScheme.mem_below_gradedIndex _,
      fun x hx _ ↦ by rw [hlab x hx]⟩
  refine ⟨hc, hr, ⟨_, _, hc, hr, by rw [hg]; exact hn', fun a ha hat ↦ ?_⟩⟩
  -- the only cell labelled `⊤` is the apex, of full scope, not visible through `n' < n` points
  obtain rfl := hlab a hat
  exfalso
  have hsurj : Function.Surjective h := fun y ↦ by
    have := Scheme.mem_visibleCells.mp ha
    rw [addApex_scope_last] at this
    exact this (mem_coe.mpr (mem_univ y))
  have := Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_fin] at this
  omega

end Apex

end StageType

/-! ### Forcing is read by the rows at a cover-hollow realization -/

namespace Realization

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

/-- **Forcing is read by the rows at a cover-hollow realization**: the stable value `⊤` of a cell
labelled `⊤` is read by the rows.  Let `R` be cover-hollow at `λ_ξ` with legal types, `x` an
occurrence, `a` a cell of its type labelled `⊤`, and `L : ℕ`.  Some rooted cover `(q, f)`
compatible with `x` forces the threshold `L` at `a` (cover-hollowness); `q` is legal, `L` is at
most the top grade `N` of `q`, `q` has a top cap with a marker, and for every top cap `c` of `q`
and every marker `r` of `c`, at the cell `e` of `q` transported from `a`,
`visibilityReplace N L (q.rowAt c r) ≤ q.rowAt c e`. -/
theorem IsCoverHollow.exists_forcesThreshold_rowAt (hR : R.IsCoverHollow)
    (hl : R.HasLegalTypes) (x : R.Occurrence) {a : Fin x.type.card} (ha : x.type.label a = ⊤)
    (L : ℕ) :
    ∃ y : Σ m : ℕ, StageType.{u} (blockStage ξ) m × (Fin x.arity ↪ Fin m),
      R.ExtendsToCover x.tuple y ∧
      StageType.ForcesThreshold (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) y.2.1 y.2.2
        x.type a L ∧
      y.2.1.IsLegal ∧ L ≤ y.2.1.topGrade ∧ (∃ c r, y.2.1.IsTopCap c ∧ y.2.1.IsMarker c r) ∧
      ∀ c r, y.2.1.IsTopCap c → y.2.1.IsMarker c r →
        ∀ i : Fin (y.2.1.toScheme.comap y.2.2).card, (i : ℕ) = a →
          visibilityReplace y.2.1.topGrade L (y.2.1.rowAt c r) ≤
            y.2.1.rowAt c (y.2.1.cellMap y.2.2 i) := by
  have hno : ¬ R.IsTopAnchor x a L := fun h ↦ hR ⟨x, a, L, h⟩
  simp only [IsTopAnchor, not_and, not_forall, not_not] at hno
  obtain ⟨y, hy, hforce⟩ := hno ha
  obtain ⟨m, q, f⟩ := y
  have hq : q.IsLegal := by
    obtain ⟨s, -, hs⟩ := hy
    exact hl ⟨s, hs.injective⟩ q hs.eval_eq
  have hβ := isSuccLimit_blockStage ξ
  have hα : blockStage ξ + ω ≤ blockStage (ξ + 1) := (blockStage_add_one ξ).ge
  obtain ⟨hf, hqp⟩ := (StageType.restrictFace_eq_some_iff q f).mp hforce.1
  have hcard : (q.comap f hf).card = x.type.card :=
    congrArg (fun s : StageType.{u} (blockStage ξ) x.arity ↦ s.card) hqp
  set i₀ : Fin (q.comap f hf).card := ⟨a, lt_of_lt_of_eq a.2 hcard.symm⟩
  have hnt : ¬ q.IsTopFree :=
    fun h ↦ h _ (StageType.label_cellMap_eq_top hforce.1 ha i₀ rfl)
  obtain ⟨c, hc⟩ := StageType.exists_isTopCap hq hnt
  obtain ⟨r, hr⟩ := StageType.exists_isMarker hc.2.1
  have hF := StageType.ForcesThreshold.le_grade_and_visibilityReplace_rowAt_le hβ hα hq hc hr
    hforce ha (e := q.cellMap f i₀) fun i hi ↦ congrArg (q.cellMap f) (Fin.ext hi)
  refine ⟨⟨m, q, f⟩, hy, hforce, hq, hc.grade_eq_topGrade ▸ hF.1, ⟨c, r, hc, hr⟩,
    fun c' r' hc' hr' i hi ↦ ?_⟩
  rw [← hc'.grade_eq_topGrade]
  exact (StageType.ForcesThreshold.le_grade_and_visibilityReplace_rowAt_le hβ hα hq hc' hr'
    hforce ha fun i' hi' ↦ congrArg (q.cellMap f) (Fin.ext (hi'.trans hi.symm))).2

end Realization

/-! ### The three determination counterexamples are excluded -/

namespace MarkedCapExclusions

open StageType

variable {k n : ℕ}

/-- **The empty root of the apex point is not a marked-cap context**: in the refutation of
determination with the predicate always true (`ExactReceivingExamples`), the context is the root
of `ExactReceivingExamples.apexPoint`, a stage type at `ω` on no points
(`ExactReceivingExamples.exists_root_apexPoint`), along the identity.  It is the instance on no
points of `StageType.not_isMarkedCapContext_of_zero`, stated for every stage type at `ω` on no
points. -/
theorem not_isMarkedCapContext_root_apexPoint (t : StageType.{0} ω 0) :
    ¬ t.IsMarkedCapContext (Function.Embedding.refl _) :=
  not_isMarkedCapContext_of_zero t _

/-- **The capped context of the anchored context is not a marked-cap context**: the legal
two-point type `GatedExtensionCounterexample.P α` capped at an ordinal `c < α` self-visible at `2`
is top-free (`StageType.isTopFree_cap`), so it is a marked-cap context along no embedding; an
instance of `StageType.not_isMarkedCapContext_of_isTopFree`. -/
theorem not_isMarkedCapContext_cap_P {α c : Ordinal.{u}} (hc : IsSelfVisible 2 (c : Label.{u}))
    (hcα : c < α) (h : Fin n ↪ Fin 2) :
    ¬ ((GatedExtensionCounterexample.P α).cap c hc hcα).IsMarkedCapContext h :=
  not_isMarkedCapContext_of_isTopFree isTopFree_cap h

/-- **The context refuting the anchored context is not a marked-cap context**:
`AnchoredDeterminationCounterexample.context α hc hcα` is the capped two-point type of
`MarkedCapExclusions.not_isMarkedCapContext_cap_P`. -/
theorem not_isMarkedCapContext_anchoredContext {α c : Ordinal.{u}}
    (hc : IsSelfVisible 2 (c : Label.{u})) (hcα : c < α) (h : Fin n ↪ Fin 2) :
    ¬ (AnchoredDeterminationCounterexample.context α hc hcα).IsMarkedCapContext h :=
  not_isMarkedCapContext_cap_P hc hcα h

/-- **A context of top grade at most `1` is not a marked-cap context over a one-point root**: the
clause `n + 1 < N` fails for `n = 1`; an instance of
`StageType.not_isMarkedCapContext_of_topGrade_le`. -/
theorem not_isMarkedCapContext_of_topGrade_le_one {α : Ordinal.{u}} {t' : StageType.{u} α k}
    (ht : t'.topGrade ≤ 1) (h : Fin 1 ↪ Fin k) : ¬ t'.IsMarkedCapContext h :=
  not_isMarkedCapContext_of_topGrade_le (ht.trans (by omega)) h

/-- **The uncapped two-point type is a marked-cap context over the empty root**: its cell `3`,
of graded index `(univ, 2)`, is labelled `⊤` and every grade is at most `2`, so it is a top cap of
grade `2 > 1` (`StageType.isMarkedCapContext_of_isTopCap_of_zero`).  So the predicate has an
instance on a legal stage type. -/
theorem isMarkedCapContext_P (α : Ordinal.{u}) (h : Fin 0 ↪ Fin 2) :
    (GatedExtensionCounterexample.P α).IsMarkedCapContext h := by
  have hc : (GatedExtensionCounterexample.P α).IsTopCap (3 : Fin 5) :=
    ⟨rfl, rfl, fun x _ ↦ (GatedExtensionCounterexample.P α).grade_le x⟩
  -- the grade of cell `3` is `GatedExtensionCounterexample.cellGrade 3 = 2`
  have hg : (GatedExtensionCounterexample.P α).toCellScheme.grade (3 : Fin 5) = 2 := rfl
  exact isMarkedCapContext_of_isTopCap_of_zero hc (by rw [hg]; omega) h

end MarkedCapExclusions

end VaughtConjecture

end

-- VaughtConjecture.Extension.SmallArities
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FieldLayer
-- import VaughtConjecture.Extension.SourcePrefix

/-!
# The completion at arity zero

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.5 (the two small arities; here `m = 0`); semantic
contract, items 2–4.

A seed on two points (`Seed α 0`) is the amalgam over the empty face of two coatom types on one
point, `{0}` and `{1}`.  Every cell of the amalgam has grade `1` (`Seed.grade_eq_one`); several
cells may lie on one point.  Its completion below the full grade is one layer of cells of full
scope and grade `1`: the canonical field layer of the amalgam at grade `1`
(`Seed.fieldLayerZero`, `VaughtConjecture.Extension.FieldLayer`).

**Bountifulness** (`Seed.isBountiful_fieldLayerZero`) is checked coatom by coatom
(`CellScheme.Rows.isBountiful_of_coatoms`):

* off the full face, the lifts are those of the amalgam: the amalgam is a source prefix of the
  field layer at every pair whose face is not the ground set
  (`Seed.isSourcePrefix_fieldLayerZero`), and its rows are bountiful
  (`Seed.cappedLift_fieldLayerZero_of_ne_univ`);
* from a coatom to the full face at grade `0` there are no cells;
* from a coatom to the full face at grade `1` (`Seed.cappedLift_fieldLayerZero`), the one-grade
  lift `CellScheme.Rows.cappedLift_of_boundary` at `j = 0` applies, with `U` the coatom, `V` the
  other coatom, and `O = (∅, 1)`: the lower lift and the lift from `O` are lifts from pairs with no
  cells, the lift from the coatom to itself is trivial, the boundary is every old cell, the field
  layer extends from the boundary at the cap `⊥` and at every positive cap along every new row,
  and every new row is lawful, short at `1` and never the formal top.  The lift keeps the cap at
  every cell below `(univ, 1)`, the new cells of full scope and the cells of the other coatom
  included (`Seed.exists_lift_fieldLayerZero`).

No completion is assumed in proving these lifts: the lifts off the full face come from the
bountifulness of the amalgam through the source prefix, not from a completion.

**The completion** (`Seed.completionBelowFullGradeZero`): the field layer, with the old cells
along `Fin.castAdd`, legal below the full grade (`Seed.isLegalBelowFullGrade_fieldLayerZero`;
completeness at `(univ, 1)` by the cell of the canonical code of the bottom labelling), and the
labelling extending the glued one at the cap `⊥` (`Scheme.exists_isLawful_fieldLayer`).  Every
lawful labelling of the amalgam extends, not only the glued one
(`Seed.exists_completionBelowFullGrade_zero`, `Seed.nonempty_completionBelowFullGrade_zero`).  No
hypothesis on the stage enters; the literal coatom faces of the completion follow from
`CompletionBelowFullGrade.restrictFace_left_completion` and
`CompletionBelowFullGrade.restrictFace_right_completion`.

## Placement

Checkpoint 2.5 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

The amalgam is [Kni26, Definition 4.3.1], with its bountifulness [Kni26, Lemma 4.3.2]; the
completion has the shape of [Kni26, Definition 4.3.14], not its rows, and its bountifulness is the
statement of [Kni26, Lemma 4.3.20] for this completion, at arity zero; the printed proof is not
used.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

namespace Seed

section

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- The first coatom is a face of the amalgam. -/
theorem erase_last_mem_faces :
    univ.erase (Fin.last (m + 1)) ∈ I.amalgam.toCellScheme.faces := by
  by_contra h
  rw [← Coatom.univ_map_left] at h
  have := StageType.restrictFace_of_notMem _ _ h
  rw [I.restrictFace_left] at this
  exact Option.some_ne_none _ this

/-- The second coatom is a face of the amalgam. -/
theorem erase_castSucc_mem_faces :
    univ.erase (Fin.castSucc (Fin.last m)) ∈ I.amalgam.toCellScheme.faces := by
  by_contra h
  rw [← Coatom.univ_map_right] at h
  have := StageType.restrictFace_of_notMem _ _ h
  rw [I.restrictFace_right] at this
  exact Option.some_ne_none _ this

end

variable {α : Ordinal.{u}} (I : Seed.{u} α 0)

/-- Every cell of the amalgam of a seed on two points has grade `1`. -/
theorem grade_eq_one (d : Fin I.amalgam.card) : I.amalgam.toCellScheme.grade d = 1 := by
  have h1 := I.grade_lt d
  have h0 : 0 < I.amalgam.toCellScheme.grade d :=
    (I.amalgam.isWellFormed.isWellFormed.gradedIndex_mem d).2.1
  omega

/-- The **field layer of a seed on two points**: the canonical field layer at grade `1` of its
amalgam.  It is the completion below the full grade (`Seed.completionBelowFullGradeZero`). -/
noncomputable abbrev fieldLayerZero : Scheme.{u} 2 :=
  I.amalgam.toScheme.fieldLayer 1 (I.not_univ_le 1)

/-- The field layer of a seed on two points is well formed. -/
theorem isWellFormed_fieldLayerZero : I.fieldLayerZero.IsWellFormed :=
  Scheme.isWellFormed_fieldLayer I.amalgam.isWellFormed one_pos (by omega)

/-- Every cell of the field layer of a seed on two points has grade `1`. -/
theorem fieldLayerZero_grade (d : Fin I.fieldLayerZero.card) :
    I.fieldLayerZero.toCellScheme.grade d = 1 :=
  Scheme.fieldLayer_grade I.grade_eq_one d

/-- The field layer of a seed on two points has a cell of graded index `(univ, 1)`: the cell of
the canonical code of the bottom labelling. -/
theorem exists_gradedIndex_eq_univ :
    ∃ t, I.fieldLayerZero.toCellScheme.gradedIndex t = (univ, 1) := by
  obtain ⟨i, -⟩ := Scheme.exists_catalogueEntry_eq
    (Scheme.canonicalCode_mem_catalogue I.grade_eq_one
      (Rows.isLawful_const_bot (R := I.amalgam.rows)))
  exact ⟨Fin.natAdd _ i, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i⟩

/-- A pair whose face is not the ground set lies above no new cell. -/
private theorem not_univ_le_of_ne {Y : Finset (Fin 2) × ℕ} (hY : Y.1 ≠ univ) :
    ¬ ((univ : Finset (Fin 2)), 1) ≤ Y :=
  fun h ↦ hY (univ_subset_iff.mp h.1)

/-- **The amalgam is a source prefix of the field layer** at every pair whose face is not the
ground set. -/
theorem isSourcePrefix_fieldLayerZero {Y : Finset (Fin 2) × ℕ} (hY : Y.1 ≠ univ) :
    I.amalgam.toCellScheme.IsSourcePrefix I.fieldLayerZero.toCellScheme (Fin.castAdd _) Y :=
  ⟨Scheme.isLowerEmbedding_fieldLayer _ _ _, Scheme.appendFullCellsScheme_scope_castAdd _ _ _,
    fun d hd ↦ ⟨⟨d, Scheme.lt_card_of_mem_below (not_univ_le_of_ne hY) hd⟩, rfl⟩⟩

/-- **Lifts off the full face**: between graded faces `X ≤ Y` with `Y` not on the ground set, the
field layer lifts capped, since the amalgam is bountiful. -/
theorem cappedLift_fieldLayerZero_of_ne_univ {X Y : Finset (Fin 2) × ℕ}
    (hX : X ∈ I.fieldLayerZero.toCellScheme.gradedFaces)
    (hY : Y ∈ I.fieldLayerZero.toCellScheme.gradedFaces) (hXY : X ≤ Y) (hYne : Y.1 ≠ univ) :
    I.fieldLayerZero.rows.CappedLift hXY :=
  (I.isSourcePrefix_fieldLayerZero hYne).cappedLift_of_isBountiful
    (by rw [Scheme.comap_rows_fieldLayer]; exact I.isBountiful) hX hY hXY le_rfl

/-- **The lift from a coatom to the full face at grade `1`.**  For the coatom `univ.erase x` and
the other coatom `univ.erase y`, the one-grade lift (`CellScheme.Rows.cappedLift_of_boundary` at
`j = 0`) applies to the field layer: the lower lift and the lift from the empty face are lifts
from pairs with no cells, the boundary is every old cell, the extension from the boundary at the
cap `⊥` and at every positive cap along every new row is that of the canonical field layer, and
every new row is lawful, short at `1` and never the formal top. -/
theorem cappedLift_fieldLayerZero {x y : Fin 2} (hxy : x ≠ y)
    (hx : univ.erase x ∈ I.amalgam.toCellScheme.faces)
    (hcover : ∀ d, I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∨
      I.amalgam.toCellScheme.scope d ⊆ univ.erase y) :
    I.fieldLayerZero.rows.CappedLift (X := (univ.erase x, 1)) (Y := (univ, 1))
      ⟨erase_subset _ _, le_rfl⟩ := by
  have hwf := I.isWellFormed_fieldLayerZero.isWellFormed
  have hne (z : Fin 2) : univ.erase z ≠ univ := by
    intro he
    have hz := mem_univ z
    rw [← he] at hz
    exact notMem_erase z univ hz
  have hcover' (d : Fin I.amalgam.card) :
      I.amalgam.toCellScheme.gradedIndex d ≤ (univ.erase x, 1) ∨
        I.amalgam.toCellScheme.gradedIndex d ≤ (univ.erase y, 1) :=
    (hcover d).imp (fun h ↦ ⟨h, (I.grade_eq_one d).le⟩) fun h ↦ ⟨h, (I.grade_eq_one d).le⟩
  refine Rows.cappedLift_of_boundary (C := univ.erase x) (B := univ) (j := 0)
    (U := (univ.erase x, 1)) (V := (univ.erase y, 1)) (O := (∅, 1)) (erase_subset _ _) ?_
    (hwf.cappedLift _ (Or.inl rfl) _) le_rfl ⟨empty_subset _, le_rfl⟩ ⟨empty_subset _, le_rfl⟩
    ⟨erase_subset _ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩ ?_ (Rows.cappedLift_refl _)
    (hwf.cappedLift _ (Or.inr rfl) _)
    (Scheme.extendsFromBoundary_bot_fieldLayer (not_univ_le_of_ne (hne x))
      (not_univ_le_of_ne (hne y)) fun d _ ↦ hcover' d)
    I.exists_gradedIndex_eq_univ fun u hu ↦ ⟨?_, ?_, ?_, fun h hh hbot ↦
      Scheme.extendsFromBoundary_fieldLayer (fun d _ ↦ I.grade_eq_one d)
        (not_univ_le_of_ne (hne x)) (not_univ_le_of_ne (hne y)) (fun d _ ↦ hcover' d) hu hh hbot⟩
  · -- A cell of graded index `(univ.erase x, 1)`.
    have hXf : (univ.erase x, 1) ∈ I.amalgam.toCellScheme.gradedFaces :=
      ⟨hx, one_pos, by rw [card_erase_of_mem (mem_univ x)]; simp⟩
    obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq _ hXf (hne x)
    exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩
  · -- The two coatoms meet in the empty face.
    intro d hdU hdV
    refine ⟨fun z hz ↦ ?_, hdU.2⟩
    have h1 := mem_erase.mp (hdU.1 hz)
    have h2 := mem_erase.mp (hdV.1 hz)
    exact absurd (show ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False by decide) fun h ↦
      h z x y h1.1 h2.1 hxy
  · exact Scheme.isConsistent_fieldLayer I.isConsistent u
  · intro d
    obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq hu
    exact (Scheme.isShort_ne_top_row_fieldLayer i _).1
  · intro d
    obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq hu
    exact (Scheme.isShort_ne_top_row_fieldLayer i _).2

/-- **The lift from a coatom to the full face, coordinate by coordinate.**  At every cap `c`
self-visible at `1`, a prescription lawful below the coatom `(univ.erase x, 1)` and an ambient
lawful below `(univ, 1)` with the same observation at `c` below the coatom have a lift lawful below
`(univ, 1)` that reads the prescription literally and keeps the observation of the ambient at `c`
at every cell below `(univ, 1)`: the new cells of full scope and the cells of the other coatom
included. -/
theorem exists_lift_fieldLayerZero {x y : Fin 2} (hxy : x ≠ y)
    (hx : univ.erase x ∈ I.amalgam.toCellScheme.faces)
    (hcover : ∀ d, I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∨
      I.amalgam.toCellScheme.scope d ⊆ univ.erase y)
    {c : Label.{u}} (hc : IsSelfVisible 1 c)
    (p : I.fieldLayerZero.toCellScheme.below (univ.erase x, 1) → Label.{u})
    (q : I.fieldLayerZero.toCellScheme.below (univ, 1) → Label.{u})
    (hp : I.fieldLayerZero.rows.IsLawfulBelow _ p) (hq : I.fieldLayerZero.rows.IsLawfulBelow _ q)
    (hpq : ∀ d, min (q (Set.inclusion (CellScheme.below_mono _
      (show ((univ.erase x, 1) : Finset (Fin 2) × ℕ) ≤ (univ, 1) from
        ⟨erase_subset _ _, le_rfl⟩)) d)) c = min (p d) c) :
    ∃ q' : I.fieldLayerZero.toCellScheme.below (univ, 1) → Label.{u},
      I.fieldLayerZero.rows.IsLawfulBelow _ q' ∧ (∀ d, min (q' d) c = min (q d) c) ∧
        ∀ d, q' (Set.inclusion (CellScheme.below_mono _
          (show ((univ.erase x, 1) : Finset (Fin 2) × ℕ) ≤ (univ, 1) from
            ⟨erase_subset _ _, le_rfl⟩)) d) = p d :=
  (Rows.cappedLift_iff_forall_exists _).mp (I.cappedLift_fieldLayerZero hxy hx hcover) c hc p q
    hp hq hpq

/-- **The field layer of a seed on two points is bountiful**, by the coatoms
(`CellScheme.Rows.isBountiful_of_coatoms`): off the full face the lifts are those of the amalgam
(through the source prefix, from the bountifulness of the amalgam), and from each coatom to the
full face they are the lifts at grade `0` (no cells) and at grade `1`
(`Seed.cappedLift_fieldLayerZero`). -/
theorem isBountiful_fieldLayerZero : I.fieldLayerZero.rows.IsBountiful := by
  have h10 : (Fin.last 1 : Fin 2) ≠ Fin.castSucc (Fin.last 0) := by decide
  have hwf := I.isWellFormed_fieldLayerZero.isWellFormed
  have hcover (d : Fin I.amalgam.card) :
      I.amalgam.toCellScheme.scope d ⊆ univ.erase (Fin.last 1) ∨
        I.amalgam.toCellScheme.scope d ⊆ univ.erase (Fin.castSucc (Fin.last 0)) :=
    I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem d) (I.scope_ne_univ d)
  have hle (z : Fin 2) (j : ℕ) (hj : j ≤ #(univ.erase z)) : j = 0 ∨ j = 1 := by
    rw [card_erase_of_mem (mem_univ z)] at hj
    simp at hj
    omega
  refine Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last 1)
    (b := Fin.castSucc (Fin.last 0)) (mem_univ _) (mem_univ _) I.subset_or_subset
    I.erase_last_mem_faces I.erase_castSucc_mem_faces
    (fun X Y hX hY hXY hYne ↦ I.cappedLift_fieldLayerZero_of_ne_univ hX hY hXY hYne)
    (fun j hj ↦ ?_) fun j hj ↦ ?_
  · rcases hle _ j hj with rfl | rfl
    · exact hwf.cappedLift _ (Or.inl rfl) _
    · exact I.cappedLift_fieldLayerZero h10 I.erase_last_mem_faces hcover
  · rcases hle _ j hj with rfl | rfl
    · exact hwf.cappedLift _ (Or.inl rfl) _
    · exact I.cappedLift_fieldLayerZero h10.symm I.erase_castSucc_mem_faces fun d ↦ (hcover d).symm

/-- **The field layer of a seed on two points is legal below the full grade.** -/
theorem isLegalBelowFullGrade_fieldLayerZero : I.fieldLayerZero.IsLegalBelowFullGrade where
  isWellFormed := I.isWellFormed_fieldLayerZero
  isCoded := Scheme.isCoded_fieldLayer I.amalgam.isCoded
  isConsistent := Scheme.isConsistent_fieldLayer I.isConsistent
  isBountiful := I.isBountiful_fieldLayerZero
  grade_lt d := (I.fieldLayerZero_grade d).trans_lt (by omega)
  exists_gradedIndex_eq X hX hX2 := by
    obtain ⟨C, j⟩ := X
    obtain rfl : j = 1 := by have := hX.2.1; simp only at hX2 this; omega
    by_cases hC : C = univ
    · subst hC
      exact I.exists_gradedIndex_eq_univ
    · obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq _ hX hC
      exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

/-- **The completion below the full grade of a seed on two points**: the field layer at grade `1`
of the amalgam, with the old cells along `Fin.castAdd`, and the extension of the glued labelling
(`Scheme.exists_isLawful_fieldLayer`). -/
noncomputable def completionBelowFullGradeZero : CompletionBelowFullGrade I where
  scheme := I.fieldLayerZero
  embed := Fin.castAddOrderEmb _
  isLowerEmbedding := Scheme.isLowerEmbedding_fieldLayer _ _ _
  scope_embed := Scheme.appendFullCellsScheme_scope_castAdd _ _ _
  comap_rows := Scheme.comap_rows_fieldLayer
  mem_range_embed z hz := by
    by_cases hlt : (z : ℕ) < I.amalgam.card
    · exact ⟨⟨z, hlt⟩, rfl⟩
    · have hz' : (z : ℕ) < I.amalgam.card + _ := z.2
      have hz2 : z = Fin.natAdd _ ⟨z - I.amalgam.card, by omega⟩ := Fin.ext (by simp; omega)
      rw [hz2] at hz
      exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ _) hz
  faces_eq := rfl
  isLegalBelowFullGrade := I.isLegalBelowFullGrade_fieldLayerZero
  label := (Scheme.exists_isLawful_fieldLayer (hS := I.not_univ_le 1)
    I.amalgam.isLawful).choose
  isLawful := (Scheme.exists_isLawful_fieldLayer (hS := I.not_univ_le 1)
    I.amalgam.isLawful).choose_spec.1
  label_embed := (Scheme.exists_isLawful_fieldLayer (hS := I.not_univ_le 1)
    I.amalgam.isLawful).choose_spec.2

/-- **The completion at arity zero.**  Every seed on two points (two coatom types on one point
over the empty face) has a completion below the full grade, whose completed scheme extends every
lawful labelling of the amalgam, not only the glued one.  No hypothesis on the stage is used. -/
theorem exists_completionBelowFullGrade_zero :
    ∃ F : CompletionBelowFullGrade I, ∀ p : Fin I.amalgam.card → Label.{u},
      I.amalgam.rows.IsLawful p → ∃ r, F.scheme.rows.IsLawful r ∧ ∀ d, r (F.embed d) = p d :=
  ⟨I.completionBelowFullGradeZero, fun _ hp ↦ by
    obtain ⟨r, hr, hre⟩ :=
      Scheme.exists_isLawful_fieldLayer (hS := I.not_univ_le 1) hp
    exact ⟨r, hr, hre⟩⟩

/-- **A seed on two points has a completion below the full grade.** -/
theorem nonempty_completionBelowFullGrade_zero : Nonempty (CompletionBelowFullGrade I) :=
  ⟨I.completionBelowFullGradeZero⟩

end Seed

end VaughtConjecture

end
