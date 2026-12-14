-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.G00a8ce34eb7c1
import AFKBatch.Ge511a2af664c6
import AFKBatch.G145c172bfe096
import AFKBatch.Gede2e8602cda1
import AFKBatch.Gf4ea621f161c7
import AFKBatch.G348036b02106f
import AFKBatch.G2021fa9b6b506
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import AFKBatch.Gc07a484e1bf61
import VaughtConjecture.Label.StepWitness


-- VaughtConjecture.MainTheorem.GrowthAdmittedCarrier
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthLadderRecognition
-- import VaughtConjecture.Continuation.GrowthTemplate
-- import VaughtConjecture.MainTheorem.GrowthPadding
-- import VaughtConjecture.MainTheorem.GrowthRoute

/-!
# Exact growth carriers from admitted carriers

Roadmap, Layer 3 ((R3), the growth carrier at a calibrated context).

At a legal context `t'` calibrated along its root `e` for a legal donor `d` with a nonempty root
(`StageType.HollowReferenceCalibration'`, `0 < n`), the requests of
`StageType.HollowReferenceCalibration'.exists_relativeLift` are read exactly at the labels of `t'`,
are calibrated, and have the relative lift on the donor.  What is left of the exact growth carrier
is one finite construction, stated here as a named hypothesis:

* **Admitted growth carriers** (`StageType.HasAdmittedGrowthCarriers`, open): for such requests, a
  growth carrier with literal context and donor faces, with a cell of full scope at the threshold,
  every such cell a controller admitted on the class
  (`GrowthCarrier.IsClassAdmittedController`).

The recovery is then compiled: availability at the cap gives an admitted controller, and its row
transfers to every lawful section (`GrowthCarrier.recovers_of_classAdmittedControllers`); the
requests read exactly at the labels of `t'` give exact recovery
(`StageType.HasAdmittedGrowthCarriers.hasExactGrowthCarriers`) for the calibration with a nonempty
root (`StageType.HollowReferenceCalibrationPos`).

The empty root is not needed: (R3) over covers of positive arity gives (R3) over every cover by
padding (`Realization.HollowReceiving.of_pos`), so exact growth carriers for the calibration with a
nonempty root give (R3) (`Realization.hollowReceiving_of_hasExactGrowthCarriers_pos`), and the main
theorem holds with the hypothesis `hexact` restricted to nonempty roots
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_growthCarriers_pos`) or replaced by
admitted growth carriers
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_admittedCarriers`).
These are implications.  The admitted carriers stay open; the hollow reference calibration with a
nonempty root has exact growth carriers from the contract at the seed position
(`StageType.hasLadderGrowthCarriersStableAtSeed_levels`) through the recognizing
carriers below.

**Recognizing growth carriers** (`StageType.HasRecognizingGrowthCarriers`; compiled from the
contract at the seed position, `StageType.hasLadderGrowthCarriersStableAtSeed_levels`, through the
ladder carriers) replace the admitted carriers: no good level continues a layer
whose cells at the threshold are all admitted (`ProfileTower.Lvl.Good.not_forall_admitted`).  The
catalogue states are admitted on the exact class (`StageType.GrowthRequests.AdmitsOnClass`), and
every lawful section, capped at a label above its cap value, is recognized as the image of such a
state (`GrowthCarrier.Recognizes`); recovery follows (`GrowthCarrier.recovers_of_recognizes`), hence
exact growth carriers at nonempty roots
(`StageType.HasRecognizingGrowthCarriers.hasExactGrowthCarriers`) and the main theorem
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_recognizingCarriers`).

## References

The growth construction is that of [Kni26, §4]; the controllers of the growth step are those of
[Kni26, §4].
-/

universe u w

namespace VaughtConjecture

open Finset StageType

namespace StageType

/-- The **hollow reference calibration with a nonempty root**. -/
def HollowReferenceCalibrationPos {α : Ordinal.{u}} {n k : ℕ} (t' : StageType.{u} α k)
    (e : Fin n ↪ Fin k) (d : StageType.{u} α (n + 1)) : Prop :=
  HollowReferenceCalibration' t' e d ∧ 0 < n

/-- **Admitted growth carriers** (open): at every legal context `t'` at a limit stage, with root
`e`, face `p` and a one-point coface `d` of `p` (`0 < n`), for every requests `Q` read exactly at
the labels of `t'`, calibrated and with the relative lift on the donor, some growth carrier with
the schemes of `t'` and `d` as literal faces has a cell of full scope at the threshold, and every
such cell is a controller admitted on the class. -/
def HasAdmittedGrowthCarriers : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (e : Fin n ↪ Fin k),
    Order.IsSuccLimit α → t'.IsLegal → ∀ (p : StageType.{u} α n)
      (hte : restrictFace e t' = some p) (d : StageType.{u} α (n + 1)) (hd : d ∈ p.cofaces),
      0 < n → ∀ Q : GrowthRequests t' d.toScheme,
        (∀ j ℓ, Q.CorrectAt t'.label j ℓ ↔ ℓ = d.label j) → Q.Calibrated hte →
        Q.HasRelativeLift hte hd.2 →
        ∃ G : GrowthCarrier t'.toScheme d.toScheme e,
          (∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold)) ∧
          ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
            G.IsClassAdmittedController Q u

/-- **Exact recovery from an admitted carrier**: a growth carrier for requests read exactly at the
labels of `t'` and calibrated, with a cell of full scope at the threshold, every such cell a
controller admitted on the class, recovers the labels of `d` exactly from the labels of `t'`. -/
theorem GrowthRequests.recovers_eq_of_admitted {α : Ordinal.{u}} {n k : ℕ}
    {t' : StageType.{u} α k} {e : Fin n ↪ Fin k} {p : StageType.{u} α n}
    {hte : restrictFace e t' = some p} {d : StageType.{u} α (n + 1)}
    {Q : GrowthRequests t' d.toScheme} (hex : ∀ j ℓ, Q.CorrectAt t'.label j ℓ ↔ ℓ = d.label j)
    (hQ : Q.Calibrated hte) (G : GrowthCarrier t'.toScheme d.toScheme e)
    (hfull : ∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold))
    (hadm : ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
      G.IsClassAdmittedController Q u) :
    G.Recovers t'.label fun j ℓ ↦ ℓ = d.label j := by
  have hdon (j : Fin d.card) : G.scheme.toCellScheme.grade (G.donorCell j) ≤ Q.threshold := by
    rw [GrowthCarrier.donorCell, Scheme.grade_faceCell]
    exact (d.grade_le j).trans hQ.arity
  have hrec := G.recovers_of_classAdmittedControllers Q hfull hadm hdon
    (fun j hj ↦ ⟨(hQ.ref j hj).1, (hQ.ref j hj).2.1⟩) ⟨hQ.marker.1, hQ.marker.2.1⟩
    (σ := t'.label) (fun _ _ h ↦ h) hQ.label_cap
  intro v hv hctx i j hij
  exact (hex j _).mp (hrec v hv hctx i j hij)

/-- **Exact growth carriers for the calibration with a nonempty root from admitted growth
carriers**: the requests of `StageType.HollowReferenceCalibration'.exists_relativeLift` and the
admitted carrier for them recover the donor exactly
(`StageType.GrowthRequests.recovers_eq_of_admitted`). -/
theorem HasAdmittedGrowthCarriers.hasExactGrowthCarriers (h : HasAdmittedGrowthCarriers.{u}) :
    HasExactGrowthCarriers.{u} HollowReferenceCalibrationPos := by
  intro α n k t' e hα ht' p hte d hd hC
  obtain ⟨hC, hn⟩ := hC
  obtain ⟨Q, hex, hQ, hrel⟩ := hC.exists_relativeLift ht' hte hd.2 hd.1 hn
  obtain ⟨G, hfull, hadm⟩ := h t' e hα ht' p hte d hd hn Q hex hQ hrel
  exact ⟨G, GrowthRequests.recovers_eq_of_admitted hex hQ G hfull hadm⟩

/-- **Recognizing growth carriers** (compiled from
`StageType.hasLadderGrowthCarriersStableAtSeed_levels` through
`StageType.HasLadderGrowthCarriers.hasRecognizingGrowthCarriers`): at every legal
context `t'` at a limit stage, with root `e`, face `p` and a one-point coface `d` of `p` (`0 < n`),
for every requests `Q` read exactly at the labels of `t'`, calibrated and with the relative lift on
the exact class, some growth carrier with the schemes of `t'` and `d` as literal faces recognizes
admitted states in its lawful sections (`GrowthCarrier.Recognizes`).  This replaces
`StageType.HasAdmittedGrowthCarriers`, whose "every cell of full scope at the threshold admitted" no
good level can continue (`ProfileTower.Lvl.Good.not_forall_admitted`). -/
def HasRecognizingGrowthCarriers : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (e : Fin n ↪ Fin k),
    Order.IsSuccLimit α → t'.IsLegal → ∀ (p : StageType.{u} α n)
      (hte : restrictFace e t' = some p) (d : StageType.{u} α (n + 1)) (hd : d ∈ p.cofaces),
      0 < n → ∀ Q : GrowthRequests t' d.toScheme,
        (∀ j ℓ, Q.CorrectAt t'.label j ℓ ↔ ℓ = d.label j) → Q.Calibrated hte →
        Q.HasRelativeLiftOnClass hte hd.2 →
        ∃ G : GrowthCarrier t'.toScheme d.toScheme e, G.Recognizes Q

/-- **Exact recovery from a recognizing carrier** for calibrated requests read exactly at the
labels of `t'`: the labels of `t'` have exactly their own bottom pattern and the cap labelled other
than `⊥` (`GrowthCarrier.recovers_of_recognizes`). -/
theorem GrowthRequests.recovers_eq_of_recognizes {α : Ordinal.{u}} {n k : ℕ}
    {t' : StageType.{u} α k} {e : Fin n ↪ Fin k} {p : StageType.{u} α n}
    {hte : restrictFace e t' = some p} {d : StageType.{u} α (n + 1)}
    {Q : GrowthRequests t' d.toScheme} (hex : ∀ j ℓ, Q.CorrectAt t'.label j ℓ ↔ ℓ = d.label j)
    (hQ : Q.Calibrated hte) (G : GrowthCarrier t'.toScheme d.toScheme e)
    (hrec : G.Recognizes Q) : G.Recovers t'.label fun j ℓ ↦ ℓ = d.label j := by
  have hrecov := G.recovers_of_recognizes Q hrec
    (fun j hj ↦ ⟨Q.mem_below_cap hQ.scope_cap (hQ.ref j hj).1, (hQ.ref j hj).2.1⟩)
    ⟨Q.mem_below_cap hQ.scope_cap hQ.marker.1, hQ.marker.2.1⟩
    (σ := t'.label) (fun _ _ ↦ Iff.rfl) hQ.label_cap
  intro v hv hctx i j hij
  exact (hex j _).mp (hrecov v hv hctx i j hij)

/-- **Exact growth carriers for the calibration with a nonempty root from recognizing growth
carriers**: the requests of `StageType.HollowReferenceCalibration'.exists_relativeLift` have the
relative lift on the exact class
(`StageType.GrowthRequests.hasRelativeLiftOnClass_of_hasRelativeLift`), and the recognizing
carrier for them recovers the donor exactly. -/
theorem HasRecognizingGrowthCarriers.hasExactGrowthCarriers
    (h : HasRecognizingGrowthCarriers.{u}) :
    HasExactGrowthCarriers.{u} HollowReferenceCalibrationPos := by
  intro α n k t' e hα ht' p hte d hd hC
  obtain ⟨hC, hn⟩ := hC
  obtain ⟨Q, hex, hQ, hrel⟩ := hC.exists_relativeLift ht' hte hd.2 hd.1 hn
  obtain ⟨G, hrec⟩ := h t' e hα ht' p hte d hd hn Q hex hQ
    (GrowthRequests.hasRelativeLiftOnClass_of_hasRelativeLift hte hd.2 hex hQ hd.1 hn hrel)
  exact ⟨G, GrowthRequests.recovers_eq_of_recognizes hex hQ G hrec⟩

/-- **Ladder growth carriers** (compiled from `StageType.hasLadderGrowthCarriersStableAtSeed_levels`
through `StageType.HasLadderGrowthCarriersStableAtSeed.hasLadderGrowthCarriers`):
as `StageType.HasRecognizingGrowthCarriers`, with the recognition replaced by its source in the
construction: a carrier with a cell of full scope at the threshold, a field ladder of height `H ≥ 1`
(rungs of graded index `(univ, 1)` reading the diagonal and the preceding rank), and every cell of
full scope at the threshold a ladder controller (`GrowthCarrier.IsLadderController`). -/
def HasLadderGrowthCarriers : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (e : Fin n ↪ Fin k),
    Order.IsSuccLimit α → t'.IsLegal → ∀ (p : StageType.{u} α n)
      (hte : restrictFace e t' = some p) (d : StageType.{u} α (n + 1)) (hd : d ∈ p.cofaces),
      0 < n → ∀ Q : GrowthRequests t' d.toScheme,
        (∀ j ℓ, Q.CorrectAt t'.label j ℓ ↔ ℓ = d.label j) → Q.Calibrated hte →
        Q.HasRelativeLiftOnClass hte hd.2 →
        ∃ G : GrowthCarrier t'.toScheme d.toScheme e,
          (∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold)) ∧
          ∃ (Mb : Type) (H : ℕ) (r : Mb → ℕ → Fin G.scheme.card), 0 < H ∧
            (∀ a, ∀ i < H, G.scheme.toCellScheme.gradedIndex (r a i) = (univ, 1)) ∧
            (∀ a, ∀ i < H, G.scheme.rowAt (r a i) (r a i) = Label.ladderSource (i + 1) (i + 1)) ∧
            (∀ a, ∀ i < H, 0 < i →
              G.scheme.rowAt (r a i) (r a (i - 1)) = Label.ladderSource (i + 1) i) ∧
            ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
              ∃ (a : Mb) (F : ℕ → Label.{u}), G.IsLadderController Q (H := H) r u a F

/-- **Ladder growth carriers recognize**: `GrowthCarrier.recognizes_of_ladder`, the threshold being
at least the arity of the donor. -/
theorem HasLadderGrowthCarriers.hasRecognizingGrowthCarriers (h : HasLadderGrowthCarriers.{u}) :
    HasRecognizingGrowthCarriers.{u} := by
  intro α n k t' e hα ht' p hte d hd hn Q hex hQ hrel
  obtain ⟨G, hfull, Mb, H, r, hH, hr, hrd, hrp, hctrl⟩ := h t' e hα ht' p hte d hd hn Q hex hQ hrel
  refine ⟨G, G.recognizes_of_ladder Q (by have := hQ.arity; omega) hfull (fun j ↦ ?_) hH r hr hrd
    hrp hctrl⟩
  rw [GrowthCarrier.donorCell, Scheme.grade_faceCell]
  exact (d.grade_le j).trans hQ.arity

end StageType

namespace Realization

/-- **(R3) from exact growth carriers with a nonempty root**: over covers of positive arity the
acquired context has a nonempty root, so exact growth carriers for `C` restricted to nonempty roots
receive every one-point coface exactly (as `Realization.hollowReceiving_of_hasExactGrowthCarriers`);
padding (`Realization.HollowReceiving.of_pos`) gives every cover. -/
theorem hollowReceiving_of_hasExactGrowthCarriers_pos
    {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    {C : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop}
    (hacq : HollowGrowthAcquisition.{u, w} H C)
    (hcar : HasExactGrowthCarriers.{u} fun {_ n _} t' h d ↦ C t' h d ∧ 0 < n) :
    HollowReceiving.{u, w} H :=
  HollowReceiving.of_pos ⟨fun α M R hα hR hH htop n hn t c hc d hd ↦ by
    obtain ⟨k, t', c', h, hc', hcc', hC⟩ := hacq.exists_context hα hR hH htop t c hc d hd
    let x : R.Occurrence := ⟨k, ⟨c', hc'.injective⟩, t', hc'.eval_eq⟩
    obtain ⟨G, hrec⟩ := hcar t' h hα (hR.isLegal _ _ hc'.eval_eq) t
      (restrictFace_of_covers hR.isConsistent hc hc' hcc') d hd ⟨hC, hn⟩
    obtain ⟨u, hu, -, hev⟩ := GrowthCarrier.exists_eval_eq_of_recovers_eq hR x G
      (G.nonempty_cofaces_inter_saturationFamily_of_isSuccPrelimit hα.isSuccPrelimit rfl) hrec
    refine ⟨u (Fin.last n), ?_⟩
    have hfun : Fin.snoc c (u (Fin.last n)) = ⇑u := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        rw [Fin.snoc_castSucc, ← hcc']
        exact (DFunLike.congr_fun hu i).symm
    rw [hfun]
    exact covers_of_eval u hev⟩

/-- The receiving form of (R3) from exact growth carriers for the reference calibration with a
nonempty root (the hypothesis follows from `StageType.hasLadderGrowthCarriersStableAtSeed_levels`
through the recognizing carriers). -/
theorem receivingHollowReceiving_of_hasExactGrowthCarriers_pos
    (hcar : HasExactGrowthCarriers.{u} HollowReferenceCalibrationPos) :
    HollowReceiving.{u, w} IsReceivingCoverHollowAtBlock :=
  (hollowReceiving_of_hasExactGrowthCarriers_pos hollowGrowthAcquisition_reference' hcar).receiving

end Realization

namespace MainTheorem

open Ordinal Realization FirstOrder Language Structure baseLanguage Expansion

/-- **The thin `ℵ₁` spectrum from growth carriers with a nonempty root**: as
`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_growthCarriers`, with `hexact` asked only at
nonempty roots.  `hstab` and `hexact` follow from the contract at the seed position
(`StageType.hasLadderGrowthCarriersStableAtSeed_levels`); `hres` is (R2), proved
by `Realization.receivingResidualReceiving_of_padded`. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_growthCarriers_pos
    (hstab : ∀ ξ < ω₁, HasStableGrowthCarriers.{0} ξ (GradedCapMarginCalibration.{0} ξ))
    (hres : ReceivingResidualReceiving.{0, 0})
    (hexact : HasExactGrowthCarriers.{0} HollowReferenceCalibrationPos) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_receivingModels'
    (Expansion.ReceivingStableCappedReceiving.of_hasStableGrowthCarriers_gradedCapMargin hstab)
    hres (Realization.receivingHollowReceiving_of_hasExactGrowthCarriers_pos hexact)

/-- **The thin `ℵ₁` spectrum from admitted growth carriers**: (R3) from the admitted carriers
(`StageType.HasAdmittedGrowthCarriers`, open) through the compiled template, relative lift and
recovery.  `hadm` is open; `hstab` follows from the contract at the seed position
(`StageType.hasLadderGrowthCarriersStableAtSeed_levels`); `hres` is (R2), proved
by `Realization.receivingResidualReceiving_of_padded`. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_admittedCarriers
    (hstab : ∀ ξ < ω₁, HasStableGrowthCarriers.{0} ξ (GradedCapMarginCalibration.{0} ξ))
    (hres : ReceivingResidualReceiving.{0, 0})
    (hadm : HasAdmittedGrowthCarriers.{0}) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_growthCarriers_pos hstab hres
    hadm.hasExactGrowthCarriers

/-- **The thin `ℵ₁` spectrum from recognizing growth carriers**: (R3) from the recognizing carriers
(`StageType.HasRecognizingGrowthCarriers`) through the compiled template, relative lift on the exact
class and recovery by recognition.  `hstab` and `hrec` follow from the contract at the seed position
(`StageType.hasLadderGrowthCarriersStableAtSeed_levels`); `hres` is (R2), proved
by `Realization.receivingResidualReceiving_of_padded`. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_recognizingCarriers
    (hstab : ∀ ξ < ω₁, HasStableGrowthCarriers.{0} ξ (GradedCapMarginCalibration.{0} ξ))
    (hres : ReceivingResidualReceiving.{0, 0})
    (hrec : HasRecognizingGrowthCarriers.{0}) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_growthCarriers_pos hstab hres
    hrec.hasExactGrowthCarriers

/-- **The thin `ℵ₁` spectrum from ladder growth carriers** (`StageType.HasLadderGrowthCarriers`),
through recognition from the field ladder.  `hstab` and `hlad` follow from the contract at the seed
position (`StageType.hasLadderGrowthCarriersStableAtSeed_levels`); `hres` is
(R2). -/
theorem densitySentence_hasThinAlephOneSpectrum_of_ladderCarriers
    (hstab : ∀ ξ < ω₁, HasStableGrowthCarriers.{0} ξ (GradedCapMarginCalibration.{0} ξ))
    (hres : ReceivingResidualReceiving.{0, 0})
    (hlad : HasLadderGrowthCarriers.{0}) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_recognizingCarriers hstab hres
    hlad.hasRecognizingGrowthCarriers

end MainTheorem

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.GrowthStableLadder
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthStableTemplate
-- import VaughtConjecture.MainTheorem.GrowthAdmittedCarrier

/-!
# One ladder carrier for both evaluations

Roadmap, Layer 3 ((R3) and (R4), the growth carrier and its two evaluations).

The ladder carrier of (R3) (`StageType.HasLadderGrowthCarriers`) is asked for requests read
exactly at the labels of the context.  The construction does not need exactness: it needs the
requests calibrated on the class, the labels of the context and of the donor admitted, and the
relative lift on the exact class.  Stated so, **one** constructor serves both evaluations.

* `StageType.HasLadderGrowthCarriersStable` (compiled from the contract at the seed position,
  `StageType.hasLadderGrowthCarriersStableAtSeed_levels`): at every legal context
  at a limit stage, for every requests calibrated on the class
  (`StageType.GrowthRequests.ClassCalibrated`), reading the donor's labels from the context's
  labels, with the relative lift on the exact class, a ladder carrier: a cell of full scope at the
  threshold, a field ladder, and every cell of full scope at the threshold a ladder controller.  The
  body is that of `StageType.HasLadderGrowthCarriers`.
* `StageType.HasLadderGrowthCarriersStable.hasLadderGrowthCarriers`: it gives the ladder carriers
  of (R3) (exact requests are admitted by the labels; calibrated requests are calibrated on the
  class).
* `StageType.HasLadderGrowthCarriersStable.hasStableGrowthCarriers`, **the stable evaluation**:
  it gives the frozen (R4) contract `StageType.HasStableGrowthCarriers ξ
  (StageType.GradedCapMarginCalibration ξ)`.  The margin calibration gives stable reads
  (`StageType.GradedCapMarginCalibration.exists_stableReads`); they are calibrated on the class,
  admitted by the labels of `T⁺` and `D`, and have the relative lift on the exact class through
  the encoded template (`StageType.GrowthRequests.StableReads.hasRelativeLiftOnClass`); the
  ladder carrier recognizes (`GrowthCarrier.recognizes_of_ladder`) and so recovers the relation of
  the requests from the labels of `T⁺` (`GrowthCarrier.recovers_of_recognizes`), which is the
  capped relation (`StageType.GrowthRequests.StableReads.cappedRelation`).
* `MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_stableLadderCarriers`: the thin `ℵ₁`
  spectrum from this one constructor and (R2).

The hypothesis `StageType.HasLadderGrowthCarriersStable` follows from the contract at the seed
position (`StageType.HasLadderGrowthCarriersStableAtSeed.hasLadderGrowthCarriersStable`), which is
compiled with no hypotheses (`StageType.hasLadderGrowthCarriersStableAtSeed_levels`);
(R3) and (R4) follow through it.
Stable modelhood is not used: the cap-to-model theorem gives it afterwards.

## References

The growth construction is that of [Kni26, §4]; the stable labels are those of the continuation
of a model at a limit stage, [Kni26, §4.3].
-/

universe u

namespace VaughtConjecture

open Finset StageType

namespace StageType

/-- **Ladder growth carriers for requests calibrated on the class** (compiled from the contract at
the seed position, `StageType.hasLadderGrowthCarriersStableAtSeed_levels`): at
every legal context `t'` at a limit stage, with root `e`, face `p` and a one-point coface `d` of `p`
(`0 < n`), for every requests `Q` calibrated on the class, reading the labels of `d` from the labels
of `t'`, with the relative lift on the exact class, some growth carrier with the schemes of `t'` and
`d` as literal faces has a cell of full scope at the threshold, a field ladder of height `H ≥ 1`,
and every cell of full scope at the threshold a ladder controller
(`GrowthCarrier.IsLadderController`).
The body is that of `StageType.HasLadderGrowthCarriers`; only the hypotheses on `Q` are weaker. -/
def HasLadderGrowthCarriersStable : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (e : Fin n ↪ Fin k),
    Order.IsSuccLimit α → t'.IsLegal → ∀ (p : StageType.{u} α n)
      (hte : restrictFace e t' = some p) (d : StageType.{u} α (n + 1)) (hd : d ∈ p.cofaces),
      0 < n → ∀ Q : GrowthRequests t' d.toScheme,
        (∀ j, Q.CorrectAt t'.label j (d.label j)) → Q.ClassCalibrated hte →
        Q.HasRelativeLiftOnClass hte hd.2 →
        ∃ G : GrowthCarrier t'.toScheme d.toScheme e,
          (∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold)) ∧
          ∃ (Mb : Type) (H : ℕ) (r : Mb → ℕ → Fin G.scheme.card), 0 < H ∧
            (∀ a, ∀ i < H, G.scheme.toCellScheme.gradedIndex (r a i) = (univ, 1)) ∧
            (∀ a, ∀ i < H, G.scheme.rowAt (r a i) (r a i) = Label.ladderSource (i + 1) (i + 1)) ∧
            (∀ a, ∀ i < H, 0 < i →
              G.scheme.rowAt (r a i) (r a (i - 1)) = Label.ladderSource (i + 1) i) ∧
            ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
              ∃ (a : Mb) (F : ℕ → Label.{u}), G.IsLadderController Q (H := H) r u a F

/-- **The (R3) instance**: requests read exactly at the labels of `t'` are read by the labels of
`d`, and calibrated requests are calibrated on the class. -/
theorem HasLadderGrowthCarriersStable.hasLadderGrowthCarriers
    (h : HasLadderGrowthCarriersStable.{u}) : HasLadderGrowthCarriers.{u} :=
  fun _ _ _ t' e hα ht' p hte d hd hn Q hex hQ hrel ↦
    h t' e hα ht' p hte d hd hn Q (fun j ↦ (hex j _).mpr rfl) (hQ.classCalibrated hte) hrel

/-- **The stable evaluation of the ladder carrier** ((R4), the frozen contract): ladder carriers
for requests calibrated on the class give stable growth carriers for the margin calibration.  At
`T⁺`, `f`, `D` and `γ`, the stable reads of the calibration are admitted by the labels of `T⁺` and
`D`, calibrated on the class, and have the relative lift on the exact class; the ladder carrier
for them recognizes, hence recovers from the labels of `T⁺` the relation of the requests, which
gives the capped relation of `D` at `γ`. -/
theorem HasLadderGrowthCarriersStable.hasStableGrowthCarriers
    (h : HasLadderGrowthCarriersStable.{u}) (ξ : Ordinal.{u}) :
    HasStableGrowthCarriers ξ (GradedCapMarginCalibration ξ) := by
  intro m k Tp f P hT hk hP D hD γ _ hC
  obtain ⟨Q, hQ, hγN⟩ := hC.exists_stableReads hT
  have hcal := hQ.classCalibrated hP
  obtain ⟨G, hfull, Mb, H, r, hH, hr, hrd, hrp, hctrl⟩ :=
    h Tp f (isSuccLimit_blockStage (ξ + 1)) hT P hP D hD hk Q hQ.correctAt_label hcal
      (hQ.hasRelativeLiftOnClass hP hD.2 hT hD.1 hk)
  have hrecog : G.Recognizes Q := G.recognizes_of_ladder Q (by have := hcal.arity; omega) hfull
    (fun j ↦ by
      rw [GrowthCarrier.donorCell, Scheme.grade_faceCell]
      exact (D.grade_le j).trans hcal.arity) hH r hr hrd hrp hctrl
  have hrecov := G.recovers_of_recognizes Q hrecog
    (fun j hj ↦ ⟨Q.mem_below_cap hcal.scope_cap (hcal.ref j hj).1, (hcal.ref j hj).2.1⟩)
    ⟨Q.mem_below_cap hcal.scope_cap hcal.marker.1, hcal.marker.2.1⟩
    (σ := Tp.label) (fun _ _ ↦ Iff.rfl) hcal.label_cap
  exact ⟨G, GrowthCarrier.Recovers.mono G hrecov fun _ _ h ↦ hQ.cappedRelation hγN h⟩

end StageType

namespace MainTheorem

open Realization FirstOrder Language Structure baseLanguage Expansion

/-- **The thin `ℵ₁` spectrum from one ladder constructor**: ladder carriers for requests calibrated
on the class (`StageType.HasLadderGrowthCarriersStable`) give both (R4) (the stable evaluation) and
(R3) (the actual evaluation); with (R2) (`hres`) the density sentence has a thin `ℵ₁` spectrum.  The
ladder hypothesis is compiled from the contract at the seed position
(`StageType.hasLadderGrowthCarriersStableAtSeed_levels`); (R2) is proved by
`Realization.receivingResidualReceiving_of_padded`. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_stableLadderCarriers
    (hres : ReceivingResidualReceiving.{0, 0}) (hlad : HasLadderGrowthCarriersStable.{0}) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_ladderCarriers
    (fun ξ _ ↦ hlad.hasStableGrowthCarriers ξ) hres hlad.hasLadderGrowthCarriers

end MainTheorem

namespace StageType

open Finset Label StageType

/-- **Ladder growth carriers at the seed position for requests calibrated on the class** (the body
of `StageType.HasLadderGrowthCarriersStable` at a context on `m + 1` points with a closed first
coatom and the root inside it).  No bound on the donor's top grade is asked: the seed exists
without it (`StageType.exists_growthSeed_of_isSuccLimit`). -/
def HasLadderGrowthCarriersStableAtSeed : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃n m : ℕ⦄ (t' : StageType.{u} α (m + 1)) (g : Fin n ↪ Fin m)
    (p' : StageType.{u} α m), Order.IsSuccLimit α → t'.IsLegal →
    restrictFace Fin.castSuccEmb t' = some p' → ∀ (p : StageType.{u} α n)
      (hte : restrictFace (g.trans Fin.castSuccEmb) t' = some p) (d : StageType.{u} α (n + 1))
      (hd : d ∈ p.cofaces), 0 < n →
      ∀ Q : GrowthRequests t' d.toScheme,
        (∀ j, Q.CorrectAt t'.label j (d.label j)) → Q.ClassCalibrated hte →
        Q.HasRelativeLiftOnClass hte hd.2 →
        ∃ G : GrowthCarrier t'.toScheme d.toScheme (g.trans Fin.castSuccEmb),
          (∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold)) ∧
          ∃ (Mb : Type) (H : ℕ) (r : Mb → ℕ → Fin G.scheme.card), 0 < H ∧
            (∀ a, ∀ i < H, G.scheme.toCellScheme.gradedIndex (r a i) = (univ, 1)) ∧
            (∀ a, ∀ i < H, G.scheme.rowAt (r a i) (r a i) = Label.ladderSource (i + 1) (i + 1)) ∧
            (∀ a, ∀ i < H, 0 < i →
              G.scheme.rowAt (r a i) (r a (i - 1)) = Label.ladderSource (i + 1) i) ∧
            ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
              ∃ (a : Mb) (F : ℕ → Label.{u}), G.IsLadderController Q (H := H) r u a F

end StageType

namespace StageType

open Finset Label StageType

/-- **The growth seed without a bound on the top grades**: at a limit stage, for a legal
context `t'` on `m + 1` points with face `p'` along the first `m` points, a root `e₀` of `p'`
with face `p`, and a legal coface `d` of `p`, some seed has `t'` as its first coatom type and `d`
as the face of its amalgam along the root followed by the new point.  The second coatom type is
the exact pinned extension (`StageType.exists_pinned_extension_of_isSuccPrelimit`); no top grade
is compared. -/
theorem exists_growthSeed_of_isSuccLimit {α : Ordinal.{u}} {m n : ℕ}
    (hα : Order.IsSuccLimit α) {t' : StageType.{u} α (m + 1)} (ht' : t'.IsLegal)
    {p' : StageType.{u} α m}
    (hp' : restrictFace Fin.castSuccEmb t' = some p') {e₀ : Fin n ↪ Fin m}
    {p : StageType.{u} α n} (hp : restrictFace e₀ p' = some p) {d : StageType.{u} α (n + 1)}
    (hd : d ∈ p.cofaces) :
    ∃ I : Seed.{u} α m, I.left = t' ∧
      restrictFace (extendByLast (e₀.trans Fin.castSuccEmb)) I.amalgam = some d := by
  obtain ⟨Q, hQ, hQp', hQd⟩ := exists_pinned_extension_of_isSuccPrelimit hα.isSuccPrelimit
    (ht'.restrictFace _ hp') hp hd.1 hd.2
  let I : Seed.{u} α m := Seed.ofCoatoms ht' hQ hp' hQp'
  refine ⟨I, rfl, ?_⟩
  have hright : restrictFace (Coatom.right m) I.amalgam = some Q := I.restrictFace_right
  rw [← extendByLast_trans, ← restrictFace_trans I.amalgam _ _ hright]
  exact hQd

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.LevelExtendingLabel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.ReplicatedLabel
-- import VaughtConjecture.MainTheorem.ReplicatedLevelMirror

/-!
# A lawful labelling of a re-rendered level extending the labels of the attachment

Roadmap, Layer 3 ((R3) and (R4), the labelling input of the levels re-rendered per grade).

**The statement** (`Seed.ALvl.HasExtendingLabel`, `Seed.HasExtendingLabelLevel`,
`Seed.ALvl.Good.HasExtendingLabelRep`): a lawful section of the scheme of a level (or of the level
with its copies at the mixed faces) that is the labelling of the attachment on its cells, literally:
`⊤`, `⊥` and ordinal labels of any size included.  It is the analogue at a level of
`Seed.HasExtendingLabel`.

**The construction** (`Seed.ALvl.extLabel`): compress, render, expand.
* The **compressed labelling** of the attachment (`Seed.compressedLabel`, the block compression of
  its labels at the grade `m + 2`) is lawful on the attachment and admitted at every grade
  (`Seed.attachAdmits_compressedLabel`); its values are self-visible at `1`.  It is a state lawful
  below every pair, but in general neither in the code grid of the level nor canonical: a level
  renders every lawful admitted state through its own orbit code, so neither is asked.
* **Rendering**: the section of a good level at a state lawful on the attachment, self-visible at
  `1` and admitted at the grade of the level is a lawful section of the whole scheme of the level
  (`Seed.ALvl.Good.isLawful_σ`): below `(univ, j)` it is lawful (`Seed.ALvl.Good.lawful`); a cell
  above `(univ, j)` has a scope other than the ground set, and below such a cell the level is the
  attachment, read literally (`Seed.ALvl.Good.literal`).
* **Expansion**: the block expansion (`Label.blockExpand`) is a witness at every grade sending only
  `⊥` to `⊥`, so it keeps the rendered section lawful, and it inverts the compression on the labels
  of the attachment (`Seed.blockExpand_compressedLabel`).

**Result** (`Seed.ALvl.Good.hasExtendingLabel`, `Seed.hasExtendingLabelLevel`,
`Seed.ALvl.Good.hasExtendingLabelRep`): every good level whose admission predicate admits the
compressed labelling has a lawful labelling extending the labels of the attachment, and so has the
level with its copies (a copy carries the label of its original).  For the levels over requests
calibrated on the class with the labels pair correct, this holds at every grade `j + 1 ≤ m + 2`,
for every height `H > 0` bounding the cells of the attachment and every block bound `B` with
`2 · #cells ≤ B`, both fixed by the seed: no bound depending on the labels and no set of values is
asked (`Seed.hasExtendingLabel_attachAdmits` asks a set of values containing the compressed labels
and a grid point above them).

**The bottom state.**  The labelling uses only the literal reading of the attachment and the
lawfulness of the section: the literal reading holds at every state lawful below `(univ, 1)`, and
the lawfulness of the section at every lawful admitted state with values self-visible at `1`.  The
compressed labelling is such a state (`Seed.attachAdmits_compressedLabel`), and it is the bottom
state when every label is `⊥`.  The ladder recovery (`Seed.lvLevel_σ_embed`, which asks a value
other than `⊥`) is not used.
* When some label of the attachment is not `⊥`, the labelling reads the ladder base as the
  expansion of the first level at the compressed labelling (`Seed.lvLevel_extLabel_embed`).
* When every label of the attachment is `⊥` (the bottom state), the compressed labelling is the
  bottom state and the labelling reads the ladder base of the levels above the first as `⊥` where
  the first level is `⊥` and as `⊤` elsewhere (`Seed.lvLevel_extLabel_embed_bot`: the gap value
  `ω * B + (j + 3)` lies in no block of the labels, so it expands to `⊤`).  The constant labelling
  `⊥` extends the labels as well (`Seed.ALvl.hasExtendingLabel_of_forall_eq_bot`).
* A cell of the attachment labelled `⊥` is labelled `⊥` (compression and expansion fix `⊥`).

**The test inputs** (`TieInstance.hasExtendingLabelLevel_tie`,
`ApexInstance.hasExtendingLabelLevel_apex`, `QuadInstance.hasExtendingLabelLevel_quad`): at every
seed of each input, every level up to the grade `m + 2` has the extending labelling, and it reads
`⊤` at the cell of the attachment at a context cell labelled `⊤` (`cellR ω`, the apex of
`topType α`, the apex of `quadType hα`).

## References

Lawful sections are [Kni26, Definition 2.5.4]; the growth construction is that of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open scoped Ordinal

namespace CellScheme.Rows

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}}

/-- **Lawfulness from lawfulness below the graded index of every cell.** -/
theorem isLawful_of_forall_isLawfulBelow_gradedIndex {w : ι → Label.{u}}
    (h : ∀ z, R.IsLawfulBelow (D.gradedIndex z) fun d ↦ w d) : R.IsLawful w where
  orderly z := (isLawfulBelow_iff_forall.mp (h z)).1 z (D.mem_below_gradedIndex z)
  locality s := (isLawfulBelow_iff_forall.mp (h s)).2.1 s (D.mem_below_gradedIndex s)
  availability s t hst hg :=
    (isLawfulBelow_iff_forall.mp (h t)).2.2 s t (D.mem_below_gradedIndex t) hst hg

end CellScheme.Rows

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H B : ℕ}

/-! ### The statement -/

/-- **A lawful labelling of a level extending the labels of the attachment**: a lawful section of
the scheme of the level that is the labelling of the attachment on its cells. -/
def ALvl.HasExtendingLabel {j : ℕ} (N : I.ALvl g H j) : Prop :=
  ∃ q : Fin N.S.card → Label.{u}, N.S.rows.IsLawful q ∧
    ∀ c, q (N.attEmb c) = (I.attachmentType g).label c

variable (I g H B) in
/-- **The extending labelling at the level of the grade `j + 1`.** -/
def HasExtendingLabelLevel {d : StageType.{u} α (n + 1)}
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    (Q : GrowthRequests I.left d.toScheme) (j : ℕ) : Prop :=
  (I.lvLevel g H B hd Q j).HasExtendingLabel

/-- **A lawful labelling of a level with its copies extending the labels of the attachment**: a
lawful section of the level mirrored at the mixed faces that is the labelling of the attachment on
its cells (the cells of the level come first). -/
def ALvl.Good.HasExtendingLabelRep {j : ℕ} {N : I.ALvl g H j}
    {A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop} (hN : N.Good B A) : Prop :=
  ∃ q : Fin (N.S.card + N.S.copyCount (I.mixedFaces g)) → Label.{u}, hN.rep.rows.IsLawful q ∧
    ∀ c, q (Fin.castAdd _ (N.attEmb c)) = (I.attachmentType g).label c

/-! ### Rendering: the section of a good level is lawful on the whole scheme -/

namespace ALvl.Good

variable {j : ℕ} {N : I.ALvl g H j} {A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop}

/-- Lawfulness below a pair off the full face is lawfulness on the attachment, for a good level
at any admission predicate. -/
theorem isLawfulBelow_attEmb_iff (hN : N.Good B A) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X.1 ≠ univ) {w : Fin N.S.card → Label.{u}} :
    N.S.rows.IsLawfulBelow X (fun z ↦ w z) ↔
      (I.attachment g).rows.IsLawfulBelow X (fun e ↦ w (N.attEmb e)) := by
  have h : (I.attachment g).toCellScheme.IsSourcePrefix N.S.toCellScheme N.attEmb X :=
    ⟨hN.lowerEmb, hN.scope_attEmb, fun z hz ↦ hN.mem_range z fun he ↦
      hX (univ_subset_iff.mp (he ▸ hz.1))⟩
  rw [← h.isLawfulBelow_iff le_rfl, hN.comap_rows]
  rfl

/-- **The section of a good level is a lawful section of the whole scheme** at a state lawful on
the attachment, self-visible at `1` and admitted at the grade of the level: below `(univ, j)` it is
lawful; every other cell is a cell of the attachment, of scope other than the ground set, and below
it the level is the attachment read literally. -/
theorem isLawful_σ (hN : N.Good B A) {P : Fin (I.attachment g).card → Label.{u}}
    (hP : (I.attachment g).rows.IsLawful P) (hv : ∀ e, IsSelfVisible 1 (P e)) (hA : A j P) :
    N.S.rows.IsLawful (N.σ P) := by
  have hlow := hN.lawful P (hP.isLawfulBelow _) hv hA
  have hP1 := hP.isLawfulBelow ((univ : Finset (Fin (m + 2))), 1)
  refine Rows.isLawful_of_forall_isLawfulBelow_gradedIndex fun z ↦ ?_
  by_cases hz : N.S.toCellScheme.grade z ≤ j
  · have hle : N.S.toCellScheme.gradedIndex z ≤ ((univ : Finset (Fin (m + 2))), j) :=
      ⟨subset_univ _, hz⟩
    exact hlow.mono hle
  · have hX : (N.S.toCellScheme.gradedIndex z).1 ≠ univ := (N.inv z).resolve_left hz
    refine (hN.isLawfulBelow_attEmb_iff hX).mpr ?_
    exact (Rows.isLawfulBelow_congr (w' := fun e ↦ N.σ P (N.attEmb e))
      fun e _ ↦ (hN.literal P hP1 e).symm).mp (hP.isLawfulBelow _)

end ALvl.Good

/-! ### Expansion: the extending labelling -/

namespace ALvl

variable {j : ℕ}

variable (N : I.ALvl g H j) in
/-- **The extending labelling of a level**: the block expansion of the section of the level at
the compressed labelling of the attachment. -/
noncomputable def extLabel (z : Fin N.S.card) : Label.{u} :=
  blockExpand (I.attachLabels g) (N.σ (I.compressedLabel g) z)

variable {N : I.ALvl g H j} {A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop}

/-- **The extending labelling is lawful** on a good level whose admission predicate admits the
compressed labelling at the grade of the level. -/
theorem Good.isLawful_extLabel (hN : N.Good B A) (hA : A j (I.compressedLabel g)) :
    N.S.rows.IsLawful N.extLabel :=
  (hN.isLawful_σ isLawful_compressedLabel
    ((I.attachmentBase g).isSelfVisible_one_of_isLawful isLawful_compressedLabel)
    hA).map_of_apply_eq_bot (K := univ.sup N.S.toCellScheme.grade)
    (fun z ↦ le_sup (f := N.S.toCellScheme.grade) (mem_univ z)) (isWitness_blockExpand _)
    fun _ h ↦ blockExpand_eq_bot_iff.mp h

/-- **The extending labelling is the labelling of the attachment on its cells**, literally: `⊤`,
`⊥` and ordinal labels of any size included. -/
theorem Good.extLabel_attEmb (hN : N.Good B A) (c : Fin (I.attachment g).card) :
    N.extLabel (N.attEmb c) = (I.attachmentType g).label c := by
  rw [extLabel, hN.literal _ (isLawful_compressedLabel.isLawfulBelow _) c]
  exact blockExpand_compressedLabel c

/-- **A good level admitting the compressed labelling has a lawful labelling extending the labels
of the attachment.** -/
theorem Good.hasExtendingLabel (hN : N.Good B A) (hA : A j (I.compressedLabel g)) :
    N.HasExtendingLabel :=
  ⟨N.extLabel, hN.isLawful_extLabel hA, hN.extLabel_attEmb⟩

/-- **The extending labelling passes to the copies**: a copy carries the label of its original. -/
theorem Good.hasExtendingLabelRep_of (hN : N.Good B A) (h : N.HasExtendingLabel) :
    hN.HasExtendingLabelRep := by
  obtain ⟨q, hq, hqc⟩ := h
  exact ⟨fun t ↦ q (N.S.mirrorOrig (I.mixedFaces g) t),
    (Scheme.mirrorData hN.not_subset_scope).isLawful_comp hq (Scheme.saturated_mirrorData _),
    fun c ↦ by simp only [Scheme.mirrorOrig_castAdd]; exact hqc c⟩

/-- **The level with its copies has a lawful labelling extending the labels of the attachment.** -/
theorem Good.hasExtendingLabelRep (hN : N.Good B A) (hA : A j (I.compressedLabel g)) :
    hN.HasExtendingLabelRep :=
  hN.hasExtendingLabelRep_of (hN.hasExtendingLabel hA)

/-- **The bottom labels**: when every label of the attachment is `⊥`, the constant labelling `⊥`
extends them, at every level. -/
theorem hasExtendingLabel_of_forall_eq_bot (N : I.ALvl g H j)
    (h : ∀ c, (I.attachmentType g).label c = ⊥) : N.HasExtendingLabel :=
  ⟨fun _ ↦ ⊥, Rows.isLawful_const_bot, fun c ↦ (h c).symm⟩

end ALvl

/-! ### The levels -/

variable {d : StageType.{u} α (n + 1)}
  {hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d}
  {Q : GrowthRequests I.left d.toScheme}

/-- **Every level has a lawful labelling extending the labels of the attachment**, for requests
calibrated on the class with the labels pair correct, every height `H > 0` bounding the cells of
the attachment and every block bound `B` with `2 · #cells ≤ B`, at every grade `j + 1 ≤ m + 2`. -/
theorem hasExtendingLabelLevel (hH : 0 < H) (hcard : (I.attachmentBase g).S.card ≤ H)
    {p₀ : StageType.{u} α n} {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀}
    (hQ : Q.ClassCalibrated hte) (hpair : ∀ y, Q.CorrectAt I.left.label y (d.label y))
    (hB : 2 * (I.attachment g).card ≤ B) (j : ℕ) (hj : j + 1 ≤ m + 2) :
    I.HasExtendingLabelLevel g H B hd Q j :=
  (lvLevel_good hH hcard hQ hB j hj).hasExtendingLabel
    (attachAdmits_compressedLabel hd hpair hQ (j + 1))

/-- **Every level with its copies has a lawful labelling extending the labels of the attachment**,
under the hypotheses of `Seed.hasExtendingLabelLevel`. -/
theorem hasExtendingLabelLevel_rep (hH : 0 < H) (hcard : (I.attachmentBase g).S.card ≤ H)
    {p₀ : StageType.{u} α n} {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀}
    (hQ : Q.ClassCalibrated hte) (hpair : ∀ y, Q.CorrectAt I.left.label y (d.label y))
    (hB : 2 * (I.attachment g).card ≤ B) (j : ℕ) (hj : j + 1 ≤ m + 2) :
    (lvLevel_good (B := B) (hd := hd) hH hcard hQ hB j hj).HasExtendingLabelRep :=
  (lvLevel_good hH hcard hQ hB j hj).hasExtendingLabelRep
    (attachAdmits_compressedLabel hd hpair hQ (j + 1))

/-! ### The ladder base under the extending labelling, and the bottom state -/

/-- **With some label other than `⊥`, the extending labelling reads the ladder base as the
expansion of the first level at the compressed labelling** (the ladder recovery,
`Seed.lvLevel_σ_embed`). -/
theorem lvLevel_extLabel_embed (hcard : (I.attachmentBase g).S.card ≤ H)
    (hpos : ∃ c, (I.attachmentType g).label c ≠ ⊥) (j : ℕ) (t : Fin (I.lvBase g H).card) :
    (I.lvLevel g H B hd Q j).extLabel ((I.lvLevel g H B hd Q j).embed t) =
      blockExpand (I.attachLabels g) (I.lvBaseSec g H (I.compressedLabel g) t) := by
  obtain ⟨c, hc⟩ := hpos
  rw [ALvl.extLabel, lvLevel_σ_embed hcard j _ (isLawful_compressedLabel.isLawfulBelow _)
    ((I.attachmentBase g).isSelfVisible_one_of_isLawful isLawful_compressedLabel)
    ⟨c, fun h ↦ hc ((blockCompress_eq_bot_iff (label_mem_attachLabels c) _).mp h)⟩]

/-- With every label `⊥`, the compressed labelling is the bottom state. -/
theorem compressedLabel_eq_bot (h : ∀ c, (I.attachmentType g).label c = ⊥) :
    I.compressedLabel g = fun _ ↦ ⊥ :=
  funext fun c ↦ (blockCompress_eq_bot_iff (label_mem_attachLabels c) _).mpr (h c)

/-- With every label `⊥`, the labels occupy no block. -/
theorem blockCount_attachLabels_eq_zero (h : ∀ c, (I.attachmentType g).label c = ⊥) :
    blockCount (I.attachLabels g) = 0 := by
  rw [blockCount, Finset.card_eq_zero, blockSet, eq_empty_iff_forall_notMem]
  intro μ hμ
  obtain ⟨x, hx, hμx⟩ := mem_biUnion.mp hμ
  obtain ⟨c, -, rfl⟩ := mem_image.mp hx
  rw [h c] at hμx
  exact notMem_empty μ hμx

/-- **The bottom state**: when every label of the attachment is `⊥`, the extending labelling reads
the ladder base of the level at the grade `j + 2` as `⊥` where the first level is `⊥` and as `⊤`
elsewhere: the gap value `ω * B + (j + 3)` (`Seed.lvLevel_σ_embed_bot`) lies in no block of the
labels.  The labelling stays lawful (`Seed.hasExtendingLabelLevel`); only the ladder recovery
fails there. -/
theorem lvLevel_extLabel_embed_bot (h : ∀ c, (I.attachmentType g).label c = ⊥) (j : ℕ)
    (t : Fin (I.lvBase g H).card) :
    (I.lvLevel g H B hd Q (j + 1)).extLabel ((I.lvLevel g H B hd Q (j + 1)).embed t) =
      if I.lvBaseSec g H (fun _ ↦ ⊥) t = ⊥ then ⊥ else ⊤ := by
  rw [ALvl.extLabel, compressedLabel_eq_bot h, lvLevel_σ_embed_bot j t]
  split_ifs
  · rfl
  · rw [gridPoint, blockExpand_coe, expandOrd_of_not]
    rintro ⟨i, hi, -⟩
    rw [blockCount_attachLabels_eq_zero h] at hi
    exact Nat.not_lt_zero _ hi

/-- **The extending labelling at a cell of the context** reads the label of the context there. -/
theorem extLabel_attachCtxCell {j : ℕ} {N : I.ALvl g H j}
    {A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop} (hN : N.Good B A)
    (x : Fin I.left.card) : N.extLabel (N.attEmb (I.attachCtxCell g x)) = I.left.label x := by
  rw [hN.extLabel_attEmb, attachCtxCell_eq, StageType.label_faceCell]

/-- The extending labelling at every level, for the first coatom type given up to equality. -/
theorem hasExtendingLabelLevel_of_eq {t' : StageType.{u} α (m + 1)} (hI : I.left = t')
    {p₀ : StageType.{u} α n} {hte : restrictFace (g.trans Fin.castSuccEmb) t' = some p₀}
    {d : StageType.{u} α (n + 1)}
    (hdA : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    {Q : GrowthRequests t' d.toScheme} (hpair : ∀ y, Q.CorrectAt t'.label y (d.label y))
    (hQ : Q.ClassCalibrated hte) (hH : 0 < H) (hcard : (I.attachmentBase g).S.card ≤ H)
    (hB : 2 * (I.attachment g).card ≤ B) :
    ∀ j, j + 1 ≤ m + 2 → I.HasExtendingLabelLevel g H B hdA (hI ▸ Q) j ∧
      ∀ x : Fin I.left.card,
        (I.lvLevel g H B hdA (hI ▸ Q) j).extLabel
          ((I.lvLevel g H B hdA (hI ▸ Q) j).attEmb (I.attachCtxCell g x)) = I.left.label x := by
  subst hI
  exact fun j hj ↦ ⟨hasExtendingLabelLevel hH hcard hQ hpair hB j hj,
    extLabel_attachCtxCell (lvLevel_good hH hcard hQ hB j hj)⟩

end Seed

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.LevelCarrierContract
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.LevelCarrier
-- import VaughtConjecture.MainTheorem.SeedLevelTopFacts
-- import VaughtConjecture.MainTheorem.GrowthStableLadder
-- import VaughtConjecture.MainTheorem.LevelExtendingLabel

/-!
# The carrier contract at the seed position from the replicated top level

Roadmap, Layer 3 ((R3) and (R4), the growth carrier of the levels re-rendered per grade).

**The contract** (`StageType.hasLadderGrowthCarriersStableAtSeed_levels`): the carrier contract
`StageType.HasLadderGrowthCarriersStableAtSeed` holds, with no hypotheses.  Not yet reviewed.

**The premises**, exactly the binders of the contract: a limit stage (`hα : Order.IsSuccLimit α`);
a legal context `t'` on `m + 1` points (`ht'`) with its first coatom `p'`
(`hp' : restrictFace Fin.castSuccEmb t' = some p'`); a root `g : Fin n ↪ Fin m` with root face `p`
(`hte : restrictFace (g.trans Fin.castSuccEmb) t' = some p`) and `0 < n` (`hn`); a legal one-point
coface `d` of `p` (`hd : d ∈ p.cofaces`); and requests `Q` with the labels pair correct (`hpair`),
calibrated on the class (`hQ`) and with the relative lift on the class (`hrel`).  The seed is that
of `StageType.exists_growthSeed_of_isSuccLimit` (first coatom type `t'`, donor the face of the
amalgam along the root and the new point).  The threshold satisfies `2 ≤ Q.threshold` by the arity
(`n + 1 ≤` threshold, `ClassCalibrated.arity`, with `0 < n`) and `Q.threshold ≤ m + 1` by the grade
of the cap in the context (`StageType.GrowthRequests.threshold_le`, from `grade_le_card`), not by
the arity.

**The seed-fixed parameters**: one parameter set at each seed, the height `Seed.seedHeightLevel`
(`#(I.attachmentBase g) + 1`; only `#attachment ≤ H` is asked, never `#amalgam ≤ H`) and the block
bound `B = Seed.seedBlockBound' I g` (`max (2 · #cells + 1) Seed.seedGridBound`).  This one `B`
is used throughout: the level `I.lvLevel g (I.seedHeightLevel g) (I.seedBlockBound' g) hdA Q m`,
its bountifulness, its mixed lifts and twins, its legality, its labelling and its completion.  Every
use of `B` is a lower bound.  The strict bound `2 · #cells < B` is
`Seed.two_mul_card_lt_seedBlockBound'`, discharged in `Seed.lvRep_isBountiful_seedChoice'` (the
twins of the lifts from the mixed faces, `Seed.lvLevel_twinGen`); the other uses take
`Seed.two_mul_card_le_seedBlockBound'`.

**The route.**
* *Per-level re-rendering* (`Seed.lvLevel`, `Seed.ALvl.next`): the level at the grade `j + 1`
  renders every state through its own orbit code at `j + 1` and the upper decoder
  (`Label.upperDecoderAt`); no state is asked to be a member of a lower catalogue.
* *Per-grade catalogues with recoding* (`Seed.lvCat`): the states in the code grid, canonical for
  the orbit code at the grade and admitted there; the catalogues of different grades are separate.
* *Plain-grid heights*: the rows of the new cells are the sections and the agreement heights in the
  grid `grid (j + 1) B` (`Seed.ALvl.Φ`).
* *Owner-capped repair and restoration*: the state step (`Seed.exists_stateStep_admitted`,
  `Seed.exists_stateStep_level`, with no relation between the grade and the threshold) gives the
  short lifts; `CellScheme.Rows.hasOwnerCappedLifts_of_rows_short` and
  `CellScheme.Rows.cappedLift_of_ownerCappedLift` give the context lift at every grade
  (`Seed.lvLevel_cappedLift`), and the donor lift is `Seed.lvLevel_cappedLift_donor`.
* *Mirror copies* at the mixed faces (`Seed.ALvl.Good.rep`): the lifts from a mixed face
  (`Seed.cappedLift_mirror_mixed_face`, through `Seed.lvLevel_ladderReading`,
  `Seed.lvLevel_shadowAgree`, `Seed.lvLevel_twinGen`), and bountifulness
  (`Seed.lvRep_isBountiful_seedChoice'`).
* *Legality below the full grade* (`Seed.lvRep_isLegalBelowFullGrade_seedChoice'`): coded, complete
  below the full grade, of grades below `m + 2` (`Seed.ALvl.Good.rep_grade_lt`).
* *The labelling* (`Seed.hasExtendingLabelLevel_rep`): lawful, extending the labels of the
  attachment.
* *Completion by `StageType.addApex`* and *recognition transport* (`Seed.exists_lvRepCarrier`,
  `Seed.lvRepCompletion_ladderController`): the completion has `t'` and `d` as literal faces, and
  every cell of full scope at the threshold is a ladder controller.

**The bottom state.**  At the bottom state the levels above the first read the ladder base as gap
values (`Seed.lvLevel_σ_embed_bot`).  Its cell stores `⊥` on the context and donor cells, so its
admission, cap and positive-value clauses hold at once, and its rung clause reads those gap values
through the table `F` taken from its row; the lift at the cap `⊥` is separate
(`Seed.ALvl.Good.hasOwnerCappedLifts_next_bot`).

**Scope.**  The construction and its facts concern the replicated level at the top grade `m + 1`,
not the levels at lower grades at unrestricted source grades.

**Consequences** (compiled implications): (R3) and (R4) through
`StageType.HasLadderGrowthCarriersStableAtSeed.hasLadderGrowthCarriersStable`, and the thin `ℵ₁`
spectrum from (R2) by `MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_stableAtSeed`.

## References

The completion of [Kni26, Definition 4.3.14]; the growth construction is that of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open scoped Ordinal

namespace StageType

/-- **The carrier contract at the seed position** (`StageType.HasLadderGrowthCarriersStableAtSeed`):
at the seed of `StageType.exists_growthSeed_of_isSuccLimit` and the seed-fixed choice
`Seed.seedHeightLevel`, `Seed.seedBlockBound'`, the completion of the replicated level at the grade
`m + 1` (legal below the full grade, `Seed.lvRep_isLegalBelowFullGrade_seedChoice'`; with the
lawful labelling extending the actual labels of the attachment, `Seed.hasExtendingLabelLevel_rep`)
is a ladder growth carrier whose cells of full scope at the threshold are ladder controllers
(`Seed.exists_lvRepCarrier`).  Every premise is a binder of the contract. -/
theorem hasLadderGrowthCarriersStableAtSeed_levels : HasLadderGrowthCarriersStableAtSeed.{u} := by
  intro α n m t' g p' hα ht' hp' p hte d hd hn Q hpair hQ hrel
  obtain ⟨I, rfl, hdA⟩ :=
    exists_growthSeed_of_isSuccLimit hα ht' hp' ((restrictFace_trans t' _ g hp').trans hte) hd
  have hL := Seed.lvRep_isLegalBelowFullGrade_seedChoice' hte hd hn hdA hpair hQ hrel
  obtain ⟨q, hq, hqe⟩ := Seed.hasExtendingLabelLevel_rep (hd := hdA)
    (Seed.seedHeightLevel_pos I g) (Seed.card_attachmentBase_le_seedHeightLevel I g) hQ hpair
    (Seed.two_mul_card_le_seedBlockBound' I g) m (by omega)
  have hN2 : 2 ≤ Q.threshold := by have := hQ.arity; omega
  exact Seed.exists_lvRepCarrier hα.isSuccPrelimit (Seed.seedHeightLevel_pos I g)
    (Seed.card_attachmentBase_le_seedHeightLevel I g) hQ (Seed.two_mul_card_le_seedBlockBound' I g)
    hN2 _ hL hq hqe

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryFullCap
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecovery

/-!
# Stable recovery schemes with a full-scope cap

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), and Layer 3,
3.3 (the private cap and the decoder of (R4)); semantic contract, item 8.

(R4) (`StableCappedReceiving`) follows from stable recovery schemes for the graded cap calibration
at every `ξ < ω₁` (`StableCappedReceiving.of_hasStableRecoverySchemes_gradedCap`), a finite
statement that is open.  The calibration (`StageType.GradedCapCalibration`) asks for a cell `b` of
`T⁺` (the **cap**) of grade `N > k`, labelled at least `λ_ξ + N`, with `γ < λ_ξ + N`, and for
**reference cells** of `T⁺` of grade at most `N` in the blocks of the ordinal labels of the coface
`D`; it puts no condition on the scope of the cap.  A cap has **full scope** when its scope is the
set of all points of `T⁺`.  This file shows that at a legal `T⁺` the cap can be taken of full
scope, that a full-scope cap leaves one graded face for the reading, and that the open statement
follows from a new named statement about legal extensions (one implication, compiled).  Each item
below is compiled in this repository (theorem named), unless marked otherwise.

**The cap can be taken of full scope** (`StageType.GradedCapCalibration.exists_univ_cap`).  For a
legal `T⁺`, `(univ, N)` is a graded face (a pair of a face and a grade between `1` and its number
of points); completeness (every graded face is the graded index of a cell) gives a cell there, and
availability (the third law of a lawful labelling) gives one labelled at least the cap.  It is a
cap of the same grade, with the same reference cells (`StageType.IsGradedCap`, the clauses of the
calibration at one cell).

**One graded face of grade `N`** (`Scheme.setOf_gradedFaces_univCap_eq_singleton`).  In a well
formed scheme `E` on the points of `T⁺` and a new point, for a full-scope cap of grade `N` and a
cell `e` of grade at most `N` whose scope contains the new point, `(univ, N)` is the only graded
face of grade `N` containing the cap and `e` (a face containing the first `m` points and the new
point is the ground set, `Scheme.eq_univ_of_map_castSuccEmb_subset`).  So for a full-scope cap the
informal remark of `VaughtConjecture.Continuation.StableRecovery` (the reading through the cap is
not confined to one graded index, and constrains every graded face of grade `N` containing the cap,
a reference cell and a new cell) ranges over the single graded face `(univ, N)`; that the reading
forces labels there stays argued, not formalized.

**A stable recovery scheme from the cells at `(univ, N)`**
(`StageType.IsStableRecoveryScheme.of_readsThroughCap_univ`).  This is
`StageType.IsStableRecoveryScheme.of_readsThroughCap` with the reading cell taken at the graded
face `(univ, N)`: completeness of the scheme of the coface gives such a cell, every new cell lies
below it since its grade is at most `k + 1 ≤ N`, and the cap lies below it whatever its scope.  The
remaining hypothesis: every cell at `(univ, N)` reads every new cell of `D` through the cap
(`StageType.ReadsThroughCap`).  This theorem does not use the scope of the cap; the full scope
enters through the uniqueness of the graded face above.

**The coface from legality** (`StageType.exists_mem_cofaces_reduce_of_isLegal`,
`StageType.IsStableRecoveryScheme.of_isLegal`).  A legal scheme `E` whose face along the first `m`
points is the scheme of `T⁺` carries a coface of `T⁺↓λ_ξ`: the labels of `T⁺` extend to a lawful
section of `E` (bountifulness at the cap `⊥`).  This is the first clause of
`StageType.IsStableRecoveryScheme`.

**Cap-reading extensions** (`StageType.HasCapReadingExtensions`, a new named statement, open). Every
legal `T⁺` with a full-scope cap `b` satisfying the clauses of the calibration, and every embedding
`f`, coface `D` and `γ` as in `StageType.HasStableRecoverySchemes`, has a **cap-reading extension**
(`StageType.IsCapReadingExtension`): a legal scheme `E` with face `T⁺` along the first points and
face `D` along `f` followed by the new point, in which every cell at `(univ, N)` reads every new
cell of `D` through the cap.  A cap-reading extension for a graded cap is a stable recovery scheme
(`StageType.IsCapReadingExtension.isStableRecoveryScheme`), so the new statement implies stable
recovery schemes for the graded cap calibration
(`StageType.HasCapReadingExtensions.hasStableRecoverySchemes`).  Reading through a cap depends on
the cap only through its grade, away from the formal top (`StageType.ReadsThroughCap.of_grade_eq`).
No implication from or to the coatom extension property with apex
(`StageType.HasApexCoatomExtensions`: two legal cofaces of one stage type are two faces of one legal
stage type on one more point, with a cell of full scope and full grade carrying its largest label;
still to be proved) is compiled or stated.

Tests of these statements at the twin donors and at the interior cap are in
`VaughtConjecture.Continuation.StableRecoveryFullCapExamples`.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label StageType

/-! ### The graded face of a full-scope cap -/

namespace Scheme

variable {m : ℕ}

/-- **The only graded face of a full-scope cap**.  Let `E` be a well formed scheme on `m + 1`
points, `b` a cell of its face along the first `m` points with scope all of them (a full-scope cap)
and grade `N`, and `e` a cell of `E` of grade at most `N` whose scope contains the new point
`Fin.last m`.  Then the graded faces of `E` of grade `N` below which both the cap and `e` lie are
exactly `(univ, N)`.  A reference cell of `T⁺` lies on the first `m` points, so adding it changes
nothing.  So for a full-scope cap the graded faces over which the informal remark of
`VaughtConjecture.Continuation.StableRecovery` ranges reduce to `(univ, N)`.  This is a statement
about faces only: the claim of that remark that the reading forces the labels of the new cells below
those faces stays argued, not formalized. -/
theorem setOf_gradedFaces_univCap_eq_singleton {E : Scheme.{u} (m + 1)} (hE : E.IsWellFormed)
    {b : Fin (E.comap Fin.castSuccEmb).card}
    (hbu : (E.comap Fin.castSuccEmb).toCellScheme.scope b = univ) {e : Fin E.card}
    (he : Fin.last m ∈ E.toCellScheme.scope e)
    (heb : E.toCellScheme.grade e ≤ E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b)) :
    {X | X ∈ E.toCellScheme.gradedFaces ∧
        X.2 = E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b) ∧
        E.cellMap Fin.castSuccEmb b ∈ E.toCellScheme.below X ∧ e ∈ E.toCellScheme.below X} =
      {((univ : Finset (Fin (m + 1))), E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b))} := by
  have hscope : E.toCellScheme.scope (E.cellMap Fin.castSuccEmb b) =
      univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) := by
    rw [← map_comap_scope, hbu]
  ext ⟨F, j⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨-, rfl, hbX, heX⟩
    refine ⟨eq_univ_of_map_castSuccEmb_subset ?_ (heX.1 he), rfl⟩
    rw [← hscope]
    exact hbX.1
  · rintro ⟨rfl, rfl⟩
    have hgf := hE.isWellFormed.gradedIndex_mem (E.cellMap Fin.castSuccEmb b)
    refine ⟨⟨hE.univ_mem_faces, hgf.2.1, ?_⟩, rfl, ⟨subset_univ _, le_rfl⟩,
      ⟨subset_univ _, heb⟩⟩
    exact (hE.isWellFormed.grade_le_card _).trans (card_le_card (subset_univ _))

end Scheme

namespace StageType

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-! ### A full-scope cap for the graded cap calibration -/

variable (ξ) in
/-- A **graded cap** of `T⁺` for `D` and `γ`: the clauses of `StageType.GradedCapCalibration` at
one cell `b` of `T⁺`.  The cell `b` has grade `N > k` and is labelled at least `λ_ξ + N`, with
`γ < λ_ξ + N`; every ordinal label of `D` is `μ + n` with `μ` zero or a limit and `n < N`, and
`T⁺` has a reference cell of grade at most `N` labelled `μ + i` with `i < N`. -/
def IsGradedCap (Tp : StageType.{u} (blockStage (ξ + 1)) m)
    (D : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (γ : Ordinal.{u}) (b : Fin Tp.card) : Prop :=
  ((blockStage ξ + Tp.toCellScheme.grade b : Ordinal.{u}) : Label.{u}) ≤ Tp.label b ∧
    k < Tp.toCellScheme.grade b ∧ γ < blockStage ξ + Tp.toCellScheme.grade b ∧
    ∀ (j : Fin D.card) (o : Ordinal.{u}), D.label j = o →
      ∃ (μ : Ordinal.{u}) (n i : ℕ) (a : Fin Tp.card), Order.IsSuccPrelimit μ ∧ o = μ + n ∧
        n < Tp.toCellScheme.grade b ∧ i < Tp.toCellScheme.grade b ∧
        Tp.toCellScheme.grade a ≤ Tp.toCellScheme.grade b ∧
        Tp.label a = ((μ + i : Ordinal.{u}) : Label.{u})

/-- The graded cap calibration is the existence of a graded cap. -/
theorem gradedCapCalibration_iff {Tp : StageType.{u} (blockStage (ξ + 1)) m} {f : Fin k ↪ Fin m}
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}} :
    GradedCapCalibration ξ Tp f D γ ↔ ∃ b, IsGradedCap ξ Tp D γ b :=
  Iff.rfl

/-- **A graded cap can be taken of full scope, with the same grade.**  For a legal `T⁺` and a graded
cap `b` of grade `N`, the pair `(univ, N)` is a graded face (`1 ≤ N ≤ m`, since `k < N` and
`StageType.grade_le`), completeness gives a cell `s` there, and availability of the labels of `T⁺`
(the scope of `b` lies in that of `s` and the grades agree) gives a cell `u` at `(univ, N)`
labelled at least `b`.  So `u` is a graded cap of full scope, of grade `N`, with the same reference
cells. -/
theorem IsGradedCap.exists_univ_cap {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}} {b : Fin Tp.card}
    (hT : Tp.IsLegal) (h : IsGradedCap ξ Tp D γ b) :
    ∃ u, Tp.toCellScheme.scope u = univ ∧ Tp.toCellScheme.grade u = Tp.toCellScheme.grade b ∧
      Tp.label b ≤ Tp.label u ∧ IsGradedCap ξ Tp D γ u := by
  obtain ⟨hb, hk, hγ, href⟩ := h
  obtain ⟨s, hs⟩ := hT.isComplete ((univ : Finset (Fin m)), Tp.toCellScheme.grade b)
    ⟨Tp.univ_mem_faces, show 0 < Tp.toCellScheme.grade b by omega, by
      rw [card_univ, Fintype.card_fin]
      exact Tp.grade_le b⟩
  obtain ⟨u, hu, hbu⟩ := Tp.isLawful.availability b s
    (by rw [show Tp.toCellScheme.scope s = univ from congrArg Prod.fst hs]; exact subset_univ _)
    (congrArg Prod.snd hs).symm
  have hus : Tp.toCellScheme.gradedIndex u = ((univ : Finset (Fin m)), Tp.toCellScheme.grade b) :=
    hu.trans hs
  have hg : Tp.toCellScheme.grade u = Tp.toCellScheme.grade b := congrArg Prod.snd hus
  refine ⟨u, congrArg Prod.fst hus, hg, hbu, ?_⟩
  rw [IsGradedCap, hg]
  exact ⟨hb.trans hbu, hk, hγ, href⟩

/-- **The cap of the graded cap calibration can be taken of full scope**: for a legal `T⁺`, the
calibration holds with a cap whose scope is all points of `T⁺`
(`StageType.IsGradedCap.exists_univ_cap`, at any cap of the calibration). -/
theorem GradedCapCalibration.exists_univ_cap {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    (hT : Tp.IsLegal) (h : GradedCapCalibration ξ Tp f D γ) :
    ∃ b, Tp.toCellScheme.scope b = univ ∧ IsGradedCap ξ Tp D γ b := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨u, hu, -, -, hcap⟩ := IsGradedCap.exists_univ_cap hT hb
  exact ⟨u, hu, hcap⟩

/-! ### The coface from legality -/

/-- **A legal extension carries a coface of `T⁺↓λ_ξ`**: if `E` is a legal scheme on `m + 1` points
whose first `m` points span a face with the scheme of `T⁺`, then some coface of `T⁺↓λ_ξ` lies on
`E`.  The labels of `T⁺↓λ_ξ` extend from the face to a lawful section of `E`
(`StageType.exists_isLawful_extend_label`, bountifulness at the cap `⊥`), read at `λ_ξ`. -/
theorem exists_mem_cofaces_reduce_of_isLegal {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {E : Scheme.{u} (m + 1)} (hE : E.IsLegal)
    (hc : univ.map Fin.castSuccEmb ∈ E.toCellScheme.faces)
    (hT : E.comap Fin.castSuccEmb = Tp.toScheme) :
    ∃ q ∈ (Tp.reduce (isSuccPrelimit_blockStage ξ)).cofaces, q.toScheme = E := by
  obtain ⟨ρ, hρ, hext⟩ :=
    exists_isLawful_extend_label (p := Tp.reduce (isSuccPrelimit_blockStage ξ)) hE hc hT
  exact ⟨ofIsLawful (isSuccPrelimit_blockStage ξ) E hE.isWellFormed hE.isCoded ρ hρ,
    ⟨hE, restrictFace_ofIsLawful _ hc hT hext⟩, rfl⟩

/-- **A stable recovery scheme from a legal extension and recovery**: the first clause of
`StageType.IsStableRecoveryScheme` (a coface of `T⁺↓λ_ξ` on `E`) holds for every legal `E` whose
face along the first `m` points has the scheme of `T⁺`
(`StageType.exists_mem_cofaces_reduce_of_isLegal`), so only the recovery clause remains.  It has
no caller in the library yet: the cap-reading route uses
`StageType.exists_mem_cofaces_reduce_of_isLegal` directly. -/
theorem IsStableRecoveryScheme.of_isLegal {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    {E : Scheme.{u} (m + 1)} (hE : E.IsLegal)
    (hc : univ.map Fin.castSuccEmb ∈ E.toCellScheme.faces)
    (hT : E.comap Fin.castSuccEmb = Tp.toScheme)
    (hrec : ∀ Q' : StageType.{u} (blockStage (ξ + 1)) (m + 1), Q'.toScheme = E →
      restrictFace Fin.castSuccEmb Q' = some Tp →
        ∃ Q, restrictFace (extendByLast f) Q' = some Q ∧ Q.toScheme = D.toScheme ∧
          ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
            (D.label j ≠ ⊤ → Q.label i = D.label j) ∧
              (D.label j = ⊤ → (γ : Label.{u}) < Q.label i)) :
    Tp.IsStableRecoveryScheme f D γ E :=
  ⟨exists_mem_cofaces_reduce_of_isLegal hE hc hT, hrec⟩

/-! ### Reading at the full-scope graded face -/

/-- **A stable recovery scheme from the cells at `(univ, N)`**: the theorem
`StageType.IsStableRecoveryScheme.of_readsThroughCap` with the reading cell taken at the graded
face `(univ, N)`, `N` the grade of the cap `b`.  Let `E` carry a coface of `T⁺↓λ_ξ` and have the
scheme of `D` as its face along `f` followed by the new point; let the cap be labelled at least
`λ_ξ + N`, with `k < N` and `γ < λ_ξ + N`.  If every cell of `E` at `(univ, N)` reads every new
cell of `D` through the cap (`StageType.ReadsThroughCap`), then `E` is a stable recovery scheme.
Completeness of `E` (the scheme of a legal coface) gives a cell at `(univ, N)`; the cap lies below
it, and so does every new cell, whose grade is at most `k + 1 ≤ N`.  The scope of the cap is not
used here: for a full-scope cap, `(univ, N)` is the only graded face of grade `N` containing the
cap and a new cell (`Scheme.setOf_gradedFaces_univCap_eq_singleton`), and every graded cap can be
taken of full scope (`StageType.GradedCapCalibration.exists_univ_cap`). -/
theorem IsStableRecoveryScheme.of_readsThroughCap_univ
    {Tp : StageType.{u} (blockStage (ξ + 1)) m} {f : Fin k ↪ Fin m}
    {P : StageType.{u} (blockStage (ξ + 1)) k} (hP : restrictFace f Tp = some P)
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} (hD : D ∈ P.cofaces) {γ : Ordinal.{u}}
    {E : Scheme.{u} (m + 1)}
    (hq : ∃ q ∈ (Tp.reduce (isSuccPrelimit_blockStage ξ)).cofaces, q.toScheme = E)
    (hf : univ.map (extendByLast f) ∈ E.toCellScheme.faces)
    (hED : E.comap (extendByLast f) = D.toScheme) {b : Fin (E.comap Fin.castSuccEmb).card}
    {b₀ : Fin Tp.card} (hbb₀ : (b : ℕ) = b₀)
    (hb : ((blockStage ξ + E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b) : Ordinal.{u}) :
      Label.{u}) ≤ Tp.label b₀)
    (hk : k < E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b))
    (hγ : γ < blockStage ξ + E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b))
    (hread : ∀ u, E.toCellScheme.gradedIndex u =
        ((univ : Finset (Fin (m + 1))), E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b)) →
      ∀ (i : Fin (E.comap (extendByLast f)).card) (j : Fin D.card), (i : ℕ) = j →
        Fin.last k ∈ D.toCellScheme.scope j →
          Tp.ReadsThroughCap E b u (E.cellMap (extendByLast f) i) (D.label j)) :
    Tp.IsStableRecoveryScheme f D γ E := by
  obtain ⟨q, ⟨hql, -⟩, hqE⟩ := id hq
  have hE : E.IsLegal := hqE ▸ hql
  set N := E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b) with hN
  -- a cell `s` at the full-scope graded face of grade `N`
  obtain ⟨s, hs⟩ := hE.isComplete ((univ : Finset (Fin (m + 1))), N)
    ⟨hE.isWellFormed.univ_mem_faces, show 0 < N by omega,
      (hE.isWellFormed.isWellFormed.grade_le_card _).trans (card_le_card (subset_univ _))⟩
  have hbelow (d : Fin E.card) (hd : E.toCellScheme.grade d ≤ N) :
      d ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex s) := by
    rw [CellScheme.mem_below, hs]
    exact Prod.mk_le_mk.mpr ⟨subset_univ _, hd⟩
  have hwf := hE.isWellFormed.comap (extendByLast f) hf
  refine of_readsThroughCap hP hD hq hf hED hbb₀ hb hγ (hbelow _ le_rfl)
    (congrArg Prod.snd hs) fun i j hij hj ↦ ⟨hbelow _ ?_, fun u hu ↦ hread u (hu.trans hs) i j
      hij hj⟩
  -- a new cell has grade at most `k + 1 ≤ N`: its grade is that of a cell of the face along `f`
  -- followed by the new point
  change (E.comap (extendByLast f)).toCellScheme.grade i ≤ N
  have := (hwf.isWellFormed.grade_le_card i).trans
    ((card_le_univ _).trans_eq (Fintype.card_fin (k + 1)))
  omega

/-! ### Cap-reading extensions -/

/-- **Reading through a cap depends on the cap only through its grade**, away from the formal top:
if the row of `u` reads `e` through the cap `b` as a cell labelled `ℓ ≠ ⊤`, then it reads `e`
through every cap `b'` of the same grade, provided `b` lies below the graded index of `u`.  Only
the clause at the formal top of `StageType.ReadsThroughCap` mentions the row of `u` at the cap. -/
theorem ReadsThroughCap.of_grade_eq {α : Ordinal.{u}} {Tp : StageType.{u} α m}
    {E : Scheme.{u} (m + 1)} {b b' : Fin (E.comap Fin.castSuccEmb).card} {u e : Fin E.card}
    {ℓ : Label.{u}} (h : Tp.ReadsThroughCap E b u e ℓ) (hℓ : ℓ ≠ ⊤)
    (hg : E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b') =
      E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b))
    (hb : E.cellMap Fin.castSuccEmb b ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u)) :
    Tp.ReadsThroughCap E b' u e ℓ := by
  intro he _
  obtain ⟨hbot, -, hord⟩ := h he hb
  refine ⟨hbot, fun h ↦ absurd h hℓ, fun μ n hμ hℓ' ↦ ?_⟩
  rw [hg]
  exact hord μ n hμ hℓ'

/-- A **cap-reading extension** of `T⁺` along `f` for `D` and a cell `b` of `T⁺` of grade `N`: a
legal scheme `E` on `m + 1` points such that

* the first `m` points span a face of `E`, with the scheme of `T⁺`;
* `f` followed by the new point spans a face of `E`, with the scheme of `D`; and
* every cell of `E` at the graded face `(univ, N)` reads every new cell of `D` (a cell whose scope
  contains the new point) through the cap (`StageType.ReadsThroughCap`, with the cell of the face
  of `E` at the position of `b` as the cap). -/
def IsCapReadingExtension {α : Ordinal.{u}} (Tp : StageType.{u} α m) (f : Fin k ↪ Fin m)
    (D : StageType.{u} α (k + 1)) (b : Fin Tp.card) (E : Scheme.{u} (m + 1)) : Prop :=
  E.IsLegal ∧ univ.map Fin.castSuccEmb ∈ E.toCellScheme.faces ∧
    E.comap Fin.castSuccEmb = Tp.toScheme ∧ univ.map (extendByLast f) ∈ E.toCellScheme.faces ∧
    E.comap (extendByLast f) = D.toScheme ∧
    ∃ b' : Fin (E.comap Fin.castSuccEmb).card, (b' : ℕ) = b ∧
      ∀ u, E.toCellScheme.gradedIndex u =
          ((univ : Finset (Fin (m + 1))), Tp.toCellScheme.grade b) →
        ∀ (i : Fin (E.comap (extendByLast f)).card) (j : Fin D.card), (i : ℕ) = j →
          Fin.last k ∈ D.toCellScheme.scope j →
            Tp.ReadsThroughCap E b' u (E.cellMap (extendByLast f) i) (D.label j)

/-- **A cap-reading extension for a graded cap is a stable recovery scheme**: it carries a coface
of `T⁺↓λ_ξ` (`StageType.exists_mem_cofaces_reduce_of_isLegal`), and its cells at `(univ, N)` read
the new cells of `D` through the cap
(`StageType.IsStableRecoveryScheme.of_readsThroughCap_univ`).  The scope of `b` is not used. -/
theorem IsCapReadingExtension.isStableRecoveryScheme {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {P : StageType.{u} (blockStage (ξ + 1)) k}
    (hP : restrictFace f Tp = some P) {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)}
    (hD : D ∈ P.cofaces) {γ : Ordinal.{u}} {b : Fin Tp.card} (hcap : IsGradedCap ξ Tp D γ b)
    {E : Scheme.{u} (m + 1)} (h : IsCapReadingExtension Tp f D b E) :
    Tp.IsStableRecoveryScheme f D γ E := by
  obtain ⟨hE, hc, hcT, hf, hED, b', hb'b, hread⟩ := h
  obtain ⟨hb, hkb, hγb, -⟩ := hcap
  -- the grade of the cap in `E` is its grade in `T⁺`
  have hg : E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b') = Tp.toCellScheme.grade b :=
    Scheme.grade_congr hcT hb'b
  refine IsStableRecoveryScheme.of_readsThroughCap_univ hP hD
    (exists_mem_cofaces_reduce_of_isLegal hE hc hcT) hf hED hb'b ?_ ?_ ?_ ?_
  · rw [hg]
    exact hb
  · rw [hg]
    exact hkb
  · rw [hg]
    exact hγb
  · rw [hg]
    exact hread

variable (ξ) in
/-- **Cap-reading extensions at `ξ`** (a new named statement; open): for every legal stage type
`T⁺` at `λ_{ξ+1}` on `m` points, every embedding `f` of `k > 0` points with face `P`, every coface
`D` of `P`, every `γ < λ_{ξ+1}` and every graded cap `b` of `T⁺` for `D` and `γ`
(`StageType.IsGradedCap`) of full scope, there is a cap-reading extension of `T⁺` along `f` for
`D` and `b` (`StageType.IsCapReadingExtension`).

It is a finite statement about stage types and schemes, with no realization.  It implies stable
recovery schemes for the graded cap calibration
(`StageType.HasCapReadingExtensions.hasStableRecoverySchemes`).  Its legality and face clauses hold
for every stable recovery scheme (argued, not formalized); its reading clause, a condition on the
rows of `E` at `(univ, N)`, replaces the recovery clause over every stage type on `E`: sufficient
(`StageType.IsStableRecoveryScheme.of_readsThroughCap_univ`), not known to be necessary, and asked
for every full-scope graded cap: a strengthening at the level of rows, not a reformulation.  It is
not proved, and no implication from or to the coatom
extension property with apex (`StageType.HasApexCoatomExtensions`, still to be proved) is compiled.
-/
def HasCapReadingExtensions : Prop :=
  ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
    (P : StageType.{u} (blockStage (ξ + 1)) k), Tp.IsLegal → 0 < k →
    restrictFace f Tp = some P → ∀ D ∈ P.cofaces, ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) →
      ∀ b : Fin Tp.card, Tp.toCellScheme.scope b = univ → IsGradedCap ξ Tp D γ b →
        ∃ E : Scheme.{u} (m + 1), IsCapReadingExtension Tp f D b E

/-- **Cap-reading extensions give stable recovery schemes for the graded cap calibration.**  Given
the calibration, take a full-scope graded cap (`StageType.GradedCapCalibration.exists_univ_cap`)
and a cap-reading extension for it, a stable recovery scheme
(`StageType.IsCapReadingExtension.isStableRecoveryScheme`).  Both statements are open; this is the
implication between them only. -/
theorem HasCapReadingExtensions.hasStableRecoverySchemes (h : HasCapReadingExtensions ξ) :
    HasStableRecoverySchemes ξ (GradedCapCalibration ξ) := by
  intro m k Tp f P hT hk hP D hD γ hγ hC
  obtain ⟨b, hbu, hcap⟩ := hC.exists_univ_cap hT
  obtain ⟨E, hE⟩ := h Tp f P hT hk hP D hD γ hγ b hbu hcap
  exact ⟨E, hE.isStableRecoveryScheme hP hD hcap⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryCapRow
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryFullCap
-- import VaughtConjecture.Extension.OrbitCode

/-!
# The row of the cap reads every reference cell at its finite part

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), and Layer 3,
3.3 (the private cap and the decoder of (R4)); semantic contract, item 8.

`VaughtConjecture.Continuation.StableRecoveryFullCap` reduces stable recovery schemes for the graded
cap calibration to cap-reading extensions (`StageType.HasCapReadingExtensions`, open): legal
extensions whose cells at the graded face `(univ, N)` read the new cells of the coface `D`
through a full-scope cap of grade `N` (`StageType.ReadsThroughCap`).  The instances compiled so far
designed the context and the reading rows together.  This file removes that design from the
reading clause: the cap's own row is a reading row, at every legal `T⁺`.  Each item below is
compiled in this repository (theorem named), unless marked otherwise.

**The finite part at a reference cell** (`Label.TransformsTo.exists_eq_omega0_mul_add`, in
`VaughtConjecture.Label.Transform`; `StageType.exists_row_eq_omega0_mul_add`, in
`VaughtConjecture.Stage.Basic`).  Let a lawful section `p` have a cell `b` of grade `N`
(the cap) and a cell `a` below it with `p a = μ + i`, `μ` zero or a limit, `i < N` and
`μ + i < p b`.  Then the row of `b` reads `a` at `ω · c + i` for some ordinal `c`: the same finite
part.  Locality at `b` gives a witness `(g, σ)` with `g N ≥ p b`, so `σ` sends the value at `a` to
`μ + i`; commuting with visibility replacement at the threshold `N` excludes `⊥`, `⊤` and every
finite part at least `N`, and fixes the finite part `i`.

**One code per block** (`Label.TransformsTo.eq_of_eq_omega0_mul_add`, in
`VaughtConjecture.Label.Transform`; `StageType.eq_of_row_eq_omega0_mul_add`, in
`VaughtConjecture.Stage.Basic`).  Two such cells of one block `μ` are read in one block
`ω · c`: the shifter sends `ω · c + j` to `μ + j` for every `j ≤ N`, and a strictly larger code
`c'` would send `ω · c'` to `μ` below `σ (ω · c + N) = μ + N`.  So the row of the cap defines a
code of the blocks of its reference cells (`StageType.capBlockCode`), and the **cap code** of a
label (`StageType.capCode`): `⊥` for `⊥`, the cap's value at itself for `⊤`, and
`ω · capBlockCode μ + n` for `μ + n` (`StageType.row_eq_capBlockCode`, `StageType.capCode_coe_add`).

**The cap row reads through the cap** (`StageType.readsThroughCap_of_capRow`).  Let `T⁺` be a
stage type at `λ_{ξ+1}`, `b` a full-scope graded cap of `T⁺` for `D` and `γ`
(`StageType.IsGradedCap`), and `E` a scheme on one more point with face `T⁺` along the first
points.  A cell `u` of `E` above the cap whose row agrees with the cap's row of `T⁺` on the cells
of that face and reads a new cell `e` at the cap code of a label `ℓ` of `D` reads `e` through the
cap as a cell labelled `ℓ`.  The reference cell is the one given by the calibration, read by the
cap row at its finite part; the code of its block is the cap code of `ℓ`.  No context is designed:
the statement holds for every legal `T⁺`, every full-scope graded cap and every scheme `E`.

**Cap-row extensions** (`StageType.IsCapRowExtension`, `StageType.HasCapRowExtensions`, a new
named statement, open).  A cap-row extension is a legal scheme `E` with the faces `T⁺` and `D` in
which every cell at `(univ, N)` agrees with the cap row on the old cells and reads every new cell
of `D` at the cap code of its label.  It is a cap-reading extension
(`StageType.IsCapRowExtension.isCapReadingExtension`), so `StageType.HasCapRowExtensions ξ` implies
`StageType.HasCapReadingExtensions ξ` (`StageType.HasCapRowExtensions.hasCapReadingExtensions`).
It prescribes the whole row at `(univ, N)` on the old cells, so it is stronger than needed: the
reading needs only the reference cells read in the block of their new cells.  Whether the cap row
on the old cells always extends to a lawful row at `(univ, N)` is not known (argued, not
formalized: on the face of `D` the block codes of the cap row need room for the values of the
donor's locality witnesses; the coded copy of the capped labels has that room by construction).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label StageType
open Ordinal hiding univ

/-! ### The row of the cap -/

namespace StageType

variable {α : Ordinal.{u}} {n : ℕ}

open Classical in
/-- The **block code of the cap** for a block `μ`: the block index of the value of the row of the
cap `b` at some cell below `b` labelled `μ + i`, with `i` below the grade of `b` and `μ + i`
below the label of `b`, if there is one, and `0` otherwise.  It does not depend on the cell
(`StageType.row_eq_capBlockCode`). -/
noncomputable def capBlockCode (T : StageType.{u} α n) (b : Fin T.card) (μ : Ordinal.{u}) :
    Ordinal.{u} :=
  if h : ∃ (a : T.toCellScheme.below (T.toCellScheme.gradedIndex b)) (i : ℕ),
      T.label a = ((μ + i : Ordinal.{u}) : Label.{u}) ∧ i < T.toCellScheme.grade b ∧
        ((μ + i : Ordinal.{u}) : Label.{u}) < T.label b
  then blockIndex (T.rows.row b h.choose) else 0

/-- **The cap row reads every reference cell at the cap's block code**: for a cell `a` below the
cap `b` labelled `μ + i` (`μ` zero or a limit), with `i` below the grade of `b` and `μ + i` below
the label of `b`, the row of `b` reads `a` at `ω · capBlockCode μ + i`. -/
theorem row_eq_capBlockCode (T : StageType.{u} α n) {a b : Fin T.card}
    (ha : a ∈ T.toCellScheme.below (T.toCellScheme.gradedIndex b)) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccPrelimit μ) {i : ℕ} (hi : i < T.toCellScheme.grade b)
    (hTa : T.label a = ((μ + i : Ordinal.{u}) : Label.{u}))
    (hab : ((μ + i : Ordinal.{u}) : Label.{u}) < T.label b) :
    T.rows.row b ⟨a, ha⟩ = ((ω * T.capBlockCode b μ + i : Ordinal.{u}) : Label.{u}) := by
  obtain ⟨c, hc⟩ := T.exists_row_eq_omega0_mul_add ha hμ hi hTa hab
  have hex : ∃ (a : T.toCellScheme.below (T.toCellScheme.gradedIndex b)) (i : ℕ),
      T.label a = ((μ + i : Ordinal.{u}) : Label.{u}) ∧ i < T.toCellScheme.grade b ∧
        ((μ + i : Ordinal.{u}) : Label.{u}) < T.label b := ⟨⟨a, ha⟩, i, hTa, hi, hab⟩
  rw [capBlockCode, dite_eq_left hex]
  obtain ⟨i', hTa', hi', ha'b⟩ := hex.choose_spec
  obtain ⟨c', hc'⟩ := T.exists_row_eq_omega0_mul_add hex.choose.2 hμ hi' hTa' ha'b
  rw [hc', blockIndex_omega0_mul_add, hc,
    T.eq_of_row_eq_omega0_mul_add ha hex.choose.2 hμ hi hi' hTa hTa' hab ha'b hc hc']

/-- The **cap code** of a label for the cap `b`: `⊥` at `⊥`; the value of the row of `b` at `b`
itself at the formal top; and at an ordinal `μ + n` (`μ` zero or a limit), `ω · c + n` for the
block code `c = capBlockCode μ` of the cap. -/
noncomputable def capCode (T : StageType.{u} α n) (b : Fin T.card) : Label.{u} → Label.{u} :=
  recBotCoeTop ⊥
    (fun o ↦ ((ω * T.capBlockCode b (ω * (o / ω)) + o % ω : Ordinal.{u}) : Label.{u}))
    (T.rows.row b ⟨b, T.toCellScheme.mem_below_gradedIndex b⟩)

/-- The cap code of `⊥` is `⊥`. -/
@[simp] theorem capCode_bot (T : StageType.{u} α n) (b : Fin T.card) : T.capCode b ⊥ = ⊥ := rfl

/-- The cap code of the formal top is the value of the row of the cap at itself. -/
@[simp] theorem capCode_top (T : StageType.{u} α n) (b : Fin T.card) :
    T.capCode b ⊤ = T.rows.row b ⟨b, T.toCellScheme.mem_below_gradedIndex b⟩ := rfl

/-- The cap code of `μ + n`, for `μ` zero or a limit: `ω · capBlockCode μ + n`. -/
theorem capCode_coe_add (T : StageType.{u} α n) (b : Fin T.card) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccPrelimit μ) (k : ℕ) :
    T.capCode b ((μ + k : Ordinal.{u}) : Label.{u}) =
      ((ω * T.capBlockCode b μ + k : Ordinal.{u}) : Label.{u}) := by
  obtain ⟨c, rfl⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hμ
  -- the cap code at an ordinal, unfolded
  change ((ω * T.capBlockCode b (ω * ((ω * c + k) / ω)) + (ω * c + k) % ω : Ordinal.{u}) :
    Label.{u}) = _
  rw [Ordinal.mul_add_div _ omega0_ne_zero, Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 k),
    add_zero, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 k)]

/-! ### The cap row reads through the cap -/

section CapRow

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-- Equal schemes have equal scopes at cells with equal positions. -/
private theorem scope_congr {S S' : Scheme.{u} m} (h : S = S') {i : Fin S.card}
    {j : Fin S'.card} (hij : (i : ℕ) = j) : S.toCellScheme.scope i = S'.toCellScheme.scope j := by
  subst h
  rw [Fin.ext hij]

/-- **The cap row reads through the cap.**  Let `b₀` be a graded cap of full scope of `T⁺` for `D`
and `γ` (`StageType.IsGradedCap`), and let `E` be a scheme on one more point whose face along the
first points is the scheme of `T⁺`, with `b` the cell of that face at the position of `b₀`.  Let
the row of a cell `u` of `E` agree with the row of the cap `b₀` of `T⁺` on the cells of that face
below `u`, and read a cell `e` at the cap code (`StageType.capCode`) of the label of a cell `j` of
`D`.  Then `u` reads `e` through the cap as a cell labelled `D.label j`
(`StageType.ReadsThroughCap`).  The reference cell is the one of the calibration: the cap row reads
it at its finite part, in the block of the cap code (`StageType.row_eq_capBlockCode`). -/
theorem readsThroughCap_of_capRow {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}} {b₀ : Fin Tp.card}
    (hbu : Tp.toCellScheme.scope b₀ = univ) (hcap : IsGradedCap ξ Tp D γ b₀)
    {E : Scheme.{u} (m + 1)} (hT : E.comap Fin.castSuccEmb = Tp.toScheme)
    {b : Fin (E.comap Fin.castSuccEmb).card} (hbb₀ : (b : ℕ) = b₀) {u e : Fin E.card}
    (hold : ∀ (a : Fin (E.comap Fin.castSuccEmb).card) (a₀ : Fin Tp.card), (a : ℕ) = a₀ →
      ∀ (ha : E.cellMap Fin.castSuccEmb a ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u))
        (ha₀ : a₀ ∈ Tp.toCellScheme.below (Tp.toCellScheme.gradedIndex b₀)),
        E.rows.row u ⟨_, ha⟩ = Tp.rows.row b₀ ⟨a₀, ha₀⟩)
    (j : Fin D.card)
    (hnew : ∀ he : e ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u),
      E.rows.row u ⟨e, he⟩ = Tp.capCode b₀ (D.label j)) :
    Tp.ReadsThroughCap E b u e (D.label j) := by
  obtain ⟨hb₀, -, -, href⟩ := hcap
  have hcard : (E.comap Fin.castSuccEmb).card = Tp.card := congrArg Scheme.card hT
  have hgb : E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b) = Tp.toCellScheme.grade b₀ :=
    Scheme.grade_congr hT hbb₀
  have hscb : E.toCellScheme.scope (E.cellMap Fin.castSuccEmb b) =
      univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) := by
    rw [← Scheme.map_comap_scope, scope_congr hT hbb₀, hbu]
  intro he hb
  refine ⟨fun h ↦ by rw [hnew he, h, capCode_bot], fun h ↦ ?_, fun μ n hμ h ↦ ?_⟩
  · rw [hnew he, h, capCode_top, hold b b₀ hbb₀ hb]
  -- the reference cell of the calibration, in the block `μ`
  obtain ⟨μ', n', i, a₀, hμ', ho, hn, hi, ha₀N, ha₀⟩ := href j (μ + n) h
  obtain ⟨rfl, rfl⟩ := (add_natCast_eq_add_natCast_iff hμ hμ').mp ho
  -- the block `μ` is at most `λ_ξ`, since the label of `D` lies below `λ_{ξ+1}`
  have hlt : μ + n < blockStage ξ + ω := by
    rcases D.atStage j with h' | h'
    · rw [h, blockStage_add_one] at h'
      exact_mod_cast h'
    · rw [h] at h'
      exact absurd h' (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)).ne
  have hμξ : μ ≤ blockStage ξ := by
    by_contra hμξ
    exact (add_omega0_le_of_isSuccPrelimit hμ (not_le.mp hμξ)).not_gt
      ((le_self_add).trans_lt hlt)
  -- the reference value lies below the cap
  have hab : ((μ + i : Ordinal.{u}) : Label.{u}) < Tp.label b₀ := by
    refine lt_of_lt_of_le ?_ hb₀
    have : μ + i < blockStage ξ + Tp.toCellScheme.grade b₀ := by
      rcases hμξ.lt_or_eq with hμξ | rfl
      · exact ((isSuccPrelimit_blockStage ξ).add_natCast_lt hμξ i).trans_le le_self_add
      · exact add_lt_add_right (Nat.cast_lt.mpr hi) _
    exact_mod_cast this
  have ha₀b : a₀ ∈ Tp.toCellScheme.below (Tp.toCellScheme.gradedIndex b₀) := by
    refine ⟨?_, ha₀N⟩
    -- the scope of `b₀` is all the points of `T⁺`
    change Tp.toCellScheme.scope a₀ ⊆ Tp.toCellScheme.scope b₀
    rw [hbu]
    exact subset_univ _
  -- the reference cell in the face of `E`, below `u`
  set a : Fin (E.comap Fin.castSuccEmb).card := Fin.cast hcard.symm a₀
  have ha : E.cellMap Fin.castSuccEmb a ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u) := by
    refine ⟨?_, ?_⟩
    · -- the scope of the reference cell lies in that of the cap, of full scope
      change E.toCellScheme.scope (E.cellMap Fin.castSuccEmb a) ⊆ _
      rw [← Scheme.map_comap_scope]
      exact (map_subset_map.mpr (subset_univ _)).trans (hscb ▸ hb.1)
    · exact (Scheme.grade_congr hT rfl).trans_le (ha₀N.trans (hgb.symm.trans_le hb.2))
  refine ⟨hgb ▸ hn, a, a₀, i, Tp.capBlockCode b₀ μ, rfl, ha₀, hgb ▸ hi, ha, ?_, ?_⟩
  · rw [hold a a₀ rfl ha ha₀b, Tp.row_eq_capBlockCode ha₀b hμ hi ha₀ hab]
  · rw [hnew he, h, capCode_coe_add _ _ hμ]

/-- A **cap-row extension** of `T⁺` along `f` for `D` and a cell `b` of `T⁺` of grade `N`: a legal
scheme `E` on `m + 1` points with the faces of a cap-reading extension
(`StageType.IsCapReadingExtension`) in which every cell `u` at the graded face `(univ, N)`

* agrees with the row of the cap `b` of `T⁺` on the cells of the face along the first points below
  it; and
* reads every new cell of `D` (a cell whose scope contains the new point) at the cap code
  (`StageType.capCode`) of its label. -/
def IsCapRowExtension {α : Ordinal.{u}} (Tp : StageType.{u} α m) (f : Fin k ↪ Fin m)
    (D : StageType.{u} α (k + 1)) (b : Fin Tp.card) (E : Scheme.{u} (m + 1)) : Prop :=
  E.IsLegal ∧ univ.map Fin.castSuccEmb ∈ E.toCellScheme.faces ∧
    E.comap Fin.castSuccEmb = Tp.toScheme ∧ univ.map (extendByLast f) ∈ E.toCellScheme.faces ∧
    E.comap (extendByLast f) = D.toScheme ∧
    ∀ u, E.toCellScheme.gradedIndex u =
        ((univ : Finset (Fin (m + 1))), Tp.toCellScheme.grade b) →
      (∀ (a : Fin (E.comap Fin.castSuccEmb).card) (a₀ : Fin Tp.card), (a : ℕ) = a₀ →
        ∀ (ha : E.cellMap Fin.castSuccEmb a ∈
            E.toCellScheme.below (E.toCellScheme.gradedIndex u))
          (ha₀ : a₀ ∈ Tp.toCellScheme.below (Tp.toCellScheme.gradedIndex b)),
          E.rows.row u ⟨_, ha⟩ = Tp.rows.row b ⟨a₀, ha₀⟩) ∧
      ∀ (i : Fin (E.comap (extendByLast f)).card) (j : Fin D.card), (i : ℕ) = j →
        Fin.last k ∈ D.toCellScheme.scope j →
        ∀ he : E.cellMap (extendByLast f) i ∈
            E.toCellScheme.below (E.toCellScheme.gradedIndex u),
          E.rows.row u ⟨_, he⟩ = Tp.capCode b (D.label j)

/-- **A cap-row extension for a full-scope graded cap is a cap-reading extension**
(`StageType.readsThroughCap_of_capRow` at every cell of `(univ, N)` and every new cell of `D`). -/
theorem IsCapRowExtension.isCapReadingExtension {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    {b : Fin Tp.card} (hbu : Tp.toCellScheme.scope b = univ) (hcap : IsGradedCap ξ Tp D γ b)
    {E : Scheme.{u} (m + 1)} (h : IsCapRowExtension Tp f D b E) :
    IsCapReadingExtension Tp f D b E := by
  obtain ⟨hE, hc, hcT, hf, hED, hrow⟩ := h
  have hcard : (E.comap Fin.castSuccEmb).card = Tp.card := congrArg Scheme.card hcT
  exact ⟨hE, hc, hcT, hf, hED, Fin.cast hcard.symm b, rfl, fun u hu i j hij hj ↦
    readsThroughCap_of_capRow hbu hcap hcT rfl (hrow u hu).1 j ((hrow u hu).2 i j hij hj)⟩

variable (ξ) in
/-- **Cap-row extensions at `ξ`** (a new named statement; open): `StageType.HasCapReadingExtensions`
with the cap-row extension (`StageType.IsCapRowExtension`) in place of the cap-reading extension.
For every legal `T⁺` at `λ_{ξ+1}`, embedding `f` of `k > 0` points with face `P`, coface `D` of
`P`, `γ < λ_{ξ+1}` and full-scope graded cap `b` of `T⁺` for `D` and `γ`, there is a cap-row
extension.  It prescribes the rows at `(univ, N)` on all the old cells, so it is stronger than
`StageType.HasCapReadingExtensions`; whether such rows are always lawful is not known. -/
def HasCapRowExtensions : Prop :=
  ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
    (P : StageType.{u} (blockStage (ξ + 1)) k), Tp.IsLegal → 0 < k →
    restrictFace f Tp = some P → ∀ D ∈ P.cofaces, ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) →
      ∀ b : Fin Tp.card, Tp.toCellScheme.scope b = univ → IsGradedCap ξ Tp D γ b →
        ∃ E : Scheme.{u} (m + 1), IsCapRowExtension Tp f D b E

/-- **Cap-row extensions give cap-reading extensions**
(`StageType.IsCapRowExtension.isCapReadingExtension`).  Both statements are open; this is the
implication only. -/
theorem HasCapRowExtensions.hasCapReadingExtensions (h : HasCapRowExtensions ξ) :
    HasCapReadingExtensions ξ := by
  intro m k Tp f P hT hk hP D hD γ hγ b hbu hcap
  obtain ⟨E, hE⟩ := h Tp f P hT hk hP D hD γ hγ b hbu hcap
  exact ⟨E, hE.isCapReadingExtension hbu hcap⟩

end CapRow

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryCoatom
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryCapRow
-- import VaughtConjecture.Extension.PinnedExtension

/-!
# Reading coatom completions: (R4) from the coatom extension property and the last step

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), and Layer 3,
3.3 (the private cap and the decoder of (R4)) with 3.4 (the exact pinned extension) and the coatom
steps of (R2), (R3) and (R4); semantic contract, items 4 and 8.

`VaughtConjecture.Continuation.StableRecoveryFullCap` reduces (R4) to cap-reading extensions
(`StageType.HasCapReadingExtensions`, open): for a legal `T⁺` with a full-scope graded cap `b` of
grade `N` and a coface `D` of the face of `T⁺` along `f`, a legal scheme on one more point with the
schemes of `T⁺` and `D` as faces whose cells at `(univ, N)` read the new cells of `D` through the
cap.  This file splits such an extension into a chain of coatom steps, all but the last given by
the coatom extension property, and isolates the last step as a new named statement.  Each item
below is compiled in this repository (theorem named), unless marked otherwise.

**A closed coatom through a closed face** (`StageType.exists_coatom_trans_eq`).  In a stage type
on `n + 1` points, a closed face `f` of `k ≤ n` points lies in a closed face `g` of `n` points (a
coatom): `f = f'.trans g`.  Points are added one at a time, each keeping the face closed (the
faces form a plan, `Geometry.IsPlan.exists_insert_mem`).

**The reading coatom completion** (`StageType.IsReadingCoatomCompletion`,
`StageType.HasReadingCoatomCompletions`, a new named statement, open).  Let `T⁺` be legal on
`m + 1` points, `g` a closed coatom of `T⁺` with face `p`, `tb` a legal coface of `p` (an
**intermediate coface**), `f` an embedding of `k > 0` points into the coatom with face `P` of `p`,
`D` a coface of `P` that is the face of `tb` along `f` followed by the new point, `γ < λ_{ξ+1}`,
and `b` a full-scope graded cap of `T⁺` for `D` and `γ`.  A reading coatom completion is a stage
type `Q` on `m + 2` points with the literal faces `T⁺` (along the first points) and `tb` (along
`g` followed by the new point), labels included, whose scheme is a cap-reading extension of `T⁺`
along `f.trans g` for `D` and `b` (`StageType.IsCapReadingExtension`).  So it is the coatom
extension of the pair `(T⁺, tb)` over `p`, with the extra clause that its cells at `(univ, N)`
read the new cells of `D` through the cap.  `StageType.HasReadingCoatomCompletions ξ` asks for one
at every such input; `tb` is arbitrary, in particular not controlled by the construction that
produced it.

**The reduction** (`StageType.HasReadingCoatomCompletions.hasCapReadingExtensions`).  The coatom
extension property at `λ_{ξ+1}` (`StageType.HasCoatomExtensions`, implied by hypothesis 8, the
coatom extension property with apex `StageType.HasApexCoatomExtensions`; both are compiled at the
block stages, `StageType.hasCoatomExtensions`, `StageType.hasApexCoatomExtensions_blockStage`) and
reading coatom completions at `ξ` give cap-reading extensions at `ξ`.  Take a closed coatom `g` of
`T⁺` through the face `f` of the root; the exact pinned extension
(`StageType.exists_pinned_extension`, one coatom extension for each point of the coatom outside the
root) gives a legal coface `tb` of the face of `T⁺` along `g` whose face along the root followed by
the new point is `D`; the last step is the reading coatom completion of `(T⁺, tb)`.  When `f` is
itself a coatom no coatom extension is used.

**(R4) and the continuation criterion** (`StableCappedReceiving.of_hasReadingCoatomCompletions`;
`ContinuationCriterion.of_hasReadingCoatomCompletions`, in
`VaughtConjecture.MainTheorem.ReadingCoatomCompletions`, so that this file does not import
`VaughtConjecture.MainTheorem.CapToModel`).  With
`StableCappedReceiving.of_hasStableRecoverySchemes_gradedCap` and
`StageType.HasCapReadingExtensions.hasStableRecoverySchemes`, (R4) follows from the coatom
extension property at every `λ_{ξ+1}` and reading coatom completions at every `ξ < ω₁`; with
`ContinuationCriterion.of_hasApexCoatomExtensions`, the continuation criterion follows from
hypothesis 8 at every `λ_{ξ+1}` and reading coatom completions at every `ξ < ω₁`.  So (R4) is
reduced, by a compiled implication, to hypothesis 8 (already among the named hypotheses, and
compiled, `StageType.hasApexCoatomExtensions_blockStage`; no statement that uses its proof in place
of the hypothesis is stated here) and the new named statement
`StageType.HasReadingCoatomCompletions`.  The new statement is proved at no
general input; its clause holds at two inputs, one and two coatom steps
(`VaughtConjecture.Continuation.StableRecoveryCoatomExamples`), and its reading rows exist on the
cells of the coatoms at every input (`StageType.exists_codedReadingLabelling`).

**Why the last step is stated separately** (argued, not formalized). The reading clause quantifies
over every cell at `(univ, N)`, a graded face of full scope; in a coatom extension these cells are
not cells of either coatom, so the coatom extension property says nothing about their rows. Adding
to a given coatom extension one more cell at `(univ, N)` that reads through the cap does not
obviously help: availability then picks some cell at `(univ, N)` above the cap, possibly an old one,
and making the new cell dominate the old ones asks each old row to read the new cell like the cap,
which ties the new row to the old, uncontrolled ones. So the reading coatom completion asks for a
completion of the amalgam of the last coatom pair with the rows at `(univ, N)` prescribed; none of
these arguments establishes whether it follows from hypothesis 8, and no implication either way is
compiled. On the cells of every labelled extension, in particular of the two coatoms, a reading row
exists (compiled): the coded copy of the labels capped at the label of the cap is lawful below
`(univ, N)` and reads the reference cells and the new cells of `D` in one block per label block, the
formal top like the cap and `⊥` as `⊥` (`StageType.exists_codedReadingLabelling`, in
`VaughtConjecture.Continuation.StableRecoveryCodedReading`, whatever the intermediate coface); the
cap row of `VaughtConjecture.Continuation.StableRecoveryCapRow` is another reading row on the cells
of `T⁺`. The open part is the completion at the cells of full scope.

## Placement

The closed coatom through a closed face belongs to Layer 3 of `roadmap/README.md`; the reading
coatom completion and (R4) belong to Layer 4.
-/

universe u w

namespace VaughtConjecture

open Finset Label StageType
open Ordinal hiding univ

namespace StageType

/-! ### A closed coatom through a closed face -/

/-- **A closed coatom through a closed face**: in a stage type on `n + 1` points, every closed face
`f` of `k ≤ n` points lies in a closed face of `n` points, `f = f'.trans g` with `univ.map g` a
face.  Points are added one at a time, each keeping the face closed. -/
theorem exists_coatom_trans_eq {α : Ordinal.{u}} {n k : ℕ} (T : StageType.{u} α (n + 1))
    (f : Fin k ↪ Fin (n + 1)) (hf : univ.map f ∈ T.toCellScheme.faces) (hk : k ≤ n) :
    ∃ (g : Fin n ↪ Fin (n + 1)) (f' : Fin k ↪ Fin n),
      univ.map g ∈ T.toCellScheme.faces ∧ f'.trans g = f := by
  induction hd : n - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    subst hd
    rcases hk.lt_or_eq with hlt | rfl
    · -- a point outside the face whose addition keeps the face closed
      have hplan := T.isWellFormed.isWellFormed.isPlan
      rw [T.isWellFormed.ground_eq] at hplan
      have hne : univ.map f ≠ univ := fun he ↦ by
        have := congrArg Finset.card he
        rw [card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          at this
        omega
      obtain ⟨x, hx, hxP⟩ := hplan.exists_insert_mem hf hne
      have hx' : x ∉ Set.range f := fun ⟨i, hi⟩ ↦ hx (by simp [← hi])
      obtain ⟨g, f₁, hg, hf₁⟩ := ih (n - (k + 1)) (by omega) (Fin.Embedding.snoc f hx')
        (by rwa [Fin.Embedding.univ_map_snoc]) (by omega) rfl
      refine ⟨g, Fin.castSuccEmb.trans f₁, hg, ?_⟩
      rw [Function.Embedding.trans_assoc, hf₁]
      exact Fin.Embedding.init_snoc f hx'
    · exact ⟨f, Function.Embedding.refl _, hf, Function.Embedding.ext fun _ ↦ rfl⟩

/-! ### The reading coatom completion -/

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-- A **reading coatom completion** of `T⁺` (on `m + 1` points) and an intermediate coface `tb` of
its face along the closed coatom `g`, for the coface `D` of the face of `tb` along `f` followed by
the new point and the cap `b`: a stage type `Q` on `m + 2` points whose faces along the first
points and along `g` followed by the new point are `T⁺` and `tb`, labels included, and whose scheme
is a cap-reading extension of `T⁺` along `f.trans g` for `D` and `b`
(`StageType.IsCapReadingExtension`: its cells at `(univ, N)` read the new cells of `D` through the
cap). -/
def IsReadingCoatomCompletion {α : Ordinal.{u}} (Tp : StageType.{u} α (m + 1))
    (g : Fin m ↪ Fin (m + 1)) (tb : StageType.{u} α (m + 1)) (f : Fin k ↪ Fin m)
    (D : StageType.{u} α (k + 1)) (b : Fin Tp.card) (Q : StageType.{u} α (m + 2)) : Prop :=
  restrictFace Fin.castSuccEmb Q = some Tp ∧ restrictFace (extendByLast g) Q = some tb ∧
    IsCapReadingExtension Tp (f.trans g) D b Q.toScheme

variable (ξ) in
/-- **Reading coatom completions at `ξ`** (a new named statement; open): for every legal `T⁺` at
`λ_{ξ+1}` on `m + 1` points, closed coatom `g` of `T⁺` with face `p`, legal coface `tb` of `p`,
embedding `f` of `k > 0` points into the coatom with face `P` of `p`, coface `D` of `P` that is
the face of `tb` along `f` followed by the new point, `γ < λ_{ξ+1}`, and full-scope graded cap `b`
of `T⁺` for `D` and `γ` (`StageType.IsGradedCap`), there is a reading coatom completion
(`StageType.IsReadingCoatomCompletion`).

It is the completion of the amalgam of the coatom pair `(T⁺, tb)` over `p`, with the rows of its
cells at `(univ, N)` reading the new cells of `D` through the cap.  The intermediate coface `tb` is
arbitrary.  With the coatom extension property it implies cap-reading extensions
(`StageType.HasReadingCoatomCompletions.hasCapReadingExtensions`).  It is not proved, and no
implication from or to the coatom extension property with apex (`StageType.HasApexCoatomExtensions`)
is compiled; that property does not prescribe the rows of its cells of full scope. -/
def HasReadingCoatomCompletions : Prop :=
  ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) (m + 1)) (g : Fin m ↪ Fin (m + 1))
    (p : StageType.{u} (blockStage (ξ + 1)) m) (tb : StageType.{u} (blockStage (ξ + 1)) (m + 1))
    (f : Fin k ↪ Fin m) (P : StageType.{u} (blockStage (ξ + 1)) k),
    Tp.IsLegal → restrictFace g Tp = some p → tb ∈ p.cofaces → 0 < k →
    restrictFace f p = some P → ∀ D ∈ P.cofaces, restrictFace (extendByLast f) tb = some D →
      ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) →
        ∀ b : Fin Tp.card, Tp.toCellScheme.scope b = univ → IsGradedCap ξ Tp D γ b →
          ∃ Q : StageType.{u} (blockStage (ξ + 1)) (m + 2),
            IsReadingCoatomCompletion Tp g tb f D b Q

/-- **Cap-reading extensions from the coatom extension property and reading coatom completions**.
At an input of `StageType.HasCapReadingExtensions ξ` the calibration forces `k < m`
(`StageType.GradedCapCalibration.lt`); a closed coatom `g` of `T⁺` contains the root
(`StageType.exists_coatom_trans_eq`); the exact pinned extension over the face of `T⁺` along `g`
(`StageType.exists_pinned_extension`, from the coatom extension property `hext`) gives an
intermediate coface `tb` with face `D`; and the reading coatom completion of `(T⁺, tb)` is a
cap-reading extension.  Both hypotheses are explicit; the coatom extension property at the block
stages is compiled (`StageType.hasCoatomExtensions`), reading coatom completions are not
proved. -/
theorem HasReadingCoatomCompletions.hasCapReadingExtensions
    (hext : HasCoatomExtensions.{u} (blockStage (ξ + 1))) (h : HasReadingCoatomCompletions ξ) :
    HasCapReadingExtensions ξ := by
  intro m k Tp f P hT hk hP D hD γ hγ b hbu hcap
  have hkm : k < m := (gradedCapCalibration_iff (f := f).mpr ⟨b, hcap⟩).lt
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hfT : univ.map f ∈ Tp.toCellScheme.faces := ((restrictFace_eq_some_iff Tp f).mp hP).1
  obtain ⟨g, f', hg, rfl⟩ := Tp.exists_coatom_trans_eq f hfT (by omega)
  have hTp : restrictFace g Tp = some (Tp.comap g hg) := restrictFace_of_mem Tp g hg
  have hpP : restrictFace f' (Tp.comap g hg) = some P := (restrictFace_trans Tp g f' hTp).trans hP
  obtain ⟨tb, htb, htbp, htbD⟩ :=
    exists_pinned_extension hext (hT.restrictFace g hTp) hpP hD.1 hD.2
  obtain ⟨Q, -, -, hQ⟩ :=
    h Tp g _ tb f' P hT hTp ⟨htb, htbp⟩ hk hpP D hD htbD γ hγ b hbu hcap
  exact ⟨Q.toScheme, hQ⟩

end StageType

/-! ### (R4) and the continuation criterion -/

/-- **(R4) from the coatom extension property and reading coatom completions**: if the coatom
extension property holds at every `λ_{ξ+1}` and reading coatom completions exist at every
`ξ < ω₁`, then (R4) holds.  Through cap-reading extensions
(`StageType.HasReadingCoatomCompletions.hasCapReadingExtensions`), stable recovery schemes for the
graded cap calibration (`StageType.HasCapReadingExtensions.hasStableRecoverySchemes`) and their
acquisition (`StableCappedReceiving.of_hasStableRecoverySchemes_gradedCap`).  Both hypotheses are
explicit; the first is compiled (`StageType.hasCoatomExtensions` at the block stages), reading
coatom completions are not proved. -/
theorem StableCappedReceiving.of_hasReadingCoatomCompletions
    (hext : ∀ ξ < ω₁, StageType.HasCoatomExtensions.{0} (blockStage (ξ + 1)))
    (h : ∀ ξ < ω₁, StageType.HasReadingCoatomCompletions.{0} ξ) : StableCappedReceiving.{w} :=
  .of_hasStableRecoverySchemes_gradedCap fun ξ hξ ↦
    ((h ξ hξ).hasCapReadingExtensions (hext ξ hξ)).hasStableRecoverySchemes

end VaughtConjecture

end

-- VaughtConjecture.Continuation.CutoffStableRecovery
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecovery
-- import VaughtConjecture.Continuation.StableRecoveryCoatom
-- import VaughtConjecture.Expansion.ReceivingModels
-- import VaughtConjecture.MainTheorem.CoatomExtensionTheorem

/-!
# Cutoff stable recovery: (R4) for receiving models through the model's own receiving

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), and Layer 3,
3.2–3.4 ((R4) of the table of Layer 3); semantic contract, item 8.

(R4) for receiving models (`Expansion.ReceivingStableCappedReceiving`) is asked only of models `R`
with the finite-cut receiving property.  In the evaluation step of (R4)
(`Realization.stablyReceivesAt_of_isStableRecoveryScheme`) a coface of `T⁺↓λ_ξ` is realized over
an occurrence `w` by generalized saturation, so recovery is asked of every stage type at
`λ_{ξ+1}` on the scheme with face `T⁺`.  Realizing it instead by the receiving of `R`, at a
permitted cutoff `δ`, the candidate type `Q'` of the realized tuple has face `T⁺` and its reduction
`Q'↓λ_ξ` lies in the receiving family of the realized coface at `δ`.  So recovery is needed only
for those `Q'`.  Each item below is compiled in this repository (theorem named), unless marked
otherwise.

**Cutoff stable recovery** (`StageType.IsCutoffStableRecovery`): a coface `q` of `T⁺↓λ_ξ` and a
permitted cutoff `δ` such that every stage type `Q'` at `λ_{ξ+1}` with face `T⁺` and with `Q'↓λ_ξ`
in the receiving family of `q` at `δ` has, along `f` followed by the new point, a face equal to `D`
off the formal top and above `γ` at the formal top.  `StageType.HasCutoffStableRecoverySchemes ξ C`
(open for the calibrations of interest) asks for one at every input of the calibration `C`: for
every input, one `(q, δ)` is chosen, and then recovery is asked of every `Q'` in the class.  A
stable recovery scheme gives cutoff stable recovery at every permitted cutoff
(`StageType.IsStableRecoveryScheme.exists_isCutoffStableRecovery`,
`StageType.HasStableRecoverySchemes.hasCutoffStableRecoverySchemes`); no converse is claimed.

**The evaluation step and the composition**
(`Realization.stablyReceivesAt_of_isCutoffStableRecovery`,
`Realization.stablyReceivesAt_of_acquiresCalibratedContexts_of_hasFiniteCutReceiving`,
`Expansion.ReceivingStableCappedReceiving.of_hasCutoffStableRecoverySchemes`,
`Expansion.ReceivingStableCappedReceiving.of_hasCutoffStableRecoverySchemes_gradedCap`).  In a
model with finite-cut receiving, acquisition of calibrated contexts and cutoff stable recovery give
(R4) at every occurrence.  For the graded cap calibration the acquisition is compiled
(`Realization.IsModel.acquiresCalibratedContexts_gradedCap`), so (R4) for receiving models follows
from cutoff stable recovery for the graded cap calibration at every `ξ < ω₁`.

**The calibration margin** (`StageType.GradedCapMarginCalibration`,
`Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin`).  The graded cap calibration
gives a cap of grade `N` with `γ < λ_ξ + N`.  A reading of the new formal-top cells of `D` through
a marker labelled `λ_ξ + i` at an offset `R` below the grade of the cap gives values at least
`λ_ξ + R`, which exceed `γ` only if `γ < λ_ξ + R` (argued here; no such reading is compiled in
this module).  The margin calibration adds to the graded cap calibration, for the same cap:
* (M1) an offset `R < N` with `γ < λ_ξ + R`;
* (M2) a **marker in the block of `λ_ξ`**: a cell labelled `λ_ξ + i` with `i < N` and of grade at
  most `N`, whether or not `D` has a label in that block (the reference clause gives one only when
  it has).
Its acquisition is compiled, in every model that is not cover-hollow and has unbounded growth,
from the argument of `Realization.IsModel.acquiresCalibratedContexts_gradedCap`: there the marker
of non-hollowness is acquired with `i < N` and grade at most `N`, and the grade `N` of the cap
exceeds `K + |x|` for `γ ≤ λ_ξ + K`, so `R = K + 1` works.  So (R4) for receiving models follows
from cutoff stable recovery for the margin calibration
(`Expansion.ReceivingStableCappedReceiving.of_hasCutoffStableRecoverySchemes_gradedCapMargin`),
whose inputs are among those of the graded cap calibration
(`StageType.GradedCapMarginCalibration.gradedCapCalibration`).

**The semantic coatom completion** (`StageType.HasCutoffCoatomCompletions`, a statement about stage
types, open; `StageType.HasCutoffCoatomCompletions.hasCutoffStableRecoverySchemes`).  For a legal
`T⁺` on `m + 1` points, a closed coatom `g` of `T⁺` with face `p`, a legal coface `tb` of `p`, and a
donor `D` that is the face of `tb` along `f` followed by the new point, it asks for a coface `q` of
`T⁺↓λ_ξ` with face `tb↓λ_ξ` along `g` followed by the new point (a completion of the reduced
coatom pair) and a permitted cutoff `δ` with cutoff stable recovery for `T⁺`, `f.trans g`, `D` and
`γ`.  For a calibration that forces a private point, the compiled coatom extension property at
`λ_{ξ+1}` (`StageType.hasCoatomExtensions`) and these completions give cutoff stable recovery: the
root lies in a closed coatom (`StageType.exists_coatom_trans_eq`), and the exact pinned extension
gives `tb` (`StageType.exists_pinned_extension`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Finset Label StageType
open Ordinal hiding univ

namespace StageType

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-! ### Cutoff stable recovery -/

/-- **Cutoff stable recovery** for a stage type `T⁺` at `λ_{ξ+1}` on `m` points, an embedding `f`
of `k` points into them, a stage type `D` on `k + 1` points and an ordinal `γ`, carried by a stage
type `q` at `λ_ξ` on `m + 1` points and a label `δ`: `q` is a coface of `T⁺↓λ_ξ`, `δ` is a
permitted cutoff at `λ_ξ`, and every stage type `Q'` at `λ_{ξ+1}` whose face along the first `m`
points is `T⁺` and whose reduction to `λ_ξ` lies in the receiving family of `q` at `δ` has, along
`f` followed by the new point, a face `Q` on the scheme of `D` that equals `D` at every cell where
`D` is not the formal top and exceeds `γ` at every cell where `D` is the formal top. -/
def IsCutoffStableRecovery (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
    (D : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (γ : Ordinal.{u})
    (q : StageType.{u} (blockStage ξ) (m + 1)) (δ : Label.{u}) : Prop :=
  q ∈ (Tp.reduce (isSuccPrelimit_blockStage ξ)).cofaces ∧ IsPermittedCutoff (blockStage ξ) δ ∧
    ∀ Q' : StageType.{u} (blockStage (ξ + 1)) (m + 1),
      Q'.reduce (isSuccPrelimit_blockStage ξ) ∈ receivingFamily q δ →
      restrictFace Fin.castSuccEmb Q' = some Tp →
        ∃ Q, restrictFace (extendByLast f) Q' = some Q ∧ Q.toScheme = D.toScheme ∧
          ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
            (D.label j ≠ ⊤ → Q.label i = D.label j) ∧
              (D.label j = ⊤ → (γ : Label.{u}) < Q.label i)

variable (ξ) in
/-- **Cutoff stable recovery for a calibration `C`**, a finite statement about stage types with no
realization: every input of `StageType.HasStableRecoverySchemes ξ C` has a carrier `(q, δ)` of
cutoff stable recovery.  The carrier is chosen for the input, before any stage type of the class.
Open for the calibrations of interest. -/
def HasCutoffStableRecoverySchemes
    (C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop) : Prop :=
  ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
    (P : StageType.{u} (blockStage (ξ + 1)) k), Tp.IsLegal → 0 < k →
    restrictFace f Tp = some P → ∀ D ∈ P.cofaces, ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) →
      C Tp f D γ → ∃ (q : StageType.{u} (blockStage ξ) (m + 1)) (δ : Label.{u}),
        Tp.IsCutoffStableRecovery f D γ q δ

/-- **A stable recovery scheme gives cutoff stable recovery** at every permitted cutoff: the
coface of `T⁺↓λ_ξ` on the scheme carries it, since every stage type whose reduction lies in its
receiving family is on the scheme. -/
theorem IsStableRecoveryScheme.isCutoffStableRecovery {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    {E : Scheme.{u} (m + 1)} (hE : Tp.IsStableRecoveryScheme f D γ E)
    {q : StageType.{u} (blockStage ξ) (m + 1)}
    (hq : q ∈ (Tp.reduce (isSuccPrelimit_blockStage ξ)).cofaces) (hqE : q.toScheme = E)
    {δ : Label.{u}} (hδ : IsPermittedCutoff (blockStage ξ) δ) :
    Tp.IsCutoffStableRecovery f D γ q δ :=
  ⟨hq, hδ, fun Q' hQ' hQ'T ↦ hE.2 Q' (hQ'.1.trans hqE) hQ'T⟩

/-- **A stable recovery scheme gives a carrier of cutoff stable recovery.** -/
theorem IsStableRecoveryScheme.exists_isCutoffStableRecovery
    {Tp : StageType.{u} (blockStage (ξ + 1)) m} {f : Fin k ↪ Fin m}
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}} {E : Scheme.{u} (m + 1)}
    (hE : Tp.IsStableRecoveryScheme f D γ E) :
    ∃ (q : StageType.{u} (blockStage ξ) (m + 1)) (δ : Label.{u}),
      Tp.IsCutoffStableRecovery f D γ q δ := by
  obtain ⟨q, hq, hqE⟩ := hE.1
  exact ⟨q, _, hE.isCutoffStableRecovery hq hqE
    (isPermittedCutoff_coe.mpr (isSuccLimit_blockStage ξ).bot_lt)⟩

/-- **Stable recovery schemes give cutoff stable recovery**, for every calibration. -/
theorem HasStableRecoverySchemes.hasCutoffStableRecoverySchemes
    {C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop}
    (h : HasStableRecoverySchemes ξ C) : HasCutoffStableRecoverySchemes ξ C :=
  fun _ _ Tp f P hT hk hP D hD γ hγ hC ↦
    let ⟨_, hE⟩ := h Tp f P hT hk hP D hD γ hγ hC
    hE.exists_isCutoffStableRecovery

/-! ### The semantic coatom completion -/

variable (ξ) in
/-- **Cutoff coatom completions for a calibration `C`** (a named statement; open): for every legal
`T⁺` at `λ_{ξ+1}` on `m + 1` points, closed coatom `g` of `T⁺` with face `p`, legal coface `tb` of
`p`, embedding `f` of `k > 0` points into the coatom with face `P` of `p`, coface `D` of `P` that is
the face of `tb` along `f` followed by the new point, and `γ < λ_{ξ+1}` with `C T⁺ (f.trans g) D γ`,
there are a coface `q` of `T⁺↓λ_ξ` whose face along `g` followed by the new point is `tb↓λ_ξ` and a
cutoff `δ` carrying cutoff stable recovery for `T⁺`, `f.trans g`, `D` and `γ`.  The carrier is
chosen for the input, before any stage type of the class; the intermediate coface `tb` is
arbitrary. -/
def HasCutoffCoatomCompletions
    (C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop) : Prop :=
  ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) (m + 1)) (g : Fin m ↪ Fin (m + 1))
    (p : StageType.{u} (blockStage (ξ + 1)) m) (tb : StageType.{u} (blockStage (ξ + 1)) (m + 1))
    (f : Fin k ↪ Fin m) (P : StageType.{u} (blockStage (ξ + 1)) k),
    Tp.IsLegal → restrictFace g Tp = some p → tb ∈ p.cofaces → 0 < k →
    restrictFace f p = some P → ∀ D ∈ P.cofaces, restrictFace (extendByLast f) tb = some D →
      ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) → C Tp (f.trans g) D γ →
        ∃ (q : StageType.{u} (blockStage ξ) (m + 2)) (δ : Label.{u}),
          restrictFace (extendByLast g) q = some (tb.reduce (isSuccPrelimit_blockStage ξ)) ∧
            Tp.IsCutoffStableRecovery (f.trans g) D γ q δ

/-- **Cutoff stable recovery from cutoff coatom completions**, for a calibration `C` that forces a
private point (`hC`, as `StageType.GradedCapCalibration.lt` does).  A closed coatom `g` of `T⁺`
contains the root (`StageType.exists_coatom_trans_eq`); the exact pinned extension over the face of
`T⁺` along `g` (`StageType.exists_pinned_extension`, with the compiled coatom extension property
at `λ_{ξ+1}`) gives an intermediate coface `tb` with face `D`; the cutoff coatom completion of
`(T⁺, tb)` carries cutoff stable recovery. -/
theorem HasCutoffCoatomCompletions.hasCutoffStableRecoverySchemes
    {C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop}
    (hC : ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
      (D : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (γ : Ordinal.{u}), C Tp f D γ → k < m)
    (h : HasCutoffCoatomCompletions ξ C) : HasCutoffStableRecoverySchemes ξ C := by
  intro m k Tp f P hT hk hP D hD γ hγ hCf
  have hkm : k < m := hC Tp f D γ hCf
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hfT : univ.map f ∈ Tp.toCellScheme.faces := ((restrictFace_eq_some_iff Tp f).mp hP).1
  obtain ⟨g, f', hg, rfl⟩ := Tp.exists_coatom_trans_eq f hfT (by omega)
  have hTp : restrictFace g Tp = some (Tp.comap g hg) := restrictFace_of_mem Tp g hg
  have hpP : restrictFace f' (Tp.comap g hg) = some P := (restrictFace_trans Tp g f' hTp).trans hP
  obtain ⟨tb, htb, htbp, htbD⟩ := exists_pinned_extension
    (hasCoatomExtensions (isSuccPrelimit_blockStage (ξ + 1))) (hT.restrictFace g hTp) hpP hD.1 hD.2
  obtain ⟨q, δ, -, hq⟩ := h Tp g _ tb f' P hT hTp ⟨htb, htbp⟩ hk hpP D hD htbD γ hγ hCf
  exact ⟨q, δ, hq⟩

end StageType

namespace Realization

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}
  {hlaw : R.IsStablyLawful} {x : (R.stableCandidate hlaw).Occurrence}
  {D : StageType.{u} (blockStage (ξ + 1)) (x.arity + 1)} {γ : Ordinal.{u}}

/-! ### The evaluation step through receiving -/

/-- **The evaluation step of (R4) through receiving**: for a model `R` with finite-cut receiving,
if an occurrence `w` of `R` contains the tuple of `x` along `f` and `(q, δ)` carries cutoff stable
recovery for the stable type of `w`, `f`, `D` and `γ`, then (R4) holds at `(x, D, γ)`.  The
receiving of `R` realizes a member of the receiving family of `q` at `δ` over `w`; the candidate
type of the realized tuple has face the stable type of `w` and reduces to that member. -/
theorem stablyReceivesAt_of_isCutoffStableRecovery (hR : R.IsModel)
    (hrec : R.HasFiniteCutReceiving) (w : R.Occurrence) {f : Fin x.arity ↪ Fin w.arity}
    (hf : f.trans w.tuple = x.tuple) {q : StageType.{u} (blockStage ξ) (w.arity + 1)}
    {δ : Label.{u}}
    (hq : (R.stableType hlaw w.tuple w.type w.eval_tuple).IsCutoffStableRecovery f D γ q δ) :
    R.StablyReceivesAt hlaw x D γ := by
  obtain ⟨hqc, hδ, hrecov⟩ := hq
  rw [reduce_stableType] at hqc
  obtain ⟨v, hv, q', hq', hvq⟩ := hrec w q hqc δ hδ
  have hcons := isConsistent_stableCandidate (hlaw := hlaw) hR.isConsistent hR.isCovering
  have hQ'v := stableCandidate_eval_of_eval (hlaw := hlaw) hvq
  have hface : restrictFace Fin.castSuccEmb (R.stableType hlaw v q' hvq) =
      some (R.stableType hlaw w.tuple w.type w.eval_tuple) := by
    rw [← hcons v _ Fin.castSuccEmb hQ'v, hv]
    exact stableCandidate_eval_of_eval w.eval_tuple
  obtain ⟨Q, hQ, hS, hl⟩ := hrecov (R.stableType hlaw v q' hvq)
    (by rw [reduce_stableType]; exact hq') hface
  refine ⟨(extendByLast f).trans v, ?_, Q, ?_, hS, hl⟩
  · rw [← hf, ← hv, ← Function.Embedding.trans_assoc, castSuccEmb_trans_extendByLast,
      Function.Embedding.trans_assoc]
  · rw [hcons v _ _ hQ'v, hQ]

/-- **(R4) at a receiving model from acquisition and cutoff stable recovery**: for a model `R`
with finite-cut receiving and a calibration `C`, acquisition of calibrated contexts in `R` and
cutoff stable recovery for `C` give (R4) at every occurrence of the candidate of positive arity,
every coface and every `γ < λ_{ξ+1}`. -/
theorem stablyReceivesAt_of_acquiresCalibratedContexts_of_hasFiniteCutReceiving
    {C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop}
    (hR : R.IsModel) (hrec : R.HasFiniteCutReceiving)
    (hS : StageType.HasCutoffStableRecoverySchemes ξ C)
    (hA : AcquiresCalibratedContexts ξ C R hR.isStablyLawful)
    (x : (R.stableCandidate hR.isStablyLawful).Occurrence) (hx : 0 < x.arity)
    (D : StageType.{u} (blockStage (ξ + 1)) (x.arity + 1)) (hD : D ∈ x.type.cofaces)
    (γ : Ordinal.{u}) (hγ : γ < blockStage (ξ + 1)) :
    R.StablyReceivesAt hR.isStablyLawful x D γ := by
  obtain ⟨w, f, hf, hC⟩ := hA x hx D hD γ hγ
  have hface : restrictFace f (R.stableType hR.isStablyLawful w.tuple w.type w.eval_tuple) =
      some x.type := by
    rw [← isConsistent_stableCandidate hR.isConsistent hR.isCovering w.tuple _ f
      (stableCandidate_eval_of_eval w.eval_tuple), hf]
    exact x.eval_tuple
  obtain ⟨q, δ, hq⟩ := hS _ f x.type (hR.hasLegalTypes w.tuple w.type w.eval_tuple) hx hface D hD
    γ hγ hC
  exact stablyReceivesAt_of_isCutoffStableRecovery hR hrec w hf hq

end Realization

namespace Expansion

/-- **(R4) for receiving models from cutoff stable recovery**, for a calibration `C ξ` at each
`ξ < ω₁` with cutoff stable recovery (`hS`) that every receiving model at `λ_ξ` which is not
cover-hollow and has top-grade supremum `⊤` acquires (`hA`). -/
theorem ReceivingStableCappedReceiving.of_hasCutoffStableRecoverySchemes
    (C : ∀ ξ : Ordinal.{0}, ∀ ⦃m k : ℕ⦄, StageType.{0} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{0} (blockStage (ξ + 1)) (k + 1) → Ordinal.{0} → Prop)
    (hS : ∀ ξ < ω₁, StageType.HasCutoffStableRecoverySchemes ξ (C ξ))
    (hA : ∀ ξ < ω₁, ∀ ⦃M : Type w⦄ (R : Realization.{0, w} (blockStage ξ) M) (hR : R.IsModel),
      R.HasFiniteCutReceiving → ¬ R.IsCoverHollow → R.topGradeSup = ⊤ →
        Realization.AcquiresCalibratedContexts ξ (C ξ) R hR.isStablyLawful) :
    ReceivingStableCappedReceiving.{w} :=
  ⟨fun ξ _ R hξ hR hrec hnh hgrow x hx D hD γ hγ ↦
    Realization.stablyReceivesAt_of_acquiresCalibratedContexts_of_hasFiniteCutReceiving hR hrec
      (hS ξ hξ) (hA ξ hξ R hR hrec hnh hgrow) x hx D hD γ hγ⟩

/-- **(R4) for receiving models from cutoff stable recovery for the graded cap calibration** at
every `ξ < ω₁`, a finite statement about stage types (open); the acquisition is compiled
(`Realization.IsModel.acquiresCalibratedContexts_gradedCap`). -/
theorem ReceivingStableCappedReceiving.of_hasCutoffStableRecoverySchemes_gradedCap
    (h : ∀ ξ < ω₁,
      StageType.HasCutoffStableRecoverySchemes.{0} ξ (StageType.GradedCapCalibration.{0} ξ)) :
    ReceivingStableCappedReceiving.{w} :=
  .of_hasCutoffStableRecoverySchemes (fun ξ ↦ StageType.GradedCapCalibration ξ) h
    fun _ _ _ _ hR _ hnh hgrow ↦ hR.acquiresCalibratedContexts_gradedCap hnh hgrow

/-- **(R4) for receiving models from cutoff stable recovery for the margin calibration** at every
`ξ < ω₁`, a finite statement about stage types (open), whose inputs are among those of the graded
cap calibration; the acquisition is compiled
(`Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin`). -/
theorem ReceivingStableCappedReceiving.of_hasCutoffStableRecoverySchemes_gradedCapMargin
    (h : ∀ ξ < ω₁, StageType.HasCutoffStableRecoverySchemes.{0} ξ
      (StageType.GradedCapMarginCalibration.{0} ξ)) :
    ReceivingStableCappedReceiving.{w} :=
  .of_hasCutoffStableRecoverySchemes (fun ξ ↦ StageType.GradedCapMarginCalibration ξ) h
    fun _ _ _ _ hR _ hnh hgrow ↦ hR.acquiresCalibratedContexts_gradedCapMargin hnh hgrow

end Expansion

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapCoatomRelabel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.PinnedExtension
-- import VaughtConjecture.Realization.Families

/-!
# Every coatom is the first coatom after relabelling

Roadmap, Layer 3 (the coatom steps of (R2), (R3) and (R4) of the table of 3.4).

A one-point coface `d'` of a face `p` of a context `t'` along a closed coatom
`f : Fin m ↪ Fin (m + 1)` is asked to have face `p` along `Fin.castSuccEmb`.  For the permutation
`σ` of `Fin (m + 1)` with `Fin.castSuccEmb.trans σ = f`
(`StageType.exists_perm_castSuccEmb_trans`), the reindexed context `t'.reindex σ` has face `p`
along `Fin.castSuccEmb` (`StageType.reindex_mem_cofaces_of_trans_eq`).  The permutation action is
`StageType.reindex` (`VaughtConjecture.Stage.Basic`).  Each item is compiled in this repository
(theorem named).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset

namespace StageType

/-- A self-embedding of `Fin k` as a permutation. -/
noncomputable def permOfEmbedding {k : ℕ} (e : Fin k ↪ Fin k) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)

@[simp] theorem permOfEmbedding_apply {k : ℕ} (e : Fin k ↪ Fin k) (i : Fin k) :
    permOfEmbedding e i = e i :=
  rfl

/-- **Every coatom is the first coatom after relabelling**: for every embedding
`f : Fin m ↪ Fin (m + 1)` some permutation `σ` has `Fin.castSuccEmb.trans σ = f`. -/
theorem exists_perm_castSuccEmb_trans {m : ℕ} (f : Fin m ↪ Fin (m + 1)) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), Fin.castSuccEmb.trans σ.toEmbedding = f := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ Set.range f := by
    by_contra hall
    push Not at hall
    have h := Fintype.card_le_of_surjective f fun a ↦ hall a
    simp at h
  refine ⟨permOfEmbedding (Fin.Embedding.snoc f ha), Function.Embedding.ext fun i ↦ ?_⟩
  simp [Fin.Embedding.snoc_castSucc]

variable {α : Ordinal.{u}}

/-- **The relabelled context is a donor at the coatom**: if `Fin.castSuccEmb.trans σ = f` and `p`
is the face of a legal `t'` along `f`, then `t'.reindex σ` is a legal one-point coface of `p`. -/
theorem reindex_mem_cofaces_of_trans_eq {m : ℕ} {t' : StageType.{u} α (m + 1)}
    (ht' : t'.IsLegal) {f : Fin m ↪ Fin (m + 1)} {p : StageType.{u} α m}
    (hp : restrictFace f t' = some p) {σ : Equiv.Perm (Fin (m + 1))}
    (hσ : Fin.castSuccEmb.trans σ.toEmbedding = f) : t'.reindex σ ∈ p.cofaces :=
  ⟨ht'.reindex σ, by rw [restrictFace_reindex, hσ, hp]⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReceivingDetermination
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactReceiving
-- import VaughtConjecture.MainTheorem.ReceivingDomains

/-!
# (R2) and (R3) for receiving models from acquisition and cutoff determination

Roadmap, Layer 3 ((R2) and (R3) of the table of 3.4) and Layer 5 (the receiving route); semantic
contract, items 5 and 12.

(R2) and (R3) for receiving models (`Realization.ReceivingResidualReceiving`, and
`Realization.HollowReceiving` for `Realization.IsReceivingCoverHollowAtBlock`) ask for exact
one-point receiving only in models that have the finite-cut receiving property.  So the coface can
be realized by the model's own receiving, at a cutoff, instead of by generalized saturation, and
the finite statement about stage types that remains is asked only of the members of a receiving
family.  Each item below is compiled in this repository (theorem named), unless marked otherwise.

**(R2) for receiving models** (`Realization.receivingResidualReceiving_of_cutoffDetermination`):
residual acquisition (`Realization.ResidualAcquisition`) and cutoff determination
(`Realization.CutoffDetermination`) for one predicate `P` on acquired contexts give (R2) for
receiving models.  It is the argument of `Realization.residualReceiving_of_cutoffDetermination`,
with finite-cut receiving of every model at every limit stage replaced by finite-cut receiving of
the given model.

**Hollow cutoff determination** (`Realization.HollowCutoffDetermination`, in
`VaughtConjecture.Continuation.ExactReceiving`, a statement about stage
types, open for every predicate of interest): cutoff determination without the bound on the top
grade of the donor.  For every input, one coface `D'` of the context and one permitted cutoff `δ`
are chosen, and then every member of the receiving family of `D'` at `δ` with face the context
must have the donor as its face.  Scheme determination (`Realization.SchemeDetermination`, the
statement asked when the coface is realized by generalized saturation) implies it
(`Realization.HollowCutoffDetermination.of_schemeDetermination`): every member of a receiving
family lies on the scheme of the family.

**(R3) for receiving models** (`Realization.hollowReceiving_of_hollowCutoffDetermination`,
`Realization.receivingHollowReceiving_of_cutoffDetermination`): hollow acquisition
(`Realization.HollowAcquisition`) and hollow cutoff determination for one predicate give (R3) for
every predicate on realizations that implies the acquisition predicate and finite-cut receiving,
in particular for `Realization.IsReceivingCoverHollowAtBlock` from acquisition at
`Realization.IsCoverHollowAtBlock`.

The predicates of the acquired contexts (the source-gap context of (R2) and the marked-cap context
of (R3)) are not defined in this module; the two compositions are generic in the predicate, and
cutoff determination is not proved for any predicate here.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Label

namespace Realization

variable {α : Ordinal.{u}}

/-! ### (R2) for receiving models -/

/-- **(R2) for receiving models from residual acquisition and cutoff determination**, for any
predicate `P` on acquired contexts.  The coface is realized over the acquired context by the
finite-cut receiving of the given model, which (R2) for receiving models assumes; no receiving of
any other model is used. -/
theorem receivingResidualReceiving_of_cutoffDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hacq : ResidualAcquisition.{u, w} P) (hdet : CutoffDetermination.{u} P) :
    ReceivingResidualReceiving.{u, w} where
  exists_covers α M R K hα hR hrec hcore hK n t c hc d hd hdK := by
    obtain ⟨k, t', c', h, hc', hcc', hP⟩ := hacq.exists_context hα hR hcore hK t c hc
    obtain ⟨D', hD', δ, hδ, hdet'⟩ := hdet.exists_coface t' h hα (hR.isLegal _ _ hc'.eval_eq) hP
      t (restrictFace_of_covers hR.isConsistent hc hc' hcc') d hd hdK
    rw [← hcc']
    exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
      (hrec.realizesOver_receivingFamily hc' hD' hδ) hdet'

/-! ### (R3) for receiving models -/

/-- **(R3) from hollow acquisition and hollow cutoff determination**, for any predicate `P` on
acquired contexts and every predicate `H'` on realizations that implies the acquisition predicate
`H` and finite-cut receiving.  The coface is realized over the acquired context by the finite-cut
receiving of the given model. -/
theorem hollowReceiving_of_hollowCutoffDetermination
    {H H' : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hacq : HollowAcquisition.{u, w} H P) (hdet : HollowCutoffDetermination.{u} P)
    (hH : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄, H' R →
      H R ∧ R.HasFiniteCutReceiving) :
    HollowReceiving.{u, w} H' where
  exists_covers α M R hα hR hH' htop n t c hc d hd := by
    obtain ⟨k, t', c', h, hc', hcc', hP⟩ := hacq.exists_context hα hR (hH hH').1 htop t c hc
    obtain ⟨D', hD', δ, hδ, hdet'⟩ := hdet.exists_coface t' h hα (hR.isLegal _ _ hc'.eval_eq) hP
      t (restrictFace_of_covers hR.isConsistent hc hc' hcc') d hd
    rw [← hcc']
    exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
      ((hH hH').2.realizesOver_receivingFamily hc' hD' hδ) hdet'

/-- **(R3) for receiving models from hollow acquisition and hollow cutoff determination**: hollow
acquisition for cover-hollowness at a block stage and hollow cutoff determination, for one
predicate `P`, give `HollowReceiving` for `IsReceivingCoverHollowAtBlock`, the (R3) hypothesis of
the receiving route. -/
theorem receivingHollowReceiving_of_cutoffDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hacq : HollowAcquisition.{u, w} IsCoverHollowAtBlock P)
    (hdet : HollowCutoffDetermination.{u} P) :
    HollowReceiving.{u, w} IsReceivingCoverHollowAtBlock :=
  hollowReceiving_of_hollowCutoffDetermination hacq hdet fun _ _ _ h ↦ h

end Realization

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.CoatomDetermination
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapCoatomRelabel
-- import VaughtConjecture.Continuation.StableRecoveryCoatom
-- import VaughtConjecture.MainTheorem.CoatomExtensionTheorem
-- import VaughtConjecture.MainTheorem.ReceivingDetermination

/-!
# Cutoff determination at the first coatom

Roadmap, Layer 3 ((R2) and (R3) of the table of 3.4, and 3.4: the exact pinned extension); semantic
contract, items 4 and 5.

Cutoff determination (`Realization.CutoffDetermination`) and hollow cutoff determination
(`Realization.HollowCutoffDetermination`) ask, over a legal context `t'` along a root `h`, for one
coface `D'` of `t'` and one permitted cutoff `δ` such that every member of the receiving family of
`D'` at `δ` with face `t'` has the donor `d` as its face along the root.  This file reduces both to
their **coatom forms**, in which the root lies in the first coatom `Fin.castSuccEmb` and the donor
is the face of a coface `tb` of the coatom face.  Each item below is compiled in this repository
(theorem named), unless marked otherwise.

**Relabelling** (`StageType.extendPerm`, in `VaughtConjecture.Extension.Basic`;
`StageType.reindex_extendPerm_symm_mem_cofaces`, in `VaughtConjecture.Realization.Families`;
`StageType.IsDeterminedWithin.reindex_extendPerm`, in
`VaughtConjecture.Continuation.ExactReceiving`).  For a permutation `σ` of the points of `t'`,
let `τ` be its extension fixing the new point.  A coface `D''` of `t'.reindex σ` gives the coface
`D''.reindex τ⁻¹` of `t'`, and determination of `d` over `t'.reindex σ` along `h''` within the
receiving family of `D''` at `δ` gives determination of `d` over `t'` along `h''.trans σ` within
the receiving family of `D''.reindex τ⁻¹` at `δ` (receiving families reindex,
`StageType.reindex_mem_receivingFamily`).

**The coatom forms** (`Realization.CoatomCutoffDetermination`,
`Realization.HollowCoatomCutoffDetermination`, statements about stage types, open for every
predicate of interest).  The context is `t'` on `k + 1` points with the root `g.trans
Fin.castSuccEmb`, the coatom face is `p` (the face of `t'` along `Fin.castSuccEmb`), and `tb` is
any legal coface of `p` whose face along `g` followed by the new point is `d`.  One coface `D'` of
`t'` with face `tb` along `extendByLast Fin.castSuccEmb` (a completion of the coatom pair
`(t', tb)` over `p`) and one permitted cutoff `δ` are chosen for the input, and `d` must be
determined over `t'` within the receiving family of `D'` at `δ`.  The donor side `tb` is not
controlled by anything: the determination is asked only along the root.  The coatom forms are
stronger hypotheses than the original forms: they imply them (below), and no converse is claimed.
In the (R2) form `tb` ranges over every legal coface of `p`, also of top grade above `K`.  The
clause that `D'` has face `tb` is not used by the reductions below; without it the coatom form
would be an exact reformulation of the original form at the inputs whose root lies in the first
coatom, since `tb` always exists.

**The reductions** (`Realization.CoatomCutoffDetermination.cutoffDetermination`,
`Realization.HollowCoatomCutoffDetermination.hollowCutoffDetermination`).  For a predicate `P` on
contexts such that no root of an acquired context is onto and `P` is invariant under relabelling
the points of the context (with the root relabelled along), the coatom form gives the original
form.  The root lies in a closed coatom (`StageType.exists_coatom_trans_eq`); a relabelling makes
the coatom the first one (`StageType.exists_perm_castSuccEmb_trans`); the exact pinned extension
(`StageType.exists_pinned_extension`, from the coatom extension property at every stage that is
zero or a limit, `StageType.hasCoatomExtensions`) gives `tb`; the coatom form gives the coface and
the cutoff; and relabelling back gives determination over `t'`
(`Realization.CoatomCutoffDetermination.exists_coface_reindex`, the castSucc case over the
relabelled context, relabelled back).  The coatom extension property is compiled, so it is not a
hypothesis.  The castSucc cases (`Realization.CoatomCutoffDetermination.exists_coface_castSucc`,
`Realization.HollowCoatomCutoffDetermination.exists_coface_castSucc`) need no relabelling and no
invariance: they apply when the root of the acquired context already lies in the first coatom (the
lost point last, in the acquisition of (R2)).  Coatom cutoff determination is antitone in the
predicate (`Realization.CoatomCutoffDetermination.mono`).  The castSucc case of cutoff
determination is recorded as cutoff determination at the first coatom
(`Realization.FirstCoatomCutoffDetermination`, given by the coatom form,
`Realization.CoatomCutoffDetermination.firstCoatom`); the relabellings
(`Realization.FirstCoatomCutoffDetermination.exists_coface_reindex`,
`Realization.FirstCoatomCutoffDetermination.cutoffDetermination`) use only that form.  The
castSucc case uses the coatom form at one coface `tb` only, the exact pinned extension, and drops
the clause that `D'` has face `tb`; so a form asking only for `tb` of top grade at most `K`
suffices when the coatom face has top grade at most `K`
(`VaughtConjecture.MainTheorem.BoundedCoatomDetermination`).

**Not claimed.**  That the coatom forms hold for the source-gap or the marked-cap contexts: that is
the finite construction of the carrier, open.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Realization

open StageType

/-! ### The coatom forms -/

/-- **Coatom cutoff determination** for `P`, a statement about stage types: at a limit stage, over
every legal `t'` on `k + 1` points with `P K t' (g.trans Fin.castSuccEmb)` and face `p` along
`Fin.castSuccEmb`, for every legal coface `tb` of `p` whose face along `g` followed by the new
point is a donor `d` of top grade at most `K`, some coface `D'` of `t'` with face `tb` along
`extendByLast Fin.castSuccEmb` and some permitted cutoff `δ` determine `d` over `t'` along
`g.trans Fin.castSuccEmb` within the receiving family of `D'` at `δ`.  The coface and the cutoff
are chosen for the input, before any member of the family.  Not proved for any `P` here. -/
structure CoatomCutoffDetermination
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop) :
    Prop where
  /-- Every donor through a coface of the coatom face is determined at a cutoff. -/
  exists_coface ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α (k + 1))
    (g : Fin n ↪ Fin k) (p : StageType.{u} α k) :
    Order.IsSuccLimit α → t'.IsLegal → P K t' (g.trans Fin.castSuccEmb) →
      restrictFace Fin.castSuccEmb t' = some p → ∀ tb ∈ p.cofaces, ∀ d : StageType.{u} α (n + 1),
        restrictFace (extendByLast g) tb = some d → d.topGrade ≤ K →
          ∃ D' ∈ t'.cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some tb ∧
            ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
              IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d

/-- **Hollow coatom cutoff determination** for `P`: the statement of `CoatomCutoffDetermination`
without the bound on the top grade of the donor.  Not proved for any `P` here. -/
structure HollowCoatomCutoffDetermination
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop) : Prop where
  /-- Every donor through a coface of the coatom face is determined at a cutoff. -/
  exists_coface ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α (k + 1))
    (g : Fin n ↪ Fin k) (p : StageType.{u} α k) :
    Order.IsSuccLimit α → t'.IsLegal → P t' (g.trans Fin.castSuccEmb) →
      restrictFace Fin.castSuccEmb t' = some p → ∀ tb ∈ p.cofaces, ∀ d : StageType.{u} α (n + 1),
        restrictFace (extendByLast g) tb = some d →
          ∃ D' ∈ t'.cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some tb ∧
            ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
              IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d

/-- **Coatom cutoff determination is antitone in the predicate**: coatom cutoff determination for
`P` gives it for every predicate `P'` that implies `P`. -/
theorem CoatomCutoffDetermination.mono
    {P P' : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : CoatomCutoffDetermination.{u} P)
    (hP : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
      P' K t' h → P K t' h) :
    CoatomCutoffDetermination.{u} P' where
  exists_coface _ _ _ _ t' g p hα ht' hP' := hdet.exists_coface t' g p hα ht' (hP _ _ hP')

variable {α : Ordinal.{u}} {n k : ℕ}

/-- **A coface of the coatom face through the donor**: at a limit stage, for a legal `t'` with
face `p` along `Fin.castSuccEmb` and face `t` along `g.trans Fin.castSuccEmb`, every coface `d` of
`t` is the face along `extendByLast g` of a legal coface of `p` (the exact pinned extension, from
the compiled coatom extension property). -/
theorem exists_mem_cofaces_restrictFace_eq (hα : Order.IsSuccLimit α)
    {t' : StageType.{u} α (k + 1)} (ht' : t'.IsLegal) {p : StageType.{u} α k}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {g : Fin n ↪ Fin k} {t : StageType.{u} α n}
    (ht : restrictFace (g.trans Fin.castSuccEmb) t' = some t) {d : StageType.{u} α (n + 1)}
    (hd : d ∈ t.cofaces) : ∃ tb ∈ p.cofaces, restrictFace (extendByLast g) tb = some d := by
  have hpt : restrictFace g p = some t := (restrictFace_trans t' _ g hp).trans ht
  obtain ⟨tb, htb, htbp, htbd⟩ := exists_pinned_extension (hasCoatomExtensions hα.isSuccPrelimit)
    (ht'.restrictFace _ hp) hpt hd.1 hd.2
  exact ⟨tb, ⟨htb, htbp⟩, htbd⟩

/-- **The coatom form at a root in the first coatom**: coatom cutoff determination gives the
conclusion of cutoff determination at every input whose root is `g.trans Fin.castSuccEmb` and
whose first coatom is a closed face.  No relabelling and no invariance of `P` is used. -/
theorem CoatomCutoffDetermination.exists_coface_castSucc
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : CoatomCutoffDetermination.{u} P) {K : ℕ} (hα : Order.IsSuccLimit α)
    {t' : StageType.{u} α (k + 1)} (ht' : t'.IsLegal) {g : Fin n ↪ Fin k}
    (hP : P K t' (g.trans Fin.castSuccEmb)) {p : StageType.{u} α k}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {t : StageType.{u} α n}
    (ht : restrictFace (g.trans Fin.castSuccEmb) t' = some t) {d : StageType.{u} α (n + 1)}
    (hd : d ∈ t.cofaces) (hdK : d.topGrade ≤ K) :
    ∃ D' ∈ t'.cofaces, ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
      IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d := by
  obtain ⟨tb, htb, htbd⟩ := exists_mem_cofaces_restrictFace_eq hα ht' hp ht hd
  obtain ⟨D', hD', -, hrest⟩ := hdet.exists_coface t' g p hα ht' hP hp tb htb d htbd hdK
  exact ⟨D', hD', hrest⟩

/-- **Cutoff determination at the first coatom** for `P`: the conclusion of cutoff determination
(`Realization.CutoffDetermination`) at every input whose root is `g.trans Fin.castSuccEmb` and
whose first coatom is a closed face `p`.  The coatom form gives it
(`CoatomCutoffDetermination.firstCoatom`), and the relabellings below use only this form.  Not
proved for any `P` here. -/
structure FirstCoatomCutoffDetermination
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop) :
    Prop where
  /-- Every donor over the root in the first coatom is determined at a cutoff. -/
  exists_coface ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α (k + 1))
    (g : Fin n ↪ Fin k) (p : StageType.{u} α k) :
    Order.IsSuccLimit α → t'.IsLegal → P K t' (g.trans Fin.castSuccEmb) →
      restrictFace Fin.castSuccEmb t' = some p → ∀ t : StageType.{u} α n,
        restrictFace (g.trans Fin.castSuccEmb) t' = some t → ∀ d ∈ t.cofaces, d.topGrade ≤ K →
          ∃ D' ∈ t'.cofaces, ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
            IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d

/-- **Coatom cutoff determination gives cutoff determination at the first coatom**
(`CoatomCutoffDetermination.exists_coface_castSucc`). -/
theorem CoatomCutoffDetermination.firstCoatom
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : CoatomCutoffDetermination.{u} P) : FirstCoatomCutoffDetermination.{u} P where
  exists_coface _ _ _ _ _ _ _ hα ht' hP hp _ ht _ hd hdK :=
    hdet.exists_coface_castSucc hα ht' hP hp ht hd hdK

/-- **Cutoff determination at the first coatom after a relabelling**: if, after relabelling the
points of `t'` by `σ`, the root is `g.trans Fin.castSuccEmb`, `P` holds and the first coatom is a
closed face, cutoff determination at the first coatom gives the conclusion of cutoff
determination over `t'` along the root `(g.trans Fin.castSuccEmb).trans σ.toEmbedding`: the
conclusion over `t'.reindex σ`, relabelled back (`StageType.reindex_extendPerm_symm_mem_cofaces`,
`StageType.IsDeterminedWithin.reindex_extendPerm`). -/
theorem FirstCoatomCutoffDetermination.exists_coface_reindex
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : FirstCoatomCutoffDetermination.{u} P) {K : ℕ} (hα : Order.IsSuccLimit α)
    {t' : StageType.{u} α (k + 1)} (ht' : t'.IsLegal) (σ : Equiv.Perm (Fin (k + 1)))
    {g : Fin n ↪ Fin k} (hP : P K (t'.reindex σ) (g.trans Fin.castSuccEmb))
    {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb (t'.reindex σ) = some p)
    {t : StageType.{u} α n}
    (ht : restrictFace ((g.trans Fin.castSuccEmb).trans σ.toEmbedding) t' = some t)
    {d : StageType.{u} α (n + 1)} (hd : d ∈ t.cofaces) (hdK : d.topGrade ≤ K) :
    ∃ D' ∈ t'.cofaces, ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
      IsDeterminedWithin (receivingFamily D' δ) t'
        ((g.trans Fin.castSuccEmb).trans σ.toEmbedding) d := by
  obtain ⟨D'', hD'', δ, hδ, hdet''⟩ := hdet.exists_coface (t'.reindex σ) g p hα (ht'.reindex σ)
    hP hp t (by rwa [restrictFace_reindex]) d hd hdK
  exact ⟨_, reindex_extendPerm_symm_mem_cofaces hD'', δ, hδ, hdet''.reindex_extendPerm⟩

/-- **The coatom form after a relabelling**: if, after relabelling the points of `t'` by `σ`, the
root is `g.trans Fin.castSuccEmb`, `P` holds and the first coatom is a closed face, coatom cutoff
determination gives the conclusion of cutoff determination over `t'` along the root
`(g.trans Fin.castSuccEmb).trans σ.toEmbedding`: the castSucc case over `t'.reindex σ`
(`CoatomCutoffDetermination.exists_coface_castSucc`), relabelled back
(`FirstCoatomCutoffDetermination.exists_coface_reindex`). -/
theorem CoatomCutoffDetermination.exists_coface_reindex
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : CoatomCutoffDetermination.{u} P) {K : ℕ} (hα : Order.IsSuccLimit α)
    {t' : StageType.{u} α (k + 1)} (ht' : t'.IsLegal) (σ : Equiv.Perm (Fin (k + 1)))
    {g : Fin n ↪ Fin k} (hP : P K (t'.reindex σ) (g.trans Fin.castSuccEmb))
    {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb (t'.reindex σ) = some p)
    {t : StageType.{u} α n}
    (ht : restrictFace ((g.trans Fin.castSuccEmb).trans σ.toEmbedding) t' = some t)
    {d : StageType.{u} α (n + 1)} (hd : d ∈ t.cofaces) (hdK : d.topGrade ≤ K) :
    ∃ D' ∈ t'.cofaces, ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
      IsDeterminedWithin (receivingFamily D' δ) t'
        ((g.trans Fin.castSuccEmb).trans σ.toEmbedding) d :=
  hdet.firstCoatom.exists_coface_reindex hα ht' σ hP hp ht hd hdK

/-- **The hollow coatom form at a root in the first coatom**: the statement of
`CoatomCutoffDetermination.exists_coface_castSucc` without the bound on the top grade. -/
theorem HollowCoatomCutoffDetermination.exists_coface_castSucc
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : HollowCoatomCutoffDetermination.{u} P) (hα : Order.IsSuccLimit α)
    {t' : StageType.{u} α (k + 1)} (ht' : t'.IsLegal) {g : Fin n ↪ Fin k}
    (hP : P t' (g.trans Fin.castSuccEmb)) {p : StageType.{u} α k}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {t : StageType.{u} α n}
    (ht : restrictFace (g.trans Fin.castSuccEmb) t' = some t) {d : StageType.{u} α (n + 1)}
    (hd : d ∈ t.cofaces) :
    ∃ D' ∈ t'.cofaces, ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
      IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d := by
  obtain ⟨tb, htb, htbd⟩ := exists_mem_cofaces_restrictFace_eq hα ht' hp ht hd
  obtain ⟨D', hD', -, hrest⟩ := hdet.exists_coface t' g p hα ht' hP hp tb htb d htbd
  exact ⟨D', hD', hrest⟩

/-- **The root in the first coatom after relabelling**: for a legal `t'` with face `t` along a
root `h` that is not onto, some relabelling `σ` of the points of `t'` and some `g` give
`h = g.trans Fin.castSuccEmb` followed by `σ`, with the first coatom of `t'.reindex σ` a closed
face.  The root lies in a closed coatom (`StageType.exists_coatom_trans_eq`), which is the first
coatom after relabelling (`StageType.exists_perm_castSuccEmb_trans`). -/
theorem exists_perm_root_eq {t' : StageType.{u} α (k + 1)} {h : Fin n ↪ Fin (k + 1)}
    {t : StageType.{u} α n} (ht : restrictFace h t' = some t) (hns : ¬ Function.Surjective h) :
    ∃ (σ : Equiv.Perm (Fin (k + 1))) (g : Fin n ↪ Fin k) (p : StageType.{u} α k),
      (g.trans Fin.castSuccEmb).trans σ.toEmbedding = h ∧
        restrictFace Fin.castSuccEmb (t'.reindex σ) = some p := by
  have hnk : n ≤ k := by
    have hle : n ≤ k + 1 := by simpa using Fintype.card_le_of_embedding h
    refine Nat.le_of_lt_succ (lt_of_le_of_ne hle fun he ↦ hns ?_)
    exact ((Fintype.bijective_iff_injective_and_card h).mpr ⟨h.injective, by simp [he]⟩).2
  obtain ⟨g', f', hg', rfl⟩ :=
    t'.exists_coatom_trans_eq h ((restrictFace_eq_some_iff t' h).mp ht).1 hnk
  obtain ⟨σ, hσ⟩ := exists_perm_castSuccEmb_trans g'
  refine ⟨σ, f', t'.comap g' hg', ?_, ?_⟩
  · rw [Function.Embedding.trans_assoc, hσ]
  · rw [restrictFace_reindex, hσ]
    exact restrictFace_of_mem t' g' hg'

/-- **Cutoff determination from its form at the first coatom**, for a predicate `P` on contexts
whose roots are never onto (`hns`) and which is invariant under relabelling the points of the
context, with the root relabelled along (`hinv`). -/
theorem FirstCoatomCutoffDetermination.cutoffDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : FirstCoatomCutoffDetermination.{u} P)
    (hns : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
      P K t' h → ¬ Function.Surjective h)
    (hinv : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
      (σ : Equiv.Perm (Fin k)), P K t' h → P K (t'.reindex σ) (h.trans σ.symm.toEmbedding)) :
    CutoffDetermination.{u} P where
  exists_coface α K n k t' h hα ht' hP t ht d hd hdK := by
    have hs := hns t' h hP
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
      obtain ⟨x, -⟩ : ∃ x, x ∉ Set.range h := by
        by_contra! hall
        exact hs hall
      exact ⟨k - 1, by have := x.2; omega⟩
    obtain ⟨σ, g, p, rfl, hp⟩ := exists_perm_root_eq ht hs
    have hroot : ((g.trans Fin.castSuccEmb).trans σ.toEmbedding).trans σ.symm.toEmbedding =
        g.trans Fin.castSuccEmb :=
      Function.Embedding.ext fun i ↦ by simp
    have hP' := hinv t' _ σ hP
    rw [hroot] at hP'
    exact hdet.exists_coface_reindex hα ht' σ hP' hp ht hd hdK

/-- **Cutoff determination from its coatom form**, for a predicate `P` on contexts whose roots are
never onto (`hns`) and which is invariant under relabelling the points of the context, with the
root relabelled along (`hinv`).  The coatom extension property, used for the exact pinned
extension, is compiled (`StageType.hasCoatomExtensions`). -/
theorem CoatomCutoffDetermination.cutoffDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : CoatomCutoffDetermination.{u} P)
    (hns : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
      P K t' h → ¬ Function.Surjective h)
    (hinv : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
      (σ : Equiv.Perm (Fin k)), P K t' h → P K (t'.reindex σ) (h.trans σ.symm.toEmbedding)) :
    CutoffDetermination.{u} P :=
  hdet.firstCoatom.cutoffDetermination hns hinv

/-- **Hollow cutoff determination from its coatom form**, under the hypotheses of
`CoatomCutoffDetermination.cutoffDetermination` on the predicate. -/
theorem HollowCoatomCutoffDetermination.hollowCutoffDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hdet : HollowCoatomCutoffDetermination.{u} P)
    (hns : ∀ ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
      P t' h → ¬ Function.Surjective h)
    (hinv : ∀ ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
      (σ : Equiv.Perm (Fin k)), P t' h → P (t'.reindex σ) (h.trans σ.symm.toEmbedding)) :
    HollowCutoffDetermination.{u} P where
  exists_coface α n k t' h hα ht' hP t ht d hd := by
    have hs := hns t' h hP
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
      obtain ⟨x, -⟩ : ∃ x, x ∉ Set.range h := by
        by_contra! hall
        exact hs hall
      exact ⟨k - 1, by have := x.2; omega⟩
    obtain ⟨σ, g, p, rfl, hp⟩ := exists_perm_root_eq ht hs
    have hroot : ((g.trans Fin.castSuccEmb).trans σ.toEmbedding).trans σ.symm.toEmbedding =
        g.trans Fin.castSuccEmb :=
      Function.Embedding.ext fun i ↦ by simp
    have hP' := hinv t' _ σ hP
    rw [hroot] at hP'
    have ht'' : restrictFace (g.trans Fin.castSuccEmb) (t'.reindex σ) = some t := by
      rw [restrictFace_reindex]
      exact ht
    obtain ⟨D'', hD'', δ, hδ, hdet''⟩ := hdet.exists_coface_castSucc hα (ht'.reindex σ) hP' hp
      ht'' hd
    exact ⟨_, reindex_extendPerm_symm_mem_cofaces hD'', δ, hδ, hdet''.reindex_extendPerm⟩

end Realization

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.CutoffCoatomRelabel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.CutoffStableRecovery
-- import VaughtConjecture.MainTheorem.CoatomDetermination

/-!
# Cutoff stable recovery at the first coatom

Roadmap, Layer 4, output 3 of higher-stage reconstruction, and Layer 3, 3.3–3.4 ((R4) of the table
of Layer 3, and the exact pinned extension); semantic contract, items 4 and 8.

Cutoff coatom completions (`StageType.HasCutoffCoatomCompletions`, in
`VaughtConjecture.Continuation.CutoffStableRecovery`) are asked at every closed coatom `g` of the
context `T⁺`.  This file reduces them to the first coatom `Fin.castSuccEmb`, the arrangement of
the coatom extension property.  Each item below is compiled in this repository (theorem named),
unless marked otherwise.

**Relabelling** (`StageType.IsCutoffStableRecovery.reindex_extendPerm`).  For a permutation `σ` of
the points of `T⁺` and its extension `τ` fixing the new point, a carrier `(q, δ)` of cutoff stable
recovery for `T⁺.reindex σ` along `f''` gives the carrier `(q.reindex τ⁻¹, δ)` for `T⁺` along
`f''.trans σ`.  Stage reduction commutes with reindexing (`StageType.reindex_reduce`), and
receiving families reindex.

**The graded cap calibration is invariant under relabelling**
(`StageType.GradedCapCalibration.reindex`): it depends only on the labels and grades of the cells
of `T⁺`, and reindexing along a bijection keeps every cell (`Scheme.surjective_cellMap_equiv`).

**The first-coatom form** (`StageType.HasCutoffFirstCoatomCompletions`, open;
`StageType.HasCutoffFirstCoatomCompletions.hasCutoffCoatomCompletions`).  Cutoff coatom completions
at the first coatom give them at every closed coatom, for a calibration invariant under
relabelling: the coatom is the first one after relabelling
(`StageType.exists_perm_castSuccEmb_trans`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-- A root followed by the new point, then the inverse extension, is the root relabelled by the
inverse followed by the new point. -/
theorem extendByLast_trans_extendPerm_symm {n : ℕ} (σ : Equiv.Perm (Fin m)) (h : Fin n ↪ Fin m) :
    (extendByLast h).trans (extendPerm σ).symm.toEmbedding =
      extendByLast (h.trans σ.symm.toEmbedding) := by
  refine Function.Embedding.ext fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.Embedding.trans_apply, extendByLast_last, Equiv.coe_toEmbedding]
    rw [Equiv.symm_apply_eq, extendPerm_last]
  | cast i => simp [extendPerm_symm_castSucc]

/-- **Cutoff stable recovery relabels**: a carrier `(q, δ)` for `T⁺.reindex σ` along `f''` gives
the carrier `(q.reindex τ⁻¹, δ)` for `T⁺` along `f''.trans σ`, for the extension `τ` of `σ` fixing
the new point. -/
theorem IsCutoffStableRecovery.reindex_extendPerm {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {σ : Equiv.Perm (Fin m)} {f'' : Fin k ↪ Fin m}
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    {q : StageType.{u} (blockStage ξ) (m + 1)} {δ : Label.{u}}
    (h : (Tp.reindex σ).IsCutoffStableRecovery f'' D γ q δ) :
    Tp.IsCutoffStableRecovery (f''.trans σ.toEmbedding) D γ (q.reindex (extendPerm σ).symm) δ := by
  obtain ⟨hq, hδ, hrec⟩ := h
  refine ⟨reindex_extendPerm_symm_mem_cofaces (by rwa [reindex_reduce]), hδ, fun Q' hQ' hQ'T ↦ ?_⟩
  have hQ'' := reindex_mem_receivingFamily (extendPerm σ) hQ'
  rw [reindex_reindex, Equiv.self_trans_symm, reindex_refl, reindex_reduce] at hQ''
  have hface : restrictFace Fin.castSuccEmb (Q'.reindex (extendPerm σ)) = some (Tp.reindex σ) := by
    rw [restrictFace_reindex, castSuccEmb_trans_extendPerm, ← restrictFace_trans Q' _ _ hQ'T,
      restrictFace_equiv]
  obtain ⟨Q, hQ, hS, hl⟩ := hrec _ hQ'' hface
  refine ⟨Q, ?_, hS, hl⟩
  rwa [restrictFace_reindex, extendByLast_trans_extendPerm] at hQ

/-- **The graded cap calibration is invariant under relabelling**: it depends only on the labels
and the grades of the cells of `T⁺`, which reindexing along a bijection keeps. -/
theorem GradedCapCalibration.reindex {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    (h : GradedCapCalibration ξ Tp f D γ) (σ : Equiv.Perm (Fin m)) (f' : Fin k ↪ Fin m) :
    GradedCapCalibration ξ (Tp.reindex σ) f' D γ := by
  have hcell (b : Fin Tp.card) : ∃ b' : Fin (Tp.reindex σ).card,
      (Tp.reindex σ).label b' = Tp.label b ∧
        (Tp.reindex σ).toCellScheme.grade b' = Tp.toCellScheme.grade b := by
    obtain ⟨b', rfl⟩ := Tp.toScheme.surjective_cellMap_equiv σ b
    exact ⟨b', rfl, rfl⟩
  obtain ⟨b, hb, hk, hγ, href⟩ := h
  obtain ⟨b', hb'l, hb'g⟩ := hcell b
  refine ⟨b', ?_, ?_, ?_, fun j o ho ↦ ?_⟩
  · rw [hb'l, hb'g]
    exact hb
  · rwa [hb'g]
  · rwa [hb'g]
  · obtain ⟨μ, n, i, a, hμ, ho', hn, hi, ha, hal⟩ := href j o ho
    obtain ⟨a', ha'l, ha'g⟩ := hcell a
    exact ⟨μ, n, i, a', hμ, ho', hb'g ▸ hn, hb'g ▸ hi, by rw [ha'g, hb'g]; exact ha,
      ha'l.trans hal⟩

variable (ξ) in
/-- **Cutoff completions at the first coatom for a calibration `C`** (a named statement; open):
the statement of `StageType.HasCutoffCoatomCompletions` at the first coatom `Fin.castSuccEmb` of
`T⁺`, the arrangement of the coatom extension property.  For every legal `T⁺` on `m + 1` points
with face `p` along `Fin.castSuccEmb`, legal coface `tb` of `p`, embedding `f` of `k > 0` points
with face `P` of `p`, coface `D` of `P` that is the face of `tb` along `f` followed by the new
point, and `γ < λ_{ξ+1}` with `C T⁺ (f.trans Fin.castSuccEmb) D γ`, there are a coface `q` of
`T⁺↓λ_ξ` with face `tb↓λ_ξ` along `extendByLast Fin.castSuccEmb` and a cutoff `δ` carrying cutoff
stable recovery for `T⁺`, `f.trans Fin.castSuccEmb`, `D` and `γ`.  The carrier is chosen for the
input, before any stage type of the class. -/
def HasCutoffFirstCoatomCompletions
    (C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop) : Prop :=
  ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) (m + 1))
    (p : StageType.{u} (blockStage (ξ + 1)) m) (tb : StageType.{u} (blockStage (ξ + 1)) (m + 1))
    (f : Fin k ↪ Fin m) (P : StageType.{u} (blockStage (ξ + 1)) k),
    Tp.IsLegal → restrictFace Fin.castSuccEmb Tp = some p → tb ∈ p.cofaces → 0 < k →
    restrictFace f p = some P → ∀ D ∈ P.cofaces, restrictFace (extendByLast f) tb = some D →
      ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) → C Tp (f.trans Fin.castSuccEmb) D γ →
        ∃ (q : StageType.{u} (blockStage ξ) (m + 2)) (δ : Label.{u}),
          restrictFace (extendByLast Fin.castSuccEmb) q =
              some (tb.reduce (isSuccPrelimit_blockStage ξ)) ∧
            Tp.IsCutoffStableRecovery (f.trans Fin.castSuccEmb) D γ q δ

/-- **Cutoff coatom completions from the first coatom**, for a calibration `C` invariant under
relabelling the points of `T⁺` with the root relabelled along (`hinv`). -/
theorem HasCutoffFirstCoatomCompletions.hasCutoffCoatomCompletions
    {C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop}
    (hinv : ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
      (D : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (γ : Ordinal.{u}) (σ : Equiv.Perm (Fin m)),
      C Tp f D γ → C (Tp.reindex σ) (f.trans σ.symm.toEmbedding) D γ)
    (h : HasCutoffFirstCoatomCompletions ξ C) : HasCutoffCoatomCompletions ξ C := by
  intro m k Tp g p tb f P hT hp htb hk hP D hD htbD γ hγ hC
  obtain ⟨σ, hσ⟩ := exists_perm_castSuccEmb_trans g
  have hp'' : restrictFace Fin.castSuccEmb (Tp.reindex σ) = some p := by
    rw [restrictFace_reindex, hσ, hp]
  have hroot : (f.trans g).trans σ.symm.toEmbedding = f.trans Fin.castSuccEmb :=
    Function.Embedding.ext fun i ↦ by simp [← hσ]
  have hC'' := hinv Tp _ D γ σ hC
  rw [hroot] at hC''
  obtain ⟨q, δ, hqtb, hq⟩ :=
    h (Tp.reindex σ) p tb f P (hT.reindex σ) hp'' htb hk hP D hD htbD γ hγ hC''
  have hroot' : (f.trans Fin.castSuccEmb).trans σ.toEmbedding = f.trans g := by
    rw [Function.Embedding.trans_assoc, hσ]
  refine ⟨q.reindex (extendPerm σ).symm, δ, ?_, hroot' ▸ hq.reindex_extendPerm⟩
  have hg : g.trans σ.symm.toEmbedding = Fin.castSuccEmb :=
    Function.Embedding.ext fun i ↦ by simp [← hσ]
  rw [restrictFace_reindex, extendByLast_trans_extendPerm_symm, hg, hqtb]

/-- **Cutoff stable recovery for the graded cap calibration from first-coatom completions**: the
graded cap calibration is invariant under relabelling and forces a private point. -/
theorem HasCutoffFirstCoatomCompletions.hasCutoffStableRecoverySchemes_gradedCap
    (h : HasCutoffFirstCoatomCompletions ξ (GradedCapCalibration ξ)) :
    HasCutoffStableRecoverySchemes ξ (GradedCapCalibration ξ) :=
  (h.hasCutoffCoatomCompletions fun _ _ _ _ _ _ σ hC ↦
    hC.reindex σ _).hasCutoffStableRecoverySchemes fun _ _ _ _ _ _ hC ↦ hC.lt

/-- **The margin calibration is invariant under relabelling**: like the graded cap calibration, it
depends only on the labels and the grades of the cells of `T⁺`. -/
theorem GradedCapMarginCalibration.reindex {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    (h : GradedCapMarginCalibration ξ Tp f D γ) (σ : Equiv.Perm (Fin m)) (f' : Fin k ↪ Fin m) :
    GradedCapMarginCalibration ξ (Tp.reindex σ) f' D γ := by
  have hcell (b : Fin Tp.card) : ∃ b' : Fin (Tp.reindex σ).card,
      (Tp.reindex σ).label b' = Tp.label b ∧
        (Tp.reindex σ).toCellScheme.grade b' = Tp.toCellScheme.grade b := by
    obtain ⟨b', rfl⟩ := Tp.toScheme.surjective_cellMap_equiv σ b
    exact ⟨b', rfl, rfl⟩
  obtain ⟨b, hb, hk, ⟨R, hR, hγ⟩, ⟨a, i, hi, ha, hal⟩, href⟩ := h
  obtain ⟨b', hb'l, hb'g⟩ := hcell b
  obtain ⟨a', ha'l, ha'g⟩ := hcell a
  refine ⟨b', ?_, ?_, ⟨R, hb'g ▸ hR, hγ⟩, ⟨a', i, hb'g ▸ hi, by rw [ha'g, hb'g]; exact ha,
    ha'l.trans hal⟩, fun j o ho ↦ ?_⟩
  · rw [hb'l, hb'g]
    exact hb
  · rwa [hb'g]
  · obtain ⟨μ, n, i, c, hμ, ho', hn, hi, hc, hcl⟩ := href j o ho
    obtain ⟨c', hc'l, hc'g⟩ := hcell c
    exact ⟨μ, n, i, c', hμ, ho', hb'g ▸ hn, hb'g ▸ hi, by rw [hc'g, hb'g]; exact hc,
      hc'l.trans hcl⟩

/-- **First-coatom completions for the graded cap calibration give them for the margin
calibration**: the inputs of the margin calibration are inputs of the graded cap calibration
(`StageType.GradedCapMarginCalibration.gradedCapCalibration`). -/
theorem HasCutoffFirstCoatomCompletions.gradedCapMargin
    (h : HasCutoffFirstCoatomCompletions ξ (GradedCapCalibration ξ)) :
    HasCutoffFirstCoatomCompletions ξ (GradedCapMarginCalibration ξ) :=
  fun _ _ Tp p tb f P hT hp htb hk hP D hD htbD γ hγ hC ↦
    h Tp p tb f P hT hp htb hk hP D hD htbD γ hγ hC.gradedCapCalibration

/-- **Cutoff stable recovery for the margin calibration from first-coatom completions**: the
margin calibration is invariant under relabelling and forces a private point. -/
theorem HasCutoffFirstCoatomCompletions.hasCutoffStableRecoverySchemes_gradedCapMargin
    (h : HasCutoffFirstCoatomCompletions ξ (GradedCapMarginCalibration ξ)) :
    HasCutoffStableRecoverySchemes ξ (GradedCapMarginCalibration ξ) :=
  (h.hasCutoffCoatomCompletions fun _ _ _ _ _ _ σ hC ↦
    hC.reindex σ _).hasCutoffStableRecoverySchemes fun _ _ _ _ _ _ hC ↦
      hC.gradedCapCalibration.lt

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.GrowthRelabel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.CutoffCoatomRelabel
-- import VaughtConjecture.Continuation.GrowthRelativeLift

/-!
# Growth carriers under relabelling

Roadmap, Layer 3 ((R3) and (R4), the growth carrier at a calibrated context).

A growth carrier for a context scheme `C` on `J` points and a donor scheme `P` along a root `e` is
a legal scheme on `J + 1` points with `C` and `P` as literal faces (`GrowthCarrier`).  For a
permutation `σ` of the points of the context, let `τ` be its extension fixing the new point
(`StageType.extendPerm`).  A carrier for the relabelled context `C.comap σ` along a root `e''`
gives, reindexed along `τ⁻¹`, a carrier for `C` along `e''.trans σ`
(`GrowthCarrier.relabel`): the context face along the first points is `C` itself and the donor
face along the root followed by the new point is `P` itself, both literally.

Reindexing along a bijection keeps every cell, with its rows (`Scheme.surjective_cellMap_equiv`),
so lawful sections correspond (`CellScheme.Rows.isLawful_comap_equiv_iff`), and the cells of the
two faces correspond with their positions (`GrowthCarrier.relabel_contextCell`,
`GrowthCarrier.relabel_donorCell`).  Hence **recovery is transported**
(`GrowthCarrier.Recovers.relabel`): if the relabelled carrier recovers `ρ` from the section `s`
read along the cell map of `σ`, the carrier for `C` recovers `ρ` from `s`.

**The surjective root.**  Calibrated requests (`StageType.GrowthRequests.Calibrated`) have a cap of
full scope whose grade, the threshold, is at least `n + 1`; grades are at most the number of points,
so `n < k` and the root is not onto (`StageType.GrowthRequests.Calibrated.lt`,
`StageType.GrowthRequests.Calibrated.not_surjective`).  The same holds for the hollow reference
calibration (`StageType.HollowReferenceCalibration'.not_surjective`), whose marked cap has grade
above `j + 1` for an enlarged root on `j ≥ n` points.  So every contract of the chain of record is
vacuous at a surjective root: no carrier is asked for there.

## References

Reindexing of stage types is [Kni26, Definition 3.1.2]; the growth construction is that of
[Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset StageType

namespace Scheme

variable {N m k : ℕ} (S : Scheme.{u} N)

/-- **Cells of a face of a face**: the cell of `S` under a cell of the face along `g` of the face
along `f` is the cell of the face of `S` along the composite, at the same position. -/
theorem cellMap_faceCell_comap (f : Fin m ↪ Fin N) (g : Fin k ↪ Fin m) {U : Scheme.{u} k}
    (hg : (S.comap f).comap g = U) (x : Fin U.card) :
    S.cellMap f ((S.comap f).faceCell g hg x) =
      S.faceCell (g.trans f) ((S.comap_comap f g).symm.trans hg) x := by
  subst hg
  exact S.cellMap_cellMap f g rfl

/-- The cells of the faces along equal embeddings agree. -/
theorem faceCell_congr {f f' : Fin m ↪ Fin N} (hf : f = f') {U : Scheme.{u} m}
    (h : S.comap f = U) (h' : S.comap f' = U) (x : Fin U.card) :
    S.faceCell f h x = S.faceCell f' h' x := by
  subst hf
  rfl

/-- The face along the identity has the cells themselves. -/
theorem faceCell_refl (h : S.comap (Function.Embedding.refl (Fin N)) = S) (x : Fin S.card) :
    S.faceCell (Function.Embedding.refl (Fin N)) h x = x :=
  (S.cellMap_eq_of_strictMono _ strictMono_id
    (fun d ↦ by simp [Function.Embedding.coe_refl]) rfl).symm

/-- **Reindexing back**: along a permutation `σ`, the face along `σ⁻¹` of the reindexed scheme is
the scheme itself, and its cell at the image of a cell `y` under the cell map of `σ` is `y`. -/
theorem faceCell_symm_cellMap (σ : Equiv.Perm (Fin N))
    (h : (S.comap σ.toEmbedding).comap σ.symm.toEmbedding = S)
    (y : Fin (S.comap σ.toEmbedding).card) :
    (S.comap σ.toEmbedding).faceCell σ.symm.toEmbedding h (S.cellMap σ.toEmbedding y) = y := by
  have hrefl : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl (Fin N) :=
    Function.Embedding.ext fun i ↦ by simp
  apply (S.cellMap σ.toEmbedding).injective
  rw [S.cellMap_faceCell_comap, S.faceCell_congr hrefl _ (by rw [comap_refl]), faceCell_refl]

/-- **Reindexing back**, for a scheme equal to the reindexed scheme: the cell at the image of `y`
is `y`, at the same position. -/
theorem faceCell_symm_cellMap_of_eq (σ : Equiv.Perm (Fin N)) {D : Scheme.{u} N}
    (hD : D = S.comap σ.toEmbedding) (h : D.comap σ.symm.toEmbedding = S)
    (y : Fin (S.comap σ.toEmbedding).card) :
    D.faceCell σ.symm.toEmbedding h (S.cellMap σ.toEmbedding y) =
      Fin.cast (congrArg Scheme.card hD).symm y := by
  subst hD
  exact S.faceCell_symm_cellMap σ h y

/-- Restriction along a permutation and then its inverse is the identity. -/
theorem comap_symm_comap (σ : Equiv.Perm (Fin N)) :
    (S.comap σ.toEmbedding).comap σ.symm.toEmbedding = S := by
  rw [comap_comap, show σ.symm.toEmbedding.trans σ.toEmbedding =
    Function.Embedding.refl (Fin N) from Function.Embedding.ext fun i ↦ by simp, comap_refl]

/-- **Lawful sections along a permutation**: the cell map of a permutation of the points is a
bijection of the cells, and a labelling of the cells of `S` is lawful exactly when its reading
along the cell map is lawful for the reindexed scheme. -/
theorem isLawful_comap_perm_iff (σ : Equiv.Perm (Fin N)) (x : Fin S.card → Label.{u}) :
    (S.comap σ.toEmbedding).rows.IsLawful (fun i ↦ x (S.cellMap σ.toEmbedding i)) ↔
      S.rows.IsLawful x := by
  let φ : Fin (S.comap σ.toEmbedding).card ≃ Fin S.card :=
    Equiv.ofBijective (S.cellMap σ.toEmbedding)
      ⟨(S.cellMap σ.toEmbedding).injective, S.surjective_cellMap_equiv σ⟩
  exact CellScheme.Rows.isLawful_comap_equiv_iff (R := S.rows) (e := φ)
    (S.isLowerEmbedding_comap σ.toEmbedding)

end Scheme

namespace GrowthCarrier

variable {J n : ℕ} {C : Scheme.{u} J} {P : Scheme.{u} (n + 1)}

/-- **The relabelled carrier**: a growth carrier for the relabelled context `C.comap σ` along
`e''`, reindexed along the inverse of the extension of `σ` fixing the new point, is a growth
carrier for `C` along `e''.trans σ`, with literal faces. -/
noncomputable def relabel (σ : Equiv.Perm (Fin J)) {e'' : Fin n ↪ Fin J}
    (G : GrowthCarrier (C.comap σ.toEmbedding) P e'') :
    GrowthCarrier C P (e''.trans σ.toEmbedding) where
  scheme := G.scheme.comap (extendPerm σ).symm.toEmbedding
  isLegal := G.isLegal.reindex _
  context_mem := by
    rw [Scheme.mem_comap_faces, map_map, castSuccEmb_trans_extendPerm_symm, ← map_map,
      map_univ_equiv]
    exact G.context_mem
  comap_context := by
    rw [Scheme.comap_comap, castSuccEmb_trans_extendPerm_symm, ← Scheme.comap_comap,
      G.comap_context, Scheme.comap_symm_comap]
  donor_mem := by
    rw [Scheme.mem_comap_faces, map_map, extendByLast_trans_extendPerm_symm,
      show (e''.trans σ.toEmbedding).trans σ.symm.toEmbedding = e'' from
        Function.Embedding.ext fun i ↦ by simp]
    exact G.donor_mem
  comap_donor := by
    rw [Scheme.comap_comap, extendByLast_trans_extendPerm_symm,
      show (e''.trans σ.toEmbedding).trans σ.symm.toEmbedding = e'' from
        Function.Embedding.ext fun i ↦ by simp]
    exact G.comap_donor

variable (σ : Equiv.Perm (Fin J)) {e'' : Fin n ↪ Fin J}
  (G : GrowthCarrier (C.comap σ.toEmbedding) P e'')

/-- The scheme of the relabelled carrier is the carrier reindexed along the inverse extension. -/
theorem relabel_scheme :
    (G.relabel σ).scheme = G.scheme.comap (extendPerm σ).symm.toEmbedding :=
  rfl

/-- **The donor cells correspond**: the cell of the carrier under a donor cell of the relabelled
carrier is the donor cell of the carrier at the same position. -/
theorem relabel_donorCell (j : Fin P.card) :
    G.scheme.cellMap (extendPerm σ).symm.toEmbedding
        ((G.relabel σ).scheme.faceCell (extendByLast (e''.trans σ.toEmbedding))
          (G.relabel σ).comap_donor j) =
      G.scheme.faceCell (extendByLast e'') G.comap_donor j := by
  refine (G.scheme.cellMap_faceCell_comap _ _ (G.relabel σ).comap_donor j).trans ?_
  refine G.scheme.faceCell_congr ?_ _ _ j
  rw [extendByLast_trans_extendPerm_symm]
  congr 1
  exact Function.Embedding.ext fun i ↦ by simp

/-- **The context cells correspond**: the cell of the carrier under the context cell of the
relabelled carrier at the image of a cell `y` of `C.comap σ` under the cell map of `σ` is the
context cell of the carrier at `y`. -/
theorem relabel_contextCell (y : Fin (C.comap σ.toEmbedding).card) :
    G.scheme.cellMap (extendPerm σ).symm.toEmbedding
        ((G.relabel σ).scheme.faceCell Fin.castSuccEmb (G.relabel σ).comap_context
          (C.cellMap σ.toEmbedding y)) =
      G.scheme.faceCell Fin.castSuccEmb G.comap_context y := by
  refine (G.scheme.cellMap_faceCell_comap _ _ (G.relabel σ).comap_context _).trans ?_
  have h2 : (G.scheme.comap Fin.castSuccEmb).comap σ.symm.toEmbedding = C := by
    rw [G.comap_context, Scheme.comap_symm_comap]
  rw [G.scheme.faceCell_congr (castSuccEmb_trans_extendPerm_symm σ) _
      ((G.scheme.comap_comap _ _).symm.trans h2),
    ← G.scheme.cellMap_faceCell_comap Fin.castSuccEmb σ.symm.toEmbedding h2]
  exact congrArg (G.scheme.cellMap Fin.castSuccEmb)
    (C.faceCell_symm_cellMap_of_eq σ G.comap_context h2 y)

/-- **Sections read back**: every lawful section of the relabelled carrier is read along the
bijection of the cells from a lawful section of the carrier. -/
theorem exists_isLawful_relabel {v : Fin (G.relabel σ).scheme.card → Label.{u}}
    (hv : (G.relabel σ).scheme.rows.IsLawful v) :
    ∃ w : Fin G.scheme.card → Label.{u}, G.scheme.rows.IsLawful w ∧
      ∀ i, w (G.scheme.cellMap (extendPerm σ).symm.toEmbedding i) = v i := by
  let f := (extendPerm σ).symm.toEmbedding
  let φ : Fin (G.relabel σ).scheme.card ≃ Fin G.scheme.card :=
    Equiv.ofBijective (G.scheme.cellMap f)
      ⟨(G.scheme.cellMap f).injective, G.scheme.surjective_cellMap_equiv _⟩
  let w : Fin G.scheme.card → Label.{u} := fun x ↦ v (φ.symm x)
  have hwv (i : Fin (G.relabel σ).scheme.card) : w (G.scheme.cellMap f i) = v i :=
    congrArg v (φ.symm_apply_apply i)
  have hfun : (fun i : Fin (G.scheme.comap f).card ↦ w (G.scheme.cellMap f i)) = v :=
    funext hwv
  refine ⟨w, (G.scheme.isLawful_comap_perm_iff (extendPerm σ).symm w).mp ?_, hwv⟩
  rw [hfun]
  exact hv

/-- **Recovery in the face formulation**: a carrier recovers `ρ` from `s` exactly when every lawful
section equal to `s` at the context cells satisfies `ρ` at the donor cells. -/
theorem recovers_iff {e : Fin n ↪ Fin J} (G : GrowthCarrier C P e) (s : Fin C.card → Label.{u})
    (ρ : Fin P.card → Label.{u} → Prop) :
    G.Recovers s ρ ↔ ∀ v : Fin G.scheme.card → Label.{u}, G.scheme.rows.IsLawful v →
      (∀ x, v (G.scheme.faceCell Fin.castSuccEmb G.comap_context x) = s x) →
      ∀ j, ρ j (v (G.scheme.faceCell (extendByLast e) G.comap_donor j)) := by
  constructor
  · intro h v hv hctx j
    exact h v hv (fun i x hix ↦ (congrArg v (congrArg _ (Fin.ext hix))).trans (hctx x)) _ j rfl
  · intro h v hv hctx i j hij
    have := h v hv (fun x ↦ hctx _ x rfl) j
    rwa [show G.scheme.faceCell (extendByLast e) G.comap_donor j =
      G.scheme.cellMap (extendByLast e) i from
        congrArg (G.scheme.cellMap (extendByLast e)) (Fin.ext hij.symm)] at this

/-- **Recovery is transported along a relabelling**: if the carrier for the relabelled context
recovers `ρ` from the section `s` read along the cell map of `σ`, the relabelled carrier recovers
`ρ` from `s`.  A lawful section of the relabelled carrier is read back along the bijection of the
cells; the context and donor cells correspond (`GrowthCarrier.relabel_contextCell`,
`GrowthCarrier.relabel_donorCell`). -/
theorem Recovers.relabel {s : Fin C.card → Label.{u}} {ρ : Fin P.card → Label.{u} → Prop}
    (h : G.Recovers (fun y ↦ s (C.cellMap σ.toEmbedding y)) ρ) : (G.relabel σ).Recovers s ρ := by
  rw [recovers_iff] at h ⊢
  intro v hv hctx j
  obtain ⟨w, hw, hwv⟩ := G.exists_isLawful_relabel σ hv
  have hd := h w hw (fun y ↦
    (congrArg w (relabel_contextCell σ G y)).symm.trans ((hwv _).trans (hctx _))) j
  have e1 : w (G.scheme.faceCell (extendByLast e'') G.comap_donor j) =
      v ((G.relabel σ).scheme.faceCell (extendByLast (e''.trans σ.toEmbedding))
        (G.relabel σ).comap_donor j) :=
    (congrArg w (relabel_donorCell σ G j)).symm.trans (hwv _)
  rwa [e1] at hd

end GrowthCarrier

/-! ### The surjective root -/

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- **Calibrated requests leave a point off the root**: the threshold is the grade of the cap, at
most the number `k` of points, and at least `n + 1`. -/
theorem GrowthRequests.Calibrated.lt {t' : StageType.{u} α k} {e : Fin n ↪ Fin k}
    {p : StageType.{u} α n} {hte : restrictFace e t' = some p} {d : StageType.{u} α (n + 1)}
    {Q : GrowthRequests t' d.toScheme} (hQ : Q.Calibrated hte) : n < k := by
  have h1 := hQ.arity
  have h2 : Q.threshold ≤ k := t'.grade_le Q.cap
  omega

/-- A root on fewer points than the context is not onto. -/
theorem not_surjective_of_lt {e : Fin n ↪ Fin k} (h : n < k) : ¬ Function.Surjective e := by
  intro hs
  have := Fintype.card_le_of_surjective e hs
  simp only [Fintype.card_fin] at this
  omega

/-- **Under calibrated requests the root is not onto**: the contracts of the chain of record
(`StageType.HasAdmittedGrowthCarriers`, `StageType.HasRecognizingGrowthCarriers`,
`StageType.HasLadderGrowthCarriers`) ask for nothing at a surjective root. -/
theorem GrowthRequests.Calibrated.not_surjective {t' : StageType.{u} α k} {e : Fin n ↪ Fin k}
    {p : StageType.{u} α n} {hte : restrictFace e t' = some p} {d : StageType.{u} α (n + 1)}
    {Q : GrowthRequests t' d.toScheme} (hQ : Q.Calibrated hte) : ¬ Function.Surjective e :=
  not_surjective_of_lt hQ.lt

/-- **The hollow reference calibration leaves two points off the root**: the marked cap has grade
above `j + 1` for the enlarged root on `j ≥ n` points, and at most `k`. -/
theorem HollowReferenceCalibration'.add_one_lt {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (hC : HollowReferenceCalibration' t' h d) : n + 1 < k := by
  obtain ⟨j, g, h₀, c, r, -, ⟨-, -, hcg, -⟩, -⟩ := hC
  have hnj : n ≤ j := by simpa using Fintype.card_le_of_embedding h₀
  have := t'.grade_le c
  omega

/-- **Under the hollow reference calibration the root is not onto**. -/
theorem HollowReferenceCalibration'.not_surjective {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (hC : HollowReferenceCalibration' t' h d) :
    ¬ Function.Surjective h :=
  not_surjective_of_lt (by have := hC.add_one_lt; omega)

/-- **Under the hollow reference calibration the donor's top grade is at most the context's**:
the donor's grades are at most `n + 1`, below the grade of the marked cap, which is labelled `⊤`. -/
theorem HollowReferenceCalibration'.topGrade_le {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (hC : HollowReferenceCalibration' t' h d) :
    d.topGrade ≤ t'.topGrade := by
  obtain ⟨j, g, h₀, c, r, -, ⟨hcap, -, hcg, -⟩, -⟩ := hC
  have hnj : n ≤ j := by simpa using Fintype.card_le_of_embedding h₀
  have hct : t'.toCellScheme.grade c ≤ t'.topGrade := grade_le_topGrade hcap.2.1
  exact topGrade_le_iff.mpr fun i _ ↦ by have := d.grade_le i; omega

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.GrowthRelabelRequests
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.GrowthRelabel
-- import VaughtConjecture.Continuation.GrowthRecognition

/-!
# Requests and recognition under relabelling

Roadmap, Layer 3 ((R3) and (R4), the growth carrier at a calibrated context).

For a permutation `σ` of the points of a context `t'`, the cell map of `σ` is a bijection from the
cells of `t'.reindex σ` onto the cells of `t'`, keeping labels, grades, scopes up to `σ` and rows
(`StageType.rowAt_reindex`, `StageType.mem_below_reindex_iff`); its inverse is
`StageType.reindexCell`.  Requests at `t'` (`StageType.GrowthRequests`) are carried to requests at
`t'.reindex σ` by moving the cap, the marker and the references along it
(`StageType.GrowthRequests.reindex`); the donor side is untouched.

* `StageType.GrowthRequests.threshold_reindex`: the threshold is kept.
* `StageType.GrowthRequests.correctAt_reindex_iff`: **the relation of the requests is invariant**:
  it holds at the relabelled requests for a section read along the cell map exactly when it holds
  at the original requests for the section.
* `StageType.GrowthRequests.admitsOnClass_reindex_iff`: **admission on the exact class is
  invariant**, the exact class of `t'.reindex σ` below the relabelled cap being that of `t'` below
  the cap.
* `GrowthCarrier.Recognizes.relabel`: **recognition is transported**: if a carrier for the
  relabelled context recognizes the relabelled requests, the relabelled carrier
  (`GrowthCarrier.relabel`) recognizes the original requests.

## References

Reindexing of stage types is [Kni26, Definition 3.1.2]; the growth construction is that of
[Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- The **cell of the relabelled type** over a cell of `t'`: the inverse of the cell map of a
permutation `σ` of the points, which is a bijection of the cells. -/
noncomputable def reindexCell (t' : StageType.{u} α k) (σ : Equiv.Perm (Fin k)) :
    Fin t'.card ≃ Fin (t'.reindex σ).card :=
  (Equiv.ofBijective (t'.toScheme.cellMap σ.toEmbedding)
    ⟨(t'.toScheme.cellMap σ.toEmbedding).injective, t'.toScheme.surjective_cellMap_equiv σ⟩).symm

variable (t' : StageType.{u} α k) (σ : Equiv.Perm (Fin k))

@[simp] theorem cellMap_reindexCell (x : Fin t'.card) :
    t'.toScheme.cellMap σ.toEmbedding (t'.reindexCell σ x) = x :=
  Equiv.apply_symm_apply (Equiv.ofBijective (t'.toScheme.cellMap σ.toEmbedding)
    ⟨(t'.toScheme.cellMap σ.toEmbedding).injective, t'.toScheme.surjective_cellMap_equiv σ⟩) x

@[simp] theorem reindexCell_cellMap (y : Fin (t'.reindex σ).card) :
    t'.reindexCell σ (t'.toScheme.cellMap σ.toEmbedding y) = y :=
  Equiv.symm_apply_apply (Equiv.ofBijective (t'.toScheme.cellMap σ.toEmbedding)
    ⟨(t'.toScheme.cellMap σ.toEmbedding).injective, t'.toScheme.surjective_cellMap_equiv σ⟩) y

/-- The cells below a relabelled cell are the relabelled cells below it. -/
theorem reindexCell_mem_below_iff (x c : Fin t'.card) :
    t'.reindexCell σ x ∈ (t'.reindex σ).toCellScheme.below
        ((t'.reindex σ).toCellScheme.gradedIndex (t'.reindexCell σ c)) ↔
      x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex c) := by
  rw [mem_below_reindex_iff, cellMap_reindexCell, cellMap_reindexCell]

/-- The grade of a relabelled cell is its grade. -/
@[simp] theorem grade_reindexCell (x : Fin t'.card) :
    (t'.reindex σ).toCellScheme.grade (t'.reindexCell σ x) = t'.toCellScheme.grade x := by
  conv_rhs => rw [← cellMap_reindexCell t' σ x]
  rfl

/-- The label of a relabelled cell is its label. -/
@[simp] theorem label_reindexCell (x : Fin t'.card) :
    (t'.reindex σ).label (t'.reindexCell σ x) = t'.label x := by
  rw [reindex_label, cellMap_reindexCell]

namespace GrowthRequests

variable {t'} {D : Scheme.{u} (n + 1)} (Q : GrowthRequests t' D)

/-- **The relabelled requests** at `t'.reindex σ`: the cap, the marker and the references moved
along the inverse of the cell map of `σ`; the offsets and the donor cells unchanged. -/
noncomputable def reindex : GrowthRequests (t'.reindex σ) D where
  cap := t'.reindexCell σ Q.cap
  marker := t'.reindexCell σ Q.marker
  markerOffset := Q.markerOffset
  bottoms := Q.bottoms
  exacts := Q.exacts
  highs := Q.highs
  ref j := t'.reindexCell σ (Q.ref j)
  offset := Q.offset

/-- The threshold of the relabelled requests is the threshold. -/
@[simp] theorem threshold_reindex : (Q.reindex σ).threshold = Q.threshold :=
  grade_reindexCell t' σ Q.cap

/-- **The relation of the requests is invariant under relabelling**: it holds at the relabelled
requests for a section read along the cell map of `σ` exactly when it holds at the requests for
the section. -/
theorem correctAt_reindex_iff (s : Fin t'.card → Label.{u}) (j : Fin D.card) (ℓ : Label.{u}) :
    (Q.reindex σ).CorrectAt (fun y ↦ s (t'.toScheme.cellMap σ.toEmbedding y)) j ℓ ↔
      Q.CorrectAt s j ℓ := by
  unfold CorrectAt readExact readMarker
  rw [threshold_reindex]
  simp only [reindex, cellMap_reindexCell]

/-- **Admission on the exact class is invariant under relabelling**: the cells of `t'.reindex σ`
below the relabelled cap are the relabelled cells below the cap, with their labels. -/
theorem admitsOnClass_reindex_iff (s : Fin t'.card → Label.{u}) (w : Fin D.card → Label.{u}) :
    (Q.reindex σ).AdmitsOnClass (fun y ↦ s (t'.toScheme.cellMap σ.toEmbedding y)) w ↔
      Q.AdmitsOnClass s w := by
  have hcls : (∀ y ∈ (t'.reindex σ).toCellScheme.below
        ((t'.reindex σ).toCellScheme.gradedIndex (Q.reindex σ).cap),
        s (t'.toScheme.cellMap σ.toEmbedding y) = ⊥ ↔ (t'.reindex σ).label y = ⊥) ↔
      ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
        s x = ⊥ ↔ t'.label x = ⊥ := by
    constructor
    · intro h x hx
      have := h (t'.reindexCell σ x) ((reindexCell_mem_below_iff t' σ x Q.cap).mpr hx)
      rwa [cellMap_reindexCell, label_reindexCell] at this
    · intro h y hy
      rw [← reindexCell_cellMap t' σ y] at hy
      have := h _ ((reindexCell_mem_below_iff t' σ _ Q.cap).mp hy)
      rwa [reindex_label]
  unfold AdmitsOnClass
  rw [hcls]
  simp only [correctAt_reindex_iff]
  change ((∀ x ∈ _, _) → s (t'.toScheme.cellMap σ.toEmbedding (t'.reindexCell σ Q.cap)) ≠ ⊥ →
    _) ↔ _
  rw [cellMap_reindexCell]

end GrowthRequests

end StageType

namespace GrowthCarrier

open StageType

variable {α : Ordinal.{u}} {J n : ℕ} {P : Scheme.{u} (n + 1)} {t' : StageType.{u} α J}
  (σ : Equiv.Perm (Fin J)) {e'' : Fin n ↪ Fin J} (G : GrowthCarrier (t'.reindex σ).toScheme P e'')

/-- The context cell of the relabelled carrier at a cell `x` of `t'` lies over the context cell
of the carrier at the relabelled cell. -/
theorem relabel_contextCell' (x : Fin t'.card) :
    G.scheme.cellMap (extendPerm σ).symm.toEmbedding
        ((G.relabel (C := t'.toScheme) σ).contextCell x) =
      G.contextCell (t'.reindexCell σ x) := by
  have h := relabel_contextCell (C := t'.toScheme) σ G (t'.reindexCell σ x)
  rw [cellMap_reindexCell] at h
  exact h

/-- **Recognition is transported along a relabelling**: if a carrier for `t'.reindex σ` recognizes
the relabelled requests, the relabelled carrier recognizes the requests.  A lawful section of the
relabelled carrier is read back to the carrier (`GrowthCarrier.exists_isLawful_relabel`); the
recognized state is moved back along the cell map, with the same donor labelling, map and capping;
admission on the exact class and the threshold are invariant
(`StageType.GrowthRequests.admitsOnClass_reindex_iff`,
`StageType.GrowthRequests.threshold_reindex`). -/
theorem Recognizes.relabel {Q : GrowthRequests t' P} (h : G.Recognizes (Q.reindex σ)) :
    (G.relabel (C := t'.toScheme) σ).Recognizes Q := by
  intro v hv
  obtain ⟨w, hw, hwv⟩ := G.exists_isLawful_relabel (C := t'.toScheme) σ hv
  obtain ⟨s, w', θ, H, hadm, hθm, hθb, hθv, hHv, hHc, hrefl, hs, hw'⟩ := h w hw
  have hctx (x : Fin t'.card) : w (G.contextCell (t'.reindexCell σ x)) =
      v ((G.relabel (C := t'.toScheme) σ).contextCell x) := by
    rw [← relabel_contextCell']
    exact hwv _
  have hmem (x : Fin t'.card) (hx : x ∈ t'.toCellScheme.below
      (t'.toCellScheme.gradedIndex Q.cap)) :
      t'.reindexCell σ x ∈ (t'.reindex σ).toCellScheme.below
        ((t'.reindex σ).toCellScheme.gradedIndex (Q.reindex σ).cap) :=
    (reindexCell_mem_below_iff t' σ x Q.cap).mpr hx
  rw [GrowthRequests.threshold_reindex] at hθv hHv
  refine ⟨fun x ↦ s (t'.reindexCell σ x), w', θ, H, ?_, hθm, hθb, hθv, hHv, ?_,
    fun x hx ↦ hrefl _ (hmem x hx), fun x hx ↦ (hs _ (hmem x hx)).trans (by rw [hctx]),
    fun j ↦ (hw' j).trans ?_⟩
  · refine (GrowthRequests.admitsOnClass_reindex_iff σ Q _ w').mp ?_
    simpa only [reindexCell_cellMap] using hadm
  · rw [← hctx]
    exact hHc
  · exact congrArg (min · H)
      ((congrArg w (relabel_donorCell (C := t'.toScheme) σ G j)).symm.trans (hwv _))

end GrowthCarrier

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.GrowthRelabelInputs
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.GrowthRelabelRequests

/-!
# Recognizing growth carriers from the seed position

Roadmap, Layer 3 ((R3), the growth carrier at a calibrated context).

The inputs of `StageType.HasRecognizingGrowthCarriers` at a context `t'` along a root `e` (requests
`Q` read exactly at the labels of `t'`, calibrated, with the relative lift on the exact class) are
carried along a permutation `σ` of the points to the inputs at `t'.reindex σ` along the relabelled
root, for the relabelled requests (`StageType.GrowthRequests.reindex`):

* `StageType.GrowthRequests.Calibrated.reindex`: calibration is kept; the cells of the root
  correspond (`StageType.cellMap_faceCell_reindex`), and so do the cleaned cap rows
  (`StageType.GrowthRequests.cleanedCapRow_reindex`).
* `StageType.GrowthRequests.allowedOnClass_reindex_iff` and
  `StageType.GrowthRequests.HasRelativeLiftOnClass.reindex`: allowed pairs and the relative lift
  on the exact class are kept, the context sections read along the cell map.
* `StageType.GrowthRequests.topGrade_le_of_exact`: **the top-grade clause of the seed position is
  automatic**: if the requests are read exactly at the labels of `t'` and some donor cell is
  labelled `⊤`, the cap is labelled `⊤` (at a cap label `o < ⊤` the labels `⊤` and `o` would read
  alike), so the donor's top grade, at most `n + 1`, is at most the threshold, hence at most the
  context's top grade.

Hence **recognizing growth carriers at the seed position give them everywhere**
(`StageType.HasRecognizingGrowthCarriersAtSeed.hasRecognizingGrowthCarriers`), and so do ladder
growth carriers at the seed position
(`StageType.HasLadderGrowthCarriersAtSeed.hasRecognizingGrowthCarriers`): the root is not onto
(`StageType.GrowthRequests.Calibrated.not_surjective`), lies in the first coatom after a relabelling
(`Realization.exists_perm_root_eq`), and the recognizing carrier there is relabelled back with its
recognition (`GrowthCarrier.Recognizes.relabel`).  These are implications; the recognizing carriers
also follow from `StageType.hasLadderGrowthCarriersStableAtSeed_levels`.

## References

Reindexing of stage types is [Kni26, Definition 3.1.2]; the growth construction is that of
[Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ} (t' : StageType.{u} α k) (σ : Equiv.Perm (Fin k))

/-- **The root cells correspond**: the cell of `t'` under a root cell of `t'.reindex σ` along
`e''` is the root cell of `t'` along `e''.trans σ` at the same position. -/
theorem cellMap_faceCell_reindex {e'' : Fin n ↪ Fin k} {p : StageType.{u} α n}
    (hte'' : restrictFace e'' (t'.reindex σ) = some p)
    (hte : restrictFace (e''.trans σ.toEmbedding) t' = some p) (i : Fin p.card) :
    t'.toScheme.cellMap σ.toEmbedding ((t'.reindex σ).faceCell hte'' i) = t'.faceCell hte i :=
  t'.toScheme.cellMap_faceCell_comap σ.toEmbedding e'' _ i

namespace GrowthRequests

variable {t'} {d : StageType.{u} α (n + 1)} (Q : GrowthRequests t' d.toScheme)

/-- The cleaned cap row of the relabelled requests is the cleaned cap row along the cell map. -/
theorem cleanedCapRow_reindex (y : Fin (t'.reindex σ).card) :
    (Q.reindex σ).cleanedCapRow y = Q.cleanedCapRow (t'.toScheme.cellMap σ.toEmbedding y) := by
  unfold cleanedCapRow
  rw [reindex_label, rowAt_reindex]
  change (if _ then ⊥ else t'.rowAt (t'.toScheme.cellMap σ.toEmbedding
    (t'.reindexCell σ Q.cap)) _) = _
  rw [cellMap_reindexCell]

variable {e'' : Fin n ↪ Fin k} {p : StageType.{u} α n}
  (hte'' : restrictFace e'' (t'.reindex σ) = some p)
  (hte : restrictFace (e''.trans σ.toEmbedding) t' = some p)

/-- **Calibration is kept under relabelling.** -/
theorem Calibrated.reindex {Q : GrowthRequests t' d.toScheme} (hQ : Q.Calibrated hte) :
    (Q.reindex σ).Calibrated hte'' where
  cover := hQ.cover
  scope_cap := by
    change (t'.toCellScheme.scope (t'.toScheme.cellMap σ.toEmbedding
      (t'.reindexCell σ Q.cap))).preimage σ.toEmbedding σ.toEmbedding.injective.injOn = univ
    rw [cellMap_reindexCell, hQ.scope_cap]
    exact preimage_univ _
  label_cap := by
    change (t'.reindex σ).label (t'.reindexCell σ Q.cap) ≠ ⊥
    rw [label_reindexCell]
    exact hQ.label_cap
  ref j hj := by
    obtain ⟨h1, h2, h3⟩ := hQ.ref j hj
    refine ⟨?_, ?_, ?_⟩
    · change (t'.reindex σ).toCellScheme.grade (t'.reindexCell σ (Q.ref j)) ≤ _
      rw [grade_reindexCell, threshold_reindex]
      exact h1
    · rw [threshold_reindex]
      exact h2
    · change (t'.reindex σ).label (t'.reindexCell σ (Q.ref j)) ≠ ⊥
      rw [label_reindexCell]
      exact h3
  marker := by
    obtain ⟨h1, h2, h3⟩ := hQ.marker
    refine ⟨?_, ?_, ?_⟩
    · change (t'.reindex σ).toCellScheme.grade (t'.reindexCell σ Q.marker) ≤ _
      rw [grade_reindexCell, threshold_reindex]
      exact h1
    · rw [threshold_reindex]
      exact h2
    · change (t'.reindex σ).label (t'.reindexCell σ Q.marker) ≠ ⊥
      rw [label_reindexCell]
      exact h3
  root i := by
    obtain ⟨h1, h2⟩ := hQ.root i
    have hc := cellMap_faceCell_reindex t' σ hte'' hte i
    refine ⟨?_, ?_⟩
    · change t'.toCellScheme.grade (t'.toScheme.cellMap σ.toEmbedding _) ≤ _
      rw [hc, threshold_reindex]
      exact h1
    · rw [cleanedCapRow_reindex, hc, h2, rowAt_reindex, hc]
      change _ = t'.rowAt (t'.toScheme.cellMap σ.toEmbedding (t'.reindexCell σ Q.cap)) _
      rw [cellMap_reindexCell]
  arity := by
    rw [threshold_reindex]
    exact hQ.arity

variable (hdp : restrictFace Fin.castSuccEmb d = some p)

/-- **Allowed pairs on the exact class are kept under relabelling**, the context section read
along the cell map of `σ`. -/
theorem allowedOnClass_reindex_iff (U : Fin t'.card → Label.{u}) (v : Fin d.card → Label.{u}) :
    (Q.reindex σ).AllowedOnClass hte'' hdp (fun y ↦ U (t'.toScheme.cellMap σ.toEmbedding y)) v ↔
      Q.AllowedOnClass hte hdp U v := by
  refine and_congr (Scheme.isLawful_comap_perm_iff t'.toScheme σ U)
    (and_congr Iff.rfl (and_congr (forall_congr' fun i ↦ ?_) (admitsOnClass_reindex_iff σ Q U v)))
  change v _ = U (t'.toScheme.cellMap σ.toEmbedding _) ↔ _
  rw [cellMap_faceCell_reindex t' σ hte'' hte]

/-- **The relative lift on the exact class is kept under relabelling.** -/
theorem HasRelativeLiftOnClass.reindex {Q : GrowthRequests t' d.toScheme}
    (h : Q.HasRelativeLiftOnClass hte hdp) : (Q.reindex σ).HasRelativeLiftOnClass hte'' hdp := by
  intro u u' v γ hall hu' hγ hag
  set U : Fin t'.card → Label.{u} := fun x ↦ u (t'.reindexCell σ x)
  set U' : Fin t'.card → Label.{u} := fun x ↦ u' (t'.reindexCell σ x)
  have hU : (fun y ↦ U (t'.toScheme.cellMap σ.toEmbedding y)) = u :=
    funext fun y ↦ congrArg u (reindexCell_cellMap t' σ y)
  have hU' : (fun y ↦ U' (t'.toScheme.cellMap σ.toEmbedding y)) = u' :=
    funext fun y ↦ congrArg u' (reindexCell_cellMap t' σ y)
  rw [← hU] at hall
  rw [← hU'] at hu'
  change (t'.toScheme.comap σ.toEmbedding).rows.IsLawful _ at hu'
  rw [Scheme.isLawful_comap_perm_iff] at hu'
  rw [threshold_reindex] at hγ
  obtain ⟨v', hall', hv'⟩ := h U U' v γ ((allowedOnClass_reindex_iff σ Q hte'' hte hdp U v).mp hall)
    hu' hγ (fun x ↦ hag _)
  refine ⟨v', ?_, hv'⟩
  rw [← hU']
  exact (allowedOnClass_reindex_iff σ Q hte'' hte hdp U' v').mpr hall'

end GrowthRequests

/-- **The top-grade clause is automatic for exact calibrated requests**: if the requests are read
exactly at the labels of `t'`, a donor cell labelled `⊤` forces the cap to be labelled `⊤` (at a cap
label `o` the reads of `⊤` and of `o` agree, both capped at `o`), so the donor's top grade, at most
`n + 1`, is at most the threshold, the grade of a cell of `t'` labelled `⊤`. -/
theorem GrowthRequests.topGrade_le_of_exact {t' : StageType.{u} α k} {e : Fin n ↪ Fin k}
    {p : StageType.{u} α n} {hte : restrictFace e t' = some p} {d : StageType.{u} α (n + 1)}
    {Q : GrowthRequests t' d.toScheme} (hex : ∀ j ℓ, Q.CorrectAt t'.label j ℓ ↔ ℓ = d.label j)
    (hQ : Q.Calibrated hte) : d.topGrade ≤ t'.topGrade := by
  refine topGrade_le_iff.mpr fun j hj ↦ ?_
  have hcap : t'.label Q.cap = ⊤ := by
    by_contra hc
    have h1 : Q.CorrectAt t'.label j ⊤ := (hex j ⊤).mpr hj.symm
    have hm : min (t'.label Q.cap) (t'.label Q.cap) = min ⊤ (t'.label Q.cap) := by
      rw [min_self, min_eq_right le_top]
    have h2 : Q.CorrectAt t'.label j (t'.label Q.cap) := by
      unfold GrowthRequests.CorrectAt at h1 ⊢
      rw [hm]
      exact h1
    exact hc (((hex j _).mp h2).trans hj)
  have h1 := grade_le_topGrade hcap
  have h2 := d.grade_le j
  have h3 := hQ.arity
  unfold GrowthRequests.threshold at h3
  omega

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.GrowthRelabelLadder
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.GrowthRelabelInputs
-- import VaughtConjecture.MainTheorem.GrowthStableLadder

/-!
# Ladder carriers under relabelling

Roadmap, Layer 3 ((R3) and (R4), the growth carrier at a calibrated context).

The body of the ladder contracts (`StageType.HasLadderGrowthCarriers`,
`StageType.HasLadderGrowthCarriersStable`) is a growth carrier with a cell of full scope at the
threshold, a field ladder, and every cell of full scope at the threshold a ladder controller
(`StageType.LadderCarrierBody`).  Along a permutation `σ` of the points of the context, the
relabelled carrier (`GrowthCarrier.relabel`) keeps all of it: its cells are those of the carrier
through the bijection of the cells, with their rows (`Scheme.rowAt_comap`) and, for the cells of
full scope, their graded indices (`Scheme.gradedIndex_comap_perm_eq_univ_iff`); the context and
donor cells correspond; and a ladder controller for the relabelled requests is a ladder controller
for the requests (`GrowthCarrier.IsLadderController.relabel`, by the invariance of admission on the
exact class).  So `StageType.LadderCarrierBody.relabel`.

The inputs of the stable ladder contract (the labels pair admitted, requests calibrated on the
class, the relative lift on the exact class) are kept under relabelling
(`StageType.GrowthRequests.ClassCalibrated.reindex`), and calibration on the class leaves a point
off the root (`StageType.GrowthRequests.ClassCalibrated.not_surjective`).  Hence the ladder contract
for requests calibrated on the class **at the seed position gives it at every context**
(`StageType.hasLadderGrowthCarriersStable_of_seed`), and, when the contract at the seed position
asks the donor's top grade to be at most the context's, at every context with that bound
(`StageType.ladderCarrierBody_of_seed_topGrade`).  Under the stable hypotheses alone that bound is
not implied: the labels pair admitted does not force the cap to be labelled `⊤`.

## References

Reindexing of stage types is [Kni26, Definition 3.1.2]; the growth construction is that of
[Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset StageType

namespace Scheme

variable {N m : ℕ} (S : Scheme.{u} N)

/-- **Cells of full scope along a permutation**: a cell of the reindexed scheme has graded index
`(univ, k)` exactly when its cell does. -/
theorem gradedIndex_comap_perm_eq_univ_iff (σ : Equiv.Perm (Fin N))
    (i : Fin (S.comap σ.toEmbedding).card) (k : ℕ) :
    (S.comap σ.toEmbedding).toCellScheme.gradedIndex i = (univ, k) ↔
      S.toCellScheme.gradedIndex (S.cellMap σ.toEmbedding i) = (univ, k) := by
  have hs : (S.comap σ.toEmbedding).toCellScheme.scope i = univ ↔
      S.toCellScheme.scope (S.cellMap σ.toEmbedding i) = univ := by
    rw [comap_scope]
    constructor
    · intro h
      ext y
      have : σ.symm y ∈ (S.toCellScheme.scope (S.cellMap σ.toEmbedding i)).preimage
          σ.toEmbedding σ.toEmbedding.injective.injOn := h ▸ mem_univ _
      simpa using this
    · intro h
      rw [h]
      exact preimage_univ _
  constructor
  · intro h
    exact Prod.ext (hs.mp (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  · intro h
    exact Prod.ext (hs.mpr (congrArg Prod.fst h)) (congrArg Prod.snd h :)

end Scheme

namespace GrowthCarrier

variable {α : Ordinal.{u}} {J n : ℕ} {P : Scheme.{u} (n + 1)} {t' : StageType.{u} α J}
  (σ : Equiv.Perm (Fin J)) {e'' : Fin n ↪ Fin J} (G : GrowthCarrier (t'.reindex σ).toScheme P e'')

/-- The **bijection of the cells** of the relabelled carrier onto the cells of the carrier. -/
noncomputable def relabelCell :
    Fin (G.relabel (C := t'.toScheme) σ).scheme.card ≃ Fin G.scheme.card :=
  Equiv.ofBijective (G.scheme.cellMap (extendPerm σ).symm.toEmbedding)
    ⟨(G.scheme.cellMap _).injective, G.scheme.surjective_cellMap_equiv _⟩

theorem relabelCell_apply (x : Fin (G.relabel (C := t'.toScheme) σ).scheme.card) :
    G.relabelCell σ x = G.scheme.cellMap (extendPerm σ).symm.toEmbedding x :=
  rfl

theorem rowAt_relabel (x y : Fin (G.relabel (C := t'.toScheme) σ).scheme.card) :
    (G.relabel (C := t'.toScheme) σ).scheme.rowAt x y =
      G.scheme.rowAt (G.relabelCell σ x) (G.relabelCell σ y) :=
  G.scheme.rowAt_comap _ x y

theorem gradedIndex_relabel_eq_univ_iff (x : Fin (G.relabel (C := t'.toScheme) σ).scheme.card)
    (k : ℕ) :
    (G.relabel (C := t'.toScheme) σ).scheme.toCellScheme.gradedIndex x = (univ, k) ↔
      G.scheme.toCellScheme.gradedIndex (G.relabelCell σ x) = (univ, k) :=
  G.scheme.gradedIndex_comap_perm_eq_univ_iff (extendPerm σ).symm x k

theorem relabelCell_contextCell (x : Fin t'.card) :
    G.relabelCell σ ((G.relabel (C := t'.toScheme) σ).contextCell x) =
      G.contextCell (t'.reindexCell σ x) :=
  relabel_contextCell' σ G x

theorem relabelCell_donorCell (j : Fin P.card) :
    G.relabelCell σ ((G.relabel (C := t'.toScheme) σ).donorCell j) = G.donorCell j :=
  relabel_donorCell (C := t'.toScheme) σ G j

/-- **Ladder controllers are transported along a relabelling**: a ladder controller of the carrier
for the relabelled requests is, through the bijection of the cells, a ladder controller of the
relabelled carrier for the requests. -/
theorem IsLadderController.relabel {Q : GrowthRequests t' P} {Mb : Type*} {H : ℕ}
    {r : Mb → ℕ → Fin G.scheme.card} {u : Fin G.scheme.card} {a : Mb} {F : ℕ → Label.{u}}
    (h : G.IsLadderController (Q.reindex σ) (H := H) r u a F) :
    (G.relabel (C := t'.toScheme) σ).IsLadderController Q (H := H)
      (fun a i ↦ (G.relabelCell σ).symm (r a i)) ((G.relabelCell σ).symm u) a F := by
  obtain ⟨hadm, htop, hrung, hval⟩ := h
  have hrow (x : Fin (G.relabel (C := t'.toScheme) σ).scheme.card) :
      (G.relabel (C := t'.toScheme) σ).scheme.rowAt ((G.relabelCell σ).symm u) x =
        G.scheme.rowAt u (G.relabelCell σ x) := by
    rw [rowAt_relabel, Equiv.apply_symm_apply]
  have hctx (x : Fin t'.card) :
      (G.relabel (C := t'.toScheme) σ).scheme.rowAt ((G.relabelCell σ).symm u)
        ((G.relabel (C := t'.toScheme) σ).contextCell x) =
          G.scheme.rowAt u (G.contextCell (t'.reindexCell σ x)) := by
    rw [hrow, relabelCell_contextCell]
  refine ⟨?_, ?_, fun i hi ↦ ?_, fun x hx hne ↦ ?_⟩
  · have e1 : (fun x ↦ (G.relabel (C := t'.toScheme) σ).scheme.rowAt ((G.relabelCell σ).symm u)
        ((G.relabel (C := t'.toScheme) σ).contextCell x)) =
          fun x ↦ G.scheme.rowAt u (G.contextCell (t'.reindexCell σ x)) := funext hctx
    have e2 : (fun j ↦ (G.relabel (C := t'.toScheme) σ).scheme.rowAt ((G.relabelCell σ).symm u)
        ((G.relabel (C := t'.toScheme) σ).donorCell j)) =
          fun j ↦ G.scheme.rowAt u (G.donorCell j) :=
      funext fun j ↦ by rw [hrow, relabelCell_donorCell]
    rw [e1, e2]
    refine (GrowthRequests.admitsOnClass_reindex_iff σ Q
      (fun x ↦ G.scheme.rowAt u (G.contextCell (t'.reindexCell σ x))) _).mp ?_
    simpa only [reindexCell_cellMap] using hadm
  · rw [hctx, hrow, Equiv.apply_symm_apply]
    exact htop
  · rw [hrow, Equiv.apply_symm_apply]
    exact hrung i hi
  · rw [hctx] at hne ⊢
    exact hval _ ((reindexCell_mem_below_iff t' σ x Q.cap).mpr hx) hne

end GrowthCarrier

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- The **body of the ladder contracts** at `t'`, `e`, `d` and `Q`: a growth carrier with the
schemes of `t'` and `d` as literal faces, a cell of full scope at the threshold, a field ladder of
height `H ≥ 1`, and every cell of full scope at the threshold a ladder controller. -/
def LadderCarrierBody (t' : StageType.{u} α k) (e : Fin n ↪ Fin k) (d : StageType.{u} α (n + 1))
    (Q : GrowthRequests t' d.toScheme) : Prop :=
  ∃ G : GrowthCarrier t'.toScheme d.toScheme e,
    (∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold)) ∧
    ∃ (Mb : Type) (H : ℕ) (r : Mb → ℕ → Fin G.scheme.card), 0 < H ∧
      (∀ a, ∀ i < H, G.scheme.toCellScheme.gradedIndex (r a i) = (univ, 1)) ∧
      (∀ a, ∀ i < H, G.scheme.rowAt (r a i) (r a i) = Label.ladderSource (i + 1) (i + 1)) ∧
      (∀ a, ∀ i < H, 0 < i →
        G.scheme.rowAt (r a i) (r a (i - 1)) = Label.ladderSource (i + 1) i) ∧
      ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
        ∃ (a : Mb) (F : ℕ → Label.{u}), G.IsLadderController Q (H := H) r u a F

/-- **The body of the ladder contracts is transported along a relabelling**: a ladder carrier at
`t'.reindex σ` for the relabelled requests gives, relabelled back, a ladder carrier at `t'` for the
requests. -/
theorem LadderCarrierBody.relabel {t' : StageType.{u} α k} (σ : Equiv.Perm (Fin k))
    {e'' : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)} {Q : GrowthRequests t' d.toScheme}
    (h : LadderCarrierBody (t'.reindex σ) e'' d (Q.reindex σ)) :
    LadderCarrierBody t' (e''.trans σ.toEmbedding) d Q := by
  obtain ⟨G, ⟨w, hw⟩, Mb, H, r, hH, hr, hrd, hrp, hctrl⟩ := h
  rw [GrowthRequests.threshold_reindex] at hw hctrl
  refine ⟨G.relabel (C := t'.toScheme) σ, ⟨(G.relabelCell σ).symm w, ?_⟩, Mb, H,
    fun a i ↦ (G.relabelCell σ).symm (r a i), hH, fun a i hi ↦ ?_, fun a i hi ↦ ?_,
    fun a i hi hi0 ↦ ?_, fun u hu ↦ ?_⟩
  · rw [GrowthCarrier.gradedIndex_relabel_eq_univ_iff, Equiv.apply_symm_apply]
    exact hw
  · rw [GrowthCarrier.gradedIndex_relabel_eq_univ_iff, Equiv.apply_symm_apply]
    exact hr a i hi
  · rw [GrowthCarrier.rowAt_relabel, Equiv.apply_symm_apply]
    exact hrd a i hi
  · rw [GrowthCarrier.rowAt_relabel, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hrp a i hi hi0
  · obtain ⟨a, F, hc⟩ := hctrl _ ((G.gradedIndex_relabel_eq_univ_iff σ u _).mp hu)
    refine ⟨a, F, ?_⟩
    have := hc.relabel σ G
    rwa [Equiv.symm_apply_apply] at this

namespace GrowthRequests

variable {t' : StageType.{u} α k} {d : StageType.{u} α (n + 1)}

/-- **Requests calibrated on the class leave a point off the root**: the threshold is at least
`n + 1` and at most `k`. -/
theorem ClassCalibrated.not_surjective {e : Fin n ↪ Fin k} {p : StageType.{u} α n}
    {hte : restrictFace e t' = some p} {Q : GrowthRequests t' d.toScheme}
    (hQ : Q.ClassCalibrated hte) : ¬ Function.Surjective e :=
  not_surjective_of_lt (by have h1 := hQ.arity; have h2 := t'.grade_le Q.cap
                           unfold threshold at h1; omega)

variable (σ : Equiv.Perm (Fin k)) {e'' : Fin n ↪ Fin k} {p : StageType.{u} α n}
  (hte'' : restrictFace e'' (t'.reindex σ) = some p)
  (hte : restrictFace (e''.trans σ.toEmbedding) t' = some p)

/-- **Calibration on the class is kept under relabelling.** -/
theorem ClassCalibrated.reindex {Q : GrowthRequests t' d.toScheme} (hQ : Q.ClassCalibrated hte) :
    (Q.reindex σ).ClassCalibrated hte'' where
  cover := hQ.cover
  scope_cap := by
    change (t'.toCellScheme.scope (t'.toScheme.cellMap σ.toEmbedding
      (t'.reindexCell σ Q.cap))).preimage σ.toEmbedding σ.toEmbedding.injective.injOn = univ
    rw [cellMap_reindexCell, hQ.scope_cap]
    exact preimage_univ _
  label_cap := by
    change (t'.reindex σ).label (t'.reindexCell σ Q.cap) ≠ ⊥
    rw [label_reindexCell]
    exact hQ.label_cap
  ref j hj := by
    obtain ⟨h1, h2, h3⟩ := hQ.ref j hj
    refine ⟨?_, ?_, ?_⟩
    · change (t'.reindex σ).toCellScheme.grade (t'.reindexCell σ (Q.ref j)) ≤ _
      rw [grade_reindexCell, threshold_reindex]
      exact h1
    · rw [threshold_reindex]
      exact h2
    · change (t'.reindex σ).label (t'.reindexCell σ (Q.ref j)) ≠ ⊥
      rw [label_reindexCell]
      exact h3
  marker := by
    obtain ⟨h1, h2, h3⟩ := hQ.marker
    refine ⟨?_, ?_, ?_⟩
    · change (t'.reindex σ).toCellScheme.grade (t'.reindexCell σ Q.marker) ≤ _
      rw [grade_reindexCell, threshold_reindex]
      exact h1
    · rw [threshold_reindex]
      exact h2
    · change (t'.reindex σ).label (t'.reindexCell σ Q.marker) ≠ ⊥
      rw [label_reindexCell]
      exact h3
  root i := by
    change t'.toCellScheme.grade (t'.toScheme.cellMap σ.toEmbedding _) ≤ _
    rw [cellMap_faceCell_reindex t' σ hte'' hte i, threshold_reindex]
    exact hQ.root i
  arity := by
    rw [threshold_reindex]
    exact hQ.arity

end GrowthRequests

/-- **The stable inputs at a relabelled context.**  For calibrated-on-the-class requests at `t'`
along `e` with the labels pair admitted and the relative lift on the exact class, some relabelling
`σ` puts the root in the first coatom, a closed face, and the relabelled requests at
`t'.reindex σ` have the same three properties, with the same donor's top-grade comparison; and a
ladder carrier there gives one at `t'`. -/
theorem ladderCarrierBody_of_reindex {α : Ordinal.{u}} {n j : ℕ}
    {t' : StageType.{u} α (j + 1)} {e : Fin n ↪ Fin (j + 1)} {p : StageType.{u} α n}
    (hte : restrictFace e t' = some p) {d : StageType.{u} α (n + 1)}
    (hdp : restrictFace Fin.castSuccEmb d = some p) {Q : GrowthRequests t' d.toScheme}
    (hlab : ∀ i, Q.CorrectAt t'.label i (d.label i)) (hQ : Q.ClassCalibrated hte)
    (hrel : Q.HasRelativeLiftOnClass hte hdp)
    (hseed : ∀ (σ : Equiv.Perm (Fin (j + 1))) (g : Fin n ↪ Fin j) (p' : StageType.{u} α j),
      restrictFace Fin.castSuccEmb (t'.reindex σ) = some p' →
      ∀ hte'' : restrictFace (g.trans Fin.castSuccEmb) (t'.reindex σ) = some p,
      (∀ i, (Q.reindex σ).CorrectAt (t'.reindex σ).label i (d.label i)) →
      (Q.reindex σ).ClassCalibrated hte'' → (Q.reindex σ).HasRelativeLiftOnClass hte'' hdp →
      LadderCarrierBody (t'.reindex σ) (g.trans Fin.castSuccEmb) d (Q.reindex σ)) :
    LadderCarrierBody t' e d Q := by
  obtain ⟨σ, g, p', rfl, hp'⟩ := Realization.exists_perm_root_eq hte hQ.not_surjective
  have hte'' : restrictFace (g.trans Fin.castSuccEmb) (t'.reindex σ) = some p := by
    rw [restrictFace_reindex]
    exact hte
  exact (hseed σ g p' hp' hte''
    (fun i ↦ (GrowthRequests.correctAt_reindex_iff σ Q t'.label i _).mpr (hlab i))
    (hQ.reindex σ hte'' hte) (hrel.reindex σ hte'' hte hdp)).relabel σ

/-- **The stable ladder contract from the seed position** (asked there without a top-grade bound):
ladder carriers for requests calibrated on the class at every context on `m + 1` points with a
closed first coatom and the root inside it give `StageType.HasLadderGrowthCarriersStable`. -/
theorem hasLadderGrowthCarriersStable_of_seed
    (h : ∀ ⦃α : Ordinal.{u}⦄ ⦃n m : ℕ⦄ (t' : StageType.{u} α (m + 1)) (g : Fin n ↪ Fin m)
      (p' : StageType.{u} α m), Order.IsSuccLimit α → t'.IsLegal →
      restrictFace Fin.castSuccEmb t' = some p' → ∀ (p : StageType.{u} α n)
        (hte : restrictFace (g.trans Fin.castSuccEmb) t' = some p) (d : StageType.{u} α (n + 1))
        (hd : d ∈ p.cofaces), 0 < n → ∀ Q : GrowthRequests t' d.toScheme,
          (∀ j, Q.CorrectAt t'.label j (d.label j)) → Q.ClassCalibrated hte →
          Q.HasRelativeLiftOnClass hte hd.2 → LadderCarrierBody t' (g.trans Fin.castSuccEmb) d Q) :
    HasLadderGrowthCarriersStable.{u} := by
  intro α n k t' e hα ht' p hte d hd hn Q hlab hQ hrel
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    obtain ⟨x, -⟩ : ∃ x, x ∉ Set.range e := by
      by_contra! hall
      exact hQ.not_surjective hall
    exact ⟨k - 1, by have := x.2; omega⟩
  exact ladderCarrierBody_of_reindex hte hd.2 hlab hQ hrel
    fun σ g p' hp' hte'' hlab'' hQ'' hrel'' ↦
      h (t'.reindex σ) g p' hα (ht'.reindex σ) hp' p hte'' d hd hn _ hlab'' hQ'' hrel''

/-- **The stable ladder contract from the seed position with the top-grade bound**: ladder
carriers for requests calibrated on the class at the seed position, asked only for donors of top
grade at most the context's, give the body at every context for such donors.  The bound is kept
under relabelling (`StageType.topGrade_reindex`). -/
theorem ladderCarrierBody_of_seed_topGrade
    (h : ∀ ⦃α : Ordinal.{u}⦄ ⦃n m : ℕ⦄ (t' : StageType.{u} α (m + 1)) (g : Fin n ↪ Fin m)
      (p' : StageType.{u} α m), Order.IsSuccLimit α → t'.IsLegal →
      restrictFace Fin.castSuccEmb t' = some p' → ∀ (p : StageType.{u} α n)
        (hte : restrictFace (g.trans Fin.castSuccEmb) t' = some p) (d : StageType.{u} α (n + 1))
        (hd : d ∈ p.cofaces), d.topGrade ≤ t'.topGrade → 0 < n →
        ∀ Q : GrowthRequests t' d.toScheme,
          (∀ j, Q.CorrectAt t'.label j (d.label j)) → Q.ClassCalibrated hte →
          Q.HasRelativeLiftOnClass hte hd.2 → LadderCarrierBody t' (g.trans Fin.castSuccEmb) d Q)
    {α : Ordinal.{u}} {n k : ℕ} (t' : StageType.{u} α k) (e : Fin n ↪ Fin k)
    (hα : Order.IsSuccLimit α) (ht' : t'.IsLegal) (p : StageType.{u} α n)
    (hte : restrictFace e t' = some p) (d : StageType.{u} α (n + 1)) (hd : d ∈ p.cofaces)
    (hdK : d.topGrade ≤ t'.topGrade) (hn : 0 < n) (Q : GrowthRequests t' d.toScheme)
    (hlab : ∀ j, Q.CorrectAt t'.label j (d.label j)) (hQ : Q.ClassCalibrated hte)
    (hrel : Q.HasRelativeLiftOnClass hte hd.2) : LadderCarrierBody t' e d Q := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    obtain ⟨x, -⟩ : ∃ x, x ∉ Set.range e := by
      by_contra! hall
      exact hQ.not_surjective hall
    exact ⟨k - 1, by have := x.2; omega⟩
  exact ladderCarrierBody_of_reindex hte hd.2 hlab hQ hrel
    fun σ g p' hp' hte'' hlab'' hQ'' hrel'' ↦
      h (t'.reindex σ) g p' hα (ht'.reindex σ) hp' p hte'' d hd
        (by rw [topGrade_reindex]; exact hdK) hn _ hlab'' hQ'' hrel''

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.GrowthRelabelStable
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.GrowthRelabelLadder

/-!
# The stable ladder contract from the seed position

Roadmap, Layer 3 ((R3) and (R4), the growth carrier at a calibrated context).

The ladder contract for requests calibrated on the class at the seed position
(`StageType.HasLadderGrowthCarriersStableAtSeed`) gives it at every context
(`StageType.HasLadderGrowthCarriersStableAtSeed.hasLadderGrowthCarriersStable`): the root of
requests calibrated on the class is not onto, lies in the first coatom after a relabelling, and
the ladder carrier there is relabelled back with its controllers
(`StageType.hasLadderGrowthCarriersStable_of_seed`).  So the one constructor at the seed position
gives (R3) (`StageType.HasLadderGrowthCarriersStable.hasLadderGrowthCarriers`) and (R4)
(`StageType.HasLadderGrowthCarriersStable.hasStableGrowthCarriers`), and the thin `ℵ₁` spectrum
with (R2) (`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_stableAtSeed`).

The contract at the seed position is compiled with no hypotheses
(`StageType.hasLadderGrowthCarriersStableAtSeed_levels`, in
`VaughtConjecture.MainTheorem.LevelCarrierContract`); (R2) is proved by
`Realization.receivingResidualReceiving_of_padded`.

## References

The growth construction is that of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset

namespace StageType

/-- **The stable ladder contract at the seed position gives it at every context** (relabelling,
`StageType.hasLadderGrowthCarriersStable_of_seed`). -/
theorem HasLadderGrowthCarriersStableAtSeed.hasLadderGrowthCarriersStable
    (h : HasLadderGrowthCarriersStableAtSeed.{u}) : HasLadderGrowthCarriersStable.{u} :=
  hasLadderGrowthCarriersStable_of_seed fun _ _ _ t' g p' hα ht' hp' p hte d hd hn Q hlab hQ
    hrel ↦ h t' g p' hα ht' hp' p hte d hd hn Q hlab hQ hrel

/-- **(R3) from the stable ladder contract at the seed position.** -/
theorem HasLadderGrowthCarriersStableAtSeed.hasLadderGrowthCarriers
    (h : HasLadderGrowthCarriersStableAtSeed.{u}) : HasLadderGrowthCarriers.{u} :=
  h.hasLadderGrowthCarriersStable.hasLadderGrowthCarriers

end StageType

namespace MainTheorem

open Ordinal Realization FirstOrder Language Structure baseLanguage Expansion StageType

/-- **The main theorem from the stable ladder contract at the seed position**: (R3) and (R4) both
from the one constructor; the hypothesis (R2) `hres` is kept (it is
`Realization.receivingResidualReceiving_of_padded`).  The contract `hlad` is
`StageType.hasLadderGrowthCarriersStableAtSeed_levels`. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_stableAtSeed
    (hres : ReceivingResidualReceiving.{0, 0})
    (hlad : HasLadderGrowthCarriersStableAtSeed.{0}) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_stableLadderCarriers hres
    hlad.hasLadderGrowthCarriersStable

/-- **The main theorem through (R3) alone from the stable ladder contract at the seed position**,
with (R4) `hstab` and (R2) `hres` as hypotheses (`hres` is
`Realization.receivingResidualReceiving_of_padded`; `hstab` also follows from `hlad`,
`StageType.HasLadderGrowthCarriersStable.hasStableGrowthCarriers`). -/
theorem densitySentence_hasThinAlephOneSpectrum_of_stableAtSeed_r3
    (hstab : ∀ ξ < ω₁, HasStableGrowthCarriers.{0} ξ (GradedCapMarginCalibration.{0} ξ))
    (hres : ReceivingResidualReceiving.{0, 0})
    (hlad : HasLadderGrowthCarriersStableAtSeed.{0}) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_ladderCarriers hstab hres hlad.hasLadderGrowthCarriers

end MainTheorem

end VaughtConjecture

end

-- VaughtConjecture.Continuation.LowProfile
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CanonicalCode
-- import VaughtConjecture.Extension.NormalForm

/-!
# LOW profiles: the LOW clause, the partner, and activation by a strict comparison

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3); semantic contract,
items 4 and 8.

The scalar part of the LOW construction [Kni26, §3.3].  A **profile** is a labelling `a : X → Label`
of a finite type of **fields**: in the construction, the cells of the donor and of the private
context, and one more field, the **cutoff** `β`.  The fields carry four designations:

* `N`, the **proper donor fields** (the donor cells whose donor label is not `⊤`);
* `T`, the **donor tops** (the donor cells whose donor label is `⊤`);
* `o` and `r`, the **owner** and the **lost top** of the private context.

**Scalars** (`Label.donorMax`, `Label.cutoffCut`, `Label.frontier`).  The **donor maximum**
`M(a)` is the supremum of `a` over `N`; the **cutoff cut** is `R_K(M(a))`, the visibility
replacement of `M(a)` at `K`, self-visible at `K` and at least `M(a)`; the **frontier** is
`e(a) = min (a o) (R_K(a r))`.

**The LOW clause** (`Label.IsLowAt K N T o r β a`): if `M(a) < a β`, every donor top is at least
`max (a β) e(a)`.  It holds at the actual profile (donor labels, private labels, any cutoff),
whose donor tops are `⊤` (`Label.isLowAt_of_forall_top`).

**The partner** (`Label.partner`): lower the cutoff field of `s` to its cutoff cut `h`.  When
`h < s β`, the partner agrees with `s` capped at `h` (`Label.min_partner`), has cutoff `h`
(`Label.partner_cutoff`), and keeps the LOW clause (`Label.IsLowAt.partner`).

**Activation by a strict comparison** (`Label.lt_of_agreementHeight_lt`, compiled in this
repository).  Let `G` be a finite set of labels containing `⊥` and `h`, let `s` have donor maximum
at most `h < s β`, and let `t` agree with `s` capped at `h` with `t β = h`.  For every profile `a`,
if the agreement height of `a` and `t` in `G` is below that of `a` and `s`, then `M(a) < a β`: the
ultrametric inequality (`Label.min_agreementHeight_le`) puts the agreement height of `a` and `s`
above `h`, where `a` and `s` agree on the proper donor fields and on the cutoff.

**The reading of the donor tops** (`Label.eq_top_of_isLowAt`, compiled in this repository).  For
a witness `(g, σ)` with `g K = ⊤`, if the LOW clause is active at `a` and `σ` reads the owner and
the lost top of `a` as `⊤`, then `σ` reads every donor top of `a` as `⊤`: `σ` is monotone and
commutes with the visibility replacement at `K`, so it reads the frontier as `⊤`.  With
activation (`Label.eq_top_of_agreementHeight_lt`): a monotone `σ` reading the agreement height of
`a` and the partner strictly below that of `a` and `s` reads every donor top of `a` as `⊤`.  This
is the per-controller argument of the LOW display: the controller of `a` reads the cell of a
profile `x` at the agreement height of `a` and `x`.

**Anchors** (`Label.lowAnchors`, compiled in this repository).  A witness `(g, σ)` with
`g K = ⊤` maps LOW profiles to LOW profiles (`Label.IsLowAt.map`).  So the normal form
`strongEncode V K ∘ a` of a LOW profile (`VaughtConjecture.Extension.NormalForm`, `V` its set of
values) is a **LOW anchor**: a LOW profile with values in the coded alphabet with block bound
`2 · #X + 1` and offset bound `K + 1`, from which the decoder recovers `a`
(`Label.exists_mem_lowAnchors`).  The LOW anchors with a given block bound are finitely many
(`Label.finite_lowAnchors`): they index the controllers of a LOW layer.  The coding is that of
the normal form; no bound on the values of `a` or on the rows is assumed.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Label

open Finset

variable {X : Type*} (K : ℕ) (N : Finset X) (T : Set X) (o r β : X)

/-! ### Scalars -/

/-- The **donor maximum** of a profile: its supremum over the proper donor fields. -/
noncomputable def donorMax (a : X → Label.{u}) : Label.{u} := N.sup a

/-- The **cutoff cut** of a profile: the visibility replacement of its donor maximum at `K`. -/
noncomputable def cutoffCut (a : X → Label.{u}) : Label.{u} :=
  visibilityReplace K K (donorMax N a)

/-- The **frontier** of a profile: the owner, capped by the visibility replacement of the lost
top at `K`. -/
noncomputable def frontier (a : X → Label.{u}) : Label.{u} :=
  min (a o) (visibilityReplace K K (a r))

/-- The **LOW clause** at `K`: if the donor maximum is below the cutoff, every donor top is at
least the cutoff and the frontier. -/
def IsLowAt (a : X → Label.{u}) : Prop :=
  donorMax N a < a β → ∀ x ∈ T, max (a β) (frontier K o r a) ≤ a x

variable {K N T o r β}

theorem le_donorMax {a : X → Label.{u}} {f : X} (hf : f ∈ N) : a f ≤ donorMax N a :=
  le_sup hf

theorem donorMax_le_cutoffCut (a : X → Label.{u}) : donorMax N a ≤ cutoffCut K N a :=
  le_visibilityReplace (by omega) _

theorem isSelfVisible_cutoffCut (a : X → Label.{u}) : IsSelfVisible K (cutoffCut K N a) :=
  visibilityReplace_self_visibilityReplace le_rfl _

/-- Profiles agreeing on the proper donor fields have the same donor maximum. -/
theorem donorMax_congr {a b : X → Label.{u}} (h : ∀ f ∈ N, a f = b f) :
    donorMax N a = donorMax N b :=
  sup_congr rfl h

/-- **The actual profile is LOW**: if every donor top is `⊤`, the LOW clause holds. -/
theorem isLowAt_of_forall_top {a : X → Label.{u}} (h : ∀ x ∈ T, a x = ⊤) :
    IsLowAt K N T o r β a := fun _ x hx ↦ by
  rw [h x hx]
  exact le_top

/-- **The clause over fewer proper donor fields implies the clause over more**: a larger set has a
larger donor maximum, so activation over it is activation over the smaller set. -/
theorem IsLowAt.of_subset {N' : Finset X} (hNN : N ⊆ N') {a : X → Label.{u}}
    (h : IsLowAt K N T o r β a) : IsLowAt K N' T o r β a := fun hact ↦
  h ((Finset.sup_mono hNN).trans_lt hact)

/-! ### The partner -/

variable [DecidableEq X]

variable (K N β) in
/-- The **partner** of a profile: its cutoff field lowered to its cutoff cut. -/
noncomputable def partner (s : X → Label.{u}) : X → Label.{u} :=
  Function.update s β (cutoffCut K N s)

/-- The partner has cutoff the cutoff cut. -/
@[simp] theorem partner_cutoff (s : X → Label.{u}) : partner K N β s β = cutoffCut K N s :=
  Function.update_self _ _ _

/-- The partner agrees with the profile off the cutoff field. -/
theorem partner_of_ne (s : X → Label.{u}) {f : X} (hf : f ≠ β) : partner K N β s f = s f :=
  Function.update_of_ne hf _ _

/-- **The partner agrees with the profile capped at the cutoff cut**, when the cutoff is at least
the cutoff cut. -/
theorem min_partner {s : X → Label.{u}} (hs : cutoffCut K N s ≤ s β) (f : X) :
    min (partner K N β s f) (cutoffCut K N s) = min (s f) (cutoffCut K N s) := by
  by_cases hf : f = β
  · subst hf
    rw [partner_cutoff, min_self, min_eq_right hs]
  · rw [partner_of_ne s hf]

/-- **The partner keeps the LOW clause**, when the cutoff field is not a proper donor field: its
donor maximum is that of `s`, at most its cutoff, and when it is below, the donor maximum of `s` is
below the cutoff of `s`, so the donor tops of `s` are at least the cutoff of `s`, above that of the
partner. -/
theorem IsLowAt.partner {s : X → Label.{u}} (hs : IsLowAt K N T o r β s) (hβN : β ∉ N)
    (hβT : β ∉ T) (hβo : β ≠ o) (hβr : β ≠ r) (hlt : cutoffCut K N s < s β) :
    IsLowAt K N T o r β (Label.partner K N β s) := by
  have hM : donorMax N (Label.partner K N β s) = donorMax N s :=
    donorMax_congr fun f hf ↦ partner_of_ne s fun h ↦ hβN (h ▸ hf)
  have hfr : frontier K o r (Label.partner K N β s) = frontier K o r s := by
    unfold frontier
    rw [partner_of_ne s (Ne.symm hβo), partner_of_ne s (Ne.symm hβr)]
  intro _ x hx
  have hxs := hs ((donorMax_le_cutoffCut s).trans_lt hlt) x hx
  have hxβ : x ≠ β := fun h ↦ hβT (h ▸ hx)
  rw [hfr, partner_cutoff, partner_of_ne s hxβ]
  exact max_le (hlt.le.trans (le_max_left _ _) |>.trans hxs) ((le_max_right _ _).trans hxs)

/-! ### Activation by a strict comparison -/

variable [Fintype X] {G : Finset Label.{u}}

omit [DecidableEq X] in
/-- **Activation by a strict comparison of agreement heights.**  Let `⊥, h ∈ G`, let `s` have
donor maximum at most `h < s β`, and let `t` agree with `s` capped at `h` and have cutoff `h`.  If
the agreement height of `a` and `t` is below that of `a` and `s`, then the donor maximum of `a` is
below its cutoff. -/
theorem lt_of_agreementHeight_lt (hG : ⊥ ∈ G) {h : Label.{u}} (hh : h ∈ G)
    {s t a : X → Label.{u}} (hsM : donorMax N s ≤ h) (hsβ : h < s β)
    (hst : ∀ f, min (t f) h = min (s f) h)
    (hlt : agreementHeight G a t < agreementHeight G a s) : donorMax N a < a β := by
  set κ := agreementHeight G a s with hκ
  -- the agreement height of `s` and `t` is at least `h`
  have hst' : h ≤ agreementHeight G s t := le_agreementHeight hh fun f ↦ (hst f).symm
  -- the agreement height of `a` and `s` is above `h`
  have hκh : h < κ := by
    by_contra hle
    have := min_agreementHeight_le hG a s t
    rw [min_eq_left ((not_lt.mp hle).trans hst')] at this
    exact hlt.not_ge this
  have hag := (agreementHeight_spec hG a s).2
  -- `a` is `s` on the proper donor fields
  have hN : ∀ f ∈ N, a f = s f := fun f hf ↦
    eq_of_min_eq_of_lt (hag f).symm (((le_donorMax hf).trans hsM).trans_lt hκh)
  rw [donorMax_congr hN]
  -- the cutoff of `a` is above `h`
  refine hsM.trans_lt (lt_of_not_ge fun hle ↦ ?_)
  have h1 := hag β
  rw [min_eq_left (hle.trans hκh.le)] at h1
  have h2 : h < min (s β) κ := lt_min hsβ hκh
  rw [← h1] at h2
  exact h2.not_ge hle

/-! ### The reading of the donor tops -/

omit [DecidableEq X] [Fintype X] in
/-- **The reading of the donor tops**: for a witness `(g, σ)` with `g K = ⊤`, if the LOW clause
is active at `a` and `σ` reads the owner and the lost top of `a` as `⊤`, then `σ` reads every
donor top of `a` as `⊤`. -/
theorem eq_top_of_isLowAt {a : X → Label.{u}} (hlow : IsLowAt K N T o r β a)
    (hact : donorMax N a < a β) {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hσ : IsWitness g σ) (hgK : g K = ⊤) (ho : σ (a o) = ⊤) (hr : σ (a r) = ⊤) :
    ∀ x ∈ T, σ (a x) = ⊤ := by
  intro x hx
  have hfx : frontier K o r a ≤ a x := (le_max_right _ _).trans (hlow hact x hx)
  have hσr : σ (visibilityReplace K K (a r)) = ⊤ := by
    rw [hσ.visibilityReplace_comm (a r) K (by rw [hgK]; exact le_top) K le_rfl, hr,
      visibilityReplace_top]
  have hσf : σ (frontier K o r a) = ⊤ := by
    unfold frontier
    rw [hσ.monotone.map_min, ho, hσr, min_self]
  exact top_le_iff.mp (hσf ▸ hσ.monotone hfx)

omit [DecidableEq X] in
/-- **Activation and reading**: under the hypotheses of `lt_of_agreementHeight_lt`, a witness
`(g, σ)` with `g K = ⊤` reading the agreement height of `a` and `t` strictly below that of `a`
and `s`, and the owner and the lost top of a LOW profile `a` as `⊤`, reads every donor top of
`a` as `⊤`. -/
theorem eq_top_of_agreementHeight_lt (hG : ⊥ ∈ G) {h : Label.{u}} (hh : h ∈ G)
    {s t a : X → Label.{u}} (hsM : donorMax N s ≤ h) (hsβ : h < s β)
    (hst : ∀ f, min (t f) h = min (s f) h) (hlow : IsLowAt K N T o r β a)
    {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}} (hσ : IsWitness g σ) (hgK : g K = ⊤)
    (hlt : σ (agreementHeight G a t) < σ (agreementHeight G a s))
    (ho : σ (a o) = ⊤) (hr : σ (a r) = ⊤) : ∀ x ∈ T, σ (a x) = ⊤ :=
  eq_top_of_isLowAt hlow (lt_of_agreementHeight_lt hG hh hsM hsβ hst
    (lt_of_not_ge fun hle ↦ hlt.not_ge (hσ.monotone hle))) hσ hgK ho hr

/-- **The partner activates**: `eq_top_of_agreementHeight_lt` with `t` the partner of `s` and `h`
its cutoff cut. -/
theorem eq_top_of_agreementHeight_partner_lt {s a : X → Label.{u}} (hG : ⊥ ∈ G)
    (hh : cutoffCut K N s ∈ G) (hsβ : cutoffCut K N s < s β) (hlow : IsLowAt K N T o r β a)
    {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}} (hσ : IsWitness g σ) (hgK : g K = ⊤)
    (hlt : σ (agreementHeight G a (partner K N β s)) < σ (agreementHeight G a s))
    (ho : σ (a o) = ⊤) (hr : σ (a r) = ⊤) : ∀ x ∈ T, σ (a x) = ⊤ :=
  eq_top_of_agreementHeight_lt hG hh (donorMax_le_cutoffCut s) hsβ (min_partner hsβ.le) hlow hσ
    hgK hlt ho hr

/-! ### Anchors -/

omit [DecidableEq X] [Fintype X] in
/-- **Witness images of LOW profiles are LOW**: for a witness `(g, σ)` with `g K = ⊤`, if `a` is
LOW so is `σ ∘ a`.  The donor maximum of `σ ∘ a` is attained at a proper donor field or is `⊥`,
so a strict comparison for `σ ∘ a` gives one for `a`; `σ` is monotone and commutes with the
frontier. -/
theorem IsLowAt.map {a : X → Label.{u}} (hlow : IsLowAt K N T o r β a) {g : ℕ → Label.{u}}
    {σ : Label.{u} → Label.{u}} (hσ : IsWitness g σ) (hgK : g K = ⊤) :
    IsLowAt K N T o r β (σ ∘ a) := by
  intro hlt x hx
  have hact : donorMax N a < a β := by
    refine lt_of_not_ge fun hle ↦ ?_
    rcases N.eq_empty_or_nonempty with hN | hN
    · rw [donorMax, hN, sup_empty, le_bot_iff] at hle
      rw [Function.comp_apply, hle, hσ.map_bot] at hlt
      exact not_lt_bot hlt
    · obtain ⟨f, hf, hfa⟩ := exists_mem_eq_sup N hN a
      have h1 : σ (a β) ≤ σ (a f) := hσ.monotone (hfa ▸ hle)
      exact hlt.not_ge (h1.trans (le_donorMax (a := σ ∘ a) hf))
  have hfr : frontier K o r (σ ∘ a) = σ (frontier K o r a) := by
    unfold frontier
    rw [hσ.monotone.map_min, Function.comp_apply, Function.comp_apply,
      hσ.visibilityReplace_comm (a r) K (by rw [hgK]; exact le_top) K le_rfl]
  rw [hfr, Function.comp_apply, Function.comp_apply, ← hσ.monotone.map_max]
  exact hσ.monotone (hlow hact x hx)

variable (K N T o r β) in
/-- The **LOW anchors** at `K` with block bound `B`: the LOW profiles with values in the coded
alphabet with block bound `B` and offset bound `K + 1`.  A finite set
(`Label.finite_lowAnchors`). -/
def lowAnchors (B : ℕ) : Set (X → Label.{u}) :=
  {a | IsLowAt K N T o r β a ∧ ∀ f, a f ∈ codedAlphabet B (K + 1)}

omit [DecidableEq X] [Fintype X] in
/-- **The LOW anchors are finitely many.** -/
theorem finite_lowAnchors [Finite X] (B : ℕ) :
    (lowAnchors K N T o r β B : Set (X → Label.{u})).Finite := by
  refine (Set.finite_range fun c : X → (codedAlphabet B (K + 1) : Finset Label.{u}) ↦
    fun f ↦ (c f : Label.{u})).subset fun a ha ↦ ⟨fun f ↦ ⟨a f, ha.2 f⟩, rfl⟩

omit [DecidableEq X] in
/-- **Every LOW profile has a LOW anchor**: its normal form `strongEncode V K ∘ a`, for `V` its
set of values, is a LOW anchor with block bound `2 · #X + 1`, from which the decoder recovers
`a` (`Label.strongDecode_strongEncode`). -/
theorem exists_mem_lowAnchors {a : X → Label.{u}} (hlow : IsLowAt K N T o r β a) :
    ∃ a' ∈ lowAnchors K N T o r β (2 * Fintype.card X + 1),
      ∀ f, strongDecode (univ.image a) K (a' f) = a f := by
  refine ⟨strongEncode (univ.image a) K ∘ a,
    ⟨hlow.map isWitness_strongEncode (stepSuppressor_of_le le_rfl), fun f ↦ ?_⟩,
    fun f ↦ strongDecode_strongEncode (mem_image_of_mem a (mem_univ f))⟩
  have hV : #(univ.image a) ≤ Fintype.card X := card_image_le.trans_eq card_univ
  have h := strongEncode_mem_codedAlphabet (V := univ.image a) (K := K) (a f)
  rw [mem_codedAlphabet] at h ⊢
  rcases h with h | ⟨i, hi, j, hj, h⟩
  · exact .inl h
  · exact .inr ⟨i, by omega, j, hj, h⟩

end VaughtConjecture.Label

end

-- VaughtConjecture.Continuation.LowTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowProfile
-- import VaughtConjecture.Extension.TowerCatalogueLayer

/-!
# The LOW layer over a level of the profile tower

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the controllers over the
lower full-scope layers); semantic contract, items 3, 4 and 8.

The display of the LOW construction [Kni26, §3.3] is built on the coatom amalgam of the private
context and the donor, with full-scope layers of every grade.  Below the grade `K` of the
controllers these are the levels of the profile tower (`ProfileTower.Lvl`,
`VaughtConjecture.Extension.ProfileTower`); a good level at the grade `g = K - 1`
(`ProfileTower.Lvl.Good`) lifts capped from either coatom into the full face at every grade at
most `g`.  This file appends the controllers at the grade `g + 1` to such a level in the way the
next level of the tower is appended (`ProfileTower.Lvl.next`): profiles on the amalgam, here with
one more field, the cutoff, and rows through the section operator of the level.

**The instance of the tower catalogue layer** (`VaughtConjecture.Extension.TowerCatalogueLayer`).
The LOW layer is the catalogue layer for the predicate `ProfileTower.lowPred` (the LOW clause at
the grade `g + 1` for the designated fields): LOW profiles are profiles with a cutoff
(`ProfileTower.LProf = ProfileTower.CProf`), the LOW catalogue is the catalogue of the LOW clause
(`ProfileTower.lowCat = ProfileTower.predCat`), the LOW layer is the catalogue layer
(`ProfileTower.Lvl.lowS = ProfileTower.Lvl.catS`), and the LOW step is the catalogue step
(`ProfileTower.Lvl.LowStep = ProfileTower.Lvl.CatStep`).  The theorems of this file are the
instances; the bottom profile and every profile with the cutoff `⊥` satisfy the LOW clause (not
active), which is the hypothesis on the predicate at the cap `⊥`.

**The LOW catalogue** (`ProfileTower.lowCat`): profiles with values in the code grid with block
bound `2 N + 2`, amalgam part lawful on the grade-`k` cut and fixed by the orbit code at `k`, and
LOW.  The cutoff is coded on its own: the orbit code of the amalgam part together with the cutoff
need not restrict to an orbit-canonical amalgam profile, and the section operator is readable
only at those (`ProfileTower.Lvl.Good.readable`).

**Rows, extension, capped lift** (`ProfileTower.Lvl.Good.isLawfulBelow_Φlow`,
`ProfileTower.Lvl.Good.lowS_consistent`, `ProfileTower.Lvl.Good.exists_extension_low`,
`ProfileTower.Lvl.Good.exists_extension_low_bot`, `ProfileTower.Lvl.Good.cappedLift_lowS`,
`ProfileTower.Lvl.Good.cappedLift_lowS_of_lowStep`, compiled in this repository, as instances).
The rows are lawful and the layer consistent; an amalgam profile lawful on the cut agreeing with
a profile of the catalogue capped at a short cap, with a cutoff making the coded profile LOW,
extends through the level and the controllers; and the LOW layer over a good level lifts capped
from either coatom into the full face given the LOW step at the positive caps, a statement about
the coatom amalgam of the private context and the donor alone.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

variable (I) in
/-- A **LOW profile** over the amalgam: a profile with a cutoff (`ProfileTower.CProf`). -/
abbrev LProf : Type (u + 1) := CProf I

/-- The amalgam part of a LOW profile. -/
abbrev amal (P : LProf I) : Prof I := camal P

/-- The LOW profile of an amalgam profile and a cutoff. -/
abbrev withCutoff (W : Prof I) (β : Label.{u}) : LProf I := withCut W β

/-- The **LOW predicate** at the grade `k`: the LOW clause for the designated fields, the cutoff
being the extra field. -/
abbrev lowPred (k : ℕ) (N : Finset (Fin I.amalgam.card ⊕ Unit))
    (T : Set (Fin I.amalgam.card ⊕ Unit)) (o r : Fin I.amalgam.card) : LProf I → Prop :=
  IsLowAt k N T (Sum.inl o) (Sum.inl r) (Sum.inr ())

variable (I) in
/-- The **LOW catalogue** at the grade `k`: the catalogue of the LOW predicate. -/
noncomputable abbrev lowCat (k : ℕ) (N : Finset (Fin I.amalgam.card ⊕ Unit))
    (T : Set (Fin I.amalgam.card ⊕ Unit)) (o r : Fin I.amalgam.card) : Finset (LProf I) :=
  predCat I k (lowPred k N T o r)

variable {k : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)} {T : Set (Fin I.amalgam.card ⊕ Unit)}
  {o r : Fin I.amalgam.card}

/-- **A profile with the cutoff `⊥` is LOW**: it is not active. -/
theorem lowPred_withCut_bot (W : Prof I) : lowPred k N T o r (withCut W ⊥) :=
  fun hact ↦ absurd hact not_lt_bot

theorem mem_lowCat {P : LProf I} : P ∈ lowCat I k N T o r ↔
    (∀ f, P f ∈ codeGrid k (bound I)) ∧ IsCutLawful I k (amal P) ∧
      orbitCode k (amal P) = amal P ∧ IsLowAt k N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) P :=
  mem_predCat

/-- **The coded profile of a cut-lawful amalgam profile with a coded cutoff lies in the LOW
catalogue exactly when it is LOW.** -/
theorem mem_lowCat_of {W : Prof I} (hW : IsCutLawful I k W) {β : Label.{u}}
    (hβ : β ∈ codeGrid k (bound I))
    (hlow : IsLowAt k N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) (withCutoff (orbitCode k W) β)) :
    withCutoff (orbitCode k W) β ∈ lowCat I k N T o r :=
  mem_predCat_of hW hβ hlow

/-- The bottom profile is in the LOW catalogue: inactive, so LOW. -/
theorem bot_mem_lowCat : (fun _ ↦ ⊥ : LProf I) ∈ lowCat I k N T o r :=
  bot_mem_predCat fun hact ↦ absurd hact not_lt_bot

/-! ### The LOW layer over a level -/

variable {g : ℕ} {L : Lvl I g}

/-- The row labelling of a LOW profile over a level (`ProfileTower.Lvl.Φcat`). -/
noncomputable abbrev Lvl.Φlow (L : Lvl I g) (C : Finset (LProf I)) (R : LProf I) :
    Fin (L.S.card + C.card) → Label.{u} :=
  L.Φcat C R

/-- **The LOW layer** over a level (`ProfileTower.Lvl.catS`). -/
noncomputable abbrev Lvl.lowS (L : Lvl I g) (C : Finset (LProf I)) : Scheme.{u} (m + 2) :=
  L.catS C

variable {C : Finset (LProf I)}

theorem Lvl.Φlow_castAdd (R : LProf I) (e : Fin L.S.card) :
    L.Φlow C R (Fin.castAdd _ e) = L.σ (amal R) e := Lvl.Φcat_castAdd R e

theorem Lvl.Φlow_natAdd (R : LProf I) (i : Fin C.card) :
    L.Φlow C R (Fin.natAdd _ i) =
      agreementHeight (grid (g + 1) (bound I)) R (C.equivFin.symm i).1 :=
  Lvl.Φcat_natAdd R i

/-- The row labelling of a profile with values in the code grid lies in the code grid. -/
theorem Lvl.Good.Φlow_mem_codeGrid (hL : L.Good) {R : LProf I}
    (hR : ∀ f, R f ∈ codeGrid (g + 1) (bound I)) (z : Fin (L.S.card + C.card)) :
    L.Φlow C R z ∈ codeGrid (g + 1) (bound I) :=
  hL.Φcat_mem_codeGrid hR z

/-- Lawfulness below a pair not above `(univ, g + 1)` in the LOW layer is lawfulness in the level.
-/
theorem Lvl.isLawfulBelow_lowS_iff {X : Finset (Fin (m + 2)) × ℕ}
    (hX : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ X)
    {v : Fin (L.S.card + C.card) → Label.{u}} :
    (L.lowS C).rows.IsLawfulBelow X (fun d ↦ v d) ↔
      L.S.rows.IsLawfulBelow X (fun d ↦ v (Fin.castAdd _ d)) :=
  L.isLawfulBelow_catS_iff hX

/-- **The row labelling of a LOW profile is lawful below `(univ, g + 1)`** in the LOW layer. -/
theorem Lvl.Good.isLawfulBelow_Φlow (hL : L.Good) {R : LProf I} (hRC : R ∈ C)
    (hRB : ∀ f, R f ∈ codeGrid (g + 1) (bound I)) (hRc : IsCutLawful I (g + 1) (amal R)) :
    (L.lowS C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g + 1) fun z ↦ L.Φlow C R z :=
  hL.isLawfulBelow_Φcat hRC hRB hRc

/-- **The LOW layer over a good level is consistent.** -/
theorem Lvl.Good.lowS_consistent (hL : L.Good)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (amal P)) :
    (L.lowS C).rows.IsConsistent :=
  hL.catS_consistent hCsub

/-- **Lifts below a pair not above `(univ, g + 1)`** are those of the level. -/
theorem Lvl.cappedLift_lowS_iff {X Y : Finset (Fin (m + 2)) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ Y) :
    (L.lowS C).rows.CappedLift hXY ↔ L.S.rows.CappedLift hXY :=
  L.cappedLift_catS_iff hXY hY

/-- A cell of the LOW layer of scope other than the ground set below `(univ, g + 1)` is an old
amalgam cell of grade at most `g + 1`. -/
theorem Lvl.Good.exists_old_lowS (hL : L.Good) {z : Fin (L.lowS C).card}
    (hz : z ∈ (L.lowS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1))
    (hne : (L.lowS C).toCellScheme.scope z ≠ univ) :
    ∃ d, I.amalgam.toCellScheme.grade d ≤ g + 1 ∧ z = Fin.castAdd _ (L.embed d) :=
  hL.exists_old_catS hz hne

/-- **Extension through the LOW layer at a positive cap**
(`ProfileTower.Lvl.Good.exists_extension_cat`). -/
theorem Lvl.Good.exists_extension_low (hL : L.Good)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (amal P))
    {P : LProf I} (hP : P ∈ C) (hPo : orbitCode (g + 1) (amal P) = amal P) {h : Label.{u}}
    (hh : IsSelfVisible (g + 1) h) (hs : IsShort (g + 1) h) (hb : h ≠ ⊥) {W : Prof I}
    (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h) {β : Label.{u}}
    (hβ : min β h = min (P (Sum.inr ())) h) (hQC : withCutoff (orbitCode (g + 1) W) β ∈ C) :
    ∃ q : (L.lowS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.lowS C).rows.IsLawfulBelow (univ, g + 1) q ∧
      (∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        q ⟨Fin.castAdd _ (L.embed d), by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            hL.gradedIndex_embed]; exact ⟨subset_univ _, hd⟩⟩ = W d) ∧
      ∀ z, min (q z) h = min (L.Φlow C P z) h :=
  hL.exists_extension_cat hCsub hP hPo hh hs hb hWP hβ hQC

/-- **Extension through the LOW layer at the cap `⊥`**
(`ProfileTower.Lvl.Good.exists_extension_cat_bot`). -/
theorem Lvl.Good.exists_extension_low_bot (hL : L.Good)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (amal P))
    {W : Prof I} (hQC : withCutoff (orbitCode (g + 1) W) ⊥ ∈ C) :
    ∃ q : (L.lowS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.lowS C).rows.IsLawfulBelow (univ, g + 1) q ∧
      ∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        q ⟨Fin.castAdd _ (L.embed d), by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            hL.gradedIndex_embed]; exact ⟨subset_univ _, hd⟩⟩ = W d :=
  hL.exists_extension_cat_bot hCsub hQC

/-- A cell of the LOW layer of graded index `(univ, g + 1)` is a controller. -/
theorem Lvl.exists_natAdd_eq_lowS (L : Lvl I g) {u : Fin (L.lowS C).card}
    (hu : (L.lowS C).toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), g + 1)) :
    ∃ i, Fin.natAdd _ i = u :=
  L.exists_natAdd_eq_catS hu

local notation "𝒞" => lowCat I (g + 1) N T o r

/-- **The capped lift from a coatom into the LOW layer over a good level**, given the LOW step on
the amalgam with the cap `⊥` part explicit (`ProfileTower.Lvl.Good.cappedLift_catS`). -/
theorem Lvl.Good.cappedLift_lowS (hL : L.Good) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hbot : ∀ w : Fin (L.lowS 𝒞).card → Label.{u},
      (L.lowS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
      ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
        ∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d)))
    (hstep : ∀ P ∈ 𝒞, ∀ h : Label.{u}, IsSelfVisible (g + 1) h → IsShort (g + 1) h → ⊥ < h →
      ∀ w : Fin (L.lowS 𝒞).card → Label.{u},
      (L.lowS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
      (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
          min (w (Fin.castAdd _ (L.embed d))) h = min (P (Sum.inl d)) h) →
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (g + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧
        IsLowAt (g + 1) N T (Sum.inl o) (Sum.inl r) (Sum.inr ())
          (withCutoff (orbitCode (g + 1) W) β)) :
    (L.lowS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_catS hgm hx (fun hact ↦ absurd hact not_lt_bot) (fun w hw ↦ by
    obtain ⟨W, hW, hWw⟩ := hbot w hw
    exact ⟨W, hW, hWw, lowPred_withCut_bot _⟩) hstep

/-- **The LOW step on the amalgam** from the coatom `univ.erase x` at the grade `g + 1`: the
catalogue step (`ProfileTower.Lvl.CatStep`) for the LOW predicate.  Open. -/
abbrev Lvl.LowStep (L : Lvl I g) (N : Finset (Fin I.amalgam.card ⊕ Unit))
    (T : Set (Fin I.amalgam.card ⊕ Unit)) (o r : Fin I.amalgam.card) (x : Fin (m + 2)) : Prop :=
  L.CatStep (lowPred (g + 1) N T o r) x

/-- **The capped lift from a coatom into the LOW layer over a good level from the LOW step**
(`ProfileTower.Lvl.Good.cappedLift_catS_of_catStep`; the profiles with the cutoff `⊥` are LOW). -/
theorem Lvl.Good.cappedLift_lowS_of_lowStep (hL : L.Good) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hstep : L.LowStep N T o r x) :
    (L.lowS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_catS_of_catStep hgm hx lowPred_withCut_bot hstep

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowTowerLevel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowTower

/-!
# The catalogue layer as a level of the profile tower

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the display above the
controllers); semantic contract, items 3, 4 and 8.

Above the grade `K` of the controllers the display is to be completed by the canonical layers of the
profile tower (`ProfileTower.Lvl.next`, `ProfileTower.Lvl.Good.next`) and the completion below the
full grade (`VaughtConjecture.Extension.ProfileTowerCompletion`).  Both start from a good level
(`ProfileTower.Lvl.Good`).  This file makes the catalogue layer of a predicate `A` over a good level
at the grade `g` a level at the grade `g + 1` (`ProfileTower.Lvl.catNext`) and proves it good
(`ProfileTower.Lvl.Good.catNext`, compiled in this repository) when `A` holds at every profile
with the cutoff `⊥` and the layer lifts capped from the two coatoms at the grade `g + 1`.

**The section operator** (`ProfileTower.Lvl.catσ`).  As for the canonical next level, at the cells
of grade at most `g + 1` the section of a profile `P` is the row labelling of its code, read by the
upper decoder of its splice at the grade `g + 1` for caps at `g + 2`; the code is the orbit code of
the splice with the cutoff `⊥`, which lies in the catalogue of `A` (`A` holds with the cutoff `⊥`;
for the LOW clause, a profile with the cutoff `⊥` is not active).  Above, it is the section of the
level.  Every field of `ProfileTower.Lvl.Good` is proved as for the canonical next level: the
agreement heights of two codes with the cutoff `⊥` agree capped where the codes do, the rows of the
catalogue profiles lie in the code grid, and the old cells are read literally.  The lift from
the two coatoms at the grade `g + 1` is a hypothesis; for the LOW predicate it is
`ProfileTower.Lvl.Good.cappedLift_lowS_seed` (`ProfileTower.Lvl.Good.lowNext`, in
`VaughtConjecture.Continuation.LowDisplayLayer`).  This file imports only the generic tower of
profiles (`VaughtConjecture.Continuation.LowTower`), not the LOW steps.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {g : ℕ} {L : Lvl I g}
  {A : CProf I → Prop}

local notation "𝒞" => predCat I (g + 1) A

variable (A) in
/-- The **section operator of the catalogue layer**: at the cells of grade at most `g + 1`, the row
labelling of the code of the profile with the cutoff `⊥`, read by the upper decoder of its splice;
above, the section of the level. -/
noncomputable def Lvl.catσ (L : Lvl I g) (P : Prof I) :
    Fin (L.S.card + (predCat I (g + 1) A).card) → Label.{u} := fun z ↦
  if (L.S.appendFullCellsScheme (g + 1) (predCat I (g + 1) A).card).grade z ≤ g + 1 then
    upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
      (L.Φcat (predCat I (g + 1) A) (withCut (code (g + 1) P) ⊥) z)
  else Fin.append (L.σ P) (fun _ ↦ ⊥) z

variable (A) in
/-- **The catalogue layer as a level** at the grade `g + 1`. -/
noncomputable def Lvl.catNext (L : Lvl I g) : Lvl I (g + 1) where
  S := L.catS (predCat I (g + 1) A)
  σ := L.catσ A
  embed := L.embed.trans (Fin.castAddOrderEmb _)
  inv d := by
    induction d using Fin.addCases with
    | left d =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd, Scheme.appendFullCellsScheme_scope_castAdd]
      exact (L.inv d).imp_left fun h ↦ h.trans (Nat.le_succ g)
    | right i => exact .inl (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

theorem Lvl.catσ_of_le {P : Prof I} {z : Fin (L.S.card + (𝒞).card)}
    (hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1) :
    L.catσ A P z = upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
      (L.Φcat 𝒞 (withCut (code (g + 1) P) ⊥) z) := by
  unfold Lvl.catσ; exact ite_eq_left hz

theorem Lvl.Good.exists_old_of_lt_cat (hL : L.Good) {z : Fin (L.S.card + (𝒞).card)}
    (hz : ¬ (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1) :
    ∃ d, z = Fin.castAdd _ (L.embed d) := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le hz
  | left e =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd] at hz
    obtain ⟨d, rfl⟩ := hL.mem_range_of_lt (by omega : g < L.S.toCellScheme.grade e)
    exact ⟨d, rfl⟩

theorem Lvl.Good.catσ_old_of_lt (hL : L.Good) {P : Prof I} {d : Fin I.amalgam.card}
    (hd : ¬ (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade
      (Fin.castAdd _ (L.embed d)) ≤ g + 1) :
    L.catσ A P (Fin.castAdd _ (L.embed d)) = P d := by
  unfold Lvl.catσ
  rw [ite_eq_right hd, Fin.append_left, hL.literal]

/-- The code of a profile lawful on the cut, with the cutoff `⊥`, lies in the catalogue. -/
theorem withCut_code_mem_predCat (hA0 : ∀ W : Prof I, A (withCut W ⊥)) {P : Prof I}
    (hP : IsCutLawful I (g + 1) P) : withCut (code (g + 1) P) ⊥ ∈ 𝒞 :=
  mem_predCat_of (isCutLawful_hat hP) (Finset.mem_insert_self _ _) (hA0 _)

theorem withCut_code_mem_codeGrid (P : Prof I) (f : Fin I.amalgam.card ⊕ Unit) :
    withCut (code (g + 1) P) ⊥ f ∈ codeGrid (g + 1) (bound I) := by
  rcases f with d | z
  · exact code_mem_codeGrid _ _ _
  · exact Finset.mem_insert_self _ _

/-- **The good level below the catalogue layer, and the catalogue layer lifting from the two
coatoms at the grade `g + 1`, give a good level.** -/
theorem Lvl.Good.catNext (hL : L.Good) (hgm : g + 1 ≤ m) (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hlift : ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
        (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩) :
    (L.catNext A).Good := by
  have hCsub : ∀ P ∈ 𝒞, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) := fun P hP ↦ ⟨(mem_predCat.mp hP).1, (mem_predCat.mp hP).2.1⟩
  have hemb := Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) (𝒞).card
    (fun i ↦ L.Φcat 𝒞 ((𝒞).equivFin.symm i).1) L.not_le
  refine
    { lowerEmb := hemb.comp hL.lowerEmb
      scope_embed := fun d ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (hL.scope_embed d)
      comap_rows := ?_
      mem_range := ?_
      faces := hL.faces
      wf := Scheme.isWellFormed_appendFullCells (M := (𝒞).card)
        (r := fun i ↦ L.Φcat 𝒞 ((𝒞).equivFin.symm i).1) (h := L.not_le) hL.wf (by omega)
        (by omega)
      coded := Scheme.isCoded_appendFullCells (h := L.not_le) hL.coded fun i d ↦
        lt_omega0_sq_of_mem_codeGrid (hL.Φcat_mem_codeGrid (hCsub _ ((𝒞).equivFin.symm i).2).1 d)
      consistent := hL.catS_consistent hCsub
      lawful := fun P hP ↦ ?_
      mem := fun P hP z ↦ ?_
      literal := fun P d ↦ ?_
      capAgree := fun P P' hP h hh hs hag z ↦ ?_
      readable := fun Q hQ hQB z ↦ ?_
      lift := fun x hx j hj ↦ ?_
      complete := fun j hj0 hj ↦ ?_ }
  · have h := Rows.comap_comap (L.catS 𝒞).rows hemb hL.lowerEmb
    rw [Scheme.comap_rows_castAdd, hL.comap_rows] at h
    exact h.symm
  · intro z hz
    induction z using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
    | left e =>
      have hz' : L.S.toCellScheme.scope e ≠ univ := by
        have := (Scheme.appendFullCellsScheme_scope_castAdd L.S (g + 1) (𝒞).card e)
        exact fun h ↦ hz (this.trans h)
      obtain ⟨d, rfl⟩ := hL.mem_range e hz'
      exact ⟨d, rfl⟩
  · -- lawful
    have hQ := withCut_code_mem_predCat hA0 hP
    have h := (hL.isLawfulBelow_Φcat hQ (hCsub _ hQ).1 (hCsub _ hQ).2).map_of_apply_eq_bot
      (fun z ↦ z.2.2)
      (isWitness_upperDecoderAt (w := hat I (g + 1) P) (B := bound I) (K := g + 2) (by omega))
      (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
    refine (Rows.isLawfulBelow_congr (R := (L.catS 𝒞).rows)
      (w := fun z ↦ upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
        (L.Φcat 𝒞 (withCut (code (g + 1) P) ⊥) z)) (w' := L.catσ A P) fun z hz ↦ ?_).mp h
    exact (L.catσ_of_le hz.2).symm
  · -- mem
    change L.catσ A P z ∈ _
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.catσ_of_le hz]
      exact upperDecoderAt_mem_codeGrid_of_mem (by omega) (hat_mem_codeGrid hP)
        (hL.Φcat_mem_codeGrid (withCut_code_mem_codeGrid _) z)
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.catσ_old_of_lt hz]
      exact hP d
  · -- literal
    change L.catσ A P (Fin.castAdd _ (L.embed d)) = P d
    by_cases hd : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade
        (Fin.castAdd _ (L.embed d)) ≤ g + 1
    · rw [L.catσ_of_le hd, Lvl.Φcat_castAdd, hL.literal]
      change upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
        (code (g + 1) P d) = P d
      rw [upperDecoderAt_orbitCode, hat_of_le]
      rw [Scheme.appendFullCellsScheme_grade_castAdd, hL.lowerEmb.grade_eq] at hd
      exact hd
    · exact hL.catσ_old_of_lt hd
  · -- capAgree
    change min (L.catσ A P z) h = min (L.catσ A P' z) h
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.catσ_of_le hz, L.catσ_of_le hz]
      refine min_upperDecoderAt_comp_eq (k := g + 1) (K := g + 2) (by omega) hh hs
        (fun d ↦ le_gridPoint_of_mem_codeGrid (hat_mem_codeGrid hP d)) (min_hat_eq hag)
        (fun c ↦ L.Φcat 𝒞 (withCut c ⊥)) (fun c c' hc hc' Γ hΓv hΓs hcc z ↦ ?_) z
      have hcB (d : Fin I.amalgam.card) : c d ∈ codeGrid (g + 1) (bound I) :=
        codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc d)
      have hcB' (d : Fin I.amalgam.card) : c' d ∈ codeGrid (g + 1) (bound I) :=
        codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc' d)
      induction z using Fin.addCases with
      | left e =>
        rw [Lvl.Φcat_castAdd, Lvl.Φcat_castAdd]
        exact hL.capAgree c c' hcB Γ hΓv hΓs hcc e
      | right i =>
        rw [Lvl.Φcat_natAdd, Lvl.Φcat_natAdd]
        refine min_agreementHeight_eq_of_isShort hΓv hΓs (fun f ↦ ?_) (fun f ↦ ?_) _
        · rcases f with d | z
          · exact ⟨hcB d, hcB' d⟩
          · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        · rcases f with d | z
          · exact hcc d
          · rfl
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.catσ_old_of_lt hz, hL.catσ_old_of_lt hz]
      exact hag d
  · -- readable
    change IsReadableAt (g + 1 + 1) Q (L.catσ A Q z)
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.catσ_of_le hz]
      refine isReadableAt_upperDecoderAt_of_mem hQ (by omega) (hat_mem_codeGrid hQB)
        (fun d ↦ ?_) (hL.Φcat_mem_codeGrid (withCut_code_mem_codeGrid _) z)
      by_cases hd : I.amalgam.toCellScheme.grade d ≤ g + 1
      · rw [hat_of_le hd]; exact isReadableAt_apply Q d
      · rw [hat_of_lt (_root_.not_le.mp hd)]; exact .inl rfl
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.catσ_old_of_lt hz]
      exact isReadableAt_apply Q d
  · -- lift
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact (L.cappedLift_catS_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr
        (hL.lift x hx j (by omega))
    · exact hlift x hx
  · -- complete
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · obtain ⟨e, he⟩ := hL.complete j hj0 (by omega)
      exact ⟨Fin.castAdd _ e, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).trans he⟩
    · obtain ⟨i₀, -⟩ := exists_equivFin_eq (C := 𝒞) (bot_mem_predCat (hA0 (fun _ ↦ ⊥) |> fun h ↦
        by convert h using 1; funext f; rcases f with d | z <;> rfl))
      exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩

/-! ### The canonical levels above -/

/-- The **canonical levels above a level**: `j` canonical next levels (`ProfileTower.Lvl.next`). -/
noncomputable def Lvl.iter {g' : ℕ} (N : Lvl I g') : (j : ℕ) → Lvl I (g' + j)
  | 0 => N
  | j + 1 => (N.iter j).next

/-- **The canonical levels above a good level are good**, up to the grade `m`
(`ProfileTower.Lvl.Good.next`); with the LOW level (`ProfileTower.Lvl.Good.lowNext`) as base they
complete the display above the controllers, and the last one, a next level, extends at `⊥`
(`ProfileTower.Lvl.Good.hasBotExtension_next`), as `ProfileTower.Lvl.Good.completion` asks. -/
theorem Lvl.Good.iter {g' : ℕ} {N : Lvl I g'} (hN : N.Good) :
    ∀ j, g' + j ≤ m → (N.iter j).Good
  | 0, _ => hN
  | j + 1, h => (hN.iter j (by omega)).next (by omega)

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Extension.AdmittedFieldLayer
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FieldLayer

/-!
# The field layer on a sub-catalogue, and the admitted field layer

Roadmap, Layer 3, 3.1, (R6), the completion below the full grade with a restricted catalogue at the
reading grades.

Let `S` be a scheme on `n` points none of whose cells lies above `(univ, k)`, and `C` a finite set
of labellings of the cells of `S`.  The **field layer on `C`** (`Scheme.fieldLayerOn S k C hS`)
appends to `S` one cell of scope `univ` and grade `k` for each member of `C`; the row of the new
cell of `a` is its **field row on `C`** (`Scheme.fieldRowOn`): `a` on the old cells, and at the new
cell of `b` the agreement height of `a` and `b` in the grid of the field layer
(`Scheme.fieldGrid`).  On the full canonical catalogue it is the canonical field layer
(`Scheme.fieldLayerOn_catalogue`, by definition).

* **Per-entry legality** (`Scheme.isLawful_fieldRowOn`): the field row on `C` of a member of `C`
  that lies in the canonical catalogue is a lawful section of the layer on `C`: on the old cells
  it is the entry, at a new cell its locality is the identity capped at the agreement height, and
  availability holds at its own cell, whose diagonal entry is the ceiling of the grid.
* For a sub-catalogue `C ⊆ S.catalogue k` the layer is consistent, well formed (when `(univ, k)`
  is a graded face), coded, and its new rows are short at `k` and never the formal top
  (`Scheme.isConsistent_fieldLayerOn`, `Scheme.isWellFormed_fieldLayerOn`,
  `Scheme.isCoded_fieldLayerOn`, `Scheme.isShort_ne_top_row_fieldLayerOn`).

**The admitted field layer.**  For a predicate `A` on the labellings of the cells of `S`, the
**admitted catalogue** (`Scheme.admittedCatalogue S k A`) is the set of entries of the canonical
catalogue satisfying `A`, and the **admitted field layer** (`Scheme.admittedFieldLayer`) is the
field layer on it.  Its laws are those of the field layer on a sub-catalogue; when `A` holds at
the constant `⊥`, it carries a cell at `(univ, k)` (`Scheme.bot_mem_admittedCatalogue`); the row
of every new cell reads, on the old cells, an entry satisfying `A`
(`Scheme.exists_admitted_row_admittedFieldLayer`); and for `A` everywhere true it is the canonical
field layer (`Scheme.admittedFieldLayer_true`).  Bountifulness of an admitted layer is not proved
here: the lifts of the canonical field layer (`Scheme.exists_isLawfulBelow_fieldLayer`,
`Scheme.exists_extension_fieldLayer`) use the entry of the orbit code of the whole boundary
labelling, which need not satisfy `A`.

## Placement

The completion below the full grade with admitted rows at the reading grades
(`roadmap/README.md`, Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} (S : Scheme.{u} n) (k : ℕ) (C : Finset (Fin S.card → Label.{u}))

/-! ### The field layer on a sub-catalogue -/

variable {S} in
/-- The member of `C` of the new cell `i`. -/
noncomputable def entryOn (i : Fin C.card) : Fin S.card → Label.{u} := (C.equivFin.symm i).1

variable {S k C}

/-- The member of the new cell `i` lies in `C`. -/
theorem entryOn_mem (i : Fin C.card) : entryOn C i ∈ C := (C.equivFin.symm i).2

/-- Every member of `C` is the member of some new cell. -/
theorem exists_entryOn_eq {a : Fin S.card → Label.{u}} (ha : a ∈ C) : ∃ i, entryOn C i = a :=
  ⟨C.equivFin ⟨a, ha⟩, by simp [entryOn]⟩

variable (S k C) in
/-- The **field row on `C`** of a labelling `a` of the old cells: `a` on the old cells, and on the
new cell `j` the agreement height of `a` with the member of `j`. -/
noncomputable def fieldRowOn (a : Fin S.card → Label.{u}) : Fin (S.card + C.card) → Label.{u} :=
  Fin.append a fun j ↦ agreementHeight (S.fieldGrid k) a (entryOn C j)

/-- The field row on `C` reads the labelling on the old cells. -/
@[simp] theorem fieldRowOn_castAdd (a : Fin S.card → Label.{u}) (d : Fin S.card) :
    S.fieldRowOn k C a (Fin.castAdd _ d) = a d :=
  Fin.append_left _ _ d

/-- The field row on `C` reads an agreement height on the new cells. -/
@[simp] theorem fieldRowOn_natAdd (a : Fin S.card → Label.{u}) (j : Fin C.card) :
    S.fieldRowOn k C a (Fin.natAdd _ j) = agreementHeight (S.fieldGrid k) a (entryOn C j) :=
  Fin.append_right _ _ j


/-- The field row on `C` of a catalogue entry takes its values in the code grid with block bound
`2 N + 2`. -/
theorem fieldRowOn_mem_codeGrid {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue k)
    (x : Fin (S.card + C.card)) : S.fieldRowOn k C a x ∈ codeGrid k (2 * S.card + 2) := by
  induction x using Fin.addCases with
  | left d =>
    rw [fieldRowOn_castAdd]
    exact codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue ha d)
  | right j =>
    rw [fieldRowOn_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- Two field rows on `C` agree capped at the agreement height of their labellings. -/
theorem min_fieldRowOn_agreementHeight (a b : Fin S.card → Label.{u}) (x : Fin (S.card + C.card)) :
    min (S.fieldRowOn k C a x) (agreementHeight (S.fieldGrid k) a b) =
      min (S.fieldRowOn k C b x) (agreementHeight (S.fieldGrid k) a b) := by
  induction x using Fin.addCases with
  | left d =>
    rw [fieldRowOn_castAdd, fieldRowOn_castAdd]
    exact (agreementHeight_spec (bot_mem_grid _ _) a b).2 d
  | right j =>
    rw [fieldRowOn_natAdd, fieldRowOn_natAdd]
    exact agreementHeight_tri (bot_mem_grid _ _) a b _

variable (S k C) in
/-- **The field layer on `C`** at grade `k`: the cells of `S`, followed by one cell of scope
`univ` and grade `k` for each member of `C`, whose row is the field row on `C` of the member. -/
noncomputable abbrev fieldLayerOn
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n :=
  S.appendFullCells k C.card (fun i ↦ S.fieldRowOn k C (entryOn C i)) hS

variable {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **On the canonical catalogue, the field layer on `C` is the canonical field layer.** -/
theorem fieldLayerOn_catalogue : S.fieldLayerOn k (S.catalogue k) hS = S.fieldLayer k hS := rfl

/-- The row of a new cell is the field row on `C` of its member. -/
theorem fieldLayerOn_row_natAdd (i : Fin C.card) (t) :
    (S.fieldLayerOn k C hS).rows.row (Fin.natAdd S.card i) t =
      S.fieldRowOn k C (entryOn C i) t.1 :=
  appendFullCells_row_natAdd i t

/-- **Per-entry legality**: the field row on `C` of a member of `C` that lies in the canonical
catalogue is a lawful section of the field layer on `C`.  On the old cells it is the entry, lawful
in `S`; at a new cell its locality is the identity capped at the agreement height, by the
ultrametric inequality; availability at the full face holds at the cell of the entry itself, whose
diagonal entry is the ceiling of the grid. -/
theorem isLawful_fieldRowOn {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue k) (haC : a ∈ C) :
    (S.fieldLayerOn k C hS).rows.IsLawful (S.fieldRowOn k C a) := by
  refine isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) fun s _ ↦ ?_
  · convert (mem_catalogue.mp ha).1 using 1
    exact funext fun d ↦ fieldRowOn_castAdd a d
  · rw [fieldRowOn_natAdd]
    exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · have hc := isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid k (2 * S.card + 2))
      a (entryOn C i)).1
    convert (TransformsTo.refl (fun t : (S.appendFullCellsScheme k C.card).below
      ((S.appendFullCellsScheme k C.card).gradedIndex (Fin.natAdd S.card i)) ↦
        (S.appendFullCellsScheme k C.card).grade t)
          fun t ↦ S.fieldRowOn k C (entryOn C i) t.1)
      |>.min_const (K := k) (fun t ↦ t.2.2.trans (appendFullCellsScheme_grade_natAdd S k _ i).le)
        hc using 1
    funext t
    rw [fieldRowOn_natAdd]
    exact min_fieldRowOn_agreementHeight a _ t.1
  · obtain ⟨i, hi⟩ := exists_entryOn_eq haC
    refine ⟨i, ?_⟩
    rw [fieldRowOn_natAdd, hi, agreementHeight_self (gridPoint_mem_grid le_rfl)
      fun x hx ↦ le_gridPoint_of_mem_grid hx]
    exact le_gridPoint_of_mem_codeGrid (fieldRowOn_mem_codeGrid ha s)

/-- **The field layer on a sub-catalogue is consistent**: the old rows are those of `S`, and the
new rows are field rows of catalogue entries in `C`. -/
theorem isConsistent_fieldLayerOn (hcons : S.rows.IsConsistent) (hC : C ⊆ S.catalogue k) :
    (S.fieldLayerOn k C hS).rows.IsConsistent :=
  isConsistent_appendFullCells hcons fun i ↦
    isLawful_fieldRowOn (hC (entryOn_mem i)) (entryOn_mem i)

/-- **The field layer on `C` is well formed** when `(univ, k)` is a graded face. -/
theorem isWellFormed_fieldLayerOn (hwf : S.IsWellFormed) (hk0 : 0 < k) (hkn : k ≤ n) :
    (S.fieldLayerOn k C hS).IsWellFormed :=
  isWellFormed_appendFullCells hwf hk0 hkn

/-- **The field layer on a sub-catalogue is coded.** -/
theorem isCoded_fieldLayerOn (hc : S.IsCoded) (hC : C ⊆ S.catalogue k) :
    (S.fieldLayerOn k C hS).IsCoded :=
  isCoded_appendFullCells hc fun i x ↦
    lt_omega0_sq_of_mem_codeGrid (fieldRowOn_mem_codeGrid (hC (entryOn_mem i)) x)

/-- **The new rows of the field layer on a sub-catalogue are short at `k` and never the formal
top.** -/
theorem isShort_ne_top_row_fieldLayerOn (hC : C ⊆ S.catalogue k) (i : Fin C.card) (t) :
    IsShort k ((S.fieldLayerOn k C hS).rows.row (Fin.natAdd S.card i) t) ∧
      (S.fieldLayerOn k C hS).rows.row (Fin.natAdd S.card i) t ≠ ⊤ := by
  rw [fieldLayerOn_row_natAdd]
  exact ⟨isShort_of_mem_codeGrid (fieldRowOn_mem_codeGrid (hC (entryOn_mem i)) t.1),
    ne_top_of_mem_codeGrid (fieldRowOn_mem_codeGrid (hC (entryOn_mem i)) t.1)⟩

/-- A cell of the field layer on `C` of graded index `(univ, k)` is new. -/
theorem exists_natAdd_eq_fieldLayerOn {u : Fin (S.fieldLayerOn k C hS).card}
    (hu : (S.fieldLayerOn k C hS).toCellScheme.gradedIndex u = (univ, k)) :
    ∃ i, Fin.natAdd S.card i = u := by
  by_cases hlt : (u : ℕ) < S.card
  · refine absurd ?_ (hS ⟨u, hlt⟩)
    rw [← appendFullCellsScheme_gradedIndex_of_lt hlt]
    exact hu.ge
  · have hu' : (u : ℕ) < S.card + C.card := u.2
    exact ⟨⟨u - S.card, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The row of a new cell, read at an old cell, is the member of the new cell. -/
theorem fieldLayerOn_row_castAdd (i : Fin C.card) (d : Fin S.card)
    (hd : Fin.castAdd C.card d ∈ (S.fieldLayerOn k C hS).toCellScheme.below
      ((S.fieldLayerOn k C hS).toCellScheme.gradedIndex (Fin.natAdd S.card i))) :
    (S.fieldLayerOn k C hS).rows.row (Fin.natAdd S.card i) ⟨_, hd⟩ = entryOn C i d := by
  rw [fieldLayerOn_row_natAdd, fieldRowOn_castAdd]

/-! ### The admitted catalogue and the admitted field layer -/

variable (S k) in
open Classical in
/-- The **admitted catalogue** at grade `k` for a predicate `A`: the entries of the canonical
catalogue satisfying `A`. -/
noncomputable def admittedCatalogue (A : (Fin S.card → Label.{u}) → Prop) :
    Finset (Fin S.card → Label.{u}) :=
  (S.catalogue k).filter A

variable {A : (Fin S.card → Label.{u}) → Prop}

/-- Membership in the admitted catalogue: an entry of the canonical catalogue satisfying `A`. -/
theorem mem_admittedCatalogue {a : Fin S.card → Label.{u}} :
    a ∈ S.admittedCatalogue k A ↔ a ∈ S.catalogue k ∧ A a := by
  classical
  simp only [admittedCatalogue, Finset.mem_filter]

/-- The admitted catalogue is a sub-catalogue. -/
theorem admittedCatalogue_subset : S.admittedCatalogue k A ⊆ S.catalogue k :=
  fun _ ha ↦ (mem_admittedCatalogue.mp ha).1

/-- **The constant `⊥` is admitted when `A` holds there**, so that the admitted layer carries a
cell at `(univ, k)`. -/
theorem bot_mem_admittedCatalogue (hA : A fun _ ↦ ⊥) :
    (fun _ ↦ ⊥ : Fin S.card → Label.{u}) ∈ S.admittedCatalogue k A :=
  mem_admittedCatalogue.mpr ⟨bot_mem_catalogue S k, hA⟩

/-- **When `A` holds everywhere, the admitted catalogue is the canonical catalogue.** -/
theorem admittedCatalogue_of_forall (hA : ∀ a, A a) : S.admittedCatalogue k A = S.catalogue k := by
  ext a
  rw [mem_admittedCatalogue]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hA a⟩⟩


variable (S k A) in
/-- **The admitted field layer** at grade `k`: the field layer on the admitted catalogue. -/
noncomputable abbrev admittedFieldLayer
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n :=
  S.fieldLayerOn k (S.admittedCatalogue k A) hS

/-- **When `A` holds everywhere, the admitted field layer is the canonical field layer.** -/
theorem admittedFieldLayer_of_forall (hA : ∀ a, A a) :
    S.admittedFieldLayer k A hS = S.fieldLayer k hS := by
  rw [admittedFieldLayer, admittedCatalogue_of_forall hA, fieldLayerOn_catalogue]

/-- **For `A` everywhere true the admitted field layer is the canonical field layer.** -/
theorem admittedFieldLayer_true :
    S.admittedFieldLayer k (fun _ ↦ True) hS = S.fieldLayer k hS :=
  admittedFieldLayer_of_forall fun _ ↦ trivial




/-- **Every row of the admitted field layer at `(univ, k)` reads, on the old cells, an entry
satisfying `A`.** -/
theorem exists_admitted_row_admittedFieldLayer {u : Fin (S.admittedFieldLayer k A hS).card}
    (hu : (S.admittedFieldLayer k A hS).toCellScheme.gradedIndex u = (univ, k)) :
    ∃ a, a ∈ S.catalogue k ∧ A a ∧ ∀ d (hd : Fin.castAdd _ d ∈
        (S.admittedFieldLayer k A hS).toCellScheme.below
          ((S.admittedFieldLayer k A hS).toCellScheme.gradedIndex u)),
      (S.admittedFieldLayer k A hS).rows.row u ⟨_, hd⟩ = a d := by
  obtain ⟨i, rfl⟩ := exists_natAdd_eq_fieldLayerOn hu
  exact ⟨entryOn _ i, mem_admittedCatalogue.mp (entryOn_mem i) |>.1,
    mem_admittedCatalogue.mp (entryOn_mem i) |>.2, fun d hd ↦ fieldLayerOn_row_castAdd i d hd⟩

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.LevelOn
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.ProfileTowerCompletion

/-!
# Good levels relative to a family of catalogues

Roadmap, Layer 3, 3.1, (R6), the completion below the full grade with restricted catalogues at the
reading grades: the invariant of the levels of the tower of rank-normalized profiles when the
layers at some grades carry only the profiles of a sub-catalogue.

Let `D : ℕ → Finset (Prof I)` be a family of catalogues, `D k` the profiles that carry a cell of
full scope at the grade `k`.  A level `L` at the grade `g` is **good relative to `D`**
(`ProfileTower.Lvl.GoodOn D L`) when it has every property of a good level
(`ProfileTower.Lvl.Good`) except that its section operator need only be lawful below `(univ, g)`
at the profiles lawful on the grade-`g` cut **whose code at `g` lies in `D g`**
(`ProfileTower.Lvl.GoodOn.lawful`).  After a layer on a sub-catalogue, the section of a profile is
the decoded row labelling of its code, which is a lawful section only when the code has a cell.

* A good level is good relative to every family (`ProfileTower.Lvl.Good.toGoodOn`), and a good
  level is exactly a level good relative to the canonical catalogues
  (`ProfileTower.Lvl.good_iff_goodOn_cat`).  The statements relative to a family in these modules
  specialize, at the canonical catalogues `D = cat I ·` and `C = cat I (g + 1)` (where
  `ProfileTower.Lvl.nextSOn` and `ProfileTower.Lvl.ΦOn` are `ProfileTower.Lvl.nextS` and
  `ProfileTower.Lvl.Φ` by definition), to those of `ProfileTower.Lvl.Good` in
  `VaughtConjecture.Extension.ProfileTower`: for example `ProfileTower.Lvl.GoodOn.isLawfulBelow_ΦOn`
  to `ProfileTower.Lvl.Good.isLawfulBelow_Φ`, and the old-cell statements below to the lemmas of
  the same names for good levels.
* The facts about the old cells of a good level that do not use the section operator hold for a
  level good relative to a family (`ProfileTower.Lvl.GoodOn.gradedIndex_embed`,
  `ProfileTower.Lvl.GoodOn.isLawfulBelow_old_iff`, `ProfileTower.Lvl.GoodOn.cappedLift_old`,
  `ProfileTower.Lvl.GoodOn.mem_range_of_lt`, `ProfileTower.Lvl.GoodOn.mem_below_cover`,
  `ProfileTower.Lvl.GoodOn.grade_lt`).
* The code at `k` of a profile of the catalogue at `k + 1` lies in the catalogue at `k`
  (`ProfileTower.code_mem_cat_of_mem_cat`): the canonical catalogues satisfy the downward clause.

## Placement

The completion below the full grade with admitted rows at the reading grades
(`roadmap/README.md`, Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **The downward clause for the canonical catalogues**: the code at `k` of a profile of the
catalogue at `k + 1` lies in the catalogue at `k`. -/
theorem code_mem_cat_of_mem_cat {k : ℕ} {R : Prof I} (hR : R ∈ cat I (k + 1)) :
    code k R ∈ cat I k := by
  obtain ⟨⟨hC, hD⟩, -⟩ := mem_cat.mp hR
  have hcut : IsCutLawful I k R := ⟨hC.mono (X := (_, k)) ⟨subset_rfl, by omega⟩,
    hD.mono (X := (_, k)) ⟨subset_rfl, by omega⟩⟩
  obtain ⟨hC', hD'⟩ := isCutLawful_hat hcut
  exact mem_cat.mpr ⟨⟨hC'.orbitCode fun d ↦ d.2.2, hD'.orbitCode fun d ↦ d.2.2⟩,
    orbitCode_orbitCode⟩

/-- The code at `k` of a profile lawful on the grade-`k` cut lies in the catalogue at `k`. -/
theorem code_mem_cat_of_isCutLawful {k : ℕ} {P : Prof I} (hP : IsCutLawful I k P) :
    code k P ∈ cat I k := by
  obtain ⟨hC, hD⟩ := isCutLawful_hat hP
  exact mem_cat.mpr ⟨⟨hC.orbitCode fun d ↦ d.2.2, hD.orbitCode fun d ↦ d.2.2⟩,
    orbitCode_orbitCode⟩

/-- **The orbit code of a profile lawful on the cut lies in the catalogue.** -/
theorem orbitCode_mem_cat_of_isCutLawful {k : ℕ} {P : Prof I} (hP : IsCutLawful I k P) :
    orbitCode k P ∈ cat I k :=
  mem_cat.mpr ⟨⟨hP.1.orbitCode fun d ↦ d.2.2, hP.2.orbitCode fun d ↦ d.2.2⟩, orbitCode_orbitCode⟩

/-- **A level good relative to a family of catalogues `D`** at the grade `g`: the properties of a
good level (`ProfileTower.Lvl.Good`), with the section operator lawful only at the profiles lawful
on the grade-`g` cut whose code at `g` lies in `D g`. -/
structure Lvl.GoodOn {g : ℕ} (D : ℕ → Finset (Prof I)) (L : Lvl I g) : Prop where
  lowerEmb : I.amalgam.toCellScheme.IsLowerEmbedding L.S.toCellScheme L.embed
  scope_embed : ∀ d, L.S.toCellScheme.scope (L.embed d) = I.amalgam.toCellScheme.scope d
  comap_rows : L.S.rows.comap lowerEmb = I.amalgam.rows
  mem_range : ∀ z, L.S.toCellScheme.scope z ≠ univ → z ∈ Set.range L.embed
  faces : L.S.toCellScheme.faces = I.amalgam.toCellScheme.faces
  wf : L.S.IsWellFormed
  coded : L.S.IsCoded
  consistent : L.S.rows.IsConsistent
  lawful : ∀ P, IsCutLawful I g P → code g P ∈ D g →
    L.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g) fun z ↦ L.σ P z
  mem : ∀ P : Prof I, (∀ d, P d ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, L.σ P z ∈ codeGrid (g + 1) (bound I)
  literal : ∀ P d, L.σ P (L.embed d) = P d
  capAgree : ∀ P P' : Prof I, (∀ d, P d ∈ codeGrid (g + 1) (bound I)) → ∀ h : Label.{u},
    IsSelfVisible (g + 1) h → IsShort (g + 1) h → (∀ d, min (P d) h = min (P' d) h) →
    ∀ z, min (L.σ P z) h = min (L.σ P' z) h
  readable : ∀ Q : Prof I, orbitCode (g + 1) Q = Q → (∀ d, Q d ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, IsReadableAt (g + 1) Q (L.σ Q z)
  lift : ∀ x ∈ (Pts : Finset (Fin (m + 2))), ∀ j ≤ g,
    L.S.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
      ⟨erase_subset _ _, le_rfl⟩
  complete : ∀ j, 0 < j → j ≤ g →
    ∃ z, L.S.toCellScheme.gradedIndex z = ((univ : Finset (Fin (m + 2))), j)

section GoodOn

variable {g : ℕ} {L : Lvl I g} {D : ℕ → Finset (Prof I)}

/-- **A good level is good relative to every family of catalogues.** -/
theorem Lvl.Good.toGoodOn (hL : L.Good) (D : ℕ → Finset (Prof I)) : L.GoodOn D where
  lowerEmb := hL.lowerEmb
  scope_embed := hL.scope_embed
  comap_rows := hL.comap_rows
  mem_range := hL.mem_range
  faces := hL.faces
  wf := hL.wf
  coded := hL.coded
  consistent := hL.consistent
  lawful P hP _ := hL.lawful P hP
  mem := hL.mem
  literal := hL.literal
  capAgree := hL.capAgree
  readable := hL.readable
  lift := hL.lift
  complete := hL.complete

/-- **A good level is a level good relative to the canonical catalogues**, and conversely: the code
at `g` of a profile lawful on the grade-`g` cut lies in the catalogue at `g`
(`ProfileTower.code_mem_cat_of_isCutLawful`). -/
theorem Lvl.good_iff_goodOn_cat : L.Good ↔ L.GoodOn fun k ↦ cat I k :=
  ⟨fun h ↦ h.toGoodOn _, fun h ↦
    { h with lawful := fun P hP ↦ h.lawful P hP (code_mem_cat_of_isCutLawful hP) }⟩

theorem Lvl.GoodOn.gradedIndex_embed (hL : L.GoodOn D) (d : Fin I.amalgam.card) :
    L.S.toCellScheme.gradedIndex (L.embed d) = I.amalgam.toCellScheme.gradedIndex d :=
  Prod.ext (hL.scope_embed d) (hL.lowerEmb.grade_eq d)

/-- The amalgam is a source prefix of a level good relative to a family, off the ground set. -/
theorem Lvl.GoodOn.isSourcePrefix (hL : L.GoodOn D) {Y : Finset (Fin (m + 2)) × ℕ}
    (hY : Y.1 ≠ univ) : I.amalgam.toCellScheme.IsSourcePrefix L.S.toCellScheme L.embed Y :=
  ⟨hL.lowerEmb, hL.scope_embed, fun z hz ↦ hL.mem_range z fun he ↦
    hY (univ_subset_iff.mp (he ▸ (hz.1 : L.S.toCellScheme.scope z ⊆ Y.1)))⟩

theorem Lvl.GoodOn.isLawfulBelow_old_iff (hL : L.GoodOn D) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X.1 ≠ univ) {w : Fin L.S.card → Label.{u}} :
    L.S.rows.IsLawfulBelow X (fun z ↦ w z) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ w (L.embed d)) := by
  have h := hL.isSourcePrefix hX
  rw [← h.isLawfulBelow_iff le_rfl, hL.comap_rows]
  rfl

theorem Lvl.GoodOn.cappedLift_old (hL : L.GoodOn D) {X Y : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ I.amalgam.toCellScheme.gradedFaces) (hY : Y ∈ I.amalgam.toCellScheme.gradedFaces)
    (hY1 : Y.1 ≠ univ) (h : X ≤ Y) : L.S.rows.CappedLift h := by
  have hP := hL.isSourcePrefix hY1
  rw [← hP.cappedLift_iff h le_rfl, hL.comap_rows]
  exact I.isBountiful hX hY h

/-- A cell of a level of grade above `g` is old. -/
theorem Lvl.GoodOn.mem_range_of_lt (hL : L.GoodOn D) {z : Fin L.S.card}
    (hz : g < L.S.toCellScheme.grade z) : z ∈ Set.range L.embed :=
  hL.mem_range z ((L.inv z).resolve_left (by omega))

/-- **The cover of `(univ, g + 1)`** for a level good relative to a family. -/
theorem Lvl.GoodOn.mem_below_cover (hL : L.GoodOn D) {x y : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset _)) (hy : y ∈ (Pts : Finset _)) (hxy : x ≠ y) (z : Fin L.S.card)
    (hz : z ∈ L.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
    z ∈ L.S.toCellScheme.below (univ.erase x, g + 1) ∨
      z ∈ L.S.toCellScheme.below (univ, g) ∨ z ∈ L.S.toCellScheme.below (univ.erase y, g + 1) := by
  by_cases hzg : L.S.toCellScheme.grade z ≤ g
  · exact .inr (.inl ⟨subset_univ _, hzg⟩)
  obtain ⟨d, rfl⟩ := hL.mem_range_of_lt (_root_.not_le.mp hzg)
  have hd : I.amalgam.toCellScheme.grade d ≤ g + 1 := by
    have := hz.2
    rwa [hL.gradedIndex_embed] at this
  rcases I.scope_subset_or hx hy hxy d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, hL.gradedIndex_embed]; exact ⟨h, hd⟩
  · refine .inr (.inr ?_)
    rw [CellScheme.mem_below, hL.gradedIndex_embed]; exact ⟨h, hd⟩

end GoodOn

/-- Every cell of a level at the grade `m` good relative to a family has grade below `m + 2`. -/
theorem Lvl.GoodOn.grade_lt {L : Lvl I m} {D : ℕ → Finset (Prof I)} (hL : L.GoodOn D)
    (z : Fin L.S.card) : L.S.toCellScheme.grade z < m + 2 := by
  rcases L.inv z with h | h
  · omega
  · obtain ⟨d, rfl⟩ := hL.mem_range z h
    rw [hL.lowerEmb.grade_eq]
    exact I.grade_lt d

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Extension.Admission
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AdmittedFieldLayer
-- import VaughtConjecture.Extension.LevelOn

/-!
# Admissions: restricted catalogues at the reading grades, and recognition

Roadmap, Layer 3, 3.1, (R6), the completion below the full grade with a restricted catalogue at the
reading grades.

Let `I` be a seed.  A **state** (`Seed.State`) is a labelling of the cells of the amalgam, the old
cells of every completion.  An **admission** (`Seed.Admission`) from the grade `N` is a predicate
`Adm` on states, a bottom class `InClass`, and a predicate `CapBot` of states admitted
unconditionally, with four laws:

* **(A1) transforms** (`Seed.Admission.map`): admitted states are closed under the transformation
  image `s ↦ min (σ ∘ s) (g ∘ grade)` of every witness `(g, σ)`, over the grading of the amalgam;
  this is the form in which locality presents a row (`Label.TransformsTo`).  It is not closure
  under `s ↦ σ ∘ s`: the shifter commutes with visibility replacement only under its suppressor;
* **(A2) caps** (`Seed.Admission.cap`): capping an admitted state at a label self-visible at a
  grade `k ≥ N` keeps it admitted;
* **(A0) bottom** (`Seed.Admission.bot`, `Seed.Admission.adm_of_capBot`): the constant `⊥` and
  the states of `CapBot` are admitted.

The rows allowed at the reading grades are the **reading rows** (`Seed.Admission.Row`): the
admitted states in the class, and the states of `CapBot`.  So `Adm` is the relation recognized
(`CompletionBelowFullGrade.adm_of_isLawfulBelow`), closed under transformations, and the class
enters only through the rows of the catalogue: the implication "in the class, then admitted" is not
closed under transformations, since a witness given by locality need not reflect `⊥`, so
recognition does not transport the class and the catalogue keeps only reading rows.

**Recognition** (`CompletionBelowFullGrade.adm_of_isLawfulBelow`).  In a completion whose rows of
full scope at the grades `≥ N` are admitted (`CompletionBelowFullGrade.HasAdmittedRows`), every
labelling `q` lawful below `(univ, j)`, `j ≥ N`, has, at every cell `u` of graded index
`(univ, j)`, the state `min (q̂_j) (q u)` admitted, `q̂_j` the splice at `j` of its old part: by
locality at `u` the row of `u` transforms to it, and by (A1).

**The coatom provision is a consequence** (`CompletionBelowFullGrade.coatomProvision`).  Every
completion with admitted rows has the coatom provision (`Seed.CoatomProvision`): at every grade
`k ≥ N`, `0 < k ≤ m + 1`, every state lawful below a coatom `(C, k)` agrees below `(C, k)` with a
state `W` lawful on the grade-`k` cut (`ProfileTower.IsCutLawful`) having the provision at `k`
(`Seed.ProvisionAt`: some cap `H` self-visible at `k`, at least every value of `W` at a cell of
grade `k`, has `min (ŵ_k) H` admitted, `ŵ_k` the splice of `W` at `k`, `ProfileTower.hat`).  The
capped lift at `⊥` from one coatom extends every state lawful below it, and every labelling lawful
below `(univ, j)`, `j ≥ N`, has the provision at its old part
(`CompletionBelowFullGrade.provisionAt_of_isLawfulBelow`: availability at the old cells of grade
`j`, then recognition at a cell of `(univ, j)` of largest label).

**The admitted catalogues and layers.**  The **admitted profile catalogue**
(`ProfileTower.admittedCat`) is the set of rank-normalized profiles of the catalogue at the grade
`k` whose splices at `k` are reading rows.  Over a level `L` at the grade `g` of the tower of
rank-normalized profiles, the **layer on a sub-catalogue** `C` (`ProfileTower.Lvl.nextSOn`)
appends one cell of full scope and grade `g + 1` for each profile of `C`, with the row labelling
`ProfileTower.Lvl.ΦOn` (the section of the profile at the cells of the level, agreement heights at
the new cells); on the whole catalogue it is the next scheme of the level
(`ProfileTower.Lvl.nextSOn_cat`).  Per-entry legality (`ProfileTower.Lvl.GoodOn.isLawfulBelow_ΦOn`),
consistency, well-formedness and coding hold for every sub-catalogue of a level good relative to a
family.  The **admitted layer** (`ProfileTower.Lvl.admittedNextS`) is the layer on the admitted
catalogue; its rows of full scope are reading rows
(`ProfileTower.Lvl.GoodOn.row_rowAt_admittedNextS`), hence admitted (`Seed.Admission.Row.adm`).
The admitted analogue of the canonical field layer at the top grade is
`ProfileTower.Lvl.admittedTop`, the admitted field layer (`Scheme.admittedFieldLayer`) for the
reading rows read on the old cells.

**The trivial admission** (`Seed.Admission.all`): every state admitted and a reading row.  Its
admitted catalogue is the whole catalogue and its admitted layers are the canonical ones
(`ProfileTower.admittedCat_all`, `ProfileTower.Lvl.admittedNextS_all`,
`ProfileTower.Lvl.admittedTop_all`).

The lifts into an admitted layer are in `VaughtConjecture.Extension.AdmittedLift`, and the
completion with admitted rows in `VaughtConjecture.Extension.RowCompletionZero`.

## Placement

The completion below the full grade with admitted rows at the reading grades
(`roadmap/README.md`, Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- A **state**: a labelling of the cells of the amalgam. -/
abbrev State : Type (u + 1) := Fin I.amalgam.card → Label.{u}

/-- **The provision at a grade and a boundary state**: some cap `H` self-visible at `k`, at least
every value of `W` at a cell of grade `k`, has the splice of `W` at `k` capped at `H` admitted. -/
def ProvisionAt (Adm : I.State → Prop) (k : ℕ) (W : I.State) : Prop :=
  ∃ H : Label.{u}, IsSelfVisible k H ∧
    (∀ d, I.amalgam.toCellScheme.grade d = k → W d ≤ H) ∧
      Adm fun d ↦ min (ProfileTower.hat I k W d) H

/-- **The coatom provision from the grade `N`**: at every grade `k ≥ N` with `0 < k ≤ m + 1` and
either coatom `C`, every state lawful below `(C, k)` agrees below `(C, k)` with a state lawful on
the grade-`k` cut that has the provision at `k`.  It is what the capped lift at `⊥` from one coatom
into the full face asks of an admitted completion (`CompletionBelowFullGrade.coatomProvision`). -/
def CoatomProvision (N : ℕ) (Adm : I.State → Prop) : Prop :=
  ∀ ⦃k : ℕ⦄, N ≤ k → 0 < k → k ≤ m + 1 → ∀ ⦃x : Fin (m + 2)⦄,
    x ∈ (ProfileTower.Pts : Finset (Fin (m + 2))) → ∀ ⦃W : I.State⦄,
      I.amalgam.rows.IsLawfulBelow (univ.erase x, k) (fun d ↦ W d) →
      ∃ W' : I.State, ProfileTower.IsCutLawful I k W' ∧
        (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, k), W' d = W d) ∧
          I.ProvisionAt Adm k W'

/-- **Closure under transformation images** over the grading of the amalgam: for every witness
`(g, σ)`, the state `d ↦ min (σ (s d)) (g (grade d))` is admitted when `s` is. -/
def IsTransformClosed (Adm : I.State → Prop) : Prop :=
  ∀ ⦃s : I.State⦄ ⦃g : ℕ → Label.{u}⦄ ⦃σ : Label.{u} → Label.{u}⦄, Adm s → IsWitness g σ →
    Adm fun d ↦ min (σ (s d)) (g (I.amalgam.toCellScheme.grade d))

variable {I}

end Seed

/-! ### Recognition -/

namespace CompletionBelowFullGrade

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} (F : CompletionBelowFullGrade I)
  (N : ℕ) (Adm : I.State → Prop)

/-- The **row state** of a cell `u`: its row read at the old cells (`⊥` at those not below it). -/
noncomputable def rowState (u : Fin F.scheme.card) : I.State := fun d ↦ F.scheme.rowAt u (F.embed d)

/-- The completion **has admitted rows** from the grade `N`: the row state of every cell of graded
index `(univ, j)` with `j ≥ N` is admitted. -/
def HasAdmittedRows : Prop :=
  ∀ ⦃u : Fin F.scheme.card⦄ ⦃j : ℕ⦄, F.scheme.toCellScheme.gradedIndex u = (univ, j) → N ≤ j →
    Adm (F.rowState u)

variable {F N Adm}

/-- **Recognition.**  In a completion with admitted rows, let `q` be lawful below `(univ, j)`,
`j ≥ N`, and `u` a cell of graded index `(univ, j)`.  Then the splice at `j` of the old part of
`q`, capped at `q u`, is admitted: by locality at `u` the row of `u` transforms to it, and admitted
states are closed under transformation witnesses (A1). -/
theorem adm_of_isLawfulBelow (hmap : I.IsTransformClosed Adm) (hF : F.HasAdmittedRows N Adm)
    {j : ℕ} (hj : N ≤ j)
    {q : Fin F.scheme.card → Label.{u}}
    (hq : F.scheme.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j) fun z ↦ q z)
    {u : Fin F.scheme.card} (hu : F.scheme.toCellScheme.gradedIndex u = (univ, j)) :
    Adm fun d ↦ min (ProfileTower.hat I j (fun e ↦ q (F.embed e)) d) (q u) := by
  obtain ⟨-, hloc, -⟩ := Rows.isLawfulBelow_iff_forall.mp hq
  obtain ⟨g, σ, hw, heq⟩ := hloc u (by rw [CellScheme.mem_below, hu])
  convert hmap (hF hu hj) hw using 1
  funext d
  have hgi := F.gradedIndex_embed d
  by_cases hd : I.amalgam.toCellScheme.grade d ≤ j
  · have hmem : F.embed d ∈ F.scheme.toCellScheme.below (F.scheme.toCellScheme.gradedIndex u) := by
      rw [CellScheme.mem_below, hgi, hu]
      exact ⟨subset_univ _, hd⟩
    rw [ProfileTower.hat_of_le hd, rowState, Scheme.rowAt_of_mem hmem,
      ← F.isLowerEmbedding.grade_eq d]
    exact heq ⟨F.embed d, hmem⟩
  · have hmem : F.embed d ∉ F.scheme.toCellScheme.below (F.scheme.toCellScheme.gradedIndex u) := by
      rw [CellScheme.mem_below, hgi, hu]
      exact fun h ↦ hd h.2
    rw [ProfileTower.hat_of_lt (not_le.mp hd), rowState, Scheme.rowAt_of_notMem hmem, hw.map_bot,
      min_bot_left, min_bot_left]

/-- **The provision is necessary for an admitted completion.**  In a completion with admitted rows
carrying a cell at `(univ, j)`, `j ≥ N`, every labelling `q` lawful below `(univ, j)` has the
provision at the grade `j` at every state `W` agreeing with its old part at the cells of grade at
most `j`: the cap is the largest label of `q` at the cells of `(univ, j)`, at least every value
of `q` at an old cell of grade `j` by availability, and the capped splice is admitted by
recognition at a cell carrying it. -/
theorem provisionAt_of_isLawfulBelow (hmap : I.IsTransformClosed Adm)
    (hF : F.HasAdmittedRows N Adm) {j : ℕ} (hj : N ≤ j)
    (hex : ∃ u, F.scheme.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), j))
    {q : Fin F.scheme.card → Label.{u}}
    (hq : F.scheme.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j) fun z ↦ q z)
    {W : I.State} (hW : ∀ d, I.amalgam.toCellScheme.grade d ≤ j → q (F.embed d) = W d) :
    I.ProvisionAt Adm j W := by
  classical
  obtain ⟨ho, -, hav⟩ := Rows.isLawfulBelow_iff_forall.mp hq
  set U := univ.filter fun z : Fin F.scheme.card ↦
    F.scheme.toCellScheme.gradedIndex z = ((univ : Finset (Fin (m + 2))), j)
  obtain ⟨u₀, hu₀⟩ := hex
  obtain ⟨u, huU, hmax⟩ := U.exists_max_image q ⟨u₀, by simpa [U] using hu₀⟩
  have hu : F.scheme.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), j) := by
    simpa [U] using huU
  have hub : u ∈ F.scheme.toCellScheme.below ((univ : Finset (Fin (m + 2))), j) := by
    rw [CellScheme.mem_below, hu]
  have hgu : F.scheme.toCellScheme.grade u = j := congrArg Prod.snd hu
  have hhat : ProfileTower.hat I j (fun e ↦ q (F.embed e)) = ProfileTower.hat I j W := by
    funext d
    by_cases hd : I.amalgam.toCellScheme.grade d ≤ j
    · rw [ProfileTower.hat_of_le hd, ProfileTower.hat_of_le hd, hW d hd]
    · rw [ProfileTower.hat_of_lt (not_le.mp hd), ProfileTower.hat_of_lt (not_le.mp hd)]
  refine ⟨q u, hgu ▸ ho u hub, fun d hd ↦ ?_, ?_⟩
  · have hsc : F.scheme.toCellScheme.scope (F.embed d) ⊆ F.scheme.toCellScheme.scope u := by
      have hsu : F.scheme.toCellScheme.scope u = univ := congrArg Prod.fst hu
      rw [hsu]
      exact subset_univ _
    have hg : F.scheme.toCellScheme.grade (F.embed d) = F.scheme.toCellScheme.grade u := by
      rw [F.isLowerEmbedding.grade_eq d, hd, hgu]
    obtain ⟨v, hv, hle⟩ := hav (F.embed d) u hub hsc hg
    rw [← hW d hd.le]
    exact hle.trans (hmax v (by simpa [U, hu] using hv))
  · have h := adm_of_isLawfulBelow hmap hF hj hq hu
    rwa [hhat] at h

/-- **The coatom provision is necessary for an admitted completion.**  In a completion with admitted
rows from the grade `N`, admitted states closed under transformation images, every state `W`
lawful below a coatom `(C, k)`, `N ≤ k`, `0 < k ≤ m + 1`, agrees below `(C, k)` with a state
lawful on the grade-`k` cut having the provision at `k`: the capped lift at `⊥` from `(C, k)` into
`(univ, k)` (bountifulness of the completion) extends `W` to a labelling lawful below `(univ, k)`,
whose old part has the provision (`CompletionBelowFullGrade.provisionAt_of_isLawfulBelow`). -/
theorem coatomProvision (hmap : I.IsTransformClosed Adm) (hF : F.HasAdmittedRows N Adm) :
    I.CoatomProvision N Adm := by
  classical
  intro k hN hk0 hkm x hx W hW
  have hL := F.isLegalBelowFullGrade
  have hne : univ.erase x ≠ univ := Seed.ne_univ_erase x
  have hfaces := F.faces_eq
  have hX : (univ.erase x, k) ∈ F.scheme.toCellScheme.gradedFaces :=
    ⟨hfaces ▸ I.erase_mem_faces hx, hk0, by simp only; rw [Seed.card_erase]; exact hkm⟩
  have hY : ((univ : Finset (Fin (m + 2))), k) ∈ F.scheme.toCellScheme.gradedFaces :=
    ⟨hL.isWellFormed.univ_mem_faces, hk0, by simp only [card_univ, Fintype.card_fin]; omega⟩
  have hXY : ((univ.erase x, k) : Finset (Fin (m + 2)) × ℕ) ≤ (univ, k) :=
    ⟨erase_subset _ _, le_rfl⟩
  -- The state, carried to the cells of the completion.
  set w : Fin F.scheme.card → Label.{u} := Function.extend F.embed W fun _ ↦ ⊥ with hw
  have hwe (d : Fin I.amalgam.card) : w (F.embed d) = W d := F.embed.injective.extend_apply _ _ d
  have hwX : F.scheme.rows.IsLawfulBelow (univ.erase x, k) fun z ↦ w z := by
    rw [F.isLawfulBelow_embed_iff hne]
    simpa only [hwe] using hW
  obtain ⟨q', ⟨hq', -⟩, hq'w⟩ := hL.isBountiful hX hY hXY ⊥ (isSelfVisible_bot k)
    (fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _) ⟨hwX, fun _ ↦ by simp⟩
  set q : Fin F.scheme.card → Label.{u} := Rows.extendBot ((univ : Finset (Fin (m + 2))), k) q'
  have hqq' (z : F.scheme.toCellScheme.below ((univ : Finset (Fin (m + 2))), k)) : q z = q' z :=
    Rows.extendBot_of_mem q' z.2
  have hq : F.scheme.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), k) fun z ↦ q z := by
    convert hq' using 1
    exact funext hqq'
  have hcut (y : Fin (m + 2)) :
      I.amalgam.rows.IsLawfulBelow (univ.erase y, k) fun d ↦ q (F.embed d) :=
    (F.isLawfulBelow_embed_iff (Seed.ne_univ_erase y)).mp
      (hq.mono (X := (univ.erase y, k)) ⟨erase_subset _ _, le_rfl⟩)
  have hex := hL.exists_gradedIndex_eq _ hY (by simp only; omega)
  refine ⟨fun d ↦ q (F.embed d), ⟨hcut _, hcut _⟩, fun d hd ↦ ?_,
    provisionAt_of_isLawfulBelow hmap hF hN hex hq fun _ _ ↦ rfl⟩
  have hdX : F.embed d ∈ F.scheme.toCellScheme.below (univ.erase x, k) := by
    rw [CellScheme.mem_below, F.gradedIndex_embed]
    exact hd
  have h := congrFun hq'w ⟨F.embed d, hdX⟩
  simp only [Function.comp_apply] at h
  rw [← hwe d, ← h, ← hqq']

end CompletionBelowFullGrade

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

variable (I) in
/-- **An admission from the grade `N`**: a predicate `Adm` on states, closed under transformation
images (A1) and caps at grades `≥ N` (A2), holding at the constant `⊥` (A0); a bottom class
`InClass` and a predicate `CapBot` of states admitted unconditionally.  The rows allowed at the
reading grades are the **reading rows** (`Seed.Admission.Row`): admitted states in the class, and
the states of `CapBot`. -/
structure Admission where
  /-- The least grade at which the rows of full scope are restricted. -/
  N : ℕ
  /-- The admitted states. -/
  Adm : I.State → Prop
  /-- The bottom class of the rows at the reading grades. -/
  InClass : I.State → Prop
  /-- The states admitted unconditionally. -/
  CapBot : I.State → Prop
  /-- (A1) Admitted states are closed under transformation images over the grading of the
  amalgam. -/
  map : I.IsTransformClosed Adm
  /-- (A2) Capping at a label self-visible at a grade `k ≥ N` keeps admission. -/
  cap : ∀ ⦃s : I.State⦄ ⦃k : ℕ⦄ ⦃h : Label.{u}⦄, N ≤ k → Adm s → IsSelfVisible k h →
    Adm fun d ↦ min (s d) h
  /-- (A0) The constant `⊥` is admitted. -/
  bot : Adm fun _ ↦ ⊥
  /-- (A0) The states of `CapBot` are admitted. -/
  adm_of_capBot : ∀ ⦃s : I.State⦄, CapBot s → Adm s

namespace Admission

variable (A : I.Admission)

/-- A **reading row**: an admitted state in the class, or a state of `CapBot`. -/
def Row (s : I.State) : Prop := (A.InClass s ∧ A.Adm s) ∨ A.CapBot s

variable {A} in
/-- **A reading row is admitted.** -/
theorem Row.adm {s : I.State} (h : A.Row s) : A.Adm s :=
  h.elim (fun h ↦ h.2) fun h ↦ A.adm_of_capBot h

variable (I) in
/-- **The trivial admission** from the grade `N`: every state is admitted, in the class, and
admitted unconditionally. -/
def all (N : ℕ) : I.Admission where
  N := N
  Adm _ := True
  InClass _ := True
  CapBot _ := True
  map _ _ _ _ _ := trivial
  cap _ _ _ _ _ _ := trivial
  bot := trivial
  adm_of_capBot _ _ := trivial

/-- Every state is a reading row of the trivial admission. -/
theorem row_all (N : ℕ) (s : I.State) : (all I N).Row s := .inr trivial

end Admission

end Seed

/-! ### The admitted profile catalogue and the layers on sub-catalogues -/

namespace ProfileTower

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

open Classical in
/-- The **profile catalogue of a predicate** `Rw` on states at the grade `k`: the rank-normalized
profiles of the catalogue at `k` whose splices at `k` satisfy `Rw`. -/
noncomputable def rowCat (Rw : I.State → Prop) (k : ℕ) : Finset (Prof I) :=
  (cat I k).filter fun R ↦ Rw (hat I k R)

/-- The **admitted profile catalogue** at the grade `k`: the rank-normalized profiles of the
catalogue at `k` whose splices at `k` are reading rows. -/
noncomputable def admittedCat (A : I.Admission) (k : ℕ) : Finset (Prof I) := rowCat A.Row k

theorem mem_rowCat {Rw : I.State → Prop} {k : ℕ} {R : Prof I} :
    R ∈ rowCat Rw k ↔ R ∈ cat I k ∧ Rw (hat I k R) := by
  classical
  simp only [rowCat, Finset.mem_filter]

theorem rowCat_subset (Rw : I.State → Prop) (k : ℕ) : rowCat Rw k ⊆ cat I k :=
  fun _ hR ↦ (mem_rowCat.mp hR).1

theorem mem_admittedCat {A : I.Admission} {k : ℕ} {R : Prof I} :
    R ∈ admittedCat A k ↔ R ∈ cat I k ∧ A.Row (hat I k R) :=
  mem_rowCat

theorem admittedCat_subset (A : I.Admission) (k : ℕ) : admittedCat A k ⊆ cat I k :=
  fun _ hR ↦ (mem_admittedCat.mp hR).1

/-- The constant `⊥` is an admitted profile when it is a reading row. -/
theorem bot_mem_admittedCat (A : I.Admission) (k : ℕ) (hA : A.Row fun _ ↦ ⊥) :
    (fun _ ↦ ⊥ : Prof I) ∈ admittedCat A k := by
  refine mem_admittedCat.mpr ⟨bot_mem_cat k, ?_⟩
  convert hA using 1
  funext d
  by_cases hd : I.amalgam.toCellScheme.grade d ≤ k
  · exact hat_of_le hd
  · exact hat_of_lt (_root_.not_le.mp hd)

/-- **The admitted catalogue of the trivial admission is the whole catalogue.** -/
theorem admittedCat_all (N k : ℕ) : admittedCat (Seed.Admission.all I N) k = cat I k := by
  classical
  exact Finset.filter_true_of_mem fun _ _ ↦ Seed.Admission.row_all N _

/-- The profile of the new cell `i` of the layer on `C`. -/
noncomputable def entryOn (C : Finset (Prof I)) (i : Fin C.card) : Prof I := (C.equivFin.symm i).1

theorem entryOn_mem {C : Finset (Prof I)} (i : Fin C.card) : entryOn C i ∈ C :=
  (C.equivFin.symm i).2

theorem exists_entryOn_eq {C : Finset (Prof I)} {R : Prof I} (hR : R ∈ C) :
    ∃ i, entryOn C i = R :=
  ⟨C.equivFin ⟨R, hR⟩, by simp [entryOn]⟩

section Step

variable {g : ℕ} (L : Lvl I g) (C : Finset (Prof I)) {D : ℕ → Finset (Prof I)}

/-- The row labelling of the layer on `C` at the grade `g + 1`: the section of `R` at the cells of
the level, and the agreement heights of `R` with the profiles of `C`. -/
noncomputable def Lvl.ΦOn (R : Prof I) : Fin (L.S.card + C.card) → Label.{u} :=
  Fin.append (L.σ R) fun i ↦ agreementHeight (grid (g + 1) (bound I)) R (entryOn C i)

/-- **The layer on a sub-catalogue** `C` over a level at the grade `g`: the level followed by one
cell at `(univ, g + 1)` per profile of `C`, with the row labelling of its profile. -/
noncomputable abbrev Lvl.nextSOn : Scheme.{u} (m + 2) :=
  L.S.appendFullCells (g + 1) C.card (fun i ↦ L.ΦOn C (entryOn C i)) L.not_le

/-- **On the whole catalogue, the layer on `C` is the next scheme of the level.** -/
theorem Lvl.nextSOn_cat : L.nextSOn (cat I (g + 1)) = L.nextS := rfl

variable {L C}

@[simp] theorem Lvl.ΦOn_castAdd (R : Prof I) (e : Fin L.S.card) :
    L.ΦOn C R (Fin.castAdd _ e) = L.σ R e := Fin.append_left _ _ e

@[simp] theorem Lvl.ΦOn_natAdd (R : Prof I) (i : Fin C.card) :
    L.ΦOn C R (Fin.natAdd _ i) = agreementHeight (grid (g + 1) (bound I)) R (entryOn C i) :=
  Fin.append_right _ _ i

theorem Lvl.GoodOn.ΦOn_mem_codeGrid (hL : L.GoodOn D) {R : Prof I}
    (hR : ∀ d, R d ∈ codeGrid (g + 1) (bound I)) (z : Fin (L.S.card + C.card)) :
    L.ΦOn C R z ∈ codeGrid (g + 1) (bound I) := by
  induction z using Fin.addCases with
  | left e => rw [Lvl.ΦOn_castAdd]; exact hL.mem R hR e
  | right i =>
    rw [Lvl.ΦOn_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- Lawfulness below a pair not above `(univ, g + 1)` in the layer on `C` is lawfulness in the
level. -/
theorem Lvl.isLawfulBelow_nextSOn_iff {X : Finset (Fin (m + 2)) × ℕ}
    (hX : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ X)
    {v : Fin (L.S.card + C.card) → Label.{u}} :
    (L.nextSOn C).rows.IsLawfulBelow X (fun d ↦ v d) ↔
      L.S.rows.IsLawfulBelow X (fun d ↦ v (Fin.castAdd _ d)) :=
  Scheme.isLawfulBelow_appendFullCells_iff hX

/-- **Per-entry legality**: the row labelling on `C` of a profile of the catalogue at `g + 1` that
lies in `C` is lawful below `(univ, g + 1)` in the layer on `C`. -/
theorem Lvl.GoodOn.isLawfulBelow_ΦOn (hL : L.GoodOn D) {R : Prof I} (hR : R ∈ cat I (g + 1))
    (hRD : code g R ∈ D g) (hRC : R ∈ C) :
    (L.nextSOn C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g + 1)
      fun z ↦ L.ΦOn C R z := by
  classical
  obtain ⟨⟨hC, hD⟩, -⟩ := mem_cat.mp hR
  have hRB := mem_codeGrid_of_mem_cat hR
  have hlow : (L.nextSOn C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g)
      fun z ↦ L.ΦOn C R z := by
    refine (Lvl.isLawfulBelow_nextSOn_iff (by rintro ⟨-, h⟩; simp only at h; omega)).mpr ?_
    simpa only [Lvl.ΦOn_castAdd] using hL.lawful R ⟨hC.mono (X := (_, g)) ⟨subset_rfl, by omega⟩,
      hD.mono (X := (_, g)) ⟨subset_rfl, by omega⟩⟩ hRD
  have hcoat (x : Fin (m + 2))
      (hRX : I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) fun d ↦ R d) :
      (L.nextSOn C).rows.IsLawfulBelow (univ.erase x, g + 1) fun z ↦ L.ΦOn C R z := by
    refine (Lvl.isLawfulBelow_nextSOn_iff fun h ↦ Seed.ne_univ_erase x
      (univ_subset_iff.mp h.1)).mpr ?_
    simp only [Lvl.ΦOn_castAdd]
    rw [hL.isLawfulBelow_old_iff (Seed.ne_univ_erase x)]
    exact (Rows.isLawfulBelow_congr (w' := fun d ↦ L.σ R (L.embed d))
      fun d _ ↦ (hL.literal R d).symm).mp hRX
  have hcC := hcoat _ hC
  have hcD := hcoat _ hD
  obtain ⟨ho2, hl2, ha2⟩ := Rows.isLawfulBelow_iff_forall.mp hlow
  obtain ⟨hoC, hlC, haC⟩ := Rows.isLawfulBelow_iff_forall.mp hcC
  obtain ⟨hoD, hlD, haD⟩ := Rows.isLawfulBelow_iff_forall.mp hcD
  have hcases {e : Fin L.S.card}
      (he : Fin.castAdd C.card e ∈
        (L.nextSOn C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      Fin.castAdd C.card e ∈ (L.nextSOn C).toCellScheme.below (coatC, g + 1) ∨
        Fin.castAdd C.card e ∈
          (L.nextSOn C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g) ∨
        Fin.castAdd C.card e ∈ (L.nextSOn C).toCellScheme.below (coatD, g + 1) := by
    have he' : e ∈ L.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) := by
      have := he
      rwa [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd] at this
    simp only [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact hL.mem_below_cover (by simp) (by simp) Seed.last_ne_castSucc e he'
  obtain ⟨i₀, hi₀⟩ := exists_entryOn_eq hRC
  refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · induction z using Fin.addCases with
    | left e =>
      rcases hcases hz with h | h | h
      exacts [hoC _ h, ho2 _ h, hoD _ h]
    | right j =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd, Lvl.ΦOn_natAdd]
      exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · induction s using Fin.addCases with
    | left e =>
      rcases hcases hs with h | h | h
      exacts [hlC _ h, hl2 _ h, hlD _ h]
    | right j =>
      set κ := agreementHeight (grid (g + 1) (bound I)) R (entryOn C j) with hκ
      have hκm : κ ∈ grid (g + 1) (bound I) := (agreementHeight_spec (bot_mem_grid _ _) _ _).1
      have hκv : IsSelfVisible (g + 1) κ := isSelfVisible_of_mem_grid hκm
      refine ⟨constStepSuppressor (g + 1) κ, id, ⟨antitone_constStepSuppressor _ _,
        isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
        fun t ↦ ?_⟩
      have htk : (L.nextSOn C).toCellScheme.grade t ≤ g + 1 := t.2.2.trans_eq
        (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd L.S (g + 1) _ j))
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id, Lvl.ΦOn_natAdd]
      obtain ⟨t, -⟩ := t
      -- Beta-reduce the capped target at the cell `t`.
      dsimp only
      induction t using Fin.addCases with
      | left e =>
        rw [Lvl.ΦOn_castAdd, Lvl.ΦOn_castAdd]
        exact hL.capAgree R (entryOn C j) hRB κ hκv (isShort_of_mem_grid hκm)
          (agreementHeight_spec (bot_mem_grid _ _) R (entryOn C j)).2 e
      | right j' =>
        rw [Lvl.ΦOn_natAdd, Lvl.ΦOn_natAdd]
        exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · induction t using Fin.addCases with
    | left e =>
      rcases hcases ht with h | h | h
      exacts [haC s _ h hst hg, ha2 s _ h hst hg, haD s _ h hst hg]
    | right j =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [Lvl.ΦOn_natAdd, hi₀, agreementHeight_self_ceiling']
      exact le_gridPoint_of_mem_codeGrid (hL.ΦOn_mem_codeGrid hRB s)

/-- **The layer on a sub-catalogue of a good level is consistent.** -/
theorem Lvl.GoodOn.isConsistent_nextSOn (hL : L.GoodOn D) (hC : C ⊆ cat I (g + 1))
    (hdown : ∀ R ∈ C, code g R ∈ D g) :
    (L.nextSOn C).rows.IsConsistent := by
  intro s
  induction s using Fin.addCases with
  | right i =>
    have hu := Scheme.appendFullCellsScheme_gradedIndex_natAdd L.S (g + 1) C.card i
    have h := hL.isLawfulBelow_ΦOn (hC (entryOn_mem i)) (hdown _ (entryOn_mem i)) (entryOn_mem i)
    rw [Scheme.appendFullCells_row_natAdd_eq]
    rw [show (L.nextSOn C).toCellScheme.gradedIndex (Fin.natAdd _ i) =
      ((univ : Finset (Fin (m + 2))), g + 1) from hu]
    exact h
  | left s =>
    have hφ := Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) C.card
      (fun i ↦ L.ΦOn C (entryOn C i)) L.not_le
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [Scheme.comap_rows_castAdd]
    convert hL.consistent s using 1
    funext t
    exact congrArg (fun R : L.S.toCellScheme.Rows ↦ R.row s t) Scheme.comap_rows_castAdd

/-- **The layer on `C` over a good level is well formed**, for `g + 1 ≤ m + 2`. -/
theorem Lvl.GoodOn.isWellFormed_nextSOn (hL : L.GoodOn D) (hg : g + 1 ≤ m + 2) :
    (L.nextSOn C).IsWellFormed :=
  Scheme.isWellFormed_appendFullCells hL.wf (by omega) hg

/-- **The layer on a sub-catalogue of a good level is coded.** -/
theorem Lvl.GoodOn.isCoded_nextSOn (hL : L.GoodOn D) (hC : C ⊆ cat I (g + 1)) :
    (L.nextSOn C).IsCoded :=
  Scheme.isCoded_appendFullCells hL.coded fun i d ↦ lt_omega0_sq_of_mem_codeGrid
    (hL.ΦOn_mem_codeGrid (mem_codeGrid_of_mem_cat (hC (entryOn_mem i))) d)

/-- A cell of the layer on `C` of graded index `(univ, g + 1)` is new. -/
theorem Lvl.exists_natAdd_eq_nextSOn {u : Fin (L.nextSOn C).card}
    (hu : (L.nextSOn C).toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), g + 1)) :
    ∃ i, Fin.natAdd _ i = u := by
  by_cases hlt : (u : ℕ) < L.S.card
  · refine absurd ?_ (L.not_le ⟨u, hlt⟩)
    rw [← Scheme.appendFullCellsScheme_gradedIndex_of_lt hlt]
    exact hu.ge
  · have hu' : (u : ℕ) < L.S.card + C.card := u.2
    exact ⟨⟨u - L.S.card, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The old cells of the layer on `C`. -/
noncomputable def Lvl.embedOn (L : Lvl I g) (C : Finset (Prof I)) :
    Fin I.amalgam.card ↪o Fin (L.nextSOn C).card :=
  L.embed.trans (Fin.castAddOrderEmb _)

/-- **The row of a cell of the layer on `C` of graded index `(univ, g + 1)`, read at the old cells,
is the splice at `g + 1` of its profile.** -/
theorem Lvl.GoodOn.rowAt_nextSOn (hL : L.GoodOn D) {u : Fin (L.nextSOn C).card}
    (hu : (L.nextSOn C).toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), g + 1)) :
    ∃ R ∈ C, ∀ d, (L.nextSOn C).rowAt u (L.embedOn C d) = hat I (g + 1) R d := by
  obtain ⟨i, rfl⟩ := Lvl.exists_natAdd_eq_nextSOn hu
  refine ⟨entryOn C i, entryOn_mem i, fun d ↦ ?_⟩
  have hgi : (L.nextSOn C).toCellScheme.gradedIndex (L.embedOn C d) =
      I.amalgam.toCellScheme.gradedIndex d :=
    (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (hL.gradedIndex_embed d)
  by_cases hd : I.amalgam.toCellScheme.grade d ≤ g + 1
  · have hmem : L.embedOn C d ∈ (L.nextSOn C).toCellScheme.below
        ((L.nextSOn C).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
      rw [CellScheme.mem_below, hgi, hu]
      exact ⟨subset_univ _, hd⟩
    rw [Scheme.rowAt_of_mem hmem, Scheme.appendFullCells_row_natAdd, hat_of_le hd]
    change L.ΦOn C (entryOn C i) (Fin.castAdd _ (L.embed d)) = _
    rw [Lvl.ΦOn_castAdd, hL.literal]
  · have hmem : L.embedOn C d ∉ (L.nextSOn C).toCellScheme.below
        ((L.nextSOn C).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
      rw [CellScheme.mem_below, hgi, hu]
      exact fun h ↦ hd h.2
    rw [Scheme.rowAt_of_notMem hmem, hat_of_lt (_root_.not_le.mp hd)]

variable (L) in
/-- **The admitted layer** over a level at the grade `g`: the layer on the admitted catalogue at
the grade `g + 1`. -/
noncomputable abbrev Lvl.admittedNextS (A : I.Admission) : Scheme.{u} (m + 2) :=
  L.nextSOn (admittedCat A (g + 1))

/-- **For the trivial admission, the admitted layer is the next scheme of the level.** -/
theorem Lvl.admittedNextS_all (N : ℕ) : L.admittedNextS (Seed.Admission.all I N) = L.nextS := by
  rw [Lvl.admittedNextS, admittedCat_all, Lvl.nextSOn_cat]

/-- **The rows of full scope of the admitted layer are reading rows**, read at the old cells. -/
theorem Lvl.GoodOn.row_rowAt_admittedNextS (hL : L.GoodOn D) (A : I.Admission)
    {u : Fin (L.admittedNextS A).card}
    (hu : (L.admittedNextS A).toCellScheme.gradedIndex u =
      ((univ : Finset (Fin (m + 2))), g + 1)) :
    A.Row fun d ↦ (L.admittedNextS A).rowAt u (L.embedOn (admittedCat A (g + 1)) d) := by
  obtain ⟨R, hR, hrow⟩ := hL.rowAt_nextSOn hu
  rw [funext hrow]
  exact (mem_admittedCat.mp hR).2

end Step

/-! ### The admitted top layer -/

/-- **The admitted top layer** over a level at the grade `m`: the admitted field layer at the grade
`m + 1` for the reading rows, read on the old cells. -/
noncomputable abbrev Lvl.admittedTop (N : Lvl I m) (A : I.Admission) : Scheme.{u} (m + 2) :=
  N.S.admittedFieldLayer (m + 1) (fun e ↦ A.Row (hat I (m + 1) fun d ↦ e (N.embed d))) N.not_le

/-- **For the trivial admission, the admitted top layer is the top layer.** -/
theorem Lvl.admittedTop_all (N : Lvl I m) (K : ℕ) :
    N.admittedTop (Seed.Admission.all I K) = N.top :=
  Scheme.admittedFieldLayer_of_forall fun _ ↦ Seed.Admission.row_all K _

end ProfileTower

end VaughtConjecture

end

-- VaughtConjecture.Extension.AdmittedLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Admission

/-!
# The capped lifts of an admitted profile layer

Roadmap, Layer 3, 3.1, (R6), the completion below the full grade with a restricted catalogue at the
reading grades: bountifulness of an admitted layer.

Let `L` be a good level at the grade `g` of the tower of rank-normalized profiles of a seed `I`,
`k = g + 1 ≤ m + 1`, `A` an admission and `C` the admitted catalogue at `k`.  The admitted layer
`L.admittedNextS A` (`ProfileTower.Lvl.admittedNextS`) appends one cell of full scope and grade `k`
per admitted profile.  Its lifts below pairs not above `(univ, k)` are those of the level
(`ProfileTower.Lvl.cappedLift_nextSOn_iff`).  This file proves the **lift from either coatom into
`(univ, k)`** (`ProfileTower.Lvl.GoodOn.cappedLift_admittedNextS`) under two **lift provisions** at
the coatom `C = univ.erase x`:

* **at the cap `⊥`** (`ProfileTower.BotLiftProvision`): every profile `f` lawful below `(C, k)`
  agrees below `(C, k)` with a profile `W` lawful on the grade-`k` cut whose code at `k`
  (`ProfileTower.code`, the orbit code of the splice) is admitted;
* **at the positive caps** (`ProfileTower.CapLiftProvision`): for every cap `h` self-visible and
  short at `k`, every admitted profile `P` and every `f` lawful below `(C, k)` agreeing with `P`
  capped at `h` below `(C, k)`, some `W` lawful on the cut agrees with `f` below `(C, k)`, with `P`
  capped at `h` everywhere, and has its orbit code at `k` admitted.

The other coatom is not prescribed: the provision chooses the cells of `D \ C` of grade `k`.

**The two extensions through an admitted layer.**  For a sub-catalogue `C` of the catalogue at `k`:

* at `⊥` (`ProfileTower.Lvl.GoodOn.exists_extensionOn_bot`): if the code of `W` lies in `C`, the row
  labelling of the code read by the orbit decoder of the splice of `W` at the least grid point is
  lawful below `(univ, k)` and reads `W` at the old cells of grade at most `k`;
* at a positive cap `h` (`ProfileTower.Lvl.GoodOn.exists_extensionOn`): if the orbit code of `W`
  lies in `C` and `W` agrees with a profile `P ∈ C` capped at `h`, the row labelling of the orbit
  code read by the orbit decoder of `W` at `h` is lawful, reads `W` at the old cells of grade at
  most `k` and agrees with the row labelling of `P` capped at `h`.

Both transport one row section of the layer by a witness that sends only `⊥` to `⊥`
(`CellScheme.Rows.IsLawfulBelow.map_of_apply_eq_bot`).  The old cells are read literally, because
the provision has put the whole boundary profile into the catalogue: the old cells off `C` are
chosen by the provision, not prescribed.

**The lift** is the one-grade lift `CellScheme.Rows.cappedLift_of_ownerCappedLift`: at `⊥` the
prescription capped at its owner is a profile lawful below `(C, k)`, extended by the provision and
`exists_extensionOn_bot`; at a positive cap, owner-capped lifts come from the serving rows
(`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`), whose lifts at the short caps are given by
the provision and `exists_extensionOn`.

**The trivial admission** (`Seed.Admission.all`) has both provisions, by the lift of the amalgam
within the other coatom from the common face (`ProfileTower.botLiftProvision_all`,
`ProfileTower.capLiftProvision_all`); on the whole catalogue the admitted layer is the canonical
next level (`ProfileTower.Lvl.admittedNextS_all`), whose lift is
`ProfileTower.Lvl.Good.cappedLift_next`.

## Placement

The completion below the full grade with admitted rows at the reading grades
(`roadmap/README.md`, Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### The lift provisions -/

/-- **The lift provision at the cap `⊥`** at the grade `k` and the coatom `univ.erase x`, for a
catalogue `C`: every profile lawful below the coatom agrees below it with a profile lawful on the
grade-`k` cut whose code at `k` lies in `C`. -/
def BotLiftProvisionIn (C : Finset (Prof I)) (k : ℕ) (x : Fin (m + 2)) : Prop :=
  ∀ f : Prof I, I.amalgam.rows.IsLawfulBelow (univ.erase x, k) (fun d ↦ f d) →
    ∃ W : Prof I, IsCutLawful I k W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, k), W d = f d) ∧ code k W ∈ C

/-- **The lift provision at the positive caps** at the grade `k` and the coatom `univ.erase x`, for
a catalogue `C`: for every cap `h` self-visible and short at `k`, every profile `P` of `C` and every
profile `f` lawful below the coatom agreeing with `P` capped at `h` below it, some profile lawful
on the grade-`k` cut agrees with `f` below the coatom and with `P` capped at `h` everywhere, and
has its orbit code at `k` in `C`. -/
def CapLiftProvisionIn (C : Finset (Prof I)) (k : ℕ) (x : Fin (m + 2)) : Prop :=
  ∀ h : Label.{u}, IsSelfVisible k h → IsShort k h → ⊥ < h → ∀ P ∈ C,
    ∀ f : Prof I, I.amalgam.rows.IsLawfulBelow (univ.erase x, k) (fun d ↦ f d) →
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, k), min (f d) h = min (P d) h) →
      ∃ W : Prof I, IsCutLawful I k W ∧
        (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, k), W d = f d) ∧
        (∀ d, min (W d) h = min (P d) h) ∧ orbitCode k W ∈ C

/-- **The lift provision at the cap `⊥`** for a predicate `Rw` on states: for its catalogue. -/
abbrev BotLiftProvisionOf (Rw : I.State → Prop) (k : ℕ) (x : Fin (m + 2)) : Prop :=
  BotLiftProvisionIn (rowCat Rw k) k x

/-- **The lift provision at the positive caps** for a predicate `Rw` on states: for its
catalogue. -/
abbrev CapLiftProvisionOf (Rw : I.State → Prop) (k : ℕ) (x : Fin (m + 2)) : Prop :=
  CapLiftProvisionIn (rowCat Rw k) k x

/-- **The lift provision at the cap `⊥`** for an admission: for its reading rows. -/
abbrev BotLiftProvision (A : I.Admission) (k : ℕ) (x : Fin (m + 2)) : Prop :=
  BotLiftProvisionOf A.Row k x

/-- **The lift provision at the positive caps** for an admission: for its reading rows. -/
abbrev CapLiftProvision (A : I.Admission) (k : ℕ) (x : Fin (m + 2)) : Prop :=
  CapLiftProvisionOf A.Row k x

section Step

variable {g : ℕ} {L : Lvl I g} {C : Finset (Prof I)} {D : ℕ → Finset (Prof I)}

/-! ### The old cells of the layer on a sub-catalogue -/

theorem Lvl.GoodOn.gradedIndex_embedOn (hL : L.GoodOn D) (d : Fin I.amalgam.card) :
    (L.nextSOn C).toCellScheme.gradedIndex (L.embedOn C d) =
      I.amalgam.toCellScheme.gradedIndex d :=
  (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (hL.gradedIndex_embed d)

/-- A cell of the layer on `C` below a pair off the ground set is an old cell of the amalgam below
that pair. -/
theorem Lvl.GoodOn.exists_embedOn_eq (hL : L.GoodOn D) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X.1 ≠ univ) {z : Fin (L.nextSOn C).card} (hz : z ∈ (L.nextSOn C).toCellScheme.below X) :
    ∃ d ∈ I.amalgam.toCellScheme.below X, L.embedOn C d = z := by
  induction z using Fin.addCases with
  | right j =>
    have h : (L.S.appendFullCellsScheme (g + 1) C.card).scope (Fin.natAdd _ j) ⊆ X.1 := hz.1
    rw [Scheme.appendFullCellsScheme_scope_natAdd] at h
    exact absurd (univ_subset_iff.mp h) hX
  | left e =>
    have hne : L.S.toCellScheme.scope e ≠ univ := fun he ↦ by
      have h : (L.S.appendFullCellsScheme (g + 1) C.card).scope (Fin.castAdd _ e) ⊆ X.1 := hz.1
      rw [Scheme.appendFullCellsScheme_scope_castAdd, he] at h
      exact hX (univ_subset_iff.mp h)
    obtain ⟨d, rfl⟩ := hL.mem_range e hne
    refine ⟨d, ?_, rfl⟩
    rw [CellScheme.mem_below, ← hL.gradedIndex_embedOn (C := C)]
    exact hz

/-- Lawfulness below a pair off the ground set in the layer on `C` is lawfulness in the amalgam,
along the old cells. -/
theorem Lvl.GoodOn.isLawfulBelow_embedOn_iff (hL : L.GoodOn D) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X.1 ≠ univ) {v : Fin (L.nextSOn C).card → Label.{u}} :
    (L.nextSOn C).rows.IsLawfulBelow X (fun z ↦ v z) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ v (L.embedOn C d)) := by
  have hX' : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ X := fun h ↦ hX (univ_subset_iff.mp h.1)
  exact (Lvl.isLawfulBelow_nextSOn_iff hX').trans
    (hL.isLawfulBelow_old_iff hX (w := fun e ↦ v (Fin.castAdd _ e)))

/-- **Lifts below a pair not above `(univ, g + 1)`** in the layer on `C` are those of the level. -/
theorem Lvl.cappedLift_nextSOn_iff {X Y : Finset (Fin (m + 2)) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ Y) :
    (L.nextSOn C).rows.CappedLift hXY ↔ L.S.rows.CappedLift hXY :=
  Scheme.cappedLift_appendFullCells_iff hXY hY

/-- An old cell of grade at most `g + 1` lies below `(univ, g + 1)` in the layer on `C`. -/
theorem Lvl.GoodOn.embedOn_mem_below (hL : L.GoodOn D) {d : Fin I.amalgam.card}
    (hd : I.amalgam.toCellScheme.grade d ≤ g + 1) :
    L.embedOn C d ∈ (L.nextSOn C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) := by
  rw [CellScheme.mem_below, hL.gradedIndex_embedOn]
  exact ⟨subset_univ _, hd⟩

/-! ### The two extensions through a layer on a sub-catalogue -/

/-- **Extension at the cap `⊥` through a layer on a sub-catalogue.**  If the code at `g + 1` of a
profile `W` lies in `C ⊆ cat I (g + 1)`, the row labelling of the code, read by the orbit decoder of
the splice of `W` at the least grid point, is lawful below `(univ, g + 1)` and reads `W` at the old
cells of grade at most `g + 1`. -/
theorem Lvl.GoodOn.exists_extensionOn_bot (hL : L.GoodOn D) (hC : C ⊆ cat I (g + 1))
    (hdown : ∀ R ∈ C, code g R ∈ D g) {W : Prof I} (hQ : code (g + 1) W ∈ C) :
    ∃ r : (L.nextSOn C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.nextSOn C).rows.IsLawfulBelow (univ, g + 1) r ∧
      ∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        r ⟨L.embedOn C d, hL.embedOn_mem_below hd⟩ = W d := by
  set W₀ := hat I (g + 1) W
  set Q : Prof I := code (g + 1) W
  have hQW (d : Fin I.amalgam.card) :
      min (Q d) (gridPoint (g + 1) 0) = min (W₀ d) (gridPoint (g + 1) 0) :=
    min_orbitCode_gridPoint_zero d
  refine ⟨fun z ↦ orbitDecoder (g + 1) W₀ (gridPoint (g + 1) 0) (L.ΦOn C Q z),
    (hL.isLawfulBelow_ΦOn (hC hQ) (hdown _ hQ) hQ).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint _ 0) (gridPoint_ne_bot _ 0))
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot _ 0)), fun d hd ↦ ?_⟩
  change orbitDecoder (g + 1) W₀ (gridPoint (g + 1) 0)
    (L.ΦOn C Q (Fin.castAdd _ (L.embed d))) = W d
  rw [Lvl.ΦOn_castAdd, hL.literal, orbitDecoder_orbitCode hQW d]
  exact hat_of_le hd

/-- **Extension at a positive cap through a layer on a sub-catalogue.**  Let
`P ∈ C ⊆ cat I (g + 1)`, `h` self-visible and short at `g + 1` other than `⊥`, and `W` a profile
agreeing with `P` capped at `h` whose orbit code at `g + 1` lies in `C`.  The row labelling of the
orbit code, read by the orbit decoder of `W` at `h`, is lawful below `(univ, g + 1)`, reads `W` at
the old cells of grade at most `g + 1`, and agrees with the row labelling of `P` capped at `h`. -/
theorem Lvl.GoodOn.exists_extensionOn (hL : L.GoodOn D) (hC : C ⊆ cat I (g + 1))
    (hdown : ∀ R ∈ C, code g R ∈ D g) {P : Prof I}
    (hP : P ∈ C) {h : Label.{u}} (hh : IsSelfVisible (g + 1) h) (hs : IsShort (g + 1) h)
    (hb : h ≠ ⊥) {W : Prof I} (hQ : orbitCode (g + 1) W ∈ C)
    (hWP : ∀ d, min (W d) h = min (P d) h) :
    ∃ r : (L.nextSOn C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.nextSOn C).rows.IsLawfulBelow (univ, g + 1) r ∧
      (∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        r ⟨L.embedOn C d, hL.embedOn_mem_below hd⟩ = W d) ∧
      ∀ z, min (r z) h = min (L.ΦOn C P z) h := by
  set Q : Prof I := orbitCode (g + 1) W
  have hPc := hC hP
  have hPo := (mem_cat.mp hPc).2
  have hQP (d : Fin I.amalgam.card) : min (Q d) h = min (P d) h :=
    min_orbitCode_eq hh hs hPo hWP d
  have hQW (d : Fin I.amalgam.card) : min (Q d) h = min (W d) h := (hQP d).trans (hWP d).symm
  have hQ3 := hC hQ
  have hQB := mem_codeGrid_of_mem_cat hQ3
  have hag (z : (L.nextSOn C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      min (orbitDecoder (g + 1) W h (L.ΦOn C Q z)) h = min (L.ΦOn C P z) h := by
    obtain ⟨z, -⟩ := z
    induction z using Fin.addCases with
    | left e =>
      rw [min_orbitDecoder_eq_of_isReadableAt hh hQW (by
          rw [Lvl.ΦOn_castAdd]; exact hL.readable Q orbitCode_orbitCode hQB e),
        Lvl.ΦOn_castAdd, Lvl.ΦOn_castAdd]
      exact hL.capAgree Q P hQB h hh hs hQP e
    | right j =>
      rw [Lvl.ΦOn_natAdd, Lvl.ΦOn_natAdd,
        min_orbitDecoder_eq (isSelfVisible_of_mem_grid (agreementHeight_spec
          (bot_mem_grid _ _) _ _).1)]
      exact min_agreementHeight_eq_of_isShort hh hs
        (fun d ↦ ⟨hQB d, mem_codeGrid_of_mem_cat hPc d⟩) hQP _
  refine ⟨fun z ↦ orbitDecoder (g + 1) W h (L.ΦOn C Q z),
    (hL.isLawfulBelow_ΦOn hQ3 (hdown _ hQ) hQ).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder hh hb) (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot hb), fun d hd ↦ ?_,
    hag⟩
  change orbitDecoder (g + 1) W h (L.ΦOn C Q (Fin.castAdd _ (L.embed d))) = W d
  rw [Lvl.ΦOn_castAdd, hL.literal, orbitDecoder_orbitCode hQW d]

/-! ### The lift from a coatom into an admitted layer -/


/-- **The capped lift from a coatom into the layer on the catalogue of a predicate `Rw`**, at the
grade `g + 1 ≤ m + 1`, under the lift provisions for `Rw` at `⊥` and at the positive caps for that
coatom: the one-grade lift
`CellScheme.Rows.cappedLift_of_ownerCappedLift`, with the lift of the level at the grade `g`, the
owner-capped lift at `⊥` by the provision at `⊥` and `Lvl.GoodOn.exists_extensionOn_bot`, and the
owner-capped lifts at the positive caps from the serving rows, by the provision at the positive caps
and `Lvl.GoodOn.exists_extensionOn`. -/
theorem Lvl.GoodOn.cappedLift_nextSOn (hL : L.GoodOn D) (hC : C ⊆ cat I (g + 1))
    (hdown : ∀ R ∈ C, code g R ∈ D g) (hgm : g + 1 ≤ m + 1)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hbot : BotLiftProvisionIn C (g + 1) x) (hcap : CapLiftProvisionIn C (g + 1) x) :
    (L.nextSOn C).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  have hne : (univ.erase x, g + 1).1 ≠ univ := Seed.ne_univ_erase x
  have hcard : #(univ.erase x) = m + 1 := Seed.card_erase x
  have hlift : (L.nextSOn C).rows.CappedLift (X := (univ.erase x, g))
      (Y := ((univ : Finset (Fin (m + 2))), g)) ⟨erase_subset _ _, le_rfl⟩ :=
    (Lvl.cappedLift_nextSOn_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr
      (hL.lift x hx g le_rfl)
  obtain ⟨c₀, hc₀⟩ := I.exists_gradedIndex_eq (univ.erase x, g + 1)
    ⟨I.erase_mem_faces hx, by omega, show g + 1 ≤ #(univ.erase x) by rw [hcard]; omega⟩
    (Seed.ne_univ_erase x)
  have hX : ∃ c, (L.nextSOn C).toCellScheme.gradedIndex c = (univ.erase x, g + 1) :=
    ⟨L.embedOn C c₀, (hL.gradedIndex_embedOn c₀).trans hc₀⟩
  -- The prescription below the coatom, read on the amalgam.
  have hold (p : (L.nextSOn C).toCellScheme.below (univ.erase x, g + 1) → Label.{u})
      (hp : (L.nextSOn C).rows.IsLawfulBelow (univ.erase x, g + 1) p) :
      I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1)
        (fun d ↦ Rows.extendBot (univ.erase x, g + 1) p (L.embedOn C d)) :=
    (hL.isLawfulBelow_embedOn_iff hne).mp (Rows.isLawfulBelow_extendBot.mpr hp)
  -- A cell below the coatom is an old cell, read through the prescription.
  have hread (p : (L.nextSOn C).toCellScheme.below (univ.erase x, g + 1) → Label.{u})
      (e : (L.nextSOn C).toCellScheme.below (univ.erase x, g + 1)) :
      ∃ d ∈ I.amalgam.toCellScheme.below (univ.erase x, g + 1),
        ∃ hd : I.amalgam.toCellScheme.grade d ≤ g + 1,
        (⟨L.embedOn C d, hL.embedOn_mem_below hd⟩ :
          (L.nextSOn C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) =
            Set.inclusion ((L.nextSOn C).toCellScheme.below_mono
              (show ((univ.erase x, g + 1) : Finset (Fin (m + 2)) × ℕ) ≤ (univ, g + 1) from
                ⟨erase_subset _ _, le_rfl⟩)) e ∧
        Rows.extendBot (univ.erase x, g + 1) p (L.embedOn C d) = p e := by
    obtain ⟨d, hd, hde⟩ := hL.exists_embedOn_eq hne e.2
    refine ⟨d, hd, hd.2, Subtype.ext hde, ?_⟩
    rw [hde]
    exact Rows.extendBot_of_mem p e.2
  refine Rows.cappedLift_of_ownerCappedLift (erase_subset _ _) hX hlift fun c hc ↦ ?_
  rcases eq_bot_or_bot_lt c with rfl | hcbot
  · -- The cap `⊥`: the owner-capped prescription, extended by the provision.
    intro p _ hp _ _ o ho hop _
    have hp' := hp.min_const_of_isSelfVisible (hp.isSelfVisible_of_gradedIndex_eq ho)
    obtain ⟨W, -, hWf, hWC⟩ := hbot (fun d ↦ Rows.extendBot (univ.erase x, g + 1)
      (fun e ↦ min (p e) (p o)) (L.embedOn C d)) (hold _ hp')
    obtain ⟨r, hr, hrW⟩ := hL.exists_extensionOn_bot hC hdown hWC
    refine ⟨r, hr, fun e ↦ ?_, fun _ ↦ by simp⟩
    obtain ⟨d, hdb, hd, hde, hdp⟩ := hread _ e
    rw [← hde, hrW d hd, hWf d hdb, hdp]
  · -- The positive caps: owner-capped lifts from the serving rows.
    obtain ⟨W₀, -, -, hW₀C⟩ := hbot (fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _)
    obtain ⟨i₀, -⟩ := exists_entryOn_eq hW₀C
    have hY : ∃ t, (L.nextSOn C).toCellScheme.gradedIndex t =
        ((univ : Finset (Fin (m + 2))), g + 1) :=
      ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩
    refine Rows.hasOwnerCappedLifts_of_rows_short (erase_subset _ _) hcbot hc hY fun u hu ↦ ?_
    obtain ⟨i, rfl⟩ := Lvl.exists_natAdd_eq_nextSOn hu
    have hPC : entryOn C i ∈ C := entryOn_mem i
    have hrowB (z : (L.nextSOn C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
        (L.nextSOn C).rows.rowBelow _ hu z = L.ΦOn C (entryOn C i) z :=
      Scheme.appendFullCells_row_natAdd i _
    have hmem := hL.ΦOn_mem_codeGrid (C := C) (mem_codeGrid_of_mem_cat (hC hPC))
    refine ⟨hL.isConsistent_nextSOn hC hdown _, fun z ↦ ?_, fun z ↦ ?_, ?_⟩
    · rw [hrowB]; exact isShort_of_mem_codeGrid (hmem _)
    · rw [hrowB]; exact ne_top_of_mem_codeGrid (hmem _)
    · intro h hh hhs hhb f hf _ hfS
      have hfP (d : Fin I.amalgam.card)
          (hd : d ∈ I.amalgam.toCellScheme.below (univ.erase x, g + 1)) :
          min (Rows.extendBot (univ.erase x, g + 1) f (L.embedOn C d)) h =
            min (entryOn C i d) h := by
        have hdb : L.embedOn C d ∈ (L.nextSOn C).toCellScheme.below (univ.erase x, g + 1) := by
          rw [CellScheme.mem_below, hL.gradedIndex_embedOn]
          exact hd
        have h1 := hfS ⟨_, hdb⟩
        rw [Rows.extendBot_of_mem f hdb]
        refine h1.trans ?_
        change min ((L.nextSOn C).rows.rowBelow _ hu ⟨L.embedOn C d, _⟩) h = _
        rw [hrowB]
        change min (L.ΦOn C (entryOn C i) (Fin.castAdd _ (L.embed d))) h = _
        rw [Lvl.ΦOn_castAdd, hL.literal]
      obtain ⟨W, -, hWf, hWP, hWQ⟩ := hcap h hh hhs hhb _ hPC
        (fun d ↦ Rows.extendBot (univ.erase x, g + 1) f (L.embedOn C d)) (hold f hf) hfP
      obtain ⟨r, hr, hrW, hrP⟩ := hL.exists_extensionOn hC hdown hPC hh hhs hhb.ne' hWQ hWP
      refine ⟨r, hr, fun e ↦ ?_, fun z ↦ by rw [hrowB]; exact hrP z⟩
      obtain ⟨d, hdb, hd, hde, hdp⟩ := hread f e
      rw [← hde, hrW d hd, hWf d hdb, hdp]


/-- **The capped lift from a coatom into the layer on the catalogue of a predicate `Rw`**, at the
grade `g + 1 ≤ m + 1`, under the lift provisions of `Rw` and the downward clause
(`ProfileTower.Lvl.GoodOn.cappedLift_nextSOn` for `C = rowCat Rw (g + 1)`). -/
theorem Lvl.GoodOn.cappedLift_nextSOn_rowCat (Rw : I.State → Prop) (hL : L.GoodOn D)
    (hdown : ∀ R ∈ rowCat Rw (g + 1), code g R ∈ D g) (hgm : g + 1 ≤ m + 1)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hbot : BotLiftProvisionOf Rw (g + 1) x) (hcap : CapLiftProvisionOf Rw (g + 1) x) :
    (L.nextSOn (rowCat Rw (g + 1))).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_nextSOn (rowCat_subset Rw _) hdown hgm hx hbot hcap

/-- **The capped lift from a coatom into the admitted layer**, at the grade `g + 1 ≤ m + 1`, under
the lift provisions of the admission and the downward clause. -/
theorem Lvl.GoodOn.cappedLift_admittedNextS (A : I.Admission) (hL : L.GoodOn D)
    (hdown : ∀ R ∈ admittedCat A (g + 1), code g R ∈ D g) (hgm : g + 1 ≤ m + 1)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hbot : BotLiftProvision A (g + 1) x) (hcap : CapLiftProvision A (g + 1) x) :
    (L.admittedNextS A).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_nextSOn_rowCat A.Row hdown hgm hx hbot hcap

end Step

/-! ### The trivial admission has the lift provisions -/

/-- **The trivial admission has the lift provision at `⊥`**, at every grade `0 < k ≤ m` and either
coatom: the fill within the other coatom (`ProfileTower.exists_isCutLawful_of_coatom` at the cap
`⊥`), whose code lies in the catalogue. -/
theorem botLiftProvisionIn_cat {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) : BotLiftProvisionIn (cat I k) k x := fun f hf ↦ by
  obtain ⟨W, hW, hWf, -⟩ := exists_isCutLawful_of_coatom hk hkm hx (isSelfVisible_bot k)
    (P := fun _ ↦ ⊥) ⟨Rows.isLawfulBelow_const_bot _, Rows.isLawfulBelow_const_bot _⟩ hf
    fun _ _ ↦ by simp
  exact ⟨W, hW, hWf, code_mem_cat_of_isCutLawful hW⟩

/-- The trivial admission has the lift provision at `⊥` at every grade `0 < k ≤ m`. -/
theorem botLiftProvision_all (N : ℕ) {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    BotLiftProvision (Seed.Admission.all I N) k x := by
  have h := botLiftProvisionIn_cat (I := I) hk hkm hx
  rwa [← admittedCat_all N k] at h

/-- **The trivial admission has the lift provision at the positive caps**, at every grade
`0 < k ≤ m` and either coatom: the fill within the other coatom at the ambient `P`
(`ProfileTower.exists_isCutLawful_of_coatom`), whose orbit code lies in the catalogue. -/
theorem capLiftProvisionIn_cat {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) : CapLiftProvisionIn (cat I k) k x :=
    fun h hh _ _ P hP f hf hfP ↦ by
  obtain ⟨W, hW, hWf, hWP⟩ := exists_isCutLawful_of_coatom hk hkm hx hh (mem_cat.mp hP).1 hf hfP
  exact ⟨W, hW, hWf, hWP, orbitCode_mem_cat_of_isCutLawful hW⟩

/-- The trivial admission has the lift provision at the positive caps at every grade
`0 < k ≤ m`. -/
theorem capLiftProvision_all (N : ℕ) {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    CapLiftProvision (Seed.Admission.all I N) k x := by
  have h := capLiftProvisionIn_cat (I := I) hk hkm hx
  rwa [← admittedCat_all N k] at h

end VaughtConjecture.ProfileTower

/-! ### Admissions with the lift provisions -/

namespace VaughtConjecture.Seed

open Finset ProfileTower

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- **An admission with the lift provisions**: an admission together with the lift provisions for
its reading rows at `⊥` and at the positive caps, at every grade `k` with `N ≤ k ≤ m + 1` and from
either coatom. -/
structure LiftAdmission extends I.Admission where
  /-- The lift provision at the cap `⊥`. -/
  botLift : ∀ ⦃k : ℕ⦄, N ≤ k → k ≤ m + 1 → ∀ ⦃x : Fin (m + 2)⦄,
    x ∈ (Pts : Finset (Fin (m + 2))) →
      BotLiftProvisionOf (fun s ↦ (InClass s ∧ Adm s) ∨ CapBot s) k x
  /-- The lift provision at the positive caps. -/
  capLift : ∀ ⦃k : ℕ⦄, N ≤ k → k ≤ m + 1 → ∀ ⦃x : Fin (m + 2)⦄,
    x ∈ (Pts : Finset (Fin (m + 2))) →
      CapLiftProvisionOf (fun s ↦ (InClass s ∧ Adm s) ∨ CapBot s) k x

variable {I}

/-- The lift provision at `⊥` of an admission with the lift provisions. -/
theorem LiftAdmission.botLiftProvision (A : I.LiftAdmission) {k : ℕ} (hk : A.N ≤ k)
    (hkm : k ≤ m + 1) {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    BotLiftProvision A.toAdmission k x :=
  A.botLift hk hkm hx

/-- The lift provision at the positive caps of an admission with the lift provisions. -/
theorem LiftAdmission.capLiftProvision (A : I.LiftAdmission) {k : ℕ} (hk : A.N ≤ k)
    (hkm : k ≤ m + 1) {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    CapLiftProvision A.toAdmission k x :=
  A.capLift hk hkm hx

end VaughtConjecture.Seed

end

-- VaughtConjecture.Extension.AdmittedCompletion
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AdmittedLift

/-!
# An admitted completion with the reading grade at the top

Roadmap, Layer 3, 3.1, (R6), the completion below the full grade with a restricted catalogue at the
reading grades; the admitted completion when the only reading grade is the top grade `m + 1`.

Let `I` be a seed on `m + 2 ≥ 4` points and `L` the good level of the tower of rank-normalized
profiles at the grade `m` (`ProfileTower.lvl`).  **The admitted top**
(`ProfileTower.Lvl.GoodOn.admittedTopCompletion`) is the admitted layer at the grade `m + 1` over
`L` (`ProfileTower.Lvl.admittedNextS`: one cell of full scope and grade `m + 1` per admitted
profile, with the row labelling of its profile).  Under

* the lift provisions at the grade `m + 1` for both coatoms (`ProfileTower.BotLiftProvision`,
  `ProfileTower.CapLiftProvision`), and
* the admission of the code of the glued labelling of the amalgam at `m + 1`,

it is a completion below the full grade whose rows of full scope at the grades `≥ m + 1` are
admitted (`ProfileTower.Lvl.GoodOn.hasAdmittedRows_admittedTopCompletion`):

* legality below the full grade: well formed, coded, consistent (the layer on a sub-catalogue),
  complete (the cell of the code of the glued labelling at `(univ, m + 1)`), and bountiful
  (`CellScheme.Rows.isBountiful_of_coatoms`: off the ground set the lifts of the amalgam, from
  either coatom at the grades `j ≤ m` the lifts of the level, at `m + 1` the lift into the admitted
  layer, `ProfileTower.Lvl.GoodOn.cappedLift_admittedNextS`);
* the lawful labelling extending the glued labelling: the extension at `⊥` of the glued labelling
  through its admitted code (`ProfileTower.Lvl.GoodOn.exists_extensionOn_bot`);
* admitted rows: the row of a cell of full scope at `m + 1` is the splice of its profile, a reading
  row (`ProfileTower.Lvl.GoodOn.row_rowAt_admittedNextS`).

The whole catalogue at the top grade has the lift provisions
(`ProfileTower.botLiftProvisionIn_cat_top`, `ProfileTower.capLiftProvisionIn_cat_top` in
`VaughtConjecture.Extension.AdmittedTower`), from
the fill of the other coatom at the top grade (`ProfileTower.exists_isCutLawful_of_coatom_top`).
The levels below the top on sub-catalogues, good relative to a family (`ProfileTower.Lvl.GoodOn`),
are assembled in `VaughtConjecture.Extension.RowCompletionZero`.

## Placement

The completion below the full grade with admitted rows at the reading grades
(`roadmap/README.md`, Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### The fill of the other coatom at the top grade -/

/-- **The fill of the other coatom at the top grade `m + 1`**, for `0 < m`: a profile `f` lawful
below a coatom `(C, m + 1)`, agreeing below it with a profile `P` lawful on the cut capped at `h`
(self-visible at `m + 1`), agrees below `(C, m + 1)` with a profile lawful on the cut that agrees
with `P` capped at `h` everywhere (`ProfileTower.exists_isCutLawful_of_coatom_succ`, which holds
for every `m`). -/
theorem exists_isCutLawful_of_coatom_top (hm : 0 < m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {h : Label.{u}} (hh : IsSelfVisible (m + 1) h)
    {P : Prof I} (hP : IsCutLawful I (m + 1) P) {f : Prof I}
    (hf : I.amalgam.rows.IsLawfulBelow (univ.erase x, m + 1) fun d ↦ f d)
    (hfP : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, m + 1), min (f d) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I (m + 1) W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, m + 1), W d = f d) ∧
      ∀ d, min (W d) h = min (P d) h :=
  have _ := hm
  exists_isCutLawful_of_coatom_succ hx hh hP hf hfP

/-! ### The admitted top over the level at the grade `m` -/

section Top

variable {L : Lvl I m} {D : ℕ → Finset (Prof I)} (Rw : I.State → Prop)

/-- The old cells of the layer on `C` form a lower embedding of the amalgam. -/
theorem Lvl.GoodOn.isLowerEmbedding_nextSOn (hL : L.GoodOn D) (C : Finset (Prof I)) :
    I.amalgam.toCellScheme.IsLowerEmbedding (L.nextSOn C).toCellScheme (L.embedOn C) :=
  (Scheme.isLowerEmbedding_castAdd (S := L.S) (m + 1) C.card
    (fun i ↦ L.ΦOn C (entryOn C i)) L.not_le).comp hL.lowerEmb

/-- The rows of the layer on `C` pull back to those of the amalgam. -/
theorem Lvl.GoodOn.comap_rows_nextSOn (hL : L.GoodOn D) (C : Finset (Prof I)) :
    (L.nextSOn C).rows.comap (hL.isLowerEmbedding_nextSOn C) = I.amalgam.rows := by
  have h := Rows.comap_comap (L.nextSOn C).rows
    (Scheme.isLowerEmbedding_castAdd (S := L.S) (m + 1) C.card
      (fun i ↦ L.ΦOn C (entryOn C i)) L.not_le) hL.lowerEmb
  rw [Scheme.comap_rows_castAdd, hL.comap_rows] at h
  exact h.symm

/-- Every cell of the layer on `C` of scope other than the ground set is old. -/
theorem Lvl.GoodOn.mem_range_embedOn (hL : L.GoodOn D) {C : Finset (Prof I)}
    (z : Fin (L.nextSOn C).card) (hz : (L.nextSOn C).toCellScheme.scope z ≠ univ) :
    z ∈ Set.range (L.embedOn C) := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
  | left z =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hz
    obtain ⟨d, rfl⟩ := hL.mem_range z hz
    exact ⟨d, rfl⟩

/-- Every cell of the layer on `C` at the grade `m + 1` has grade below `m + 2`. -/
theorem Lvl.GoodOn.grade_nextSOn_lt (hL : L.GoodOn D) {C : Finset (Prof I)}
    (z : Fin (L.nextSOn C).card) : (L.nextSOn C).toCellScheme.grade z < m + 2 := by
  induction z using Fin.addCases with
  | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  | left z => rw [Scheme.appendFullCellsScheme_grade_castAdd]; exact hL.grade_lt z

/-- **Completeness below the full grade** of the layer on `C` at the grade `m + 1`, when `C` is
not empty. -/
theorem Lvl.GoodOn.exists_gradedIndex_eq_nextSOn (hL : L.GoodOn D) {C : Finset (Prof I)}
    (hC : C.Nonempty) (X : Finset (Fin (m + 2)) × ℕ)
    (hX : X ∈ (L.nextSOn C).toCellScheme.gradedFaces) (hX2 : X.2 < m + 2) :
    ∃ d, (L.nextSOn C).toCellScheme.gradedIndex d = X := by
  obtain ⟨B, j⟩ := X
  have hgi (e : Fin L.S.card) :
      (L.nextSOn C).toCellScheme.gradedIndex (Fin.castAdd _ e) = L.S.toCellScheme.gradedIndex e :=
    Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _
  by_cases hB : B = univ
  · subst hB
    have hj0 : 0 < j := hX.2.1
    simp only at hX2
    rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · obtain ⟨t, ht⟩ := hL.complete j hj0 (by omega)
      exact ⟨_, (hgi t).trans ht⟩
    · obtain rfl : j = m + 1 := by omega
      obtain ⟨R, hR⟩ := hC
      obtain ⟨i₀, -⟩ := exists_entryOn_eq hR
      exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩
  · have hfaces : (L.nextSOn C).toCellScheme.faces = I.amalgam.toCellScheme.faces := hL.faces
    obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (B, j) ⟨hfaces ▸ hX.1, hX.2⟩ hB
    exact ⟨Fin.castAdd _ (L.embed d), (hgi _).trans ((hL.gradedIndex_embed d).trans hd)⟩

/-- **The admitted top is bountiful**, under the lift provisions at `m + 1` for both coatoms
(`CellScheme.Rows.isBountiful_of_coatoms`). -/
theorem Lvl.GoodOn.isBountiful_admittedNextS (hL : L.GoodOn D)
    (hdown : ∀ R ∈ rowCat Rw (m + 1), code m R ∈ D m)
    (hbot : ∀ x ∈ (Pts : Finset (Fin (m + 2))), BotLiftProvisionOf Rw (m + 1) x)
    (hcap : ∀ x ∈ (Pts : Finset (Fin (m + 2))), CapLiftProvisionOf Rw (m + 1) x) :
    (L.nextSOn (rowCat Rw (m + 1))).rows.IsBountiful := by
  have hfull {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
      (j : ℕ) (hj : j ≤ #(univ.erase x)) :
      (L.nextSOn (rowCat Rw (m + 1))).rows.CappedLift (X := (univ.erase x, j))
        (Y := ((univ : Finset (Fin (m + 2))), j)) ⟨erase_subset _ _, le_rfl⟩ := by
    rw [Seed.card_erase] at hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact (Lvl.cappedLift_nextSOn_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr
        (hL.lift x hx j (by omega))
    · exact hL.cappedLift_nextSOn_rowCat Rw hdown le_rfl hx (hbot x hx) (hcap x hx)
  have hfaces : (L.nextSOn (rowCat Rw (m + 1))).toCellScheme.faces =
      I.amalgam.toCellScheme.faces := hL.faces
  have hgf : (L.nextSOn (rowCat Rw (m + 1))).toCellScheme.gradedFaces =
      I.amalgam.toCellScheme.gradedFaces := by
    unfold CellScheme.gradedFaces
    rw [hfaces]
  exact Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last (m + 1))
    (b := Fin.castSucc (Fin.last m)) (mem_univ _) (mem_univ _)
    (fun B hB hne ↦ I.subset_or_subset B (hfaces ▸ hB) hne)
    (hfaces ▸ I.erase_last_mem_faces)
    (hfaces ▸ I.erase_castSucc_mem_faces)
    (fun X Y hX hY h hYne ↦ (Lvl.cappedLift_nextSOn_iff h fun h' ↦
      hYne (univ_subset_iff.mp h'.1)).mpr (hL.cappedLift_old (hgf ▸ hX) (hgf ▸ hY) hYne h))
    (hfull (by simp)) (hfull (by simp))

/-- **The admitted top is legal below the full grade.** -/
theorem Lvl.GoodOn.isLegalBelowFullGrade_admittedNextS (hL : L.GoodOn D)
    (hdown : ∀ R ∈ rowCat Rw (m + 1), code m R ∈ D m)
    (hbot : ∀ x ∈ (Pts : Finset (Fin (m + 2))), BotLiftProvisionOf Rw (m + 1) x)
    (hcap : ∀ x ∈ (Pts : Finset (Fin (m + 2))), CapLiftProvisionOf Rw (m + 1) x)
    (hne : (rowCat Rw (m + 1)).Nonempty) :
    (L.nextSOn (rowCat Rw (m + 1))).IsLegalBelowFullGrade where
  isWellFormed := hL.isWellFormed_nextSOn (by omega)
  isCoded := hL.isCoded_nextSOn (rowCat_subset Rw _)
  isConsistent := hL.isConsistent_nextSOn (rowCat_subset Rw _) hdown
  isBountiful := hL.isBountiful_admittedNextS Rw hdown hbot hcap
  grade_lt := hL.grade_nextSOn_lt
  exists_gradedIndex_eq := hL.exists_gradedIndex_eq_nextSOn hne

/-- **The glued labelling extends to a lawful section of the admitted top**, unchanged at the old
cells, when its code at `m + 1` is admitted (`ProfileTower.Lvl.GoodOn.exists_extensionOn_bot`). -/
theorem Lvl.GoodOn.exists_isLawful_admittedNextS (hL : L.GoodOn D)
    (hdown : ∀ R ∈ rowCat Rw (m + 1), code m R ∈ D m)
    (hlab : code (m + 1) (fun d ↦ I.amalgam.label d) ∈ rowCat Rw (m + 1)) :
    ∃ q : Fin (L.nextSOn (rowCat Rw (m + 1))).card → Label.{u},
      (L.nextSOn (rowCat Rw (m + 1))).rows.IsLawful q ∧
      ∀ d, q (L.embedOn (rowCat Rw (m + 1)) d) = I.amalgam.label d := by
  obtain ⟨r, hr, hrW⟩ := hL.exists_extensionOn_bot (rowCat_subset Rw _) hdown hlab
  have hall (z : Fin (L.nextSOn (rowCat Rw (m + 1))).card) :
      z ∈ (L.nextSOn (rowCat Rw (m + 1))).toCellScheme.below
        ((univ : Finset (Fin (m + 2))), m + 1) :=
    ⟨subset_univ _, by
      have : (L.nextSOn (rowCat Rw (m + 1))).toCellScheme.grade z < m + 2 := hL.grade_nextSOn_lt z
      -- The second component of the graded index is the grade.
      change (L.nextSOn (rowCat Rw (m + 1))).toCellScheme.grade z ≤ m + 1
      omega⟩
  refine ⟨fun z ↦ r ⟨z, hall z⟩, hr.isLawful hall, fun d ↦ ?_⟩
  have hd : I.amalgam.toCellScheme.grade d ≤ m + 1 := by have := I.grade_lt d; omega
  exact hrW d hd

/-- **The admitted top completion**: the admitted layer at the grade `m + 1` over a good level at
the grade `m`, with the glued labelling extended through its admitted code. -/
noncomputable def Lvl.GoodOn.admittedTopCompletion (hL : L.GoodOn D)
    (hdown : ∀ R ∈ rowCat Rw (m + 1), code m R ∈ D m)
    (hbot : ∀ x ∈ (Pts : Finset (Fin (m + 2))), BotLiftProvisionOf Rw (m + 1) x)
    (hcap : ∀ x ∈ (Pts : Finset (Fin (m + 2))), CapLiftProvisionOf Rw (m + 1) x)
    (hlab : code (m + 1) (fun d ↦ I.amalgam.label d) ∈ rowCat Rw (m + 1)) :
    CompletionBelowFullGrade I where
  scheme := L.nextSOn (rowCat Rw (m + 1))
  embed := L.embedOn (rowCat Rw (m + 1))
  isLowerEmbedding := hL.isLowerEmbedding_nextSOn _
  scope_embed d := congrArg Prod.fst (hL.gradedIndex_embedOn d)
  comap_rows := hL.comap_rows_nextSOn _
  mem_range_embed := hL.mem_range_embedOn
  faces_eq := hL.faces
  isLegalBelowFullGrade := hL.isLegalBelowFullGrade_admittedNextS Rw hdown hbot hcap ⟨_, hlab⟩
  label := (hL.exists_isLawful_admittedNextS Rw hdown hlab).choose
  isLawful := (hL.exists_isLawful_admittedNextS Rw hdown hlab).choose_spec.1
  label_embed := (hL.exists_isLawful_admittedNextS Rw hdown hlab).choose_spec.2

/-- **The admitted top completion has admitted rows from every grade `N ≥ m + 1`**: its cells of
full scope at the grades `≥ m + 1` are the new cells, whose rows are reading rows. -/
theorem Lvl.GoodOn.hasAdmittedRows_admittedTopCompletion (hL : L.GoodOn D)
    (hdown : ∀ R ∈ rowCat Rw (m + 1), code m R ∈ D m)
    (hbot : ∀ x ∈ (Pts : Finset (Fin (m + 2))), BotLiftProvisionOf Rw (m + 1) x)
    (hcap : ∀ x ∈ (Pts : Finset (Fin (m + 2))), CapLiftProvisionOf Rw (m + 1) x)
    (hlab : code (m + 1) (fun d ↦ I.amalgam.label d) ∈ rowCat Rw (m + 1))
    {N : ℕ} (hN : m + 1 ≤ N) :
    (hL.admittedTopCompletion Rw hdown hbot hcap hlab).HasAdmittedRows N Rw := by
  intro u j hu hj
  have hgu : (L.nextSOn (rowCat Rw (m + 1))).toCellScheme.grade u = j := congrArg Prod.snd hu
  have hlt : (L.nextSOn (rowCat Rw (m + 1))).toCellScheme.grade u < m + 2 := hL.grade_nextSOn_lt u
  obtain rfl : j = m + 1 := by omega
  obtain ⟨R, hR, hrow⟩ := hL.rowAt_nextSOn hu
  change Rw fun d ↦ (L.nextSOn (rowCat Rw (m + 1))).rowAt u (L.embedOn (rowCat Rw (m + 1)) d)
  rw [funext hrow]
  exact (mem_rowCat.mp hR).2

end Top

end VaughtConjecture.ProfileTower

namespace VaughtConjecture

open Finset Label ProfileTower

end VaughtConjecture

end

-- VaughtConjecture.Extension.AdmittedTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AdmittedCompletion

/-!
# The tower of layers on a family of catalogues

Roadmap, Layer 3, 3.1, (R6), the completion below the full grade with restricted catalogues at the
reading grades: layers on sub-catalogues below the top grade, carrying further layers.

Let `D : ℕ → Finset (Prof I)` be a family of catalogues, `D k ⊆ cat I k`.  **The next level on
`C`** (`ProfileTower.Lvl.nextOn L C`) of a level `L` at the grade `g` is the layer on `C`
(`ProfileTower.Lvl.nextSOn`) with the section operator of the canonical next level read on `C`
(`ProfileTower.Lvl.nextσOn`: at the cells of grade at most `g + 1`, the row labelling on `C` of the
code of the profile at `g + 1`, read by the upper decoder of its splice).

**The next level is good relative to `D`** (`ProfileTower.Lvl.GoodOn.nextOn`), for a level good
relative to `D` at the grade `g`, `g + 1 ≤ m + 1`, the layer on `C = D (g + 1)`, under
* the **downward clause** at `g`: the code at `g` of every profile of `D (g + 1)` lies in `D g`;
* the **lift provisions** for `D (g + 1)` at the grade `g + 1` from either coatom
  (`ProfileTower.BotLiftProvisionIn`, `ProfileTower.CapLiftProvisionIn`).
The section of a profile whose code lies in `D (g + 1)` is lawful: the row labelling of its code
is lawful by the downward clause (`ProfileTower.Lvl.GoodOn.isLawfulBelow_ΦOn`), and the upper
decoder is a witness sending only `⊥` to `⊥`.  The other invariants (codes in the grid, literal,
capped agreement, readable) are read off the row labellings as for the canonical next level; the
lift at `g + 1` is `ProfileTower.Lvl.GoodOn.cappedLift_nextSOn`; and the cell at `(univ, g + 1)`
comes from the provision at `⊥` (the code of a profile lifted from `⊥` lies in `D (g + 1)`).

**The family of a predicate** (`ProfileTower.rowFamily I N Rw`: the whole catalogue below `N`,
the catalogue of `Rw` from `N`) has the downward clause at the grades `k ≤ m` from that of `Rw` at
`N ≤ k ≤ m` (`ProfileTower.rowFamily_down`), and the lift provisions at every grade
`0 < k ≤ m + 1` from those of `Rw` at `N ≤ k ≤ m + 1` (`ProfileTower.rowFamily_lift`).  The levels
on the family and the completion are in `VaughtConjecture.Extension.RowCompletionZero`
(`Seed.exists_rowCompletion₀`).

## Placement

The completion below the full grade with admitted rows at the reading grades
(`roadmap/README.md`, Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### The next level on a catalogue -/

section NextOn

variable {g : ℕ} (L : Lvl I g) (C : Finset (Prof I))

/-- The section operator of the next level on `C`: at the cells of grade at most `g + 1`, the row
labelling on `C` of the code of the profile, read by the upper decoder of its splice; above, the
section of the level. -/
noncomputable def Lvl.nextσOn (P : Prof I) : Fin (L.S.card + C.card) → Label.{u} := fun z ↦
  if (L.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1 then
    upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P) (L.ΦOn C (code (g + 1) P) z)
  else Fin.append (L.σ P) (fun _ ↦ ⊥) z

/-- **The next level on `C`**, at the grade `g + 1`. -/
noncomputable def Lvl.nextOn : Lvl I (g + 1) where
  S := L.nextSOn C
  σ := L.nextσOn C
  embed := L.embedOn C
  inv d := by
    induction d using Fin.addCases with
    | left d =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd, Scheme.appendFullCellsScheme_scope_castAdd]
      exact (L.inv d).imp_left fun h ↦ h.trans (Nat.le_succ g)
    | right i => exact .inl (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le


variable {L C} {D : ℕ → Finset (Prof I)}

theorem Lvl.nextσOn_of_le {P : Prof I} {z : Fin (L.S.card + C.card)}
    (hz : (L.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1) :
    L.nextσOn C P z =
      upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P) (L.ΦOn C (code (g + 1) P) z) := by
  unfold Lvl.nextσOn; exact ite_eq_left hz

theorem Lvl.GoodOn.ΦOn_old (hL : L.GoodOn D) (R : Prof I) (d : Fin I.amalgam.card) :
    L.ΦOn C R (Fin.castAdd _ (L.embed d)) = R d := by
  rw [Lvl.ΦOn_castAdd, hL.literal]

/-- A cell of the layer on `C` of grade above `g + 1` is an old cell of the level. -/
theorem Lvl.GoodOn.exists_old_of_lt_On (hL : L.GoodOn D) {z : Fin (L.S.card + C.card)}
    (hz : ¬ (L.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1) :
    ∃ d, z = Fin.castAdd _ (L.embed d) := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le hz
  | left e =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd] at hz
    obtain ⟨d, rfl⟩ := hL.mem_range_of_lt (by omega : g < L.S.toCellScheme.grade e)
    exact ⟨d, rfl⟩

theorem Lvl.GoodOn.nextσOn_old_of_lt (hL : L.GoodOn D) {P : Prof I} {d : Fin I.amalgam.card}
    (hd : ¬ (L.S.appendFullCellsScheme (g + 1) C.card).grade (Fin.castAdd _ (L.embed d)) ≤ g + 1) :
    L.nextσOn C P (Fin.castAdd _ (L.embed d)) = P d := by
  unfold Lvl.nextσOn
  rw [ite_eq_right hd, Fin.append_left, hL.literal]

/-- **The next section on `C` is literal.** -/
theorem Lvl.GoodOn.nextOn_literal (hL : L.GoodOn D) (P : Prof I) (d : Fin I.amalgam.card) :
    (L.nextOn C).σ P ((L.nextOn C).embed d) = P d := by
  change L.nextσOn C P (Fin.castAdd _ (L.embed d)) = P d
  by_cases hd : (L.S.appendFullCellsScheme (g + 1) C.card).grade
      (Fin.castAdd _ (L.embed d)) ≤ g + 1
  · rw [Lvl.nextσOn_of_le hd, hL.ΦOn_old, upperDecoderAt_orbitCode, hat_of_le]
    rw [Scheme.appendFullCellsScheme_grade_castAdd, hL.lowerEmb.grade_eq] at hd
    exact hd
  · exact hL.nextσOn_old_of_lt hd

/-- **The next section on `C` is lawful** at the profiles whose code at `g + 1` lies in `C`, under
the downward clause. -/
theorem Lvl.GoodOn.nextOn_lawful (hL : L.GoodOn D) (hC : C ⊆ cat I (g + 1))
    (hdown : ∀ R ∈ C, code g R ∈ D g) (P : Prof I) (hPC : code (g + 1) P ∈ C) :
    (L.nextOn C).S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g + 1)
      fun z ↦ (L.nextOn C).σ P z := by
  have h := (hL.isLawfulBelow_ΦOn (hC hPC) (hdown _ hPC) hPC).map_of_apply_eq_bot
    (fun z ↦ z.2.2)
    (isWitness_upperDecoderAt (w := hat I (g + 1) P) (B := bound I) (K := g + 2) (by omega))
    (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
  refine (Rows.isLawfulBelow_congr (R := (L.nextSOn C).rows)
    (w := fun z ↦ upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
      (L.ΦOn C (code (g + 1) P) z)) (w' := L.nextσOn C P) fun z hz ↦ ?_).mp h
  exact (Lvl.nextσOn_of_le hz.2).symm

/-- **The next section on `C` takes values in the code grid at `g + 2`.** -/
theorem Lvl.GoodOn.nextOn_mem (hL : L.GoodOn D) (P : Prof I)
    (hP : ∀ d, P d ∈ codeGrid (g + 1 + 1) (bound I)) (z : Fin (L.nextOn C).S.card) :
    (L.nextOn C).σ P z ∈ codeGrid (g + 1 + 1) (bound I) := by
  change L.nextσOn C P z ∈ _
  by_cases hz : (L.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1
  · rw [Lvl.nextσOn_of_le hz]
    exact upperDecoderAt_mem_codeGrid_of_mem (by omega) (hat_mem_codeGrid hP)
      (hL.ΦOn_mem_codeGrid (code_mem_codeGrid _ _) z)
  · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_On hz
    rw [hL.nextσOn_old_of_lt hz]
    exact hP d

/-- **The next section on `C` agrees capped at every cap self-visible and short at `g + 2`.** -/
theorem Lvl.GoodOn.nextOn_capAgree (hL : L.GoodOn D) (P P' : Prof I)
    (hP : ∀ d, P d ∈ codeGrid (g + 1 + 1) (bound I)) (h : Label.{u})
    (hh : IsSelfVisible (g + 1 + 1) h) (hs : IsShort (g + 1 + 1) h)
    (hag : ∀ d, min (P d) h = min (P' d) h) (z : Fin (L.nextOn C).S.card) :
    min ((L.nextOn C).σ P z) h = min ((L.nextOn C).σ P' z) h := by
  change min (L.nextσOn C P z) h = min (L.nextσOn C P' z) h
  by_cases hz : (L.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1
  · rw [Lvl.nextσOn_of_le hz, Lvl.nextσOn_of_le hz]
    refine min_upperDecoderAt_comp_eq (k := g + 1) (K := g + 2) (by omega) hh hs
      (fun d ↦ le_gridPoint_of_mem_codeGrid (hat_mem_codeGrid hP d)) (min_hat_eq hag) (L.ΦOn C)
      (fun c c' hc hc' Γ hΓv hΓs hcc z ↦ ?_) z
    have hcB (d : Fin I.amalgam.card) : c d ∈ codeGrid (g + 1) (bound I) :=
      codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc d)
    have hcB' (d : Fin I.amalgam.card) : c' d ∈ codeGrid (g + 1) (bound I) :=
      codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc' d)
    induction z using Fin.addCases with
    | left e =>
      rw [Lvl.ΦOn_castAdd, Lvl.ΦOn_castAdd]
      exact hL.capAgree c c' hcB Γ hΓv hΓs hcc e
    | right i =>
      rw [Lvl.ΦOn_natAdd, Lvl.ΦOn_natAdd]
      exact min_agreementHeight_eq_of_isShort hΓv hΓs (fun d ↦ ⟨hcB d, hcB' d⟩) hcc _
  · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_On hz
    rw [hL.nextσOn_old_of_lt hz, hL.nextσOn_old_of_lt hz]
    exact hag d

/-- **The next section on `C` is readable at `g + 2`** for the orbit-canonical profiles. -/
theorem Lvl.GoodOn.nextOn_readable (hL : L.GoodOn D) (Q : Prof I)
    (hQ : orbitCode (g + 1 + 1) Q = Q) (hQB : ∀ d, Q d ∈ codeGrid (g + 1 + 1) (bound I))
    (z : Fin (L.nextOn C).S.card) : IsReadableAt (g + 1 + 1) Q ((L.nextOn C).σ Q z) := by
  change IsReadableAt (g + 1 + 1) Q (L.nextσOn C Q z)
  by_cases hz : (L.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1
  · rw [Lvl.nextσOn_of_le hz]
    refine isReadableAt_upperDecoderAt_of_mem hQ (by omega) (hat_mem_codeGrid hQB) (fun d ↦ ?_)
      (hL.ΦOn_mem_codeGrid (code_mem_codeGrid _ _) z)
    by_cases hd : I.amalgam.toCellScheme.grade d ≤ g + 1
    · rw [hat_of_le hd]; exact isReadableAt_apply Q d
    · rw [hat_of_lt (_root_.not_le.mp hd)]; exact .inl rfl
  · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_On hz
    rw [hL.nextσOn_old_of_lt hz]
    exact isReadableAt_apply Q d

/-- **The next level on `C` is good relative to `D`**, for `C = D (g + 1) ⊆ cat I (g + 1)`, under
the downward clause at `g` and the lift provisions for `C` at `g + 1` from either coatom. -/
theorem Lvl.GoodOn.nextOn (hL : L.GoodOn D) (hgm : g + 1 ≤ m + 1)
    (hC : D (g + 1) ⊆ cat I (g + 1)) (hdown : ∀ R ∈ D (g + 1), code g R ∈ D g)
    (hbot : ∀ x ∈ (Pts : Finset (Fin (m + 2))), BotLiftProvisionIn (D (g + 1)) (g + 1) x)
    (hcap : ∀ x ∈ (Pts : Finset (Fin (m + 2))), CapLiftProvisionIn (D (g + 1)) (g + 1) x) :
    (L.nextOn (D (g + 1))).GoodOn D where
  lowerEmb := (Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) (D (g + 1)).card
      (fun i ↦ L.ΦOn (D (g + 1)) (entryOn (D (g + 1)) i)) L.not_le).comp hL.lowerEmb
  scope_embed d := (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans (hL.scope_embed d)
  comap_rows := by
    have h := Rows.comap_comap (L.nextSOn (D (g + 1))).rows
      (Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) (D (g + 1)).card
        (fun i ↦ L.ΦOn (D (g + 1)) (entryOn (D (g + 1)) i)) L.not_le) hL.lowerEmb
    rw [Scheme.comap_rows_castAdd, hL.comap_rows] at h
    exact h.symm
  mem_range z hz := by
    induction z using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
    | left e =>
      have hz' : L.S.toCellScheme.scope e ≠ univ := by
        have := Scheme.appendFullCellsScheme_scope_castAdd L.S (g + 1) (D (g + 1)).card e
        exact fun h ↦ hz (this.trans h)
      obtain ⟨d, rfl⟩ := hL.mem_range e hz'
      exact ⟨d, rfl⟩
  faces := hL.faces
  wf := hL.isWellFormed_nextSOn (by omega)
  coded := hL.isCoded_nextSOn hC
  consistent := hL.isConsistent_nextSOn hC hdown
  lawful P _ hPC := hL.nextOn_lawful hC hdown P hPC
  mem := hL.nextOn_mem
  literal := hL.nextOn_literal
  capAgree := hL.nextOn_capAgree
  readable := hL.nextOn_readable
  lift x hx j hj := by
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact (Lvl.cappedLift_nextSOn_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr
        (hL.lift x hx j (by omega))
    · exact hL.cappedLift_nextSOn hC hdown hgm hx (hbot x hx) (hcap x hx)
  complete j hj0 hj := by
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · obtain ⟨e, he⟩ := hL.complete j hj0 (by omega)
      exact ⟨Fin.castAdd _ e, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).trans he⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ (Pts : Finset (Fin (m + 2))) := ⟨Fin.last (m + 1), by simp⟩
      obtain ⟨W, -, -, hWC⟩ := hbot x hx (fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _)
      obtain ⟨i₀, -⟩ := exists_entryOn_eq hWC
      exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩

end NextOn

/-! ### The catalogues of an admission from its grade -/

/-- The catalogue of a predicate that holds everywhere is the whole catalogue. -/
theorem rowCat_of_forall {Rw : I.State → Prop} (h : ∀ s, Rw s) (k : ℕ) : rowCat Rw k = cat I k := by
  ext R
  rw [mem_rowCat]
  exact ⟨fun hR ↦ hR.1, fun hR ↦ ⟨hR, h _⟩⟩

/-- Catalogues of equivalent predicates are equal. -/
theorem rowCat_congr {Rw Rw' : I.State → Prop} (h : ∀ s, Rw s ↔ Rw' s) (k : ℕ) :
    rowCat Rw k = rowCat Rw' k := by
  ext R
  rw [mem_rowCat, mem_rowCat, h]

variable (I) in
/-- **The family of catalogues of a predicate from a grade `N`**: at the grade `k`, the profiles of
the catalogue whose splice at `k` satisfies `Rw` when `N ≤ k`; the whole catalogue below `N`, the
catalogue of `Rw` from `N`. -/
noncomputable def rowFamily (N : ℕ) (Rw : I.State → Prop) (k : ℕ) : Finset (Prof I) :=
  rowCat (fun s ↦ N ≤ k → Rw s) k

theorem rowFamily_of_lt {N : ℕ} (Rw : I.State → Prop) {k : ℕ} (hk : k < N) :
    rowFamily I N Rw k = cat I k :=
  rowCat_of_forall (fun _ h ↦ absurd h (by omega)) k

theorem rowFamily_of_le {N : ℕ} (Rw : I.State → Prop) {k : ℕ} (hk : N ≤ k) :
    rowFamily I N Rw k = rowCat Rw k :=
  rowCat_congr (fun _ ↦ ⟨fun h ↦ h hk, fun h _ ↦ h⟩) k

/-- **The downward clause for the family of a predicate** at the grades `k ≤ m`, from the
downward clause of its catalogues at the grades `N ≤ k ≤ m`; below `N` the codes of profiles lie in
the catalogue. -/
theorem rowFamily_down {N : ℕ} {Rw : I.State → Prop}
    (hdown : ∀ k, N ≤ k → k ≤ m → ∀ R ∈ rowCat Rw (k + 1), code k R ∈ rowCat Rw k) (k : ℕ)
    (hkm : k ≤ m) (R : Prof I) (hR : R ∈ rowFamily I N Rw (k + 1)) :
    code k R ∈ rowFamily I N Rw k := by
  rcases lt_or_ge k N with hk | hk
  · rw [rowFamily_of_lt Rw hk]
    exact code_mem_cat_of_mem_cat (rowCat_subset _ _ hR)
  · rw [rowFamily_of_le Rw hk]
    rw [rowFamily_of_le Rw (by omega)] at hR
    exact hdown k hk hkm R hR

/-- The whole catalogue at the top grade has the lift provision at `⊥`, for `0 < m`. -/
theorem botLiftProvisionIn_cat_top (hm : 0 < m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) : BotLiftProvisionIn (cat I (m + 1)) (m + 1) x :=
    fun f hf ↦ by
  obtain ⟨W, hW, hWf, -⟩ := exists_isCutLawful_of_coatom_top hm hx (isSelfVisible_bot _)
    (P := fun _ ↦ ⊥) ⟨Rows.isLawfulBelow_const_bot _, Rows.isLawfulBelow_const_bot _⟩ hf
    fun _ _ ↦ by simp
  exact ⟨W, hW, hWf, code_mem_cat_of_isCutLawful hW⟩

/-- The whole catalogue at the top grade has the lift provision at the positive caps, for
`0 < m`. -/
theorem capLiftProvisionIn_cat_top (hm : 0 < m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) : CapLiftProvisionIn (cat I (m + 1)) (m + 1) x :=
    fun h hh _ _ P hP f hf hfP ↦ by
  obtain ⟨W, hW, hWf, hWP⟩ := exists_isCutLawful_of_coatom_top hm hx hh (mem_cat.mp hP).1 hf hfP
  exact ⟨W, hW, hWf, hWP, orbitCode_mem_cat_of_isCutLawful hW⟩

/-- **The lift provisions for the family of a predicate**, at every grade `0 < k ≤ m + 1`: those
of the predicate at the grades `≥ N`, those of the whole catalogue below. -/
theorem rowFamily_lift (hm : 0 < m) {N : ℕ} {Rw : I.State → Prop}
    (hbot : ∀ k, N ≤ k → k ≤ m + 1 → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      BotLiftProvisionOf Rw k x)
    (hcap : ∀ k, N ≤ k → k ≤ m + 1 → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      CapLiftProvisionOf Rw k x) {k : ℕ} (hk0 : 0 < k)
    (hkm : k ≤ m + 1) {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    BotLiftProvisionIn (rowFamily I N Rw k) k x ∧ CapLiftProvisionIn (rowFamily I N Rw k) k x := by
  rcases lt_or_ge k N with hk | hk
  · rw [rowFamily_of_lt _ hk]
    rcases Nat.lt_or_eq_of_le hkm with hkm' | rfl
    · exact ⟨botLiftProvisionIn_cat hk0 (by omega) hx, capLiftProvisionIn_cat hk0 (by omega) hx⟩
    · exact ⟨botLiftProvisionIn_cat_top hm hx, capLiftProvisionIn_cat_top hm hx⟩
  · rw [rowFamily_of_le _ hk]
    exact ⟨hbot k hk hkm x hx, hcap k hk hkm x hx⟩

end VaughtConjecture.ProfileTower

/-! ### The admitted completion -/

namespace VaughtConjecture

open Finset Label ProfileTower

/-- **The trivial admission with the lift provisions**, from a grade `N ≥ 1`, for `0 < m`. -/
noncomputable def Seed.LiftAdmission.all {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)
    (N : ℕ) (hN : 1 ≤ N) (hm : 0 < m) : I.LiftAdmission where
  toAdmission := Seed.Admission.all I N
  botLift k hk hkm x hx := by
    change BotLiftProvisionIn (rowCat _ k) k x
    have hk' : N ≤ k := hk
    rw [rowCat_of_forall (fun _ ↦ .inr trivial)]
    rcases Nat.lt_or_eq_of_le hkm with hkm' | rfl
    · exact botLiftProvisionIn_cat (by omega) (by omega) hx
    · exact botLiftProvisionIn_cat_top hm hx
  capLift k hk hkm x hx := by
    change CapLiftProvisionIn (rowCat _ k) k x
    have hk' : N ≤ k := hk
    rw [rowCat_of_forall (fun _ ↦ .inr trivial)]
    rcases Nat.lt_or_eq_of_le hkm with hkm' | rfl
    · exact capLiftProvisionIn_cat (by omega) (by omega) hx
    · exact capLiftProvisionIn_cat_top hm hx

end VaughtConjecture

end

-- VaughtConjecture.Extension.RowCompletionZero
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AdmittedTower

/-!
# The completion on the catalogues of a predicate from every grade

Roadmap, Layer 3, 3.1, (R6), the completion below the full grade with admitted rows at the reading
grades: the levels of the tower started at the grade `0`.

**The level at the grade `0`** (`ProfileTower.base₀`, good by `ProfileTower.base₀_good`): the
amalgam with the identity section.  **The levels on a family from the grade `0`**
(`ProfileTower.lvlOn₀`): the level at the grade `0`, then the next levels on the family; they are
good relative to the family (`ProfileTower.lvlOn₀_goodOn`) and every row of a cell of full scope
reads, at the old cells, the splice of a profile of the family at its grade
(`ProfileTower.lvlOn₀_rowsInAll`).

**The completion on the catalogues of a predicate from every grade `N`**
(`Seed.exists_rowCompletion₀`): for a seed on at least three points and a predicate on states with
the lift provisions at the grades `N ≤ k ≤ m + 1` from either coatom, the downward clause at the
grades `≥ N`, and the code of the glued labelling in the catalogue at `m + 1` when `N ≤ m + 1`,
some completion below the full grade has the row of every cell of full scope at a grade `≥ N`
satisfying the predicate.  As `Seed.exists_rowCompletion`, without asking `N ≥ 3` or `m ≥ 2`.

## Placement

The completion below the full grade with admitted rows at the reading grades
(`roadmap/README.md`, Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ}

variable (I : Seed.{u} α m) in
/-- **The level at the grade `0`**: the amalgam with the identity section. -/
noncomputable def base₀ : Lvl I 0 where
  S := I.tower 0
  σ := I.towerSection (bound I) 0
  embed := I.towerEmbed 0
  inv := I.tower_grade_le_or 0

variable {I : Seed.{u} α m}

/-- **The level at the grade `0` is good.** -/
theorem base₀_good : (base₀ I).Good where
  lowerEmb := I.isLowerEmbedding_tower 0
  scope_embed := I.scope_towerEmbed 0
  comap_rows := I.comap_rows_tower 0
  mem_range := I.mem_range_towerEmbed 0
  faces := I.faces_tower 0
  wf := I.isWellFormed_tower 0 (by omega)
  coded := I.isCoded_tower 0
  consistent := I.isConsistent_tower 0
  lawful P hP := Seed.isLawfulBelow_towerSection (B := bound I)
    (I.scope_subset_or (x := Fin.last (m + 1)) (y := Fin.castSucc (Fin.last m)) (by simp)
      (by simp) Seed.last_ne_castSucc) 0 (by omega) hP.1 hP.2
  mem _ hP z := hP z
  literal P d := Seed.towerSection_towerEmbed (B := bound I) 0 P d
  capAgree _ _ _ _ _ _ hag z := hag z
  readable Q _ _ z := isReadableAt_apply Q z
  lift := I.towerInvariant_zero
  complete _ hj0 hj := absurd hj (by omega)

/-! ### The levels on a family of catalogues from the grade `0` -/

variable (I) in
/-- **The levels on `D` from the grade `0`**: the level at the grade `j`, the level at the grade
`0`, then the next levels on `D`. -/
noncomputable def lvlOn₀ (D : ℕ → Finset (Prof I)) : (j : ℕ) → Lvl I j
  | 0 => base₀ I
  | j + 1 => (lvlOn₀ D j).nextOn (D (j + 1))

/-- **The levels on `D` from the grade `0` are good relative to `D`** up to the grade `m`, under
the downward clause and the lift provisions at the grades `0 < k ≤ m`. -/
theorem lvlOn₀_goodOn {D : ℕ → Finset (Prof I)} (hD : ∀ k, D k ⊆ cat I k)
    (hdown : ∀ k, k + 1 ≤ m → ∀ R ∈ D (k + 1), code k R ∈ D k)
    (hbot : ∀ k, 0 < k → k ≤ m → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      BotLiftProvisionIn (D k) k x)
    (hcap : ∀ k, 0 < k → k ≤ m → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      CapLiftProvisionIn (D k) k x) :
    (j : ℕ) → j ≤ m → (lvlOn₀ I D j).GoodOn D
  | 0, _ => base₀_good.toGoodOn D
  | j + 1, hj => (lvlOn₀_goodOn hD hdown hbot hcap j (by omega)).nextOn (by omega) (hD _)
      (hdown _ hj) (hbot _ (by omega) (by omega)) (hcap _ (by omega) (by omega))

/-- The rows of a level **read the catalogues of `D` at every grade**: the row of every cell of
full scope, read at the old cells, is the splice at its grade `j` of a profile of `D j`. -/
def Lvl.RowsInAll {g : ℕ} (D : ℕ → Finset (Prof I)) (L : Lvl I g) : Prop :=
  ∀ z j, L.S.toCellScheme.gradedIndex z = ((univ : Finset (Fin (m + 2))), j) →
    ∃ R ∈ D j, ∀ d, L.S.rowAt z (L.embed d) = hat I j R d

/-- **The next level on `D (g + 1)` reads the catalogues of `D` at every grade** when the level
does. -/
theorem Lvl.GoodOn.rowsInAll_nextOn {g : ℕ} {L : Lvl I g} {D : ℕ → Finset (Prof I)}
    (hL : L.GoodOn D) (hrows : L.RowsInAll D) : (L.nextOn (D (g + 1))).RowsInAll D := by
  intro z j hz
  induction z using Fin.addCases with
  | left e =>
    have he : L.S.toCellScheme.gradedIndex e = ((univ : Finset (Fin (m + 2))), j) :=
      (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).symm.trans hz
    obtain ⟨R, hR, hrow⟩ := hrows e j he
    exact ⟨R, hR, fun d ↦ (Scheme.rowAt_appendFullCells_castAdd
      (r' := fun i ↦ L.ΦOn (D (g + 1)) (entryOn (D (g + 1)) i)) (h := L.not_le) e
      (L.embed d)).trans (hrow d)⟩
  | right i =>
    have hji : j = g + 1 := by
      have := congrArg Prod.snd hz
      change ((L.S.appendFullCellsScheme (g + 1) (D (g + 1)).card).gradedIndex
        (Fin.natAdd _ i)).2 = _ at this
      rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at this
      exact this.symm
    subst hji
    obtain ⟨R, hR, hrow⟩ := hL.rowAt_nextSOn (C := D (g + 1)) hz
    exact ⟨R, hR, hrow⟩

/-- **The levels on `D` from the grade `0` read the catalogues of `D` at every grade.** -/
theorem lvlOn₀_rowsInAll {D : ℕ → Finset (Prof I)} (hD : ∀ k, D k ⊆ cat I k)
    (hdown : ∀ k, k + 1 ≤ m → ∀ R ∈ D (k + 1), code k R ∈ D k)
    (hbot : ∀ k, 0 < k → k ≤ m → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      BotLiftProvisionIn (D k) k x)
    (hcap : ∀ k, 0 < k → k ≤ m → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      CapLiftProvisionIn (D k) k x) :
    (j : ℕ) → j ≤ m → (lvlOn₀ I D j).RowsInAll D
  | 0, _ => fun z j hz ↦ by
    -- The level at the grade `0` has no cell of full scope.
    exfalso
    have h := (base₀ I).inv z
    have hpos := (base₀_good (I := I)).wf.isWellFormed.grade_pos z
    have hg : (base₀ I).S.toCellScheme.grade z = j := congrArg Prod.snd hz
    have hs : (base₀ I).S.toCellScheme.scope z = univ := congrArg Prod.fst hz
    rcases h with h | h
    · omega
    · exact h hs
  | j + 1, hj => (lvlOn₀_goodOn hD hdown hbot hcap j (by omega)).rowsInAll_nextOn
      (lvlOn₀_rowsInAll hD hdown hbot hcap j (by omega))

end VaughtConjecture.ProfileTower

/-! ### The completion on the catalogues of a predicate from every grade -/

namespace VaughtConjecture

open Finset Label ProfileTower

/-- **The completion on the catalogues of a predicate from every grade `N`**: for a seed on
`m + 2 ≥ 3` points and a predicate `Rw` on states with the lift provisions at every grade
`N ≤ k ≤ m + 1` from either coatom, the downward clause at the grades `N ≤ k ≤ m` and, when
`N ≤ m + 1`, the code of the glued labelling at `m + 1` in the catalogue, some completion below the
full grade has the row of every cell of full scope at a grade `≥ N` satisfying `Rw` (read at the
old cells): the levels on the family of `Rw` started at the grade `0` (the amalgam with the
identity section, `ProfileTower.lvlOn₀`) up to the grade `m`, then the layer on the catalogue of
`Rw` at `m + 1`. -/
theorem Seed.exists_rowCompletion₀ {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)
    (hm : 0 < m) {N : ℕ} {Rw : I.State → Prop}
    (hbotP : ∀ k, N ≤ k → k ≤ m + 1 → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      BotLiftProvisionOf Rw k x)
    (hcapP : ∀ k, N ≤ k → k ≤ m + 1 → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      CapLiftProvisionOf Rw k x)
    (hdown : ∀ k, N ≤ k → k ≤ m → ∀ R ∈ rowCat Rw (k + 1), code k R ∈ rowCat Rw k)
    (hlab : N ≤ m + 1 → Rw (hat I (m + 1) (code (m + 1) fun d ↦ I.amalgam.label d))) :
    ∃ F : CompletionBelowFullGrade I, F.HasAdmittedRows N Rw := by
  classical
  set D := rowFamily I N Rw
  have hD (k : ℕ) : D k ⊆ cat I k := rowCat_subset _ k
  have hdD := rowFamily_down hdown
  have hdD' (k : ℕ) (hk : k + 1 ≤ m) := hdD k (by omega)
  have hprov (k : ℕ) (hk0 : 0 < k) (hkm : k ≤ m + 1) (x : Fin (m + 2))
      (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :=
    rowFamily_lift hm hbotP hcapP hk0 hkm hx
  have hL := lvlOn₀_goodOn hD hdD' (fun k hk hkm x hx ↦ (hprov k hk (by omega) x hx).1)
    (fun k hk hkm x hx ↦ (hprov k hk (by omega) x hx).2) m le_rfl
  have hR := lvlOn₀_rowsInAll hD hdD' (fun k hk hkm x hx ↦ (hprov k hk (by omega) x hx).1)
    (fun k hk hkm x hx ↦ (hprov k hk (by omega) x hx).2) m le_rfl
  set Rt : I.State → Prop := fun s ↦ N ≤ m + 1 → Rw s
  have hdtop : ∀ R ∈ rowCat Rt (m + 1), code m R ∈ D m := hdD m le_rfl
  have hbot (x) (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
      BotLiftProvisionOf Rt (m + 1) x := (hprov _ (by omega) le_rfl x hx).1
  have hcap (x) (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
      CapLiftProvisionOf Rt (m + 1) x := (hprov _ (by omega) le_rfl x hx).2
  have hlab' : code (m + 1) (fun d ↦ I.amalgam.label d) ∈ rowCat Rt (m + 1) := by
    have hW : IsCutLawful I (m + 1) fun d ↦ I.amalgam.label d :=
      ⟨I.amalgam.isLawful.isLawfulBelow _, I.amalgam.isLawful.isLawfulBelow _⟩
    exact mem_rowCat.mpr ⟨code_mem_cat_of_isCutLawful hW, hlab⟩
  set L := lvlOn₀ I D m
  refine ⟨hL.admittedTopCompletion Rt hdtop hbot hcap hlab', fun u k hu hk ↦ ?_⟩
  -- The rows of the completion: the top layer, then the layers of the levels.
  change Rw fun d ↦ (L.nextSOn (rowCat Rt (m + 1))).rowAt u
    (L.embedOn (rowCat Rt (m + 1)) d)
  induction u using Fin.addCases with
  | right i =>
    obtain ⟨R, hR', hrow⟩ := hL.rowAt_nextSOn (C := rowCat Rt (m + 1))
      (u := Fin.natAdd _ i) (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)
    have hki : k = m + 1 := by
      have := congrArg Prod.snd hu
      change ((L.S.appendFullCellsScheme (m + 1) (rowCat Rt (m + 1)).card).gradedIndex
        (Fin.natAdd _ i)).2 = _ at this
      rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at this
      exact this.symm
    rw [funext hrow]
    exact (mem_rowCat.mp hR').2 (hki ▸ hk)
  | left e =>
    have he : L.S.toCellScheme.gradedIndex e = ((univ : Finset (Fin (m + 2))), k) :=
      (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).symm.trans hu
    obtain ⟨R, hR', hrow⟩ := hR e k he
    have hrow' (d : Fin I.amalgam.card) :
        (L.nextSOn (rowCat Rt (m + 1))).rowAt (Fin.castAdd _ e)
          (L.embedOn (rowCat Rt (m + 1)) d) = hat I k R d :=
      (Scheme.rowAt_appendFullCells_castAdd
        (r' := fun i ↦ L.ΦOn (rowCat Rt (m + 1)) (entryOn (rowCat Rt (m + 1)) i))
        (h := L.not_le) e (L.embed d)).trans (hrow d)
    rw [funext hrow']
    have hR'' : R ∈ rowCat Rw k := by
      have := hR'
      simp only [D, rowFamily_of_le Rw hk] at this
      exact this
    exact (mem_rowCat.mp hR'').2

/-- **The completion on the catalogues of a predicate from a grade `N`**, for a seed on
`m + 2 ≥ 4` points (`Seed.exists_rowCompletion₀`). -/
theorem Seed.exists_rowCompletion {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)
    (hm : 2 ≤ m) {N : ℕ} {Rw : I.State → Prop}
    (hbotP : ∀ k, N ≤ k → k ≤ m + 1 → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      BotLiftProvisionOf Rw k x)
    (hcapP : ∀ k, N ≤ k → k ≤ m + 1 → ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      CapLiftProvisionOf Rw k x)
    (hdown : ∀ k, N ≤ k → k ≤ m → ∀ R ∈ rowCat Rw (k + 1), code k R ∈ rowCat Rw k)
    (hlab : N ≤ m + 1 → Rw (hat I (m + 1) (code (m + 1) fun d ↦ I.amalgam.label d))) :
    ∃ F : CompletionBelowFullGrade I, F.HasAdmittedRows N Rw :=
  I.exists_rowCompletion₀ (by omega) hbotP hcapP hdown hlab

/-- **The admitted completion**: for a seed on `m + 2 ≥ 3` points and an admission with the lift
provisions (`Seed.LiftAdmission`) from a grade `N`, under the downward clause at the grades
`N ≤ k ≤ m` and, when `N ≤ m + 1`, the admission of the code of the glued labelling at `m + 1`,
some completion below the full grade has admitted rows from `N` (`Seed.exists_rowCompletion₀` for
the reading rows). -/
theorem Seed.exists_admittedCompletion {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)
    (hm : 0 < m) (A : I.LiftAdmission)
    (hdown : ∀ k, A.N ≤ k → k ≤ m → ∀ R ∈ admittedCat A.toAdmission (k + 1),
      code k R ∈ admittedCat A.toAdmission k)
    (hlab : A.N ≤ m + 1 → A.Row (hat I (m + 1) (code (m + 1) fun d ↦ I.amalgam.label d))) :
    ∃ F : CompletionBelowFullGrade I, F.HasAdmittedRows A.N A.Adm := by
  obtain ⟨F, hF⟩ := I.exists_rowCompletion₀ hm (Rw := A.Row)
    (fun _ hk hkm _ hx ↦ A.botLiftProvision hk hkm hx)
    (fun _ hk hkm _ hx ↦ A.capLiftProvision hk hkm hx) hdown hlab
  exact ⟨F, fun _ _ hu hj ↦ (hF hu hj).adm⟩

end VaughtConjecture

end

-- VaughtConjecture.Continuation.LowDisplayTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowTowerLevel
-- import VaughtConjecture.Extension.ProfileTowerCompletion
-- import VaughtConjecture.Extension.RowCompletionZero

/-!
# The completed display over the catalogue layer

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the display as a stage
type); semantic contract, items 3, 4 and 8.

Let `I` be a seed on `m + 2` points, `L` a good level at the grade `g` and `A` a predicate on
profiles with a cutoff holding with the cutoff `⊥`, whose catalogue layer at the grade `g + 1`
lifts capped from the two coatoms, so that it is a good level (`ProfileTower.Lvl.Good.catNext`).
This file completes it to a stage type on `m + 2` points.

**Grade prefixes** (`Scheme.IsGradePrefix`).  A lower embedding of the cells of a scheme `E` into
those of `D` keeping scopes and rows, whose image contains every cell of grade at most `K`.  Rows
are read through it (`Scheme.IsGradePrefix.rowAt_eq`); it composes, and appending cells of full
scope above `K` gives one (`Scheme.IsGradePrefix.castAdd`, `Scheme.IsGradePrefix.castSucc`).

**The tower above the catalogue layer** (compiled in this repository).  The levels from the grade
`0` (`ProfileTower.lvlZero`, good up to `m`, from the level at the grade `0`,
`ProfileTower.base₀`), so the base levels need no bound `K ≥ 3`.  The canonical levels above the
catalogue layer (`ProfileTower.Lvl.iter`) are good up to `m`; the catalogue layer extends at `⊥`
from the two coatoms (`ProfileTower.Lvl.Good.hasBotExtension_catNext`), and so does every level
above (`ProfileTower.Lvl.Good.hasBotExtension_iter`), so the completion below the full grade over
the level at `m` applies also when the catalogue layer is that level (`K = m`).  The catalogue
layer is a grade prefix at `g + 1` of every level above (`ProfileTower.Lvl.isGradePrefix_iter`).

**The display** (`CompletionBelowFullGrade.display`).  Over a lawful labelling `q` at the stage
of a completed scheme, extending the glued labels: the completed scheme labelled by `q`, with the
apex added.  It is legal (`CompletionBelowFullGrade.isLegal_display`); its faces along the two
coatoms are the private context and the donor, literally, labels included
(`CompletionBelowFullGrade.restrictFace_left_display`,
`CompletionBelowFullGrade.restrictFace_right_display`); the completed scheme is a grade prefix of
it below the full grade (`CompletionBelowFullGrade.isGradePrefix_display`); and the cells of its
proper faces are the old cells of the amalgam at the same positions
(`CompletionBelowFullGrade.faceCell_display`).  Over the catalogue layer the completion is
`ProfileTower.lowCompletion`, and the catalogue layer is a grade prefix of its scheme at `g + 1`
(`ProfileTower.isGradePrefix_lowCompletion`), its old cells reached through the old cells of
the catalogue layer (`ProfileTower.lowCompletion_embed`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label CellScheme

variable {n : ℕ}

/-- A **grade prefix** of `E` in `D` at the grade `K`: a lower embedding of the cells keeping scopes
and rows whose image contains every cell of grade at most `K`. -/
structure IsGradePrefix (E D : Scheme.{u} n) (φ : Fin E.card → Fin D.card) (K : ℕ) : Prop where
  /-- The cell map is a lower embedding. -/
  lowerEmb : E.toCellScheme.IsLowerEmbedding D.toCellScheme φ
  /-- The cell map keeps scopes. -/
  scope_eq (t : Fin E.card) : D.toCellScheme.scope (φ t) = E.toCellScheme.scope t
  /-- The rows pull back to those of `E`. -/
  comap_rows : D.rows.comap lowerEmb = E.rows
  /-- Every cell of grade at most `K` is in the image. -/
  mem_range (d : Fin D.card) : D.toCellScheme.grade d ≤ K → d ∈ Set.range φ

namespace IsGradePrefix

variable {E D F : Scheme.{u} n} {φ : Fin E.card → Fin D.card} {ψ : Fin F.card → Fin E.card}
  {K : ℕ}

/-- The identity is a grade prefix. -/
protected theorem id (E : Scheme.{u} n) (K : ℕ) : IsGradePrefix E E id K :=
  ⟨IsLowerEmbedding.id _, fun _ ↦ rfl, Rows.comap_id _, fun d _ ↦ ⟨d, rfl⟩⟩

/-- Grade prefixes compose. -/
theorem comp (h : IsGradePrefix E D φ K) (h' : IsGradePrefix F E ψ K) :
    IsGradePrefix F D (φ ∘ ψ) K where
  lowerEmb := h.lowerEmb.comp h'.lowerEmb
  scope_eq t := (h.scope_eq _).trans (h'.scope_eq t)
  comap_rows := by
    change (D.rows.comap h.lowerEmb).comap h'.lowerEmb = F.rows
    rw [h.comap_rows, h'.comap_rows]
  mem_range d hd := by
    obtain ⟨e, rfl⟩ := h.mem_range d hd
    obtain ⟨f, rfl⟩ := h'.mem_range e (by rwa [h.lowerEmb.grade_eq] at hd)
    exact ⟨f, rfl⟩

/-- A grade prefix at `K` is a grade prefix at every smaller grade. -/
theorem mono (h : IsGradePrefix E D φ K) {K' : ℕ} (hK : K' ≤ K) : IsGradePrefix E D φ K' :=
  ⟨h.lowerEmb, h.scope_eq, h.comap_rows, fun d hd ↦ h.mem_range d (hd.trans hK)⟩

/-- A grade prefix keeps graded indices. -/
theorem gradedIndex_eq (h : IsGradePrefix E D φ K) (t : Fin E.card) :
    D.toCellScheme.gradedIndex (φ t) = E.toCellScheme.gradedIndex t :=
  Prod.ext (h.scope_eq t) (h.lowerEmb.grade_eq t)

/-- **Rows are read through a grade prefix.** -/
theorem rowAt_eq (h : IsGradePrefix E D φ K) (u x : Fin E.card) :
    D.rowAt (φ u) (φ x) = E.rowAt u x := by
  have hiff : φ x ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex (φ u)) ↔
      x ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u) := by
    rw [CellScheme.mem_below, CellScheme.mem_below]
    exact h.lowerEmb.le_iff x u
  by_cases hx : x ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u)
  · rw [rowAt_of_mem (hiff.mpr hx), rowAt_of_mem hx]
    exact congrArg (fun R : E.toCellScheme.Rows ↦ R.row u ⟨x, hx⟩) h.comap_rows
  · rw [rowAt_of_notMem (mt hiff.mp hx), rowAt_of_notMem hx]

/-- **Appending cells of full scope above `K`** gives a grade prefix at `K`. -/
theorem castAdd {S : Scheme.{u} n} {k M : ℕ} {r : Fin M → Fin (S.card + M) → Label.{u}}
    {h : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d} (hK : K < k) :
    IsGradePrefix S (S.appendFullCells k M r h) (Fin.castAdd M) K where
  lowerEmb := isLowerEmbedding_castAdd k M r h
  scope_eq := appendFullCellsScheme_scope_castAdd S k M
  comap_rows := comap_rows_castAdd
  mem_range d hd := by
    induction d using Fin.addCases with
    | left e => exact ⟨e, rfl⟩
    | right i =>
      have : (S.appendFullCellsScheme k M).grade (Fin.natAdd S.card i) ≤ K := hd
      rw [appendFullCellsScheme_grade_natAdd] at this
      omega

/-- **Appending one cell of full scope above `K`** gives a grade prefix at `K`. -/
theorem castSucc {S : Scheme.{u} n} {j : ℕ} {r : Fin (S.card + 1) → Label.{u}}
    {h : ∀ d, ¬ ((univ : Finset (Fin n)), j) ≤ S.toCellScheme.gradedIndex d} (hK : K < j) :
    IsGradePrefix S (S.appendFullCell j r h) Fin.castSucc K where
  lowerEmb := isLowerEmbedding_castSucc j r h
  scope_eq := appendFullCellScheme_scope_castSucc S j
  comap_rows := comap_rows_castSucc
  mem_range d hd := by
    induction d using Fin.lastCases with
    | cast e => exact ⟨e, rfl⟩
    | last =>
      have : (S.appendFullCellScheme j).grade (Fin.last _) ≤ K := hd
      rw [appendFullCellScheme_grade_last] at this
      omega

end IsGradePrefix

end VaughtConjecture.Scheme

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ}

/-! ### The levels from the grade `0` -/

variable (I : Seed.{u} α m) in
/-- **The levels from the grade `0`**: the level at the grade `0` (`ProfileTower.base₀`) and the
canonical next levels. -/
noncomputable def lvlZero : (g : ℕ) → Lvl I g
  | 0 => base₀ I
  | g + 1 => (lvlZero g).next

variable {I : Seed.{u} α m}

/-- **The levels from the grade `0` are good up to `m`.** -/
theorem lvlZero_good : ∀ g, g ≤ m → (lvlZero I g).Good
  | 0, _ => base₀_good
  | g + 1, h => (lvlZero_good g (by omega)).next h

/-! ### The canonical levels above a level -/

/-- The cells of a level among those of the canonical levels above it. -/
noncomputable def Lvl.iterEmb {g' : ℕ} (N : Lvl I g') :
    (j : ℕ) → Fin N.S.card → Fin (N.iter j).S.card
  | 0 => id
  | j + 1 => Fin.castAdd _ ∘ N.iterEmb j

/-- **A level is a grade prefix of every canonical level above it**, at its grade. -/
theorem Lvl.isGradePrefix_iter {g' : ℕ} (N : Lvl I g') :
    ∀ j, Scheme.IsGradePrefix N.S (N.iter j).S (N.iterEmb j) g'
  | 0 => Scheme.IsGradePrefix.id _ _
  | j + 1 => (Scheme.IsGradePrefix.castAdd (S := (N.iter j).S) (k := g' + j + 1)
      (M := (cat I (g' + j + 1)).card) (r := fun i ↦ (N.iter j).Φ (entry I (g' + j + 1) i))
      (h := (N.iter j).not_le) (by omega)).comp (N.isGradePrefix_iter j)

/-- The old cells of a canonical level above `N` are those of `N`. -/
theorem Lvl.iter_embed {g' : ℕ} (N : Lvl I g') :
    ∀ j d, (N.iter j).embed d = N.iterEmb j (N.embed d)
  | 0, _ => rfl
  | j + 1, d => congrArg (Fin.castAdd _) (N.iter_embed j d)

/-- **The canonical levels above a level extending at `⊥` extend at `⊥`.** -/
theorem Lvl.Good.hasBotExtension_iter {g' : ℕ} {N : Lvl I g'} (hN : N.Good)
    (hB : N.HasBotExtension) : ∀ j, g' + j ≤ m → (N.iter j).HasBotExtension
  | 0, _ => hB
  | j + 1, h => (hN.iter j (by omega)).hasBotExtension_next

/-! ### The catalogue layer extends at `⊥` -/

variable {g : ℕ} {L : Lvl I g} {A : CProf I → Prop}

local notation "𝒞" => predCat I (g + 1) A

/-- **The catalogue layer over a good level extends at `⊥`** from the two coatoms at the grade
`g + 1`, when `A` holds with the cutoff `⊥`: the old labels at the grade `g + 1` are lawful on the
cut, and their orbit code with the cutoff `⊥` lies in the catalogue
(`ProfileTower.Lvl.Good.exists_extension_cat_bot`). -/
theorem Lvl.Good.hasBotExtension_catNext (hL : L.Good) (hA0 : ∀ W : Prof I, A (withCut W ⊥)) :
    (L.catNext A).HasBotExtension := by
  classical
  change ∀ w : Fin (L.catS 𝒞).card → Label.{u},
    (L.catS 𝒞).rows.IsLawfulBelow (coatC, g + 1) (fun z ↦ w z) →
    (L.catS 𝒞).rows.IsLawfulBelow (coatD, g + 1) (fun z ↦ w z) →
    ∃ r : (L.catS 𝒞).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.catS 𝒞).rows.IsLawfulBelow (univ, g + 1) r ∧
        ∀ z, (L.catS 𝒞).toCellScheme.scope z.1 ≠ univ → r z = w z
  intro w hwC hwD
  have hCsub : ∀ P ∈ 𝒞, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) := fun P hP ↦ ⟨(mem_predCat.mp hP).1, (mem_predCat.mp hP).2.1⟩
  set W : Prof I := fun d ↦
    if I.amalgam.toCellScheme.grade d ≤ g + 1 then w (Fin.castAdd _ (L.embed d)) else ⊥ with hW
  have hWc (x : Fin (m + 2))
      (hw : (L.catS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) fun z ↦ w z) :
      I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) fun d ↦ W d := by
    have h1 := (L.isLawfulBelow_catS_iff (C := 𝒞) (X := (univ.erase x, g + 1))
      (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1))).mp hw
    have h2 := (hL.isLawfulBelow_old_iff (X := (univ.erase x, g + 1)) (Seed.ne_univ_erase x)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp h1
    exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (univ.erase x, g + 1))
      fun d hd ↦ (show W d = _ from ite_eq_left hd.2).symm).mp h2
  have hWcut : IsCutLawful I (g + 1) W := ⟨hWc _ hwC, hWc _ hwD⟩
  obtain ⟨q, hq, hqW⟩ := hL.exists_extension_cat_bot hCsub (W := W)
    (mem_predCat_of hWcut (Finset.mem_insert_self _ _) (hA0 _))
  refine ⟨q, hq, fun z hz ↦ ?_⟩
  obtain ⟨d, hd, hdz⟩ := hL.exists_old_catS z.2 hz
  obtain ⟨z, hzm⟩ := z
  subst hdz
  exact (hqW d hd).trans (ite_eq_left hd)

end VaughtConjecture.ProfileTower

/-! ### The completed scheme with a labelling and the apex -/

namespace VaughtConjecture.CompletionBelowFullGrade

open Finset Label StageType

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} (F : CompletionBelowFullGrade I)
  {q : Fin F.scheme.card → Label.{u}} (hq : F.scheme.rows.IsLawful q) (hqα : ∀ d, AtStage α (q d))

/-- **The display of a completion below the full grade** over a lawful labelling `q` at the stage:
the completed scheme labelled by `q`, with the apex added. -/
noncomputable def display : StageType.{u} α (m + 2) :=
  (F.withLabel hq hqα).addApex F.isLegalBelowFullGrade (Nat.succ_pos _)

/-- **The display is legal.** -/
theorem isLegal_display : (F.display hq hqα).IsLegal := StageType.isLegal_addApex _ _

/-- The labels of the display are `q` on the completed scheme. -/
theorem display_label_castSucc (d : Fin F.scheme.card) :
    (F.display hq hqα).label (Fin.castSucc d) = q d :=
  StageType.addApex_label_castSucc (t := F.withLabel hq hqα) F.isLegalBelowFullGrade
    (Nat.succ_pos _) d

/-- **The completed scheme is a grade prefix of the display** at every grade below `m + 2`. -/
theorem isGradePrefix_display {K : ℕ} (hK : K < m + 2) :
    Scheme.IsGradePrefix F.scheme (F.display hq hqα).toScheme Fin.castSucc K :=
  Scheme.IsGradePrefix.castSucc (h := F.isLegalBelowFullGrade.not_le) hK

variable {hq hqα}

/-- **The faces of the display along a proper face are those of the amalgam**, when `q` extends
the glued labels. -/
theorem restrictFace_display (hqe : ∀ d, q (F.embed d) = I.amalgam.label d) {k : ℕ}
    (f : Fin k ↪ Fin (m + 2)) (hf : univ.map f ≠ univ) :
    restrictFace f (F.display hq hqα) = restrictFace f I.amalgam :=
  (StageType.restrictFace_addApex _ _ _ hf).trans (F.restrictFace_withLabel hq hqα hqe f hf)

/-- **The private face of the display is the first coatom type**, literally. -/
theorem restrictFace_left_display (hqe : ∀ d, q (F.embed d) = I.amalgam.label d) :
    restrictFace Fin.castSuccEmb (F.display hq hqα) = some I.left :=
  (F.restrictFace_display hqe _ Coatom.univ_map_left_ne).trans I.restrictFace_left

/-- **The donor face of the display is the second coatom type**, literally. -/
theorem restrictFace_right_display (hqe : ∀ d, q (F.embed d) = I.amalgam.label d) :
    restrictFace (extendByLast Fin.castSuccEmb) (F.display hq hqα) = some I.right :=
  (F.restrictFace_display hqe _ Coatom.univ_map_right_ne).trans I.restrictFace_right

/-- **The cells of a proper face of the display are the old cells** of the amalgam at the same
positions. -/
theorem faceCell_display {k : ℕ} {f : Fin k ↪ Fin (m + 2)} (hf : univ.map f ≠ univ)
    {t : StageType.{u} α k} (h : restrictFace f (F.display hq hqα) = some t)
    (h' : restrictFace f I.amalgam = some t) (i : Fin t.card) :
    faceCell h i = Fin.castSucc (F.embed (faceCell h' i)) := by
  have hmono : StrictMono (Fin.castSucc ∘ F.embed) :=
    Fin.strictMono_castSucc.comp F.embed.strictMono
  have hscope (d : Fin I.amalgam.card) : (F.display hq hqα).toCellScheme.scope
      ((Fin.castSucc ∘ F.embed) d) = I.amalgam.toCellScheme.scope d :=
    (Scheme.appendFullCellScheme_scope_castSucc _ _ _).trans (F.scope_embed d)
  have hvis (z : Fin (F.display hq hqα).card)
      (hz : ((F.display hq hqα).toCellScheme.scope z : Set (Fin (m + 2))) ⊆ Set.range f) :
      z ∈ Set.range (Fin.castSucc ∘ F.embed) := by
    have hne : (F.display hq hqα).toCellScheme.scope z ≠ univ := fun he ↦ hf
      (eq_univ_of_forall fun x ↦ by
        obtain ⟨y, rfl⟩ : x ∈ Set.range f := hz (mem_coe.mpr (he.symm ▸ mem_univ x))
        exact mem_map_of_mem _ (mem_univ y))
    induction z using Fin.lastCases with
    | last => exact absurd (Scheme.appendFullCellScheme_scope_last _ _) hne
    | cast z =>
      rw [show (F.display hq hqα).toCellScheme.scope (Fin.castSucc z) =
        F.scheme.toCellScheme.scope z from Scheme.appendFullCellScheme_scope_castSucc _ _ _]
        at hne
      obtain ⟨d, rfl⟩ := F.mem_range_embed z hne
      exact ⟨d, rfl⟩
  exact Scheme.cellMap_eq_of_strictMono_of_mem_range (S := I.amalgam.toScheme)
    (T := (F.display hq hqα).toScheme) (φ := Fin.castSucc ∘ F.embed) f hmono hscope hvis rfl

end VaughtConjecture.CompletionBelowFullGrade

/-! ### The completion over the catalogue layer -/

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {g j : ℕ} {I : Seed.{u} α (g + 1 + j)} {L : Lvl I g}
  {A : CProf I → Prop}

local notation "𝒞" => predCat I (g + 1) A

/-- **The completion over the catalogue layer**: the completion below the full grade
(`ProfileTower.Lvl.Good.completion`) over the level at the grade `m = g + 1 + j`, the `j`-th
canonical level above the catalogue layer of a good level, when the catalogue layer is a good
level and `A` holds with the cutoff `⊥`. -/
noncomputable def lowCompletion (hL : L.Good) (hN : (L.catNext A).Good)
    (hA0 : ∀ W : Prof I, A (withCut W ⊥)) : CompletionBelowFullGrade I :=
  (hN.iter j le_rfl).completion
    (hN.hasBotExtension_iter (hL.hasBotExtension_catNext hA0) j le_rfl) (by omega)

variable (hL : L.Good) (hN : (L.catNext A).Good) (hA0 : ∀ W : Prof I, A (withCut W ⊥))

/-- The completed scheme over the catalogue layer is the top layer over the level at `m`. -/
theorem lowCompletion_scheme : (lowCompletion hL hN hA0).scheme = ((L.catNext A).iter j).top :=
  rfl

variable (A j) in
/-- The cells of the catalogue layer among those of the completed scheme. -/
noncomputable def lowCellMap (L : Lvl I g) :
    Fin (L.catS 𝒞).card → Fin ((L.catNext A).iter j).top.card :=
  Fin.castAdd _ ∘ (L.catNext A).iterEmb j

/-- **The catalogue layer is a grade prefix of the completed scheme** at the grade `g + 1`. -/
theorem isGradePrefix_lowCompletion :
    Scheme.IsGradePrefix (L.catS 𝒞) (lowCompletion hL hN hA0).scheme (lowCellMap j A L) (g + 1) :=
  (Scheme.IsGradePrefix.castAdd (S := ((L.catNext A).iter j).S) (k := g + 1 + j + 1)
    (M := (((L.catNext A).iter j).S.catalogue (g + 1 + j + 1)).card)
    (r := fun i ↦ ((L.catNext A).iter j).S.fieldRow (g + 1 + j + 1)
      (((L.catNext A).iter j).S.catalogueEntry (g + 1 + j + 1) i))
    (h := ((L.catNext A).iter j).not_le) (by omega)).comp ((L.catNext A).isGradePrefix_iter j)

/-- The old cells of the completed scheme are the old cells of the catalogue layer. -/
theorem lowCompletion_embed (d : Fin I.amalgam.card) :
    (lowCompletion hL hN hA0).embed d = lowCellMap j A L (Fin.castAdd _ (L.embed d)) :=
  congrArg (Fin.castAdd _) ((L.catNext A).iter_embed j d)

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.SourceGapContext
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactReceiving
-- import VaughtConjecture.Extension.Apex

/-!
# Source-gap contexts: residual acquisition, and separated top supports

Roadmap, Layer 3 ((R2) of the table of 3.4: exact residual receiving, reduced in
`VaughtConjecture.Continuation.ExactReceiving` to residual acquisition and cutoff determination
for a predicate on acquired contexts) and Layer 4 (the residual comparison); semantic contract,
item 8.

**Source-gap contexts.**  Let `t'` be a stage type on `k` points and `h : Fin n ↪ Fin k` the
embedding of a root.  `t'` is a **source-gap context of grade `K` along `h`**
(`StageType.IsSourceGapContext`) when there are a point `l` outside the range of `h` (the **lost
point**), a cell `o` (the **owner**) and a cell `r` (the **lost top**) with:

* the top grade of `t'` (`StageType.topGrade`, the largest grade of a cell labelled `⊤`) is `K`;
* the owner has full scope, grade `K`, and label `⊤`;
* the lost top has label `⊤`, and its scope contains `l`;
* (**strict source gaps**) the row of the owner at the lost top, replaced at `K`
  (`Label.visibilityReplace K K`), lies strictly below the row of the owner at the owner, and at
  every cell labelled `⊤` whose scope avoids `l` (the **retained** top cells).

Rows are read through `Scheme.rowAt` (the row of a cell at a cell below it, `⊥` elsewhere); every
top cell lies below the owner, since its grade is at most the top grade.  The cells visible through
`h` avoid `l`, so the top cells of the root are retained.  This predicate is defined in this
repository.  The owner and the lost top form a private gap in the sense of the LOW construction
of 3.3 (`roadmap/README.md`: a cell `c` of grade `K` and a cell `r` below it with
`visibilityReplace K K (E_c r) < E_c c`, the row above the replaced value at the root tops), with
the lost point, the full scope of the owner, and the gap at every retained top cell made
explicit.

**Residual acquisition** (compiled in this repository,
`Realization.residualAcquisition_isSourceGapContext`), with no hypothesis beyond those of
`Realization.ResidualAcquisition` (a model at a limit stage, no cover that is a globally rigid
core, top-grade supremum `K`); the acquired context is on `k + 1` points with the lost point last
and the root along the initial segment (`Realization.exists_covers_isSourceGapContextAt`):

* `K > 0`, since at top-grade supremum `0` the empty tuple is a globally rigid core
  (`Realization.IsModel.isGloballyRigidCore_empty_iff`);
* the **tail** is an occurrence `x₀` above which (in the inclusion order of supports) every
  occurrence has top grade `K` (`Realization.exists_forall_le_topGrade_eq`); covering gives an
  occurrence `z` above it containing the cover, hence a top cell of grade `K` in its type
  (`StageType.exists_grade_eq_topGrade`);
* `z` is not a globally rigid core: some cover `x` of a stage type `Q` along `e₀` has an admissible
  top support `H` (`StageType.IsAdmissibleTopSupport`) containing the top cells visible through
  `e₀` and missing a top cell; `Q` has top grade `K` (the tail again);
* **first loss** (`StageType.exists_firstLoss`, stage types only): a closed face `B` above the
  range of `e₀` of largest size on which `H` contains every top cell, and a point `p` with
  `insert p B` closed (accessibility of plans, `Geometry.IsPlan.exists_insert_mem`); some top cell
  `r ∉ H` has scope in `insert p B` containing `p`;
* **the owner** (`StageType.exists_owner`): the top cell of grade `K` visible through `e₀` is in
  `H`, and completeness of `Q` with availability of the lawful section witnessing `H` gives a cell
  of `H` with graded index `(insert p B, K)`;
* **the gaps**: in the lawful section `τ` witnessing `H` (`τ = ⊤` exactly on `H`,
  `StageType.IsAdmissibleTopSupport.exists_isLawful`), the witness of locality at the owner has
  suppressor `⊤` up to grade `K` and shifter sending the row at a cell of `H` to `⊤` and the row
  at `r` to `τ r ≠ ⊤`; monotonicity and the commutation of the shifter with visibility replacement
  give `visibilityReplace K K (row o r) < row o a`
  (`CellScheme.Rows.IsLawful.visibilityReplace_row_lt`); restricted to the face on
  `insert p B`, enumerated with `p` last, these are the gaps.

The last four steps concern stage types only and use no model
(`StageType.exists_isSourceGapContextAt_comap`).

**The coatom off the lost point is closed.**  In the acquired context the lost point is the last
point `p` and the first coatom (the complement of `p`) is the face `B` of first loss, which is
closed.  A **source-gap context with the coatom off the lost point closed**
(`StageType.IsSourceGapContextOff`) is a source-gap context at a lost point `l` whose complement
`univ.erase l` is a closed face; its residual acquisition is compiled
(`Realization.residualAcquisition_isSourceGapContextOff`).  A **source-gap context with the lost
point last** (`StageType.IsSourceGapContextLast`) is a source-gap context whose lost point is the
last point; it is the form at which the coatom form of determination is asked in
`VaughtConjecture.MainTheorem.SourceGapLastRoute`.  Both imply `StageType.IsSourceGapContext`
(`StageType.IsSourceGapContextOff.isSourceGapContext`,
`StageType.IsSourceGapContextLast.isSourceGapContext`).  A source-gap context of grade `K` has top
grade `K` (`StageType.IsSourceGapContext.topGrade_eq`), so every face of one, the first coatom in
particular, has top grade at most `K`
(`StageType.IsSourceGapContext.topGrade_le_of_restrictFace`).

**Determination is open.**  Cutoff determination for source-gap contexts
(`Realization.CutoffDetermination`) is not attempted here.  With it and (R1) for every model at
every limit stage, (R2) follows
(`Realization.residualReceiving_of_cutoffDetermination_isSourceGapContext`, compiled in this
repository, with determination a hypothesis).  Nothing here proves (R2).

**Non-vacuity: legal source-gap types exist.**  If no legal stage type were a source-gap context,
(R2) would hold outright: the compiled acquisition leaves no model at a limit stage with no cover
that is a globally rigid core and with natural top-grade supremum
(`Realization.residualReceiving_of_forall_not_isSourceGapContext`, a valid conditional theorem).
Its hypothesis is false: a legal source-gap stage type exists at every stage
(`GatedExtensionCounterexample.isSourceGapContext_P`,
`Realization.not_forall_not_isSourceGapContext`, in
`VaughtConjecture.Continuation.SourceGapContextInstance`), so the vacuity argument for (R2) is
ruled out.  That is existence of a finite stage type; that such a type occurs as the type of a
cover in a residual model is not proved here, and (R2) and determination stay open.  No stage type
built with `StageType.addApex` is a source-gap context
(`StageType.not_isSourceGapContext_addApex`): the owner must be the apex, whose row is the coded
copy of the labels and reads every top cell at the code of `⊤`, so the gap at the owner fails
(`Label.le_visibilityReplace`).

**Separated top supports.**  An admissible top support is defined through a lawful section (a
legal relabelling that is `⊤` exactly on the support).  A **separated top support**
(`StageType.IsSeparatedTopSupport`) is stated through the rows instead: it consists of top cells,
is available within itself (a cell of the support has a cell of the support at every graded index
with larger scope and the same grade), and is source-separated (below every cell `o` of the
support, the row at a top cell outside it, replaced at the grade of `o`, lies strictly below the
row at every cell of the support).  Every admissible top support is separated
(`StageType.IsAdmissibleTopSupport.isSeparatedTopSupport`, compiled in this repository).  So
rigidity of a core for separated supports gives rigidity
(`StageType.IsSeparatedRigidCoreIn.isRigidCoreIn`),
a globally rigid core for separated supports is a globally rigid core
(`Realization.IsGloballySeparatedRigidCore.isGloballyRigidCore`), and the residual hypothesis
stated with admissible supports gives it stated with separated ones
(`Realization.not_exists_isGloballySeparatedRigidCore`).  This is the direction a first-loss
argument on separated supports uses.  The converse, that a separated support is admissible (the
uniform lowering off the support is lawful), is not formalized here.

**The compiled determination counterexamples are excluded.**  Determination fails for the
predicate that is always true over a top-free root along the identity
(`StageType.not_isDeterminedWithin_receivingFamily_of_isTopFree`,
`StageType.not_isDeterminedWithin_saturationFamily_of_isTopFree`), at the empty root of the apex
point `ExactReceivingExamples.apexPoint`.  A source-gap context is not top-free (its owner is
labelled `⊤`, `StageType.not_isSourceGapContext_of_isTopFree`) and its root map is not surjective
(`StageType.not_isSourceGapContext_of_surjective`), so neither the general obstruction nor the apex
instance is a source-gap context (`VaughtConjecture.Continuation.SourceGapContextExamples`).  This
says nothing about determination for source-gap contexts.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Finset Label

/-! ### A lost top read below a surviving owner -/

namespace CellScheme.Rows.IsLawful

variable {ι β : Type*} {D : CellScheme ι β} {R : D.Rows} {τ : ι → Label.{u}}

/-- **A lost top is read strictly below a surviving top**: in a lawful section `τ` with `τ o = ⊤`,
if a cell `r` below `o` has `τ r ≠ ⊤` and a cell `a` below `o` has `τ a = ⊤`, then the row of `o`
at `r`, replaced at the grade of `o`, lies strictly below the row of `o` at `a`.  The witness of
locality at `o` has suppressor `⊤` up to the grade of `o`, sends the row at `a` to `⊤` and the row
at `r` to `τ r`; its shifter is monotone and commutes with visibility replacement there. -/
theorem visibilityReplace_row_lt (hτ : R.IsLawful τ) {o : ι} (ho : τ o = ⊤)
    {r a : D.below (D.gradedIndex o)} (hr : τ r ≠ ⊤) (ha : τ a = ⊤) :
    visibilityReplace (D.grade o) (D.grade o) (R.row o r) < R.row o a := by
  obtain ⟨g, σ, hw, heq⟩ := hτ.locality o
  -- below `o`, the target of locality is `τ` itself, since `τ o = ⊤`
  have hq (d : D.below (D.gradedIndex o)) : τ d = min (σ (R.row o d)) (g (D.grade d)) := by
    have := heq d
    simp only [ho, min_top_right] at this
    exact this
  have hgo : g (D.grade o) = ⊤ :=
    (min_eq_top.mp ((hq ⟨o, D.mem_below_gradedIndex o⟩).symm.trans ho)).2
  have hσa : σ (R.row o a) = ⊤ := (min_eq_top.mp ((hq a).symm.trans ha)).1
  have hgr : g (D.grade r) = ⊤ := top_le_iff.mp (hgo.symm.le.trans (hw.antitone r.2.2))
  have hσr : σ (R.row o r) = τ r := by rw [hq r, hgr, min_top_right]
  have hcomm := hw.visibilityReplace_comm (R.row o r) (D.grade o) (by rw [hgo]; exact le_top)
    (D.grade o) le_rfl
  refine lt_of_not_ge fun hle ↦ hr ?_
  have h := hw.monotone hle
  rwa [hσa, hcomm, hσr, top_le_iff, visibilityReplace_eq_top_iff] at h

end CellScheme.Rows.IsLawful

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {τ : Fin S.card → Label.{u}}

/-- **A lost top is read strictly below a surviving top**, through `rowAt`: the form of
`CellScheme.Rows.IsLawful.visibilityReplace_row_lt` for cells of a scheme on `n` points. -/
theorem visibilityReplace_rowAt_lt (hτ : S.rows.IsLawful τ) {o r a : Fin S.card} (ho : τ o = ⊤)
    (hr : τ r ≠ ⊤) (ha : τ a = ⊤)
    (hrb : r ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex o))
    (hab : a ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex o)) :
    visibilityReplace (S.toCellScheme.grade o) (S.toCellScheme.grade o) (S.rowAt o r) <
      S.rowAt o a := by
  rw [rowAt_of_mem hrb, rowAt_of_mem hab]
  exact hτ.visibilityReplace_row_lt (r := ⟨r, hrb⟩) (a := ⟨a, hab⟩) ho hr ha

end Scheme

/-! ### Separated top supports -/

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ} {t : StageType.{u} α n}

/-- An admissible top support is the top set of a lawful section of the rows of `t`. -/
theorem IsAdmissibleTopSupport.exists_isLawful {H : Set (Fin t.card)}
    (h : t.IsAdmissibleTopSupport H) :
    ∃ τ : Fin t.card → Label.{u}, t.rows.IsLawful τ ∧ ∀ d, τ d = ⊤ ↔ d ∈ H := by
  obtain ⟨t', _, hs, h'⟩ := h
  obtain ⟨S, p, _, _, hp, _⟩ := t'
  -- the scheme of the witness is the scheme of `t`
  change S = t.toScheme at hs
  subst hs
  exact ⟨p, hp, fun d ↦ (h' d d rfl).2.1⟩

variable (t) in
/-- A set `H` of cells of `t` is a **separated top support** when it consists of top cells and:

* (availability) a cell of `H` has a cell of `H` at every graded index with a larger scope and the
  same grade;
* (source separation) below every cell `o` of `H`, the row of `o` at every top cell `r` not in
  `H`, replaced at the grade of `o` (`Label.visibilityReplace`), lies strictly below the row of
  `o` at every cell `a` of `H` (the cell `o` itself included).

It is a necessary condition for admissibility (`IsAdmissibleTopSupport.isSeparatedTopSupport`),
stated through the rows, with no lawful section quantified.  The acquisition below works with
admissible supports directly; this form and its rigid cores are kept to record the direction of
the comparison between the two forms of top support. -/
structure IsSeparatedTopSupport (H : Set (Fin t.card)) : Prop where
  /-- The support consists of top cells. -/
  subset : H ⊆ {d | t.label d = ⊤}
  /-- Availability within the support. -/
  available (d : Fin t.card) : d ∈ H → ∀ w : Fin t.card,
    t.toCellScheme.scope d ⊆ t.toCellScheme.scope w →
      t.toCellScheme.grade d = t.toCellScheme.grade w →
        ∃ u, t.toCellScheme.gradedIndex u = t.toCellScheme.gradedIndex w ∧ u ∈ H
  /-- Source separation below every cell of the support. -/
  separated (o : Fin t.card) : o ∈ H →
    ∀ a r : t.toCellScheme.below (t.toCellScheme.gradedIndex o), a.1 ∈ H → t.label r = ⊤ →
      r.1 ∉ H → visibilityReplace (t.toCellScheme.grade o) (t.toCellScheme.grade o)
        (t.rows.row o r) < t.rows.row o a

/-- **An admissible top support is separated**: availability is that of the witnessing lawful
section, and source separation is `CellScheme.Rows.IsLawful.visibilityReplace_row_lt` at its
locality. -/
theorem IsAdmissibleTopSupport.isSeparatedTopSupport {H : Set (Fin t.card)}
    (h : t.IsAdmissibleTopSupport H) : t.IsSeparatedTopSupport H := by
  obtain ⟨τ, hτ, hτH⟩ := h.exists_isLawful
  refine ⟨h.subset, fun d hd w hsc hg ↦ ?_, fun o ho a r ha _ hr ↦ ?_⟩
  · obtain ⟨u, hu, hle⟩ := hτ.availability d w hsc hg
    exact ⟨u, hu, (hτH u).mp (top_le_iff.mp (((hτH d).mpr hd).symm.le.trans hle))⟩
  · exact hτ.visibilityReplace_row_lt ((hτH o).mpr ho) (mt (hτH r).mp hr) ((hτH a).mpr ha)

variable (t) in
/-- The core along `e` is **rigid for separated supports** in `t` when every separated top support
containing the top cells visible through `e` contains every top cell. -/
def IsSeparatedRigidCoreIn (e : Fin k ↪ Fin n) : Prop :=
  ∀ H : Set (Fin t.card), t.IsSeparatedTopSupport H →
    (∀ d ∈ t.visibleCells e, t.label d = ⊤ → d ∈ H) → ∀ d, t.label d = ⊤ → d ∈ H

/-- **Rigidity for separated supports gives rigidity**: every admissible top support is separated
(`IsAdmissibleTopSupport.isSeparatedTopSupport`). -/
theorem IsSeparatedRigidCoreIn.isRigidCoreIn {e : Fin k ↪ Fin n} (h : t.IsSeparatedRigidCoreIn e) :
    t.IsRigidCoreIn e :=
  fun H hH hcore ↦ h H hH.isSeparatedTopSupport hcore

end StageType

namespace Realization

variable {α : Ordinal.{u}} {M : Type w} {R : Realization.{u, w} α M} {k : ℕ}

variable (R) in
/-- A tuple `c` is a **globally rigid core for separated supports** of `R` when, for every cover
`x` of a stage type `t` in `R` and every face embedding `e` with `x ∘ e = c`, the core along `e`
is rigid for separated supports in `t`. -/
def IsGloballySeparatedRigidCore (c : Fin k → M) : Prop :=
  ∀ ⦃m : ℕ⦄ (t : StageType.{u} α m) (x : Fin m → M) (e : Fin k ↪ Fin m), R.Covers t x →
    x ∘ e = c → t.IsSeparatedRigidCoreIn e

/-- A globally rigid core for separated supports is a globally rigid core. -/
theorem IsGloballySeparatedRigidCore.isGloballyRigidCore {c : Fin k → M}
    (h : R.IsGloballySeparatedRigidCore c) : R.IsGloballyRigidCore c :=
  fun _ t x e hx hxe ↦ (h t x e hx hxe).isRigidCoreIn

/-- **No globally rigid core, hence none for separated supports**: the residual hypothesis of
(R2), stated with admissible top supports, gives the same hypothesis stated with separated
ones. -/
theorem not_exists_isGloballySeparatedRigidCore
    (h : ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c) :
    ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballySeparatedRigidCore c :=
  fun ⟨k, p, c, hc, hcore⟩ ↦ h ⟨k, p, c, hc, hcore.isGloballyRigidCore⟩

end Realization

/-! ### Source-gap contexts -/

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ}

/-- The source-gap clauses of `t'` along `h` at the lost point `l`, the owner `o`, and the lost
top `r` (see `IsSourceGapContext`). -/
structure IsSourceGapContextAt (K : ℕ) (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (l : Fin k)
    (o r : Fin t'.card) : Prop where
  /-- The lost point is not a point of the root. -/
  notMem_range : l ∉ Set.range h
  /-- The top grade of the context is `K`. -/
  topGrade_eq : t'.topGrade = K
  /-- The owner has full scope. -/
  scope_owner : t'.toCellScheme.scope o = univ
  /-- The owner has grade `K`. -/
  grade_owner : t'.toCellScheme.grade o = K
  /-- The owner is labelled `⊤`. -/
  label_owner : t'.label o = ⊤
  /-- The lost top is labelled `⊤`. -/
  label_lost : t'.label r = ⊤
  /-- The lost top contains the lost point. -/
  mem_scope_lost : l ∈ t'.toCellScheme.scope r
  /-- The strict source gap at the owner. -/
  gap_owner : visibilityReplace K K (t'.rowAt o r) < t'.rowAt o o
  /-- The strict source gap at every top cell avoiding the lost point. -/
  gap_retained (a : Fin t'.card) : t'.label a = ⊤ → l ∉ t'.toCellScheme.scope a →
    visibilityReplace K K (t'.rowAt o r) < t'.rowAt o a

/-- A **source-gap context** of grade `K`: a stage type `t'` on `k` points with an embedding `h` of
a root, a **lost point** `l` outside the root, an **owner** `o`, and a **lost top** `r`, such that
the top grade of `t'` is `K`; the owner has full scope and grade `K` and is labelled `⊤`; the lost
top is labelled `⊤` and its scope contains `l`; and the row of the owner at the lost top, replaced
at `K` (`Label.visibilityReplace K K`), lies strictly below the row of the owner at the owner and
at every top cell whose scope avoids `l` (the **strict source gaps**).  The rows are read through
`Scheme.rowAt`.  The cells of `t'` visible through `h` avoid `l`, so the gaps hold at the top
cells of the root.  Defined in this repository; residual acquisition is compiled
(`Realization.residualAcquisition_isSourceGapContext`), with the lost point the last of `k + 1`
points; determination is open. -/
def IsSourceGapContext (K : ℕ) (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) : Prop :=
  ∃ (l : Fin k) (o r : Fin t'.card), t'.IsSourceGapContextAt K h l o r

namespace IsSourceGapContextAt

variable {K : ℕ} {t' : StageType.{u} α k} {h : Fin n ↪ Fin k} {l : Fin k} {o r : Fin t'.card}

/-- A source-gap context is not top-free: its owner is labelled `⊤`. -/
theorem not_isTopFree (hs : t'.IsSourceGapContextAt K h l o r) : ¬ t'.IsTopFree :=
  fun ht ↦ ht o hs.label_owner

/-- The root of a source-gap context misses a point: the lost point. -/
theorem not_surjective (hs : t'.IsSourceGapContextAt K h l o r) : ¬ Function.Surjective h :=
  fun hh ↦ hs.notMem_range (hh l)

end IsSourceGapContextAt

/-- **A top-free type is not a source-gap context.** -/
theorem not_isSourceGapContext_of_isTopFree {K : ℕ} {t' : StageType.{u} α k}
    (ht : t'.IsTopFree) (h : Fin n ↪ Fin k) : ¬ t'.IsSourceGapContext K h :=
  fun ⟨_, _, _, hs⟩ ↦ hs.not_isTopFree ht

/-- **No source-gap context along a surjective root**, the identity in particular. -/
theorem not_isSourceGapContext_of_surjective {K : ℕ} {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} (hh : Function.Surjective h) : ¬ t'.IsSourceGapContext K h :=
  fun ⟨_, _, _, hs⟩ ↦ hs.not_surjective hh

/-- A **source-gap context with the coatom off the lost point closed**: a source-gap context of
grade `K` along `h` at a lost point `l` (`IsSourceGapContextAt`) such that the complement
`univ.erase l` of the lost point is a closed face of `t'`; equivalently, the lost point is an
extreme point of the plan of `t'` (`StageType.erase_mem_faces_iff_mem_extremes`, by
`Geometry.mem_extremes`).  Residual acquisition is compiled
(`Realization.residualAcquisition_isSourceGapContextOff`); cutoff determination follows from the
compiled bounded coatom form with the lost point last
(`Realization.BoundedCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff` applied
to `Realization.boundedCoatomCutoffDetermination_sourceGapLast`, in
`VaughtConjecture.MainTheorem.LowPaddedRoute`). -/
def IsSourceGapContextOff (K : ℕ) (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) : Prop :=
  ∃ (l : Fin k) (o r : Fin t'.card), t'.IsSourceGapContextAt K h l o r ∧
    univ.erase l ∈ t'.toCellScheme.faces

/-- **The coatom off a point is closed exactly when the point is extreme**: `univ.erase l` is a
closed face of `t'` if and only if `l` is an extreme point of the plan of `t'` (`Geometry.extremes`,
`StageType.isPlan`). -/
theorem erase_mem_faces_iff_mem_extremes {t' : StageType.{u} α k} {l : Fin k} :
    univ.erase l ∈ t'.toCellScheme.faces ↔ l ∈ Geometry.extremes t'.toCellScheme.faces univ := by
  simp [Geometry.mem_extremes]

/-- A **source-gap context with the lost point last**: a source-gap context of grade `K` along `h`
at a lost point `l` (`IsSourceGapContextAt`) that is the last of the `k` points. -/
def IsSourceGapContextLast (K : ℕ) (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) : Prop :=
  ∃ (l : Fin k) (o r : Fin t'.card), (l : ℕ) + 1 = k ∧ t'.IsSourceGapContextAt K h l o r

/-- A source-gap context with the coatom off the lost point closed is a source-gap context. -/
theorem IsSourceGapContextOff.isSourceGapContext {K : ℕ} {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} (hs : t'.IsSourceGapContextOff K h) : t'.IsSourceGapContext K h :=
  let ⟨l, o, r, hs, _⟩ := hs
  ⟨l, o, r, hs⟩

/-- A source-gap context with the lost point last is a source-gap context. -/
theorem IsSourceGapContextLast.isSourceGapContext {K : ℕ} {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} (hs : t'.IsSourceGapContextLast K h) : t'.IsSourceGapContext K h :=
  let ⟨l, o, r, _, hs⟩ := hs
  ⟨l, o, r, hs⟩

/-- A source-gap context of grade `K` has top grade `K`. -/
theorem IsSourceGapContext.topGrade_eq {K : ℕ} {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    (hs : t'.IsSourceGapContext K h) : t'.topGrade = K :=
  let ⟨_, _, _, hs⟩ := hs
  hs.topGrade_eq

/-- A source-gap context of grade `K` with the lost point last has top grade `K`. -/
theorem IsSourceGapContextLast.topGrade_eq {K : ℕ} {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} (hs : t'.IsSourceGapContextLast K h) : t'.topGrade = K :=
  hs.isSourceGapContext.topGrade_eq

/-- **The faces of a source-gap context of grade `K` have top grade at most `K`**, the first
coatom in particular. -/
theorem IsSourceGapContext.topGrade_le_of_restrictFace {K : ℕ} {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} (hs : t'.IsSourceGapContext K h) {f : Fin m ↪ Fin k}
    {p : StageType.{u} α m} (hp : restrictFace f t' = some p) : p.topGrade ≤ K :=
  (StageType.topGrade_le_of_restrictFace hp).trans hs.topGrade_eq.le

/-! ### First loss -/

/-- A top grade that is positive is the grade of a top cell. -/
theorem exists_grade_eq_topGrade {t : StageType.{u} α n} (h : 0 < t.topGrade) :
    ∃ d, t.label d = ⊤ ∧ t.toCellScheme.grade d = t.topGrade := by
  unfold topGrade at h ⊢
  set s := ({d | t.label d = ⊤} : Finset (Fin t.card)) with hs
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he, sup_empty] at h
    exact absurd h (lt_irrefl 0)
  · obtain ⟨d, hd, hd'⟩ := exists_mem_eq_sup s hne t.toCellScheme.grade
    exact ⟨d, by simpa [hs] using hd, hd'.symm⟩

/-- **First loss.**  Let `H` contain every top cell of `Q` whose scope lies in a closed face `G`,
and miss some top cell.  Then there are a closed face `B ⊇ G` on which `H` contains every top cell
and a point `p ∉ B` with `insert p B` closed, such that some top cell `r` not in `H` has scope in
`insert p B` and containing `p`.  `B` is a closed face of largest size above `G` on which `H` is
full, and `p` extends it by accessibility of plans (`Geometry.IsPlan.exists_insert_mem`). -/
theorem exists_firstLoss {Q : StageType.{u} α m} {H : Set (Fin Q.card)} {G : Finset (Fin m)}
    (hG : G ∈ Q.toCellScheme.faces)
    (hfull : ∀ d, Q.toCellScheme.scope d ⊆ G → Q.label d = ⊤ → d ∈ H)
    (hloss : ∃ d, Q.label d = ⊤ ∧ d ∉ H) :
    ∃ (B : Finset (Fin m)) (p : Fin m), B ∈ Q.toCellScheme.faces ∧ G ⊆ B ∧ p ∉ B ∧
      insert p B ∈ Q.toCellScheme.faces ∧
      (∀ d, Q.toCellScheme.scope d ⊆ B → Q.label d = ⊤ → d ∈ H) ∧
      ∃ r, Q.label r = ⊤ ∧ r ∉ H ∧ Q.toCellScheme.scope r ⊆ insert p B ∧
        p ∈ Q.toCellScheme.scope r := by
  classical
  obtain ⟨B, hB, hmax⟩ := exists_max_image
    {B ∈ Q.toCellScheme.faces | G ⊆ B ∧
      ∀ d, Q.toCellScheme.scope d ⊆ B → Q.label d = ⊤ → d ∈ H} card
    ⟨G, mem_filter.mpr ⟨hG, Subset.rfl, hfull⟩⟩
  obtain ⟨hBf, hGB, hBfull⟩ := mem_filter.mp hB
  have hne : B ≠ univ := by
    rintro rfl
    obtain ⟨d, hd, hdH⟩ := hloss
    exact hdH (hBfull d (subset_univ _) hd)
  obtain ⟨p, hp, hpB⟩ := Q.isPlan.exists_insert_mem hBf hne
  have hnot : ¬ ∀ d, Q.toCellScheme.scope d ⊆ insert p B → Q.label d = ⊤ → d ∈ H := by
    intro hfull'
    have := hmax _ (mem_filter.mpr ⟨hpB, hGB.trans (subset_insert _ _), hfull'⟩)
    rw [card_insert_of_notMem hp] at this
    omega
  push Not at hnot
  obtain ⟨r, hrs, hr, hrH⟩ := hnot
  refine ⟨B, p, hBf, hGB, hp, hpB, hBfull, r, hr, hrH, hrs, ?_⟩
  by_contra hpr
  exact hrH (hBfull r ((subset_insert_iff_of_notMem hpr).mp hrs) hr)

/-- **An owner by availability**: in a legal `Q` with a lawful section `τ`, a cell `s` with
`τ s = ⊤` and scope inside a closed face `F` gives a cell `o` of graded index `(F, grade s)` with
`τ o = ⊤` (completeness, then availability of `τ`). -/
theorem exists_owner {Q : StageType.{u} α m} (hQ : Q.IsLegal) {τ : Fin Q.card → Label.{u}}
    (hτ : Q.rows.IsLawful τ) {F : Finset (Fin m)} (hF : F ∈ Q.toCellScheme.faces)
    {s : Fin Q.card} (hs : τ s = ⊤) (hsF : Q.toCellScheme.scope s ⊆ F) :
    ∃ o, Q.toCellScheme.gradedIndex o = (F, Q.toCellScheme.grade s) ∧ τ o = ⊤ := by
  have hwf := Q.isWellFormed.isWellFormed
  obtain ⟨w, hw⟩ := hQ.isComplete (F, Q.toCellScheme.grade s)
    ⟨hF, hwf.grade_pos s, (hwf.grade_le_card s).trans (card_le_card hsF)⟩
  have hwF : Q.toCellScheme.scope w = F := congrArg Prod.fst hw
  obtain ⟨u, hu, hle⟩ := hτ.availability s w (hwF ▸ hsF) (congrArg Prod.snd hw).symm
  exact ⟨u, hu.trans hw, top_le_iff.mp (hs.symm.le.trans hle)⟩

/-- A tuple whose values are among the values of `φ` factors through `φ` along an embedding. -/
private theorem exists_embedding_comp_eq {β : Type*} {c : Fin n → β} (hc : Function.Injective c)
    {φ : Fin k → β} (h : ∀ i, ∃ j, φ j = c i) : ∃ e : Fin n ↪ Fin k, φ ∘ e = c := by
  choose j hj using h
  exact ⟨⟨j, fun a b hab ↦ hc (by rw [← hj a, ← hj b, hab])⟩, funext hj⟩

/-- **A source-gap context from a proper admissible top support** (stage types only, no model):
let `Q` be legal of top grade `K`, let `H` be an admissible top support of `Q` containing every top
cell with scope in a closed face `G` and missing some top cell, and let a top cell `s₀` of grade
`K` have scope in `G`.  Then every injective `g` with values in `G` factors as
`ι ∘ Fin.castSucc ∘ e` through an enumeration `ι` of a closed face, and the face of `Q` along `ι`
is a source-gap context of grade `K` along `e` followed by the initial segment, with the last
point lost; the image under `ι` of its first coatom, `univ.map (Fin.castSuccEmb.trans ι)`, is a
closed face of `Q`.

First loss (`exists_firstLoss`) gives a closed `B ⊇ G` and `p`; `ι` enumerates `insert p B` with
`p` last, so the first coatom is `B`; the owner is the cell of `H` of graded index
`(insert p B, K)` (`exists_owner`, from `s₀`); the gaps are
`CellScheme.Rows.IsLawful.visibilityReplace_row_lt` for the lawful section witnessing `H`,
restricted to the face. -/
theorem exists_isSourceGapContextAt_comap {Q : StageType.{u} α m} (hQ : Q.IsLegal) {K : ℕ}
    (hQK : Q.topGrade = K) {H : Set (Fin Q.card)} (hH : Q.IsAdmissibleTopSupport H)
    {G : Finset (Fin m)} (hG : G ∈ Q.toCellScheme.faces)
    (hfull : ∀ d, Q.toCellScheme.scope d ⊆ G → Q.label d = ⊤ → d ∈ H)
    (hloss : ∃ d, Q.label d = ⊤ ∧ d ∉ H) {s₀ : Fin Q.card} (hs₀ : Q.label s₀ = ⊤)
    (hs₀K : Q.toCellScheme.grade s₀ = K) (hs₀G : Q.toCellScheme.scope s₀ ⊆ G) {g : Fin n → Fin m}
    (hg : Function.Injective g) (hgG : ∀ i, g i ∈ G) :
    ∃ (k : ℕ) (ι : Fin (k + 1) ↪ Fin m) (hι : univ.map ι ∈ Q.toCellScheme.faces)
      (e : Fin n ↪ Fin k), (∀ i, ι (e i).castSucc = g i) ∧
        univ.map (Fin.castSuccEmb.trans ι) ∈ Q.toCellScheme.faces ∧
        ∃ o r,
          (Q.comap ι hι).IsSourceGapContextAt K (e.trans Fin.castSuccEmb) (Fin.last k) o r := by
  classical
  -- the lawful section witnessing `H`
  obtain ⟨τ, hτ, hτH⟩ := hH.exists_isLawful
  -- first loss and the owner
  obtain ⟨B, p, hBf, hGB, hpB, hF, hBfull, r, hr, hrH, hrF, hpr⟩ :=
    exists_firstLoss hG hfull hloss
  obtain ⟨o, ho, hoτ⟩ := exists_owner hQ hτ hF ((hτH s₀).mpr (hfull s₀ hs₀G hs₀))
    (hs₀G.trans (hGB.trans (subset_insert _ _)))
  rw [hs₀K] at ho
  -- the enumeration `ι` of `insert p B` with `p` last
  set k := #B
  let φ : Fin k → Fin m := fun i ↦ B.orderEmbOfFin rfl i
  have hφ : Function.Injective φ := (B.orderEmbOfFin rfl).injective
  have hφr : Set.range φ = B := by simp [φ]
  let ι : Fin (k + 1) ↪ Fin m :=
    ⟨Fin.snoc φ p, Fin.snoc_injective_of_injective hφ (by rw [hφr]; exact hpB)⟩
  have hιc (i : Fin k) : ι i.castSucc = φ i := Fin.snoc_castSucc (α := fun _ ↦ Fin m) _ _ _
  have hιl : ι (Fin.last k) = p := Fin.snoc_last (α := fun _ ↦ Fin m) _ _
  have hιF : univ.map ι = insert p B := by
    ext y
    simp only [mem_map, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => exact Or.inl hιl
      | cast i =>
        refine Or.inr ?_
        rw [hιc, ← mem_coe, ← hφr]
        exact Set.mem_range_self i
    · rintro (rfl | hy)
      · exact ⟨Fin.last k, hιl⟩
      · obtain ⟨i, rfl⟩ : y ∈ Set.range φ := hφr ▸ hy
        exact ⟨i.castSucc, hιc i⟩
  have hF' : univ.map ι ∈ Q.toCellScheme.faces := hιF ▸ hF
  set t' := Q.comap ι hF'
  have hι : restrictFace ι Q = some t' := restrictFace_of_mem _ _ hF'
  -- the root embedding `e`
  obtain ⟨e, he⟩ := exists_embedding_comp_eq hg (φ := φ) fun i ↦ by
    obtain ⟨j, hj⟩ : g i ∈ Set.range φ := hφr ▸ hGB (hgG i)
    exact ⟨j, hj⟩
  -- the first coatom of the face is `B`, closed
  have hBι : univ.map (Fin.castSuccEmb.trans ι) = B := by
    ext y
    simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply, Fin.coe_castSuccEmb]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hιc, ← mem_coe, ← hφr]
      exact Set.mem_range_self i
    · intro hy
      obtain ⟨i, rfl⟩ : y ∈ Set.range φ := hφr ▸ hy
      exact ⟨i, hιc i⟩
  refine ⟨k, ι, hF', e, fun i ↦ (hιc (e i)).trans (congrFun he i), hBι ▸ hBf, ?_⟩
  -- the cells of `t'`
  have hvis {d : Fin Q.card} (hd : Q.toCellScheme.scope d ⊆ insert p B) :
      ∃ d', faceCell hι d' = d :=
    Q.toScheme.exists_faceCell_eq _ (Scheme.mem_visibleCells.mpr fun y hy ↦ by
      obtain ⟨i, -, hi⟩ := mem_map.mp (hιF ▸ hd hy)
      exact ⟨i, hi⟩)
  have hoF : Q.toCellScheme.scope o = insert p B := congrArg Prod.fst ho
  have hoK : Q.toCellScheme.grade o = K := congrArg Prod.snd ho
  obtain ⟨o', rfl⟩ := hvis hoF.le
  obtain ⟨r', rfl⟩ := hvis hrF
  have hscope_o : t'.toCellScheme.scope o' = univ := by
    refine map_injective ι ?_
    rw [← scope_faceCell hι, hoF, hιF]
  have hgrade_o : t'.toCellScheme.grade o' = K := (grade_faceCell hι o').symm.trans hoK
  have hlabel_o : t'.label o' = ⊤ :=
    (label_faceCell hι o').symm.trans (hH.subset ((hτH _).mp hoτ))
  have htopK : t'.topGrade = K := le_antisymm (hQK ▸ topGrade_le_of_restrictFace hι)
    (hgrade_o ▸ grade_le_topGrade hlabel_o)
  -- every top cell of `t'` lies below the owner
  have hbelow {a : Fin t'.card} (ha : t'.label a = ⊤) :
      a ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex o') :=
    (CellScheme.gradedIndex_le_iff _).mpr
      ⟨(CellScheme.gradedIndex_fst _ ▸ hscope_o ▸ subset_univ _ :),
        (CellScheme.gradedIndex_snd _ ▸ hgrade_o ▸ htopK ▸ grade_le_topGrade ha :)⟩
  have hlabel_r : t'.label r' = ⊤ := (label_faceCell hι r').symm.trans hr
  -- the lawful section witnessing `H`, on the face
  have hτ' := isLawful_comp_faceCell hι hτ
  have hgap {a : Fin t'.card} (ha : t'.label a = ⊤) (haτ : τ (faceCell hι a) = ⊤) :
      visibilityReplace K K (t'.rowAt o' r') < t'.rowAt o' a := by
    have := Scheme.visibilityReplace_rowAt_lt hτ' hoτ (mt (hτH _).mp hrH) haτ (hbelow hlabel_r)
      (hbelow ha)
    rwa [hgrade_o] at this
  refine ⟨o', r', ⟨fun ⟨i, hi⟩ ↦ ?_, htopK, hscope_o, hgrade_o, hlabel_o, hlabel_r, ?_,
    hgap hlabel_o hoτ, fun a ha hla ↦ hgap ha ?_⟩⟩
  · -- the root avoids the last point
    exact (Fin.castSucc_lt_last (e i)).ne hi
  · -- the lost top contains the last point
    rw [scope_faceCell hι, mem_map] at hpr
    obtain ⟨y, hy, hyp⟩ := hpr
    obtain rfl : y = Fin.last k := ι.injective (hyp.trans hιl.symm)
    exact hy
  · -- a top cell avoiding the last point is visible in `B`, so in `H`
    refine (hτH _).mpr (hBfull _ ?_ ((label_faceCell hι a).trans ha))
    rw [scope_faceCell hι]
    intro y hy
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr fun h ↦ hla (h ▸ hy')
    rw [hιc, ← mem_coe, ← hφr]
    exact Set.mem_range_self i

/-! ### Types with an apex are not source-gap contexts -/

/-- **No type with an apex added is a source-gap context** (`addApex`), at any grade and along any
root.  The owner has grade at least the grade `n` of the apex (the top grade), so it is the apex
(`eq_of_grade_addApex`); the row of the apex is the coded copy of the labels (`apexRow`), which
reads every top cell, the apex included, at the code of `⊤`; so the gap at the owner would make a
label strictly larger than its own replacement at `K ≤ n`, against `le_visibilityReplace`. -/
theorem not_isSourceGapContext_addApex {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade)
    (hn : 0 < n) (K : ℕ) (h : Fin k ↪ Fin n) : ¬ (t.addApex ht hn).IsSourceGapContext K h := by
  rintro ⟨l, o, r, hs⟩
  have hgi : (t.addApex ht hn).toCellScheme.gradedIndex (Fin.last _) = (univ, n) :=
    Scheme.appendFullCellScheme_gradedIndex_last _ _
  have hlast : (t.addApex ht hn).toCellScheme.grade (Fin.last _) = n := congrArg Prod.snd hgi
  have hgo : (t.addApex ht hn).toCellScheme.grade o = n := by
    refine le_antisymm ((t.addApex ht hn).grade_le o) ?_
    have := grade_le_topGrade (addApex_label_last ht hn)
    rw [hlast, hs.topGrade_eq] at this
    rw [hs.grade_owner]
    exact this
  obtain rfl := eq_of_grade_addApex ht hn hgo
  have key (x : Fin (t.addApex ht hn).card) (hx : (t.addApex ht hn).label x = ⊤) :
      (t.addApex ht hn).rowAt (Fin.last _) x = apexRow ht (Fin.last _) := by
    have hb : x ∈ (t.addApex ht hn).toCellScheme.below
        ((t.addApex ht hn).toCellScheme.gradedIndex (Fin.last _)) := by
      rw [CellScheme.mem_below, hgi, CellScheme.gradedIndex_le_iff]
      exact ⟨subset_univ _, (t.addApex ht hn).grade_le x⟩
    rw [Scheme.rowAt_of_mem hb]
    -- the rows of `t.addApex` are those of `appendFullCell`
    change (t.toScheme.appendFullCell n (apexRow ht) ht.not_le).rows.row (Fin.last _) ⟨x, hb⟩ = _
    rw [Scheme.appendFullCell_row_last]
    -- the cells of `t.addApex` are the cells of `t` and the apex
    change Fin (t.card + 1) at x
    induction x using Fin.lastCases with
    | last => rfl
    | cast d =>
      rw [addApex_label_castSucc] at hx
      rw [apexRow_castSucc, hx, apexRow_last]
  have hgap := hs.gap_owner
  rw [key r hs.label_lost, key _ hs.label_owner] at hgap
  exact (le_visibilityReplace (by omega) _).not_gt hgap

end StageType

/-! ### Residual acquisition -/

namespace Realization

variable {α : Ordinal.{u}} {M : Type w} {R : Realization.{u, w} α M} {n : ℕ}

/-- **Residual acquisition of a source-gap context**, in the form with the lost point last: in a
model at a limit stage with no cover that is a globally rigid core and with top-grade supremum
`K`, every cover `c` of a stage type `t` extends to a cover `c'` of a stage type `t'` on `k + 1`
points along `e` followed by the initial segment, and `t'` is a source-gap context of grade `K`
along it with the last point lost, and the first coatom of `t'` (the complement of the lost point)
is a closed face.

The **tail** is an occurrence `x₀` above which (in the inclusion order of supports) every
occurrence has top grade `K` (`exists_forall_le_topGrade_eq`).  Covering gives an occurrence `z`
above `x₀` containing `c`, of top grade `K`, with a top cell of grade `K` (`K > 0`, since otherwise
the empty tuple is a globally rigid core).  As `z` is not a globally rigid core, a cover `x` of a
stage type `Q` along `e₀` has an admissible top support `H` containing the top cells visible
through `e₀` and missing a top cell, and `Q` has top grade `K` (it lies above the tail).  The rest
is `StageType.exists_isSourceGapContextAt_comap` with `G` the range of `e₀`. -/
theorem exists_covers_isSourceGapContextAt (hα : Order.IsSuccLimit α) (hR : R.IsModel)
    (hcore : ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c)
    {K : ℕ} (hK : R.topGradeSup = K) {t : StageType.{u} α n} {c : Fin n → M}
    (hc : R.Covers t c) :
    ∃ (k : ℕ) (t' : StageType.{u} α (k + 1)) (c' : Fin (k + 1) → M) (e : Fin n ↪ Fin k),
      R.Covers t' c' ∧ c' ∘ (e.trans Fin.castSuccEmb) = c ∧
        univ.map Fin.castSuccEmb ∈ t'.toCellScheme.faces ∧
        ∃ o r, t'.IsSourceGapContextAt K (e.trans Fin.castSuccEmb) (Fin.last k) o r := by
  classical
  -- the eventual top grade is positive: otherwise the empty tuple is a globally rigid core
  have hKpos : 0 < K := by
    refine Nat.pos_of_ne_zero fun hK0 ↦ hcore ?_
    obtain ⟨p, hp⟩ := hR.exists_covers_zero
    exact ⟨0, p, ![], hp, (hR.isGloballyRigidCore_empty_iff hα).mpr (by rw [hK, hK0]; rfl)⟩
  -- the tail, and an occurrence `z` above it containing the points of `c`
  obtain ⟨x₀, hx₀⟩ := exists_forall_le_topGrade_eq hR.isConsistent hR.isCovering hK
  obtain ⟨z, hz⟩ := hR.isCovering.exists_subset_support (univ.image c ∪ x₀.support)
  have hzK : z.type.topGrade = K := hx₀ z (subset_union_right.trans hz)
  -- `z` is not a globally rigid core
  have hnr : ¬ R.IsGloballyRigidCore z.tuple :=
    fun h ↦ hcore ⟨_, _, _, covers_of_eval _ z.eval_tuple, h⟩
  simp only [IsGloballyRigidCore, StageType.IsRigidCoreIn] at hnr
  push Not at hnr
  obtain ⟨m, Q, x, e₀, hx, hxe, H, hH, hcoreH, d₀, hd₀, hd₀H⟩ := hnr
  -- the occurrence of `x` lies above `z`, so `Q` has top grade `K`
  let y : R.Occurrence := ⟨m, ⟨x, hx.injective⟩, Q, hx.eval_eq⟩
  have hzy : z ≤ y := by
    intro a ha
    obtain ⟨j, rfl⟩ := (Occurrence.mem_support _).mp ha
    exact (Occurrence.mem_support _).mpr ⟨e₀ j, congrFun hxe j⟩
  have hQK : Q.topGrade = K := hx₀ y ((subset_union_right.trans hz).trans hzy)
  -- the face of `Q` along `e₀` is the type of `z`
  have hface : StageType.restrictFace e₀ Q = some z.type := by
    have he : e₀.trans ⟨x, hx.injective⟩ = z.tuple := Function.Embedding.ext fun j ↦ congrFun hxe j
    rw [← hR.isConsistent _ Q e₀ hx.eval_eq, he, z.eval_tuple]
  have hG : univ.map e₀ ∈ Q.toCellScheme.faces := ((StageType.restrictFace_eq_some_iff _ _).mp
    hface).1
  have hfull (d : Fin Q.card) (hd : Q.toCellScheme.scope d ⊆ univ.map e₀) (hdt : Q.label d = ⊤) :
      d ∈ H :=
    hcoreH d (mem_filter.mpr ⟨mem_univ _, hd⟩) hdt
  -- a top cell `s` of grade `K` of the type of `z`, visible through `e₀` in `Q`
  obtain ⟨s, hs, hsK⟩ := StageType.exists_grade_eq_topGrade (t := z.type) (hzK ▸ hKpos)
  have hsG : Q.toCellScheme.scope (StageType.faceCell hface s) ⊆ univ.map e₀ := by
    rw [StageType.scope_faceCell]
    exact map_subset_map.mpr (subset_univ _)
  -- the positions `g` of `c` in `x`, inside the range of `e₀`
  have hpos (i : Fin n) : ∃ j₀, x (e₀ j₀) = c i := by
    obtain ⟨j₀, hj₀⟩ := (Occurrence.mem_support _).mp
      (hz (mem_union_left _ (mem_image_of_mem c (mem_univ i))))
    exact ⟨j₀, (congrFun hxe j₀).trans hj₀⟩
  obtain ⟨g, hg⟩ := StageType.exists_embedding_comp_eq hc.injective (φ := x) fun i ↦
    let ⟨j₀, hj₀⟩ := hpos i
    ⟨e₀ j₀, hj₀⟩
  have hgG (i : Fin n) : g i ∈ univ.map e₀ := by
    obtain ⟨j₀, hj₀⟩ := hpos i
    exact mem_map.mpr ⟨j₀, mem_univ _, hx.injective (hj₀.trans (congrFun hg i).symm)⟩
  obtain ⟨k, ι, hι, e, he, hcf, o, r, hsg⟩ := StageType.exists_isSourceGapContextAt_comap
    (hR.isLegal _ _ hx.eval_eq) hQK hH hG hfull ⟨d₀, hd₀, hd₀H⟩
    ((StageType.label_faceCell hface s).trans hs)
    ((StageType.grade_faceCell hface s).trans (hsK.trans hzK)) hsG g.injective hgG
  refine ⟨k, Q.comap ι hι, x ∘ ι, e, ⟨hx.injective.comp ι.injective, ?_⟩, ?_,
    (StageType.map_univ_mem_comap_faces_iff Q ι Fin.castSuccEmb hι).mpr hcf, o, r, hsg⟩
  · have hxι : (⟨x ∘ ι, hx.injective.comp ι.injective⟩ : Fin (k + 1) ↪ M) =
        ι.trans ⟨x, hx.injective⟩ := Function.Embedding.ext fun _ ↦ rfl
    rw [hxι, hR.isConsistent _ Q ι hx.eval_eq, StageType.restrictFace_of_mem _ _ hι]
  · funext i
    simp only [Function.comp_apply, Function.Embedding.trans_apply, Fin.coe_castSuccEmb, he]
    exact congrFun hg i

/-- **Residual acquisition for source-gap contexts** (`ResidualAcquisition`), with no hypothesis:
the acquired context of `exists_covers_isSourceGapContextAt`. -/
theorem residualAcquisition_isSourceGapContext :
    ResidualAcquisition.{u, w} fun K t' h ↦ t'.IsSourceGapContext K h where
  exists_context _ _ _ _ hα hR hcore hK _ _ _ hc := by
    obtain ⟨k, t', c', e, hc', hcc', -, o, r, hs⟩ :=
      exists_covers_isSourceGapContextAt hα hR hcore hK hc
    exact ⟨k + 1, t', c', _, hc', hcc', Fin.last k, o, r, hs⟩

/-- **Residual acquisition for source-gap contexts with the coatom off the lost point closed**
(`ResidualAcquisition`), with no hypothesis: the acquired context of
`exists_covers_isSourceGapContextAt`, whose first coatom, the complement of the last point, is
closed. -/
theorem residualAcquisition_isSourceGapContextOff :
    ResidualAcquisition.{u, w} fun K t' h ↦ t'.IsSourceGapContextOff K h where
  exists_context _ _ _ _ hα hR hcore hK _ _ _ hc := by
    obtain ⟨k, t', c', e, hc', hcc', hcf, o, r, hs⟩ :=
      exists_covers_isSourceGapContextAt hα hR hcore hK hc
    refine ⟨k + 1, t', c', _, hc', hcc', Fin.last k, o, r, hs, ?_⟩
    rwa [Fin.univ_castSuccEmb, erase_cons]

/-- **(R2) from (R1) and cutoff determination for source-gap contexts**: the reduction
`residualReceiving_of_cutoffDetermination` with the compiled acquisition
`residualAcquisition_isSourceGapContext`.  Cutoff determination for source-gap contexts is open:
it is a hypothesis here, not proved.  (R1) is assumed for every model at every limit stage, as in
the reduction. -/
theorem residualReceiving_of_cutoffDetermination_isSourceGapContext
    (hrec : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving)
    (hdet : CutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContext K h) :
    ResidualReceiving.{u, w} :=
  residualReceiving_of_cutoffDetermination hrec residualAcquisition_isSourceGapContext hdet

/-- **If no legal stage type is a source-gap context, (R2) holds**: the compiled acquisition
leaves no model at a limit stage with no cover that is a globally rigid core and with natural
top-grade supremum, so (R2) holds vacuously.  The hypothesis is false: legal source-gap stage
types exist at every stage (`Realization.not_forall_not_isSourceGapContext`), so this does not
prove (R2); occurrence of such a type in a residual model is not proved. -/
theorem residualReceiving_of_forall_not_isSourceGapContext
    (hvac : ∀ ⦃α : Ordinal.{u}⦄ ⦃n k K : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
      t'.IsLegal → ¬ t'.IsSourceGapContext K h) :
    ResidualReceiving.{u, w} where
  exists_covers _ _ R _ hα hR hcore hK _ t c hc _ _ _ := by
    obtain ⟨k, t', c', h, hc', -, hP⟩ :=
      residualAcquisition_isSourceGapContext.exists_context hα hR hcore hK t c hc
    exact absurd hP (hvac t' h (hR.isLegal _ _ hc'.eval_eq))

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.LowDisplay
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactReceiving
-- import VaughtConjecture.Continuation.SourceGapContext
-- import VaughtConjecture.Extension.CanonicalCode
-- import VaughtConjecture.Extension.PinnedExtension

/-!
# LOW displays: exact donor recovery from finite-cut receiving

Roadmap, Layer 3 ((R2) of the table of 3.4: exact residual receiving, the LOW construction of
3.3); semantic contract, items 4 and 8.

The two-coface geometry of the LOW construction [Kni26, §3.3]: a **private context** `t'` on
`k + 1` points and a **donor** `tb` on `k + 1` points are two one-point cofaces of one stage type
`p` on `k` points, `t'` along `Fin.castSuccEmb` and `tb` along `Fin.castSuccEmb`.  A **display** of
the pair is a legal stage type `D` on `k + 2` points with face `t'` along `Fin.castSuccEmb` (the
private face) and face `tb` along `extendByLast Fin.castSuccEmb` (the donor face): a coface of `t'`
completing the coatom pair `(t', tb)` over `p`.

**LOW displays** (`StageType.IsLowDisplay`).  A display `D` is a LOW display at a threshold `a`
(a label other than `⊤`) when every lawful section `q` of the rows of `D` that agrees with `t'` on
the private face, and agrees with the labels of `D` at some cutoff `δ > a` (`min (q i) δ =
min (D.label i) δ` at every cell), agrees with `tb` on the donor face.  The sections `q` are
arbitrary lawful labellings: no stage bound, no top-freeness, no relation to `D` beyond the cutoff.
This is what converts finite-cut receiving into exact donor recovery, literal tops included.

**Recovery** (`StageType.IsLowDisplay.isDeterminedWithin`, compiled in this repository).  Every
member of the receiving family of a LOW display at a cutoff above the threshold, with private face
`t'`, has donor face `tb`: so `tb` is determined over `t'` along `Fin.castSuccEmb` within that
family (`StageType.IsDeterminedWithin`), and so is every face of `tb` along `extendByLast g` over
`t'` along `g.trans Fin.castSuccEmb`
(`StageType.IsDeterminedWithin.restrictFace_extendByLast`).  At a limit stage a permitted cutoff
above the threshold exists (`StageType.IsLowDisplay.exists_cutoff`).

**Separated displays** (`StageType.IsSeparatedLowDisplay`; `StageType.IsLowDisplay.of_separated`,
compiled in this repository).  The mechanism of [Kni26, §3.3] for LOW displays: two cells `lo` and
`hi` of `D`, labelled by a proper label and by `⊤` (the **separator**), and the **separator
reading**: every lawful section that agrees with `t'` on the private face and reads `lo` strictly
below `hi` reads every donor top as `⊤`.  A cutoff above the label of `lo` keeps `lo` below `hi`
in every section agreeing with `D` at the cutoff (`Label.lt_of_min_eq_of_min_eq`), and above the
proper donor labels it keeps those labels; so a separated display with threshold above the label
of `lo` and the proper donor labels is a LOW display.

**Reading through a controller** (`StageType.exists_controller`,
`StageType.IsControllerReading.label_eq_top`,
`StageType.IsSeparatedLowDisplay.of_controllerReading`, compiled in this repository). In a legal
stage type, a lawful section `q` that is `⊤` at a cell of grade `K` is, at every cell of grade at
most `K`, the image `σ` of the row of some cell of graded index `(univ, K)` (a **controller**) under
a locality witness `(g, σ)` with `g K = ⊤`: completeness gives a controller, availability makes `q`
top at one of them, and locality there has target `q`. So the separator reading follows from the
**controller reading** (`StageType.IsControllerReading`), a property of the rows of the controllers:
for every controller and every such witness, if `σ` reads the owner and the lost top as `⊤` and the
separator strictly increasing, it reads every donor top as `⊤`. This is the form in which [Kni26,
§3.3] reads the donor through the controller of the actual state.

**The instance without new tops** (`StageType.IsLowDisplay.of_forall_top_root` here, and
`StageType.exists_isLowDisplay_of_forall_top_root` in
`VaughtConjecture.MainTheorem.LowDisplayRoute`, compiled in this repository).  When every top of
the donor lies in the common face, every display is a LOW display at a threshold above its proper
labels: donor tops are private cells, kept literally.  The display is the exact pinned extension
of `t'` along `Fin.castSuccEmb` through `tb`
(`StageType.exists_pinned_extension`, from the compiled coatom extension property).

**The LOW family** (`StageType.IsLowFamily`): the inputs of the construction, a legal source-gap
context `t'` of grade `K` with the lost point last and a legal donor `tb` of top grade at most `K`
with the same face `p` (the root) along `Fin.castSuccEmb`.  The root is shared
(`StageType.IsLowFamily.label_root`), the donor tops avoiding the new point are root cells
(`StageType.IsLowFamily.exists_root_of_last_notMem`), and the strict source gaps hold at the
private copies of the root tops (`StageType.IsLowFamily.gap_root`).

**LOW displays at source-gap contexts** (`StageType.HasLowDisplays`, in
`VaughtConjecture.MainTheorem.LowDisplayRoute`, a statement about stage types; proved by
`StageType.hasLowDisplays_of_padded` in `VaughtConjecture.MainTheorem.LowPaddedRoute`). At a limit
stage, every LOW family `(t', tb)` has a LOW display at a threshold occurring at the stage. This is
the finite theorem of the LOW construction [Kni26, §3.3]: the display is built on the coatom amalgam
of `t'` and `tb` with full-scope rows of every grade up to `k + 2` added, the separator among the
new full-scope cells of grade `K`, and the separator reading from the strict source gaps of the
context. Its proof is the construction of that scheme, its legality for the two-coface geometry, and
the reading; formalized through the padded tower (`VaughtConjecture.Continuation.LowPaddedTower`).
The coding of the rows is the native one (`Scheme.IsCoded`, row values below `ω²`): the
construction keeps the rows of `t'` and `tb` literally and codes only its new rows.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label

/-! ### Two readings at a cutoff -/

namespace Label

/-- **A cutoff keeps a separator**: if `lo` lies below the cutoff `δ`, a label `x` agreeing with
`lo` at `δ` lies strictly below a label `y` agreeing with `⊤` at `δ`. -/
theorem lt_of_min_eq_of_min_eq {lo δ x y : Label.{u}} (hlo : lo < δ)
    (hx : min x δ = min lo δ) (hy : min y δ = min ⊤ δ) : x < y := by
  rw [min_eq_left hlo.le] at hx
  rw [min_eq_right le_top] at hy
  have hxδ : x < δ := by
    by_contra h
    rw [min_eq_right (not_lt.mp h)] at hx
    exact hlo.ne hx.symm
  rw [min_eq_left hxδ.le] at hx
  exact hx ▸ hlo.trans_le (min_eq_right_iff.mp hy)

end Label

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ}

/-! ### Stage types on one scheme -/

/-- **Labels on one scheme**: a stage type `q` on the scheme of `D` has a labelling of the cells of
`D`, lawful for the rows of `D`, agreeing with the labels of `q` at equal positions. -/
theorem exists_isLawful_of_toScheme_eq {q D : StageType.{u} α n} (h : q.toScheme = D.toScheme) :
    ∃ l : Fin D.card → Label.{u}, D.rows.IsLawful l ∧
      ∀ (i : Fin q.card) (j : Fin D.card), (i : ℕ) = j → q.label i = l j := by
  obtain ⟨S, lq, _, _, hlq, _⟩ := q
  obtain ⟨S', _, _, _, _, _⟩ := D
  obtain rfl : S = S' := h
  exact ⟨lq, hlq, fun i j hij ↦ by obtain rfl := Fin.ext hij; rfl⟩

/-- **Face cells on one scheme**: two stage types on one scheme with the same face along `f`
have their face cells at equal positions. -/
theorem val_faceCell_eq {q D : StageType.{u} α n} (h : q.toScheme = D.toScheme)
    {f : Fin m ↪ Fin n} {t : StageType.{u} α m} (hq : restrictFace f q = some t)
    (hD : restrictFace f D = some t) (i : Fin t.card) :
    (faceCell hq i : ℕ) = faceCell hD i := by
  obtain ⟨S, _, _, _, _, _⟩ := q
  obtain ⟨S', _, _, _, _, _⟩ := D
  obtain rfl : S = S' := h
  rfl

/-- **Visible cells on one scheme**: the cells visible through `f` depend only on the scheme. -/
theorem mem_visibleCells_of_toScheme_eq {q D : StageType.{u} α n} (h : q.toScheme = D.toScheme)
    {f : Fin m ↪ Fin n} {i : Fin q.card} {j : Fin D.card} (hij : (i : ℕ) = j)
    (hi : i ∈ q.toScheme.visibleCells f) : j ∈ D.toScheme.visibleCells f := by
  obtain ⟨S, _, _, _, _, _⟩ := q
  obtain ⟨S', _, _, _, _, _⟩ := D
  obtain rfl : S = S' := h
  obtain rfl := Fin.ext hij
  exact hi

/-! ### LOW displays -/

/-- The **private cells** of a display: the cells of `D` visible through `Fin.castSuccEmb`, at the
cells of the private context. -/
noncomputable abbrev privateCell {t' : StageType.{u} α (k + 1)} {D : StageType.{u} α (k + 2)}
    (h : restrictFace Fin.castSuccEmb D = some t') : Fin t'.card → Fin D.card :=
  faceCell h

/-- A **LOW display** of the donor `tb` over the private context `t'`, at the threshold `a`: a
legal stage type `D` on `k + 2` points with face `t'` along `Fin.castSuccEmb` and face `tb` along
`extendByLast Fin.castSuccEmb`, such that every lawful section of the rows of `D` agreeing with
`t'` on the private face and with the labels of `D` at a cutoff above `a` agrees with `tb` on the
donor face. -/
structure IsLowDisplay (t' tb : StageType.{u} α (k + 1)) (D : StageType.{u} α (k + 2))
    (a : Label.{u}) : Prop where
  /-- The display is legal. -/
  isLegal : D.IsLegal
  /-- The private face is the private context. -/
  face_private : restrictFace Fin.castSuccEmb D = some t'
  /-- The donor face is the donor. -/
  face_donor : restrictFace (extendByLast Fin.castSuccEmb) D = some tb
  /-- The threshold is not `⊤`. -/
  ne_top : a ≠ ⊤
  /-- **Recovery**: lawful sections with the private face literal and the observation of `D` at a
  cutoff above the threshold have the donor face literal. -/
  recovery : ∀ q : Fin D.card → Label.{u}, D.rows.IsLawful q →
    (∀ z, q (faceCell face_private z) = t'.label z) → ∀ δ : Label.{u}, a < δ →
      (∀ i, min (q i) δ = min (D.label i) δ) → ∀ x, q (faceCell face_donor x) = tb.label x

variable {t' tb : StageType.{u} α (k + 1)} {D : StageType.{u} α (k + 2)} {a : Label.{u}}

/-- A LOW display is a coface of the private context. -/
theorem IsLowDisplay.mem_cofaces (hD : IsLowDisplay t' tb D a) : D ∈ t'.cofaces :=
  ⟨hD.isLegal, hD.face_private⟩

/-- **Recovery in the receiving family**: every member of the receiving family of a LOW display at
a cutoff above the threshold, with private face `t'`, has donor face `tb`.  So `tb` is determined
over `t'` along `Fin.castSuccEmb` within that family. -/
theorem IsLowDisplay.isDeterminedWithin (hD : IsLowDisplay t' tb D a) {δ : Label.{u}}
    (hδ : a < δ) :
    IsDeterminedWithin (receivingFamily D δ) t' Fin.castSuccEmb tb := by
  intro q ⟨hS, hcap⟩ hq
  obtain ⟨l, hl, hql⟩ := exists_isLawful_of_toScheme_eq hS
  -- the position of a cell of `q` as a cell of `D`
  have hcard : q.card = D.card := congrArg Scheme.card hS
  have hpos (j : Fin D.card) : ((Fin.cast hcard.symm j : Fin q.card) : ℕ) = j := rfl
  have hlj (j : Fin D.card) : l j = q.label (Fin.cast hcard.symm j) :=
    (hql _ j (hpos j)).symm
  have hcapl (j : Fin D.card) : min (l j) δ = min (D.label j) δ := by
    rw [hlj]
    exact hcap _ j (hpos j)
  -- the private face of `q` is literal
  have hprivate (z : Fin t'.card) : l (faceCell hD.face_private z) = t'.label z := by
    rw [hlj, ← label_faceCell hq z]
    congr 1
    exact Fin.ext ((val_faceCell_eq hS hq hD.face_private z).symm)
  have hrec := hD.recovery l hl hprivate δ hδ hcapl
  rw [← hD.face_donor]
  refine restrictFace_congr_label hS fun i j hij hi ↦ ?_
  obtain ⟨x, rfl⟩ := exists_faceCell_eq hD.face_donor (mem_visibleCells_of_toScheme_eq hS hij hi)
  rw [hql i _ hij, hrec x, label_faceCell]

/-- **Determination of the faces of the donor**: if `tb` is determined over `t'` along
`Fin.castSuccEmb` within a family, then its face `d` along `extendByLast g` is determined over
`t'` along `g.trans Fin.castSuccEmb` within the same family. -/
theorem IsDeterminedWithin.restrictFace_extendByLast {U : Set (StageType.{u} α (k + 2))}
    (hdet : IsDeterminedWithin U t' Fin.castSuccEmb tb) {g : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (hd : restrictFace (extendByLast g) tb = some d) :
    IsDeterminedWithin U t' (g.trans Fin.castSuccEmb) d := by
  intro q hqU hq
  rw [← VaughtConjecture.extendByLast_trans, ← restrictFace_trans q _ _ (hdet q hqU hq)]
  exact hd

/-- **A permitted cutoff above the threshold**: at a limit stage, some permitted cutoff lies above
a threshold other than `⊤` that occurs at the stage. -/
theorem exists_isPermittedCutoff_lt (hα : Order.IsSuccLimit α) (ha : a ≠ ⊤)
    (haα : AtStage α a) : ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧ a < δ := by
  have hlt : a < α := haα.resolve_right ha
  induction a using WithBot.recBotCoe with
  | bot =>
    exact ⟨((0 : Ordinal.{u}) : Label.{u}), isPermittedCutoff_coe.mpr hα.bot_lt,
      WithBot.bot_lt_coe _⟩
  | coe a =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd rfl ha
    | coe o =>
      have ho : o < α := by exact_mod_cast hlt
      exact ⟨((Order.succ o : Ordinal.{u}) : Label.{u}),
        isPermittedCutoff_coe.mpr (hα.succ_lt ho), by exact_mod_cast Order.lt_succ o⟩

/-- **LOW displays determine the donor at a permitted cutoff**: at a limit stage, a LOW display at
a threshold occurring at the stage determines every face `d` of the donor along `extendByLast g`
over `t'` along `g.trans Fin.castSuccEmb`, at a permitted cutoff. -/
theorem IsLowDisplay.exists_cutoff (hD : IsLowDisplay t' tb D a) (hα : Order.IsSuccLimit α)
    (haα : AtStage α a) {g : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)}
    (hd : restrictFace (extendByLast g) tb = some d) :
    ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
      IsDeterminedWithin (receivingFamily D δ) t' (g.trans Fin.castSuccEmb) d := by
  obtain ⟨δ, hδ, haδ⟩ := exists_isPermittedCutoff_lt hα hD.ne_top haα
  exact ⟨δ, hδ, (hD.isDeterminedWithin haδ).restrictFace_extendByLast hd⟩

/-! ### Separated displays -/

/-- A **separated LOW display**: a display `D` of `tb` over `t'` with two cells `lo` and `hi`, the
**separator**, labelled by a proper label and by `⊤`, such that every lawful section of the rows
of `D` agreeing with `t'` on the private face and reading `lo` strictly below `hi` reads every top
of the donor as `⊤` (the **separator reading**). -/
structure IsSeparatedLowDisplay (t' tb : StageType.{u} α (k + 1)) (D : StageType.{u} α (k + 2))
    (lo hi : Fin D.card) : Prop where
  /-- The display is legal. -/
  isLegal : D.IsLegal
  /-- The private face is the private context. -/
  face_private : restrictFace Fin.castSuccEmb D = some t'
  /-- The donor face is the donor. -/
  face_donor : restrictFace (extendByLast Fin.castSuccEmb) D = some tb
  /-- The lower separator cell carries a proper label. -/
  label_lo : D.label lo ≠ ⊤
  /-- The upper separator cell carries `⊤`. -/
  label_hi : D.label hi = ⊤
  /-- **The separator reading.** -/
  reading : ∀ q : Fin D.card → Label.{u}, D.rows.IsLawful q →
    (∀ z, q (faceCell face_private z) = t'.label z) → q lo < q hi →
      ∀ x, tb.label x = ⊤ → q (faceCell face_donor x) = ⊤

/-- **A separated display is a LOW display** at every threshold, other than `⊤`, at least the
label of the lower separator cell and the labels of the donor other than `⊤`: a cutoff above the
threshold keeps the separator (`Label.lt_of_min_eq_of_min_eq`), the separator reading gives the
donor tops, and the cutoff keeps the proper donor labels (`Label.eq_of_min_eq_of_lt`). -/
theorem IsLowDisplay.of_separated {lo hi : Fin D.card} (hD : IsSeparatedLowDisplay t' tb D lo hi)
    (ha : a ≠ ⊤) (hlo : D.label lo ≤ a) (htb : ∀ x, tb.label x ≠ ⊤ → tb.label x ≤ a) :
    IsLowDisplay t' tb D a where
  isLegal := hD.isLegal
  face_private := hD.face_private
  face_donor := hD.face_donor
  ne_top := ha
  recovery q hq hp δ haδ hcap x := by
    have hsep : q lo < q hi :=
      Label.lt_of_min_eq_of_min_eq (hlo.trans_lt haδ) (hcap lo) (hD.label_hi ▸ hcap hi)
    by_cases hx : tb.label x = ⊤
    · rw [hx]
      exact hD.reading q hq hp hsep x hx
    · have h := hcap (faceCell hD.face_donor x)
      rw [label_faceCell] at h
      exact Label.eq_of_min_eq_of_lt h.symm ((htb x hx).trans_lt haδ)

/-- **A separated display at a limit stage is a LOW display at a threshold occurring at the
stage**: the threshold is an ordinal below the stage above every label of the display other than
`⊤` (`StageType.exists_lt_forall_label_lt`). -/
theorem exists_isLowDisplay_of_separated (hα : Order.IsSuccLimit α) {lo hi : Fin D.card}
    (hD : IsSeparatedLowDisplay t' tb D lo hi) :
    ∃ a : Label.{u}, AtStage α a ∧ IsLowDisplay t' tb D a := by
  obtain ⟨o, hoα, ho⟩ := D.exists_lt_forall_label_lt hα
  have hoα' : (o : Label.{u}) < α := by exact_mod_cast hoα
  refine ⟨(o : Label.{u}), .inl hoα',
    IsLowDisplay.of_separated hD (ne_top_of_lt hoα') (ho lo hD.label_lo).le fun x hx ↦ ?_⟩
  rw [← label_faceCell hD.face_donor x] at hx ⊢
  exact (ho _ hx).le

/-! ### Reading through a controller -/

/-- **The top chart**: in a legal stage type `D` on `m` points, let `q` be a lawful section of the
rows of `D` with `q s = ⊤` at a cell `s` of grade `K`.  Some cell `w` of graded index `(univ, K)`
(a **controller**) has a locality witness `(g, σ)` with `g K = ⊤` such that `q` is `σ` of the row
of `w` at every cell of grade at most `K`.  Completeness gives a cell of graded index
`(univ, K)`, availability of `q` makes one of them `⊤`, and locality there has target `q`. -/
theorem exists_controller {D : StageType.{u} α m} (hD : D.IsLegal) {q : Fin D.card → Label.{u}}
    (hq : D.rows.IsLawful q) {s : Fin D.card} (hs : q s = ⊤) :
    ∃ w : Fin D.card, D.toCellScheme.gradedIndex w = (univ, D.toCellScheme.grade s) ∧
      ∃ (g : ℕ → Label.{u}) (σ : Label.{u} → Label.{u}), IsWitness g σ ∧
        g (D.toCellScheme.grade s) = ⊤ ∧ ∀ d : Fin D.card,
          D.toCellScheme.grade d ≤ D.toCellScheme.grade s → q d = σ (D.rowAt w d) := by
  have hg : D.toCellScheme.grade s ≤ #(univ : Finset (Fin m)) := by
    rw [card_univ, Fintype.card_fin]
    exact D.grade_le s
  obtain ⟨u₀, hu₀⟩ := (isLegal_iff.mp hD).2.2 (univ, D.toCellScheme.grade s)
    ⟨D.univ_mem_faces, D.isWellFormed.isWellFormed.grade_pos s, hg⟩
  have hsc : D.toCellScheme.scope s ⊆ D.toCellScheme.scope u₀ := by
    rw [show D.toCellScheme.scope u₀ = univ from congrArg Prod.fst hu₀]
    exact subset_univ _
  obtain ⟨w, hw, hsw⟩ := hq.availability s u₀ hsc (congrArg Prod.snd hu₀).symm
  rw [hu₀] at hw
  rw [hs, top_le_iff] at hsw
  have hb {y : Fin D.card} (hy : D.toCellScheme.grade y ≤ D.toCellScheme.grade s) :
      y ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex w) := by
    rw [CellScheme.mem_below, hw]
    exact ⟨subset_univ _, hy⟩
  obtain ⟨g, σ, hwit, heq⟩ := hq.locality w
  -- below `w`, the target of locality is `q` itself, since `q w = ⊤`
  have hq' (d : D.toCellScheme.below (D.toCellScheme.gradedIndex w)) :
      q d = min (σ (D.rows.row w d)) (g (D.toCellScheme.grade d)) := by
    have := heq d
    simp only [hsw, min_top_right] at this
    exact this
  have hgw : g (D.toCellScheme.grade s) = ⊤ := by
    have h := (hq' ⟨w, D.toCellScheme.mem_below_gradedIndex w⟩).symm.trans hsw
    rw [show D.toCellScheme.grade w = D.toCellScheme.grade s from congrArg Prod.snd hw] at h
    exact (_root_.min_eq_top.mp h).2
  refine ⟨w, hw, g, σ, hwit, hgw, fun d hd ↦ ?_⟩
  rw [hq' ⟨d, hb hd⟩, Scheme.rowAt_of_mem (hb hd)]
  have hgd : g (D.toCellScheme.grade d) = ⊤ := top_le_iff.mp (hgw ▸ hwit.antitone hd)
  rw [hgd, min_top_right]

/-- The **controller reading** of a stage type `D` at grade `K`, for the cells `o`, `r`
(the private tops), the separator `lo`, `hi`, and a set `X` of cells (the donor tops): for every
controller `w` (graded index `(univ, K)`) and every witness `(g, σ)` with `g K = ⊤`, if `σ` reads
`o` and `r` through the row of `w` as `⊤` and `lo` strictly below `hi`, then it reads every cell
of `X` as `⊤`.  A property of the rows of the controllers alone. -/
def IsControllerReading (D : StageType.{u} α m) (K : ℕ) (o r lo hi : Fin D.card)
    (X : Set (Fin D.card)) : Prop :=
  ∀ w : Fin D.card, D.toCellScheme.gradedIndex w = (univ, K) →
    ∀ (g : ℕ → Label.{u}) (σ : Label.{u} → Label.{u}), IsWitness g σ → g K = ⊤ →
      σ (D.rowAt w o) = ⊤ → σ (D.rowAt w r) = ⊤ → σ (D.rowAt w lo) < σ (D.rowAt w hi) →
        ∀ x ∈ X, σ (D.rowAt w x) = ⊤

/-- **The controller reading gives the reading of every lawful section**: in a legal `D`, a
lawful section `q` with `q o = q r = ⊤` and `q lo < q hi`, where `o` has grade `K` and `r`,
`lo`, `hi` and the cells of `X` have grade at most `K`, reads every cell of `X` as `⊤`.  The top
chart at `o` (`StageType.exists_controller`) gives a controller `w` with `q = σ ∘ (row of w)` up
to grade `K`. -/
theorem IsControllerReading.label_eq_top {D : StageType.{u} α m} (hD : D.IsLegal) {K : ℕ}
    {o r lo hi : Fin D.card} {X : Set (Fin D.card)} (hX : IsControllerReading D K o r lo hi X)
    (ho : D.toCellScheme.grade o = K) (hr : D.toCellScheme.grade r ≤ K)
    (hlo : D.toCellScheme.grade lo ≤ K) (hhi : D.toCellScheme.grade hi ≤ K)
    (hXK : ∀ x ∈ X, D.toCellScheme.grade x ≤ K) {q : Fin D.card → Label.{u}}
    (hq : D.rows.IsLawful q) (hqo : q o = ⊤) (hqr : q r = ⊤) (hsep : q lo < q hi) :
    ∀ x ∈ X, q x = ⊤ := by
  obtain ⟨w, hw, g, σ, hwit, hg, hread⟩ := exists_controller hD hq hqo
  rw [ho] at hw hg hread
  intro x hx
  rw [hread x (hXK x hx)]
  refine hX w hw g σ hwit hg ?_ ?_ ?_ x hx
  · rw [← hread o ho.le, hqo]
  · rw [← hread r hr, hqr]
  · rwa [← hread lo hlo, ← hread hi hhi]

/-- **Separated displays from the controller reading**: a display `D` of `tb` over `t'` (legal,
with the two faces) at a source-gap context of grade `K` with owner `o` and lost top `r`, with
separator cells `lo`, `hi` of grade at most `K` labelled by a proper label and by `⊤`, is a
separated LOW display when the controller reading holds at grade `K` for the private copies of
`o` and `r`, the separator, and the donor copies of the tops of `tb` (of top grade at most `K`). -/
theorem IsSeparatedLowDisplay.of_controllerReading {K n : ℕ} {h : Fin n ↪ Fin (k + 1)}
    {l : Fin (k + 1)} {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt K h l o r)
    (htbK : tb.topGrade ≤ K) (hD : D.IsLegal) (h₁ : restrictFace Fin.castSuccEmb D = some t')
    (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb) {lo hi : Fin D.card}
    (hlo : D.label lo ≠ ⊤) (hhi : D.label hi = ⊤) (hlog : D.toCellScheme.grade lo ≤ K)
    (hhig : D.toCellScheme.grade hi ≤ K)
    (hX : IsControllerReading D K (faceCell h₁ o) (faceCell h₁ r) lo hi
      {i | ∃ x, tb.label x = ⊤ ∧ faceCell h₂ x = i}) :
    IsSeparatedLowDisplay t' tb D lo hi where
  isLegal := hD
  face_private := h₁
  face_donor := h₂
  label_lo := hlo
  label_hi := hhi
  reading q hq hp hsep x hx := by
    have hr : D.toCellScheme.grade (faceCell h₁ r) ≤ K := by
      rw [grade_faceCell, ← hs.topGrade_eq]
      exact grade_le_topGrade hs.label_lost
    refine hX.label_eq_top hD (by rw [grade_faceCell]; exact hs.grade_owner) hr hlog hhig
      ?_ hq (by rw [hp]; exact hs.label_owner) (by rw [hp]; exact hs.label_lost) hsep _ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [grade_faceCell]
    exact topGrade_le_iff.mp htbK y hy

/-! ### The instance without new tops -/

/-- **Displays without new tops are LOW displays**: if every top of the donor `tb` avoids the last
point (lies in the common face `p`), every display of `(t', tb)` is a LOW display at every
threshold, other than `⊤`, at least its labels other than `⊤`.  A donor top is a private cell,
kept literally by the private face, and the cutoff keeps the proper donor labels. -/
theorem IsLowDisplay.of_forall_top_root (hD : D.IsLegal)
    (h₁ : restrictFace Fin.castSuccEmb D = some t')
    (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb)
    (htop : ∀ x, tb.label x = ⊤ → Fin.last k ∉ tb.toCellScheme.scope x)
    (ha : a ≠ ⊤) (hDa : ∀ i, D.label i ≠ ⊤ → D.label i ≤ a) : IsLowDisplay t' tb D a where
  isLegal := hD
  face_private := h₁
  face_donor := h₂
  ne_top := ha
  recovery q _ hp δ haδ hcap x := by
    by_cases hx : tb.label x = ⊤
    · -- the donor top avoids the new point, so it is a private cell
      have hlast : Fin.last (k + 1) ∉ D.toCellScheme.scope (faceCell h₂ x) := by
        rw [scope_faceCell, mem_map]
        rintro ⟨y, hy, hyl⟩
        induction y using Fin.lastCases with
        | last => exact htop x hx hy
        | cast y =>
          rw [extendByLast_castSucc] at hyl
          exact (Fin.castSucc_lt_last _).ne hyl
      obtain ⟨z, hz⟩ := exists_faceCell_eq_of_last_notMem h₁ hlast
      rw [← hz, hp z, ← label_faceCell h₁ z, hz, label_faceCell, hx]
    · have h := hcap (faceCell h₂ x)
      have hxa : tb.label x ≤ a := by
        have := hDa (faceCell h₂ x) (by rwa [label_faceCell])
        rwa [label_faceCell] at this
      rw [label_faceCell] at h
      exact Label.eq_of_min_eq_of_lt h.symm (hxa.trans_lt haδ)

/-! ### The LOW family -/

/-- The **LOW family** at a source-gap context: a legal private context `t'` on `k + 1` points,
a source-gap context of grade `K` with the lost point last, owner `o` and lost top `r`; a legal
donor `tb` of top grade at most `K`; and their common face `p` along `Fin.castSuccEmb` (the
**root**).  These are the inputs of the LOW construction [Kni26, §3.3]. -/
structure IsLowFamily (K : ℕ) (t' tb : StageType.{u} α (k + 1)) (p : StageType.{u} α k)
    (o r : Fin t'.card) : Prop where
  /-- The private context is legal. -/
  isLegal_private : t'.IsLegal
  /-- The donor is legal. -/
  isLegal_donor : tb.IsLegal
  /-- The root is the face of the private context along the first points. -/
  face_private : restrictFace Fin.castSuccEmb t' = some p
  /-- The root is the face of the donor along the first points. -/
  face_donor : restrictFace Fin.castSuccEmb tb = some p
  /-- The private context is a source-gap context with the lost point last. -/
  isSourceGapContextAt : t'.IsSourceGapContextAt K Fin.castSuccEmb (Fin.last k) o r
  /-- The tops of the donor have grade at most `K`. -/
  topGrade_donor : tb.topGrade ≤ K

namespace IsLowFamily

variable {K : ℕ} {p : StageType.{u} α k} {o r : Fin t'.card}

/-- **The root is shared**: the private and donor copies of a root cell carry its label. -/
theorem label_root (hF : IsLowFamily K t' tb p o r) (y : Fin p.card) :
    t'.label (faceCell hF.face_private y) = tb.label (faceCell hF.face_donor y) := by
  rw [label_faceCell, label_faceCell]

/-- **The donor tops off the root are the new tops**: a top of the donor avoiding the new point is
the donor copy of a root cell. -/
theorem exists_root_of_last_notMem (hF : IsLowFamily K t' tb p o r) {x : Fin tb.card}
    (hx : Fin.last k ∉ tb.toCellScheme.scope x) : ∃ y, faceCell hF.face_donor y = x :=
  exists_faceCell_eq_of_last_notMem hF.face_donor hx

/-- **The strict source gaps at the root tops**: the owner's row reads the private copy of every
root cell labelled `⊤` strictly above its replaced reading of the lost top. -/
theorem gap_root (hF : IsLowFamily K t' tb p o r) {y : Fin p.card} (hy : p.label y = ⊤) :
    Label.visibilityReplace K K (t'.rowAt o r) < t'.rowAt o (faceCell hF.face_private y) :=
  hF.isSourceGapContextAt.gap_retained _ (by rw [label_faceCell]; exact hy)
    (last_notMem_scope_faceCell hF.face_private y)

/-- **The tops of the donor have grade at most `K`.** -/
theorem grade_le (hF : IsLowFamily K t' tb p o r) {x : Fin tb.card} (hx : tb.label x = ⊤) :
    tb.toCellScheme.grade x ≤ K :=
  (topGrade_le_iff.mp hF.topGrade_donor) x hx

end IsLowFamily

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.LowLayer
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplay
-- import VaughtConjecture.Continuation.LowProfile

/-!
# LOW controller layers

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3); semantic contract,
items 4 and 8.

The cells of full scope and grade `K` of a LOW display are its **controllers** [Kni26, §3.3].
Each controller carries a **LOW profile** (`Label.IsLowAt`): a labelling of the **fields** of the
display, which are its cells and one more field, the cutoff (`Fin D.card ⊕ Unit`).  The row of a
controller reads every other cell of grade at most `K` at its profile, and every controller at the
**agreement height** (`Label.agreementHeight`, in a finite set of labels `G`) of the two profiles:
the shape of the field rows of `VaughtConjecture.Extension.FieldLayer`, with the cutoff as an
extra field.  The fields are designated from the LOW family: the proper donor fields and the donor
tops are the donor cells whose donor label is, or is not, `⊤`; the owner and the lost top are the
private cells of the owner and of the lost top; the cutoff is the extra field.

**LOW layers** (`StageType.IsLowLayer`).  A display `D` of the LOW family `(t', tb)` has a LOW layer
at grade `K` when every controller carries a LOW profile read by its row as above, and two
controllers, the separator `lo` and `hi`, carry the partner of a profile `s` and `s` itself
(`Label.partner`), with the cutoff cut of `s` below the cutoff of `s` and in `G`.

**The controller reading from a LOW layer** (`StageType.IsLowLayer.isControllerReading`, compiled
in this repository).  For a controller `w` and a witness `(g, σ)` with `g K = ⊤`: the row of `w`
reads the private owner, the lost top and the donor tops at the profile of `w`, and the separator
at the agreement heights of that profile with the partner of `s` and with `s`.  So a strict
reading of the separator activates the LOW clause of the profile of `w`
(`Label.eq_top_of_agreementHeight_partner_lt`), and the donor tops are read as `⊤`.  The private
and donor cells are not controllers: their scopes miss a point
(`StageType.gradedIndex_faceCell_ne`).

**LOW layers at source-gap contexts** (`StageType.HasLowLayers`, in
`VaughtConjecture.MainTheorem.LowDisplayRoute`; proved, `StageType.hasLowLayers_of_padded`, in
`VaughtConjecture.MainTheorem.LowPaddedRoute`): every LOW family has a legal display with a
LOW layer at `K` whose separator is labelled by a proper label and `⊤`.  It gives controlled LOW
displays (`StageType.HasLowLayers.hasControlledLowDisplays`), hence (R2) for receiving models.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.StageType

open Finset Label

variable {α : Ordinal.{u}} {n m k : ℕ}

/-- **A face cell along a map that is not onto is not of full scope.** -/
theorem gradedIndex_faceCell_ne {D : StageType.{u} α n} {f : Fin m ↪ Fin n}
    {t : StageType.{u} α m} (h : restrictFace f D = some t) (hf : ¬ Function.Surjective f)
    (i : Fin t.card) (K : ℕ) : D.toCellScheme.gradedIndex (faceCell h i) ≠ (univ, K) := by
  intro he
  apply hf
  intro y
  have hy : y ∈ D.toCellScheme.scope (faceCell h i) := by
    rw [show D.toCellScheme.scope (faceCell h i) = univ from congrArg Prod.fst he]
    exact mem_univ y
  rw [scope_faceCell, mem_map] at hy
  obtain ⟨x, -, rfl⟩ := hy
  exact ⟨x, rfl⟩

/-- The initial segment of `k + 1` points is not onto. -/
theorem not_surjective_castSuccEmb : ¬ Function.Surjective (Fin.castSuccEmb : Fin (k + 1) ↪ _) :=
  fun hs ↦ by
    obtain ⟨x, hx⟩ := hs (Fin.last (k + 1))
    exact (Fin.castSucc_lt_last x).ne hx

/-- The extension of the initial segment by the last point misses the lost point. -/
theorem not_surjective_extendByLast_castSuccEmb :
    ¬ Function.Surjective (extendByLast (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))) := fun hs ↦ by
  obtain ⟨x, hx⟩ := hs (Fin.castSucc (Fin.last k))
  induction x using Fin.lastCases with
  | last =>
    rw [extendByLast_last] at hx
    exact (Fin.castSucc_lt_last _).ne hx.symm
  | cast x =>
    rw [extendByLast_castSucc] at hx
    exact (Fin.castSucc_lt_last x).ne (Fin.castSucc_injective _ hx)

variable {t' tb : StageType.{u} α (k + 1)} {D : StageType.{u} α (k + 2)}

/-! ### The designated fields -/

/-- The fields of a display: its cells and the cutoff. -/
abbrev LowField (D : StageType.{u} α m) : Type := Fin D.card ⊕ Unit

/-- The proper donor fields: the donor cells whose donor label is not `⊤`. -/
noncomputable def properDonorFields (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb) :
    Finset (LowField D) :=
  (univ.filter fun y ↦ tb.label y ≠ ⊤).image fun y ↦ Sum.inl (faceCell h₂ y)

/-- The donor tops: the donor cells whose donor label is `⊤`. -/
def donorTopFields (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb) :
    Set (LowField D) :=
  {f | ∃ y, tb.label y = ⊤ ∧ f = Sum.inl (faceCell h₂ y)}

/-! ### LOW layers -/

/-- A **LOW layer** of a display `D` of `(t', tb)` at grade `K`, for the owner `o` and the lost top
`r` of `t'`: a finite set `G` of labels with `⊥`, a LOW profile at every controller (a cell of
graded index `(univ, K)`), read by its row at the other cells of grade at most `K` and, at the
controllers, at agreement heights in `G`; and two controllers `lo` and `hi` carrying the partner
of a profile `s` and `s`, with the cutoff cut of `s` in `G` and below the cutoff of `s`. -/
structure IsLowLayer (K : ℕ) (h₁ : restrictFace Fin.castSuccEmb D = some t')
    (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb) (o r : Fin t'.card)
    (G : Finset Label.{u}) (entry : Fin D.card → LowField D → Label.{u})
    (s : LowField D → Label.{u}) (lo hi : Fin D.card) : Prop where
  /-- The grid contains `⊥`. -/
  bot_mem : ⊥ ∈ G
  /-- The profile of every controller is LOW. -/
  isLowAt : ∀ w, D.toCellScheme.gradedIndex w = (univ, K) →
    IsLowAt K (properDonorFields h₂) (donorTopFields h₂) (Sum.inl (faceCell h₁ o))
      (Sum.inl (faceCell h₁ r)) (Sum.inr ()) (entry w)
  /-- A controller reads the other cells of grade at most `K` at its profile. -/
  rowAt_old : ∀ w, D.toCellScheme.gradedIndex w = (univ, K) → ∀ d,
    D.toCellScheme.gradedIndex d ≠ (univ, K) → D.toCellScheme.grade d ≤ K →
      D.rowAt w d = entry w (Sum.inl d)
  /-- A controller reads a controller at the agreement height of their profiles. -/
  rowAt_controller : ∀ w x, D.toCellScheme.gradedIndex w = (univ, K) →
    D.toCellScheme.gradedIndex x = (univ, K) → D.rowAt w x = agreementHeight G (entry w) (entry x)
  /-- The lower separator cell is a controller. -/
  gradedIndex_lo : D.toCellScheme.gradedIndex lo = (univ, K)
  /-- The upper separator cell is a controller. -/
  gradedIndex_hi : D.toCellScheme.gradedIndex hi = (univ, K)
  /-- The upper separator cell carries `s`. -/
  entry_hi : entry hi = s
  /-- The lower separator cell carries the partner of `s`. -/
  entry_lo : entry lo = partner K (properDonorFields h₂) (Sum.inr ()) s
  /-- The cutoff cut of `s` is in the grid. -/
  cutoffCut_mem : cutoffCut K (properDonorFields h₂) s ∈ G
  /-- The cutoff cut of `s` is below its cutoff. -/
  cutoffCut_lt : cutoffCut K (properDonorFields h₂) s < s (Sum.inr ())

/-- **The controller reading of a LOW layer**: the private owner of grade `K`, the lost top and the
donor tops of grade at most `K` are read at the profiles, and the separator at the agreement
heights with the partner of `s` and with `s`; a strict reading of the separator activates the LOW
clause (`Label.eq_top_of_agreementHeight_partner_lt`). -/
theorem IsLowLayer.isControllerReading {K : ℕ} {h₁ : restrictFace Fin.castSuccEmb D = some t'}
    {h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb} {o r : Fin t'.card}
    {G : Finset Label.{u}} {entry : Fin D.card → LowField D → Label.{u}}
    {s : LowField D → Label.{u}} {lo hi : Fin D.card}
    (hL : IsLowLayer K h₁ h₂ o r G entry s lo hi)
    (ho : t'.toCellScheme.grade o ≤ K) (hr : t'.toCellScheme.grade r ≤ K)
    (htbK : tb.topGrade ≤ K) :
    IsControllerReading D K (faceCell h₁ o) (faceCell h₁ r) lo hi
      {i | ∃ x, tb.label x = ⊤ ∧ faceCell h₂ x = i} := by
  intro w hw g σ hσ hgK hσo hσr hsep x hx
  have hold₁ (z : Fin t'.card) (hz : t'.toCellScheme.grade z ≤ K) :
      D.rowAt w (faceCell h₁ z) = entry w (Sum.inl (faceCell h₁ z)) :=
    hL.rowAt_old w hw _ (gradedIndex_faceCell_ne h₁ not_surjective_castSuccEmb z K)
      (by rw [grade_faceCell]; exact hz)
  rw [hold₁ o ho] at hσo
  rw [hold₁ r hr] at hσr
  rw [hL.rowAt_controller w lo hw hL.gradedIndex_lo, hL.rowAt_controller w hi hw hL.gradedIndex_hi,
    hL.entry_lo, hL.entry_hi] at hsep
  obtain ⟨y, hy, rfl⟩ := hx
  rw [hL.rowAt_old w hw _ (gradedIndex_faceCell_ne h₂ not_surjective_extendByLast_castSuccEmb y K)
    (by rw [grade_faceCell]; exact topGrade_le_iff.mp htbK y hy)]
  exact eq_top_of_agreementHeight_partner_lt hL.bot_mem hL.cutoffCut_mem hL.cutoffCut_lt
    (hL.isLowAt w hw) hσ hgK hsep hσo hσr _ ⟨y, hy, rfl⟩

end VaughtConjecture.StageType

end

-- VaughtConjecture.Continuation.LowLayerScheme
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowProfile
-- import VaughtConjecture.Extension.CatalogueLayer

/-!
# The LOW layer scheme

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3); semantic contract,
items 3, 4 and 8.

The layer of controllers of the LOW construction [Kni26, §3.3] over an arbitrary scheme: the
catalogue layer of `VaughtConjecture.Extension.CatalogueLayer` with the cutoff as an extra field
(`Scheme.lowLayer = Scheme.catalogueLayer` with the old cells read through `Sum.inl`; the theorems
of this file are its instances).  Let `S` be a scheme on `n` points with
no cell above `(univ, K)`, `G` a finite set of labels, and `C` a finite catalogue of **profiles**,
labellings of the **fields** `Fin S.card ⊕ Unit` (the cells of `S` and one more field, the
cutoff).  The **LOW layer** (`Scheme.lowLayer S K G C hS`) appends to `S` one cell of scope `univ`
and grade `K` for each profile `a` of `C` (`Scheme.lowEntry`), whose row is the **LOW row** of `a`
(`Scheme.lowRow`): `a` on the old cells, and on the new cell of a profile `b` the agreement height
of `a` and `b` in `G` (`Label.agreementHeight`), which compares the cutoffs as well as the
cells.  This is the field row of `VaughtConjecture.Extension.FieldLayer` with the cutoff as an
extra field.

**Rows** (`Scheme.lowRow_castAdd`, `Scheme.lowRow_natAdd`, `Scheme.rowAt_lowLayer_castAdd`,
`Scheme.rowAt_lowLayer_natAdd`): the row of the new cell of `a` reads the old cells of grade at most
`K` at `a` and the new cells at agreement heights; these are the clauses of
`StageType.IsLowLayer`.

**Consistency** (`Scheme.isConsistent_lowLayer`, compiled in this repository).  If `S` is
consistent and every profile of `C` is lawful on the old cells, with values at most a largest
member of `G`, whose members are self-visible at `K` and include `⊥`, then the LOW layer is
consistent: the LOW row of every profile is a lawful section of the layer
(`Scheme.isLawful_lowRow`).  On the old cells it is the profile; at a new cell its locality is the
identity capped at the agreement height, by the ultrametric inequality
(`Scheme.min_lowRow_agreementHeight`); availability at the full face holds at the cell of the
profile itself, read at the largest member of `G`.  The layer is well formed and, when the
profiles and `G` lie below `ω²`, coded (`Scheme.isWellFormed_lowLayer`, `Scheme.isCoded_lowLayer`).
No strong coding of the rows of `S` is used.

**Completeness at the layer** (`Scheme.exists_gradedIndex_eq_lowLayer`): when `C` is nonempty,
`(univ, K)` is the graded index of a cell; below it, the graded faces are those of `S`.

**Extension of a whole old section at a lowered donor top**
(`Scheme.not_isLawfulBelow_lowLayer_of_lowered`, compiled in this repository).  Let every profile
of `C` be LOW and let `a ∈ C` have donor maximum below a cap `c ≤` its cutoff.  No labelling lawful
below `(univ, K)` in the layer reads the owner (of grade `K`) and the lost top above `c`, a donor
top at `c`, the proper donor fields as `a`, and the cell of `a` at least at `c`.  So a lawful
section of all the old cells that keeps the owner and the lost top above `c` and lowers a donor
top to `c` has no extension through the new cells agreeing with the row of `a` capped at `c`.
This is a fact about the rows of the layer, for every coding of its values.  It is **not** a
failure of bountifulness: bountifulness lifts from one graded face `X < (univ, K)`, and no such
face contains both the owner (grade `K`, scope the private face) and a donor top through the new
point (its scope is not in the private face), so a lift may choose the owner and the lost top
itself, at or near the cap.  Over the profile tower the lift is compiled when the donor has a top
of grade `K` (`ProfileTower.Lvl.Good.cappedLift_lowS_seed`), and the completed display carries a
LOW layer (`ProfileTower.isLowLayer_lowDisplay`, in
`VaughtConjecture.Continuation.LowDisplayLayer`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} (S : Scheme.{u} n) (K : ℕ) (G : Finset Label.{u})
  (C : Finset (Fin S.card ⊕ Unit → Label.{u}))

/-- The profile of the `i`-th new cell (`Scheme.layerEntry`). -/
noncomputable abbrev lowEntry (i : Fin C.card) : Fin S.card ⊕ Unit → Label.{u} :=
  layerEntry C i

theorem lowEntry_mem (i : Fin C.card) : lowEntry S C i ∈ C := layerEntry_mem i

theorem exists_lowEntry_eq {a : Fin S.card ⊕ Unit → Label.{u}} (ha : a ∈ C) :
    ∃ i, lowEntry S C i = a :=
  exists_layerEntry_eq ha

/-- The **LOW row** of a profile `a` (`Scheme.layerRow` with the old cells read through
`Sum.inl`): `a` on the old cells, and on the new cell of a profile `b` the agreement height of `a`
and `b` in `G`. -/
noncomputable abbrev lowRow (a : Fin S.card ⊕ Unit → Label.{u}) :
    Fin (S.card + C.card) → Label.{u} :=
  layerRow S Sum.inl G C a

variable {S G C} in
theorem lowRow_castAdd (a : Fin S.card ⊕ Unit → Label.{u}) (d : Fin S.card) :
    lowRow S G C a (Fin.castAdd _ d) = a (Sum.inl d) :=
  layerRow_castAdd a d

variable {S G C} in
theorem lowRow_natAdd (a : Fin S.card ⊕ Unit → Label.{u}) (j : Fin C.card) :
    lowRow S G C a (Fin.natAdd _ j) = agreementHeight G a (lowEntry S C j) :=
  layerRow_natAdd a j

/-- **The LOW layer**: the catalogue layer (`Scheme.catalogueLayer`) of `C` with the old cells read
through `Sum.inl`, one cell of scope `univ` and grade `K` for each profile of `C`, whose row is the
LOW row of the profile. -/
noncomputable abbrev lowLayer
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), K) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n :=
  S.catalogueLayer K Sum.inl G C hS

variable {S K G C} {hS : ∀ d, ¬ ((univ : Finset (Fin n)), K) ≤ S.toCellScheme.gradedIndex d}

/-- **Two LOW rows agree capped at the agreement height of their profiles**
(`Scheme.min_layerRow_agreementHeight`). -/
theorem min_lowRow_agreementHeight (hG : ⊥ ∈ G) (a b : Fin S.card ⊕ Unit → Label.{u})
    (x : Fin (S.card + C.card)) :
    min (lowRow S G C a x) (agreementHeight G a b) =
      min (lowRow S G C b x) (agreementHeight G a b) :=
  min_layerRow_agreementHeight hG a b x

/-- **The LOW row of a profile is a lawful section of the LOW layer**, for a profile `a` of `C`
lawful on the old cells, when `⊥ ∈ G`, the members of `G` are self-visible at `K`, and some member
`y` of `G` lies above every member of `G` and every value of `a` (`Scheme.isLawful_layerRow`). -/
theorem isLawful_lowRow (hG : ⊥ ∈ G) (hvis : ∀ x ∈ G, IsSelfVisible K x) {y : Label.{u}}
    (hy : y ∈ G) (hmax : ∀ x ∈ G, x ≤ y) {a : Fin S.card ⊕ Unit → Label.{u}} (ha : a ∈ C)
    (hlaw : S.rows.IsLawful fun d ↦ a (Sum.inl d)) (hay : ∀ f, a f ≤ y) :
    (S.lowLayer K G C hS).rows.IsLawful (lowRow S G C a) :=
  isLawful_layerRow hG hvis hy hmax ha hlaw hay

/-- **The LOW layer is consistent**, under the hypotheses of `Scheme.isLawful_lowRow` for every
profile of `C` (`Scheme.isConsistent_catalogueLayer`). -/
theorem isConsistent_lowLayer (hcons : S.rows.IsConsistent) (hG : ⊥ ∈ G)
    (hvis : ∀ x ∈ G, IsSelfVisible K x) {y : Label.{u}} (hy : y ∈ G) (hmax : ∀ x ∈ G, x ≤ y)
    (hC : ∀ a ∈ C, S.rows.IsLawful (fun d ↦ a (Sum.inl d)) ∧ ∀ f, a f ≤ y) :
    (S.lowLayer K G C hS).rows.IsConsistent :=
  isConsistent_catalogueLayer hcons hG hvis hy hmax hC

/-- **The LOW layer is well formed** when `(univ, K)` is a graded face. -/
theorem isWellFormed_lowLayer (hwf : S.IsWellFormed) (hK0 : 0 < K) (hKn : K ≤ n) :
    (S.lowLayer K G C hS).IsWellFormed :=
  isWellFormed_catalogueLayer hwf hK0 hKn

/-- **The LOW layer is coded** when the profiles and `G` lie below `ω ^ 2`. -/
theorem isCoded_lowLayer (hc : S.IsCoded) (hG : ⊥ ∈ G)
    (hGω : ∀ x ∈ G, x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hCω : ∀ a ∈ C, ∀ f, a f < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})) :
    (S.lowLayer K G C hS).IsCoded :=
  isCoded_catalogueLayer hc hG hGω hCω

/-- **Completeness at the layer**: when `C` is nonempty, `(univ, K)` is the graded index of a
new cell. -/
theorem exists_gradedIndex_eq_lowLayer (hC : C.Nonempty) :
    ∃ s, (S.lowLayer K G C hS).toCellScheme.gradedIndex s = (univ, K) :=
  exists_gradedIndex_eq_catalogueLayer hC

/-- **The LOW layer reads an old cell at the profile**: the new cell of a profile reads every old
cell of grade at most `K` at the profile (`Scheme.rowAt_catalogueLayer_castAdd`). -/
theorem rowAt_lowLayer_castAdd (i : Fin C.card) {d : Fin S.card}
    (hd : S.toCellScheme.grade d ≤ K) :
    (S.lowLayer K G C hS).rowAt (Fin.natAdd S.card i) (Fin.castAdd C.card d) =
      lowEntry S C i (Sum.inl d) :=
  rowAt_catalogueLayer_castAdd i hd

/-- **The LOW layer reads a new cell at the agreement height** of the two profiles. -/
theorem rowAt_lowLayer_natAdd (i j : Fin C.card) :
    (S.lowLayer K G C hS).rowAt (Fin.natAdd S.card i) (Fin.natAdd S.card j) =
      agreementHeight G (lowEntry S C i) (lowEntry S C j) := by
  have hmem : Fin.natAdd S.card j ∈ (S.lowLayer K G C hS).toCellScheme.below
      ((S.lowLayer K G C hS).toCellScheme.gradedIndex (Fin.natAdd S.card i)) := by
    rw [CellScheme.mem_below]
    change (S.appendFullCellsScheme K C.card).gradedIndex (Fin.natAdd S.card j) ≤
      (S.appendFullCellsScheme K C.card).gradedIndex (Fin.natAdd S.card i)
    rw [appendFullCellsScheme_gradedIndex_natAdd, appendFullCellsScheme_gradedIndex_natAdd]
  rw [rowAt_of_mem hmem]
  exact (appendFullCells_row_natAdd (S := S) (k := K) (M := C.card)
    (r := fun i ↦ lowRow S G C (lowEntry S C i)) (h := hS) i _).trans (layerRow_natAdd _ j)

end VaughtConjecture.Scheme

/-! ### Lowering a donor top above the donor maximum -/

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} {S : Scheme.{u} n} {K : ℕ} {G : Finset Label.{u}}
  {C : Finset (Fin S.card ⊕ Unit → Label.{u})}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), K) ≤ S.toCellScheme.gradedIndex d}

/-- A cell of the LOW layer of graded index `(univ, K)` is new
(`Scheme.exists_eq_natAdd_of_gradedIndex_catalogueLayer`). -/
theorem exists_natAdd_eq_lowLayer {s : Fin (S.lowLayer K G C hS).card}
    (hs : (S.lowLayer K G C hS).toCellScheme.gradedIndex s = (univ, K)) :
    ∃ i, Fin.natAdd S.card i = s := by
  obtain ⟨i, rfl⟩ := exists_eq_natAdd_of_gradedIndex_catalogueLayer hs
  exact ⟨i, rfl⟩

local notation "𝓛" => Scheme.lowLayer S K G C hS

/-- **No extension of a whole old section with a lowered donor top.**  Let every profile of `C`
be LOW (for proper donor fields `N`, donor tops `T`, owner `o`, lost top `r` and the cutoff),
and let `a ∈ C` with donor maximum below a cap `c ≤ a β`.  Then no labelling `p'` lawful below
`(univ, K)` in the LOW layer reads the owner (of grade `K`) and the lost top strictly above `c`,
a donor top `x` at `c`, the proper donor fields as `a`, and the new cell of `a` at least at `c`.
Availability at the owner gives a new cell `u` read above `c`; locality at `u` reads the old
cells through the profile `e` of `u`.  If `e` is active, it reads `x` at least at the frontier,
above `c`; if not, the agreement height of `e` and `a`, read at least at `c`, is either above the
donor maximum of `a`, where `e` agrees with `a` on the proper donor fields and the cutoff and is
active, or at most it, where `e` reads a proper donor field at least at `c`.  A fact about the rows
of the layer, for every coding.  It is not a failure of bountifulness: no graded face below
`(univ, K)` contains both the owner and a donor top through the new point, so a capped lift from
a graded face may choose the owner and the lost top itself. -/
theorem not_isLawfulBelow_lowLayer_of_lowered {N : Finset (Fin S.card ⊕ Unit)}
    {T : Set (Fin S.card ⊕ Unit)} {o r x : Fin S.card}
    (hC : ∀ e ∈ C, IsLowAt K N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) e) (hG : ⊥ ∈ G)
    (hgo : S.toCellScheme.grade o = K) (hgr : S.toCellScheme.grade r ≤ K)
    (hgx : S.toCellScheme.grade x ≤ K) (hxT : Sum.inl x ∈ T)
    (hN : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ S.toCellScheme.grade d ≤ K)
    {i : Fin C.card} {c : Label.{u}} (hM : donorMax N (lowEntry S C i) < c)
    (hcβ : c ≤ lowEntry S C i (Sum.inr ())) {p' : Fin (𝓛).card → Label.{u}}
    (hp' : (𝓛).rows.IsLawfulBelow (univ, K) fun d ↦ p' d)
    (hpo : c < p' (Fin.castAdd C.card o)) (hpr : c < p' (Fin.castAdd C.card r))
    (hpx : p' (Fin.castAdd C.card x) = c)
    (hpN : ∀ d, Sum.inl d ∈ N → p' (Fin.castAdd C.card d) = lowEntry S C i (Sum.inl d))
    (hpi : c ≤ p' (Fin.natAdd S.card i)) : False := by
  set a := lowEntry S C i with ha_def
  obtain ⟨-, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hp'
  have hbelow_old {d : Fin S.card} (hd : S.toCellScheme.grade d ≤ K) :
      Fin.castAdd C.card d ∈ (𝓛).toCellScheme.below (univ, K) :=
    ⟨subset_univ _, (appendFullCellsScheme_grade_castAdd S K _ d).trans_le hd⟩
  have hbelow_new (j : Fin C.card) : Fin.natAdd S.card j ∈ (𝓛).toCellScheme.below (univ, K) :=
    (appendFullCellsScheme_gradedIndex_natAdd S K _ j).le
  -- availability at the owner: a new cell `u` read at least as the owner
  obtain ⟨u, hu, hou⟩ := havail (Fin.castAdd C.card o) (Fin.natAdd S.card i) (hbelow_new i)
    (by simp) (by simp [hgo])
  rw [appendFullCellsScheme_gradedIndex_natAdd] at hu
  obtain ⟨j, rfl⟩ := exists_natAdd_eq_lowLayer hu
  set e := lowEntry S C j with he_def
  set v := p' (Fin.natAdd S.card j) with hv_def
  have hcv : c < v := hpo.trans_le hou
  -- locality at `u`
  obtain ⟨g, σ, hσ, heq⟩ := hloc _ (hbelow_new j)
  have hmem (y : Fin (𝓛).card) (hy : y ∈ (𝓛).toCellScheme.below (univ, K)) :
      y ∈ (𝓛).toCellScheme.below ((𝓛).toCellScheme.gradedIndex (Fin.natAdd S.card j)) := by
    rw [show (𝓛).toCellScheme.gradedIndex (Fin.natAdd S.card j) = (univ, K) from
      appendFullCellsScheme_gradedIndex_natAdd S K _ j]
    exact hy
  have hread (y : Fin (𝓛).card) (hy : y ∈ (𝓛).toCellScheme.below (univ, K)) :
      min (p' y) v =
        min (σ ((𝓛).rowAt (Fin.natAdd S.card j) y)) (g ((𝓛).toCellScheme.grade y)) := by
    rw [rowAt_of_mem (hmem y hy)]
    exact heq ⟨y, hmem y hy⟩
  have hgK : v ≤ g K := by
    have h := hread _ (hbelow_new j)
    rw [min_self] at h
    have hgr : (𝓛).toCellScheme.grade (Fin.natAdd S.card j) = K :=
      appendFullCellsScheme_grade_natAdd S K _ j
    rw [hgr] at h
    exact h.trans_le (min_le_right _ _)
  have hg (y : Fin (𝓛).card) (hy : y ∈ (𝓛).toCellScheme.below (univ, K)) :
      v ≤ g ((𝓛).toCellScheme.grade y) := hgK.trans (hσ.antitone hy.2)
  -- reading the old cells through `e`
  have hold {d : Fin S.card} (hd : S.toCellScheme.grade d ≤ K) :
      min (p' (Fin.castAdd C.card d)) v = min (σ (e (Sum.inl d))) (g ((𝓛).toCellScheme.grade
        (Fin.castAdd C.card d))) := by
    rw [hread _ (hbelow_old hd), rowAt_lowLayer_castAdd j hd]
  have hlow_exact {d : Fin S.card} (hd : S.toCellScheme.grade d ≤ K)
      (hlt : p' (Fin.castAdd C.card d) < v) : σ (e (Sum.inl d)) = p' (Fin.castAdd C.card d) := by
    have h := hold hd
    rw [min_eq_left hlt.le] at h
    have hgd := hg _ (hbelow_old hd)
    rcases le_total (σ (e (Sum.inl d))) (g ((𝓛).toCellScheme.grade (Fin.castAdd C.card d))) with
      h' | h'
    · rw [min_eq_left h'] at h; exact h.symm
    · rw [min_eq_right h'] at h; exact absurd (h ▸ hlt) (not_lt.mpr hgd)
  have hhigh {d : Fin S.card} (hd : S.toCellScheme.grade d ≤ K)
      (hlt : c < p' (Fin.castAdd C.card d)) : c < σ (e (Sum.inl d)) := by
    have h := hold hd
    have hgd := hg _ (hbelow_old hd)
    by_contra hle
    have h1 : min (σ (e (Sum.inl d))) (g ((𝓛).toCellScheme.grade (Fin.castAdd C.card d))) ≤ c :=
      (min_le_left _ _).trans (not_lt.mp hle)
    rw [← h] at h1
    exact (lt_min hlt hcv).not_ge h1
  have hσx : σ (e (Sum.inl x)) = c := by
    rw [← hpx]; exact hlow_exact hgx (by rw [hpx]; exact hcv)
  have hσo : c < σ (e (Sum.inl o)) := hhigh hgo.le hpo
  have hσr : c < σ (e (Sum.inl r)) := hhigh hgr hpr
  -- the profile `e` is not active
  have hinact : ¬ donorMax N e < e (Sum.inr ()) := by
    intro hact
    have hfx := (le_max_right _ _).trans (hC e (lowEntry_mem S C j) hact _ hxT)
    have hfr : min (e (Sum.inl o)) (e (Sum.inl r)) ≤ frontier K (Sum.inl o) (Sum.inl r) e :=
      min_le_min le_rfl (le_visibilityReplace (by omega) _)
    have := hσ.monotone (hfr.trans hfx)
    rw [hσ.monotone.map_min, hσx] at this
    exact (lt_min hσo hσr).not_ge this
  -- the agreement height of `e` and `a` is read at least at `c`
  have hκ : c ≤ σ (agreementHeight G e a) := by
    have h := hread _ (hbelow_new i)
    rw [rowAt_lowLayer_natAdd] at h
    have h1 : c ≤ min (p' (Fin.natAdd S.card i)) v := le_min hpi hcv.le
    rw [h] at h1
    exact h1.trans (min_le_left _ _)
  have hag := (agreementHeight_spec hG e a).2
  set κ := agreementHeight G e a
  by_cases hMκ : donorMax N a < κ
  · -- `e` agrees with `a` on the proper donor fields and on the cutoff: it is active
    have hNe : ∀ f ∈ N, e f = a f := fun f hf ↦
      eq_of_min_eq_of_lt (hag f).symm ((le_donorMax hf).trans_lt hMκ)
    apply hinact
    rw [donorMax_congr hNe]
    refine lt_of_lt_of_le (lt_min (hM.trans_le hcβ) hMκ) ?_
    rw [← hag (Sum.inr ())]
    exact min_le_left _ _
  · -- `e` reads a proper donor field at least at `κ`, read below `c`
    rcases N.eq_empty_or_nonempty with hNe | hNe
    · rw [donorMax, hNe, sup_empty] at hMκ
      have hκb : κ = ⊥ := le_bot_iff.mp (not_lt.mp hMκ)
      rw [hκb, hσ.map_bot] at hκ
      exact (bot_le.trans_lt ((bot_le.trans_lt hM))).ne' (le_bot_iff.mp hκ) |>.elim
    · obtain ⟨f, hf, hfa⟩ := exists_mem_eq_sup N hNe a
      obtain ⟨d, rfl, hd⟩ := hN f hf
      have hef : κ ≤ e (Sum.inl d) := by
        have h := hag (Sum.inl d)
        have hκa : κ ≤ a (Sum.inl d) := by
          have := not_lt.mp hMκ
          rwa [donorMax, hfa] at this
        rw [min_eq_right hκa] at h
        exact min_eq_right_iff.mp h
      have hpd : p' (Fin.castAdd C.card d) = a (Sum.inl d) := hpN d hf
      have hdc : p' (Fin.castAdd C.card d) < c := by
        rw [hpd]; exact (le_donorMax hf).trans_lt hM
      have h1 := hlow_exact hd (hdc.trans hcv)
      have h2 := hσ.monotone hef
      rw [h1] at h2
      exact (hκ.trans h2).not_gt hdc

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Continuation.LowExtension
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowLayerScheme

/-!
# Extension through the LOW layer at a positive cap

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: bountifulness of the
layer of controllers); semantic contract, items 3, 4 and 8.

The controllers of the LOW construction [Kni26, §3.3] are a field layer whose profiles carry one
more field, the cutoff, and satisfy the LOW clause (`VaughtConjecture.Continuation.LowLayerScheme`).
This file settles the extension through the controllers at a positive cap, the step of a capped
lift into `(univ, K)` that chooses the labels of the controllers once the old cells are labelled,
and isolates the one condition the LOW clause adds to the extension of the canonical field layer
(`Scheme.exists_extension_fieldLayer`).

**The orbit-canonical LOW catalogue** (`Scheme.lowCatalogue`).  For a scheme `S`, a grade `K` and
the designations of the LOW construction (proper donor fields `N`, donor tops `T`, owner `o`, lost
top `r`, cutoff the extra field), the catalogue is the finite set of profiles with values in the
code grid with block bound `2 (N + 1)` (`N` the number of cells), lawful on the old cells, bottom at
the old cells of grade above `K`, fixed by the orbit code at `K`, and LOW.  The LOW layer over it
(`Scheme.lowLayerCat`) takes agreement heights in the grid `Scheme.lowGrid` with block bound
`2 (N + 1) + 2`.  Its rows are lawful (`Scheme.isLawful_lowRow_lowCatalogue`).  The orbit code of a
profile lawful below `(univ, K)` on the old cells, spliced with bottom above `K`, with any cutoff,
lies in the catalogue exactly when it is LOW (`Scheme.orbitCode_lowSplice_mem_lowCatalogue`): the
orbit map is a witness bounded by grade `K` (`Label.IsLowAt.map`).

**Extension at a positive cap** (`Scheme.exists_extension_lowLayer`, compiled in this repository).
Let `p` be lawful below `(univ, K)` in `S`, `a` a catalogue entry, `h` self-visible and short at `K`
with `⊥ < h`, and `p` agree with `a` capped at `h` on the old cells of grade at most `K`.  For a
cutoff `β` agreeing with that of `a` capped at `h` and such that the spliced profile `(p, β)` is
LOW, some labelling lawful below `(univ, K)` in the LOW layer reads `p` on the old cells of grade at
most `K` and agrees with the LOW row of `a` capped at `h` at every cell below `(univ, K)`, the
controllers included.  The proof is that of the canonical field layer, with the cutoff as a field:
the orbit code `b` of `(p, β)` is an entry, relative room makes it agree with `a` capped at `h`,
cutoff included (`Label.min_orbitCode_eq`), the agreement heights of `b` agree with those of `a`
capped at `h` (`Label.min_agreementHeight_eq_of_isShort`), and the LOW row of `b` read by the orbit
decoder at `h` is the extension, lawful by positive-cap transport with the LOW row of `a` as lawful
companion.

**The agreement-height bookkeeping at the controllers** (`Label.agree_of_le_agreementHeight`,
`Scheme.min_lowRow_eq_of_min_eq`).  An extension that agrees with the LOW row of `a` capped at `h`
reads the controller of `a` at least at `h`, so the profile `b` serving it agrees with `a` capped
at `h` on every field, the cutoff included; conversely two profiles agreeing capped at `h ∈ G`
have LOW rows agreeing capped at `h`.  So the cutoff of the serving profile is prescribed capped
at `h` by the anchor of the ambient section, and nothing else is.

**The cutoff and the frontier condition** (`Label.isLowAt_of_min_eq`,
`Label.donorMax_lt_of_min_eq`, `Label.frontier_le_of_min_eq`, compiled in this repository).  Let
`a` be LOW and `u` agree with `a` capped at `h` on every field.  With the cutoff of `u` at most `h`
(for instance `min (a β) h`), `u` is LOW as soon as it satisfies the **frontier condition**: when
its donor maximum is below its cutoff, every donor top is at least its frontier
`min (u o) (R_K (u r))`; the clause `u x ≥ u β` is inherited from `a`.  Conversely, when the donor
maximum of `a` is below `min (a β) h`, every profile agreeing with `a` capped at `h` is active,
whatever its cutoff, so a LOW one satisfies the frontier condition.  Hence the cutoff of the serving
profile cannot be chosen to avoid the frontier: at the tie of donor raising
(`Label.le_or_eq_of_raise`, a donor top left exactly at the cap `h = R_K M`), the LOW clause asks
that the frontier of the old labels be at most `h`.

**Exact remaining condition for the extension** (`Scheme.exists_extension_lowLayer_of_frontier`):
with the cutoff `min (a β) h`, the only hypothesis beyond those of the canonical field layer is the
frontier condition on the old labels `p`.  The steps of a capped lift that label the old cells (the
lowering of the lost top below the cap from the donor coatom,
`StageType.IsSourceGapContextAt.exists_installation_of_le_owner`, and donor raising from the
private coatom, `StageType.IsLowFamily.donorRaisingGap`) are there to make it hold; the extension
from an arbitrary boundary labelling does not hold (`Scheme.not_isLawfulBelow_lowLayer_of_lowered`).

**The capped lift from a face into the layer** (`Scheme.cappedLift_lowLayerCat`, compiled in this
repository).  For a consistent `S`, a face `C` other than `univ` and the lift of `S` from `(C, j)`
to `(univ, j)`, the LOW layer at `j + 1` lifts capped from `(C, j + 1)` to `(univ, j + 1)` as soon
as the labellings lawful below `(C, j + 1)` extend to labellings of `S` lawful below
`(univ, j + 1)`: arbitrarily at the cap `⊥`, and at a positive cap short at `j + 1` along an entry
`a` agreeing with `a` capped at the cap and satisfying the frontier condition (**the LOW step**).
It is the one-grade lift of `VaughtConjecture.Extension.OwnerCappedLift` with the boundary triple
`(C, j + 1)` three times, so that the whole old part of the lift is the LOW step; the two-coatom
triple of the canonical layers asks the extension from every boundary labelling, which fails at
a boundary labelling with a donor top at the cap below a higher frontier
(`Scheme.not_isLawfulBelow_lowLayer_of_lowered`).

**Over a level of the profile tower** (argued, not compiled).  When `S` is a good level at the grade
`j` (`ProfileTower.Lvl.Good`), the LOW step for the catalogue of this file (profiles of all the
cells of `S`) asks a capped lift of `S` from a coatom into `(univ, j + 1)` along an arbitrary
ambient lawful labelling.  Through the level lift at the grade `j`, the cells of grade `j + 1` of
the other coatom are then a union fill over the common face, which fails for a legal seed at the
grade `2` (`UnionFillCounterexample.not_unionFill_seed`); in the other order it is the two-face
lift, which fails too (`TwoFaceLiftCounterexample.not_twoFaceLift_two`).  So over the tower the LOW
layer is to be built as the next layer of the tower is (`ProfileTower.Lvl.next`): profiles on the
amalgam with the cutoff, rows through the section operator; there the LOW step is a statement
about the amalgam alone.  The extension of this file carries over except at one point: the orbit
code of an amalgam profile together with its cutoff, restricted to the amalgam, need not be
orbit-canonical, which the readability of the section operator (`ProfileTower.Lvl.Good.readable`)
asks.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

/-! ### The cutoff and the frontier condition -/

namespace VaughtConjecture.Label

open Finset

variable {X : Type*} {K : ℕ} {N : Finset X} {T : Set X} {o r β : X}

/-- **Agreement capped below the cap keeps the donor maximum**: if `u` and `a` agree capped at `h`
on the proper donor fields and the donor maximum of `u` is below `h`, the two donor maxima are
equal. -/
theorem donorMax_eq_of_min_eq {u a : X → Label.{u}} {h : Label.{u}}
    (hag : ∀ f ∈ N, min (u f) h = min (a f) h) (hM : donorMax N u < h) :
    donorMax N u = donorMax N a :=
  donorMax_congr fun f hf ↦
    (eq_of_min_eq_of_lt (hag f hf) ((le_donorMax (a := u) hf).trans_lt hM)).symm

/-- **Activity is forced by the anchor**: if `u` agrees with `a` capped at `h` on the proper donor
fields and at the cutoff, and the donor maximum of `a` is below `min (a β) h`, then the donor
maximum of `u` is below its cutoff, whatever the cutoff of `u` above `h`. -/
theorem donorMax_lt_of_min_eq {u a : X → Label.{u}} {h : Label.{u}}
    (hag : ∀ f ∈ N, min (u f) h = min (a f) h) (hβ : min (u β) h = min (a β) h)
    (hact : donorMax N a < min (a β) h) : donorMax N u < u β := by
  have hMa : donorMax N a < h := hact.trans_le (min_le_right _ _)
  have hMu : donorMax N u = donorMax N a := by
    symm
    exact donorMax_eq_of_min_eq (fun f hf ↦ (hag f hf).symm) hMa
  rw [hMu]
  exact hact.trans_le (hβ ▸ min_le_left _ _)

/-- **A LOW profile agreeing with an active anchor satisfies the frontier condition**: under
`Label.donorMax_lt_of_min_eq`, a LOW `u` has every donor top at least its frontier.  The cutoff of
`u` cannot be chosen to avoid this. -/
theorem frontier_le_of_min_eq {u a : X → Label.{u}} {h : Label.{u}}
    (hu : IsLowAt K N T o r β u) (hag : ∀ f ∈ N, min (u f) h = min (a f) h)
    (hβ : min (u β) h = min (a β) h) (hact : donorMax N a < min (a β) h) :
    ∀ x ∈ T, frontier K o r u ≤ u x := fun x hx ↦
  (le_max_right _ _).trans (hu (donorMax_lt_of_min_eq hag hβ hact) x hx)

/-- **The frontier condition suffices**: if `a` is LOW, `u` agrees with `a` capped at `h` on every
field, the cutoff of `u` is at most `h`, and every donor top of `u` is at least its frontier when
the donor maximum of `u` is below its cutoff, then `u` is LOW.  The clause `u β ≤ u x` is
inherited from `a`. -/
theorem isLowAt_of_min_eq {u a : X → Label.{u}} {h : Label.{u}} (ha : IsLowAt K N T o r β a)
    (hag : ∀ f, min (u f) h = min (a f) h) (hβh : u β ≤ h)
    (hfr : donorMax N u < u β → ∀ x ∈ T, frontier K o r u ≤ u x) :
    IsLowAt K N T o r β u := by
  intro hact x hx
  refine max_le ?_ (hfr hact x hx)
  have hMu : donorMax N u < h := hact.trans_le hβh
  have hβa : u β ≤ a β := by
    have h1 := hag β
    rw [min_eq_left hβh] at h1
    exact h1 ▸ min_le_left _ _
  have hMa : donorMax N a < a β := by
    rw [← donorMax_eq_of_min_eq (fun f _ ↦ hag f) hMu]
    exact hact.trans_le hβa
  have hax : u β ≤ a x := hβa.trans ((le_max_left _ _).trans (ha hMa x hx))
  calc u β ≤ min (a x) h := le_min hax hβh
    _ = min (u x) h := (hag x).symm
    _ ≤ u x := min_le_left _ _

end VaughtConjecture.Label

/-! ### The orbit-canonical LOW catalogue -/

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} (S : Scheme.{u} n) (K : ℕ) (N : Finset (Fin S.card ⊕ Unit))
  (T : Set (Fin S.card ⊕ Unit)) (o r : Fin S.card)

/-- The **LOW grid** at `K`: the grid with block bound `2 (N + 1) + 2`, for `N` cells. -/
noncomputable abbrev lowGrid : Finset Label.{u} := grid K (2 * (S.card + 1) + 2)

open Classical in
/-- The **orbit-canonical LOW catalogue** at `K`: the profiles of the fields (the cells and the
cutoff) with values in the code grid with block bound `2 (N + 1)`, lawful on the old cells, bottom
at the old cells of grade above `K`, fixed by the orbit code at `K`, and LOW. -/
noncomputable def lowCatalogue : Finset (Fin S.card ⊕ Unit → Label.{u}) :=
  {a ∈ Fintype.piFinset fun _ ↦ codeGrid K (2 * (S.card + 1)) |
    S.rows.IsLawful (fun d ↦ a (Sum.inl d)) ∧
      (∀ d, K < S.toCellScheme.grade d → a (Sum.inl d) = ⊥) ∧ orbitCode K a = a ∧
        IsLowAt K N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) a}

variable {S K N T o r}

/-- Membership in the LOW catalogue. -/
theorem mem_lowCatalogue {a : Fin S.card ⊕ Unit → Label.{u}} :
    a ∈ S.lowCatalogue K N T o r ↔ S.rows.IsLawful (fun d ↦ a (Sum.inl d)) ∧
      (∀ d, K < S.toCellScheme.grade d → a (Sum.inl d) = ⊥) ∧ orbitCode K a = a ∧
        IsLowAt K N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) a := by
  simp only [lowCatalogue, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun f ↦ ?_, h⟩⟩
  rw [← congrFun h.2.2.1 f]
  exact orbitMap_mem_codeGrid (by simp) _

/-- An entry of the LOW catalogue takes its values in the code grid with block bound `2 (N + 1)`.
-/
theorem mem_codeGrid_of_mem_lowCatalogue {a : Fin S.card ⊕ Unit → Label.{u}}
    (ha : a ∈ S.lowCatalogue K N T o r) (f : Fin S.card ⊕ Unit) :
    a f ∈ codeGrid K (2 * (S.card + 1)) := by
  rw [← congrFun (mem_lowCatalogue.mp ha).2.2.1 f]
  exact orbitMap_mem_codeGrid (by simp) _

/-- The LOW grid contains `⊥`. -/
theorem bot_mem_lowGrid : (⊥ : Label.{u}) ∈ S.lowGrid K := bot_mem_grid _ _

/-- The members of the LOW grid and the values of the entries are at most its ceiling. -/
theorem le_ceiling_of_mem_lowCatalogue {a : Fin S.card ⊕ Unit → Label.{u}}
    (ha : a ∈ S.lowCatalogue K N T o r) (f : Fin S.card ⊕ Unit) :
    a f ≤ gridPoint K (2 * (S.card + 1) + 2) :=
  le_gridPoint_of_mem_codeGrid (codeGrid_mono (by omega) (mem_codeGrid_of_mem_lowCatalogue ha f))

variable (S K N T o r) in
/-- **The LOW layer over the orbit-canonical LOW catalogue.** -/
noncomputable abbrev lowLayerCat
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), K) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n :=
  S.lowLayer K (S.lowGrid K) (S.lowCatalogue K N T o r) hS

variable {hS : ∀ d, ¬ ((univ : Finset (Fin n)), K) ≤ S.toCellScheme.gradedIndex d}

/-- **The LOW row of an entry of the LOW catalogue is a lawful section of the layer.** -/
theorem isLawful_lowRow_lowCatalogue {a : Fin S.card ⊕ Unit → Label.{u}}
    (ha : a ∈ S.lowCatalogue K N T o r) :
    (S.lowLayerCat K N T o r hS).rows.IsLawful
      (lowRow S (S.lowGrid K) (S.lowCatalogue K N T o r) a) :=
  isLawful_lowRow (bot_mem_grid _ _) (fun _ hx ↦ isSelfVisible_of_mem_grid hx)
    (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx) ha
    (mem_lowCatalogue.mp ha).1 (le_ceiling_of_mem_lowCatalogue ha)

/-- **The LOW layer over the LOW catalogue is consistent.** -/
theorem isConsistent_lowLayerCat (hcons : S.rows.IsConsistent) :
    (S.lowLayerCat K N T o r hS).rows.IsConsistent :=
  isConsistent_lowLayer hcons (bot_mem_grid _ _) (fun _ hx ↦ isSelfVisible_of_mem_grid hx)
    (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx) fun _ ha ↦
      ⟨(mem_lowCatalogue.mp ha).1, le_ceiling_of_mem_lowCatalogue ha⟩

/-! ### Spliced profiles -/

variable (S K) in
/-- The **spliced profile** of a labelling `p` of the old cells and a cutoff `β`: `p` at the old
cells of grade at most `K`, `⊥` above, and `β` at the cutoff. -/
noncomputable def lowSplice (p : Fin S.card → Label.{u}) (β : Label.{u}) :
    Fin S.card ⊕ Unit → Label.{u} :=
  Sum.elim (S.toCellScheme.splice K (fun _ ↦ ⊥) p) fun _ ↦ β

@[simp] theorem lowSplice_inr (p : Fin S.card → Label.{u}) (β : Label.{u}) (z : Unit) :
    S.lowSplice K p β (Sum.inr z) = β := rfl

theorem lowSplice_inl_of_le (p : Fin S.card → Label.{u}) (β : Label.{u}) {d : Fin S.card}
    (hd : S.toCellScheme.grade d ≤ K) : S.lowSplice K p β (Sum.inl d) = p d := by
  simp only [lowSplice, Sum.elim_inl]
  exact CellScheme.splice_of_le hd

theorem lowSplice_inl_of_lt (p : Fin S.card → Label.{u}) (β : Label.{u}) {d : Fin S.card}
    (hd : K < S.toCellScheme.grade d) : S.lowSplice K p β (Sum.inl d) = ⊥ := by
  simp only [lowSplice, Sum.elim_inl]
  exact CellScheme.splice_of_lt hd

/-- **The orbit code of a LOW spliced profile is an entry of the LOW catalogue**, for `p` lawful
below `(univ, K)`: the orbit map is a witness bounded by grade `K`, so it keeps lawfulness on the
old cells and the LOW clause, and the orbit code is idempotent. -/
theorem orbitCode_lowSplice_mem_lowCatalogue {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, K) fun d ↦ p d) {β : Label.{u}}
    (hlow : IsLowAt K N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) (S.lowSplice K p β)) :
    orbitCode K (S.lowSplice K p β) ∈ S.lowCatalogue K N T o r := by
  set t := S.lowSplice K p β with ht
  set s := S.toCellScheme.splice K (fun _ ↦ ⊥) p with hs
  have hts (d : Fin S.card) : t (Sum.inl d) = s d := rfl
  have hbot (d : Fin S.card) (hd : K < S.toCellScheme.grade d) :
      orbitCode K t (Sum.inl d) = ⊥ := by
    rw [orbitCode_eq_bot_iff]
    exact lowSplice_inl_of_lt p β hd
  -- the mapped splice, lawful below `(univ, K)` and bottom above `K`
  set m : Fin S.card → Label.{u} := fun d ↦ orbitMap K t (s d) with hm
  have hml : S.rows.IsLawfulBelow (univ, K) fun d ↦ m d :=
    ((isLawful_splice_bot hp).isLawfulBelow _).map_of_apply_eq_bot (fun d ↦ d.2.2)
      (isWitness_orbitMap K t) fun _ ↦ orbitMap_eq_bot_iff.mp
  have heq : S.toCellScheme.splice K (fun _ ↦ ⊥) m = m := by
    funext d
    by_cases hd : S.toCellScheme.grade d ≤ K
    · exact CellScheme.splice_of_le hd
    · rw [CellScheme.splice_of_lt (not_le.mp hd)]
      exact (hbot d (not_le.mp hd)).symm
  refine mem_lowCatalogue.mpr ⟨?_, hbot, orbitCode_orbitCode, ?_⟩
  · have := isLawful_splice_bot hml
    rw [heq] at this
    exact this
  · exact hlow.map (isWitness_orbitMap K t) (stepSuppressor_of_le le_rfl)

/-! ### The agreement-height bookkeeping at the controllers -/

/-- **Two profiles agreeing capped at a member `h` of the grid have LOW rows agreeing capped at
`h`**: the agreement height of the two profiles is at least `h`. -/
theorem min_lowRow_eq_of_min_eq {G : Finset Label.{u}} {C : Finset (Fin S.card ⊕ Unit → Label.{u})}
    (hG : ⊥ ∈ G) {h : Label.{u}} (hh : h ∈ G) {a b : Fin S.card ⊕ Unit → Label.{u}}
    (hab : ∀ f, min (a f) h = min (b f) h) (x : Fin (S.card + C.card)) :
    min (lowRow S G C a x) h = min (lowRow S G C b x) h := by
  have hle : h ≤ agreementHeight G a b := le_agreementHeight hh hab
  have h1 := min_lowRow_agreementHeight (C := C) hG a b x
  calc min (lowRow S G C a x) h
      = min (min (lowRow S G C a x) (agreementHeight G a b)) h := by
        rw [min_assoc, min_eq_right hle]
    _ = min (lowRow S G C b x) h := by rw [h1, min_assoc, min_eq_right hle]

end VaughtConjecture.Scheme

namespace VaughtConjecture.Label

variable {ι : Type*} [Fintype ι]

/-- **The serving profile agrees with the anchor capped at the cap, cutoff included**: if a
labelling reads the agreement height of `b` and `a` in `G` at least at `h` (the reading of the
controller of `a`, whose own entry is the ceiling), then `b` and `a` agree capped at `h` on every
field. -/
theorem agree_of_le_agreementHeight {G : Finset Label.{u}} (hG : ⊥ ∈ G) {a b : ι → Label.{u}}
    {h : Label.{u}} (hle : h ≤ agreementHeight G b a) (f : ι) : min (b f) h = min (a f) h := by
  have h1 := (agreementHeight_spec hG b a).2 f
  calc min (b f) h = min (min (b f) (agreementHeight G b a)) h := by
        rw [min_assoc, min_eq_right hle]
    _ = min (a f) h := by rw [h1, min_assoc, min_eq_right hle]

end VaughtConjecture.Label

/-! ### Extension at a positive cap -/

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} {S : Scheme.{u} n} {K : ℕ} {N : Finset (Fin S.card ⊕ Unit)}
  {T : Set (Fin S.card ⊕ Unit)} {o r : Fin S.card}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), K) ≤ S.toCellScheme.gradedIndex d}

local notation "𝓛" => Scheme.lowLayerCat S K N T o r hS
local notation "ρ" => lowRow S (S.lowGrid K) (S.lowCatalogue K N T o r)

/-- An old cell of grade at most `K` lies below `(univ, K)` in the LOW layer. -/
theorem castAdd_mem_below_lowLayerCat {d : Fin S.card} (hd : S.toCellScheme.grade d ≤ K) :
    Fin.castAdd (S.lowCatalogue K N T o r).card d ∈ (𝓛).toCellScheme.below (univ, K) :=
  ⟨subset_univ _, (appendFullCellsScheme_grade_castAdd S K _ d).trans_le hd⟩

/-- **Extension through the LOW layer at a positive cap.**  Let `p` be lawful below `(univ, K)`
in `S`, `a` an entry of the LOW catalogue, `h` self-visible and short at `K` with `⊥ < h`, `p`
agreeing with `a` capped at `h` at the old cells of grade at most `K`, and `β` a cutoff agreeing
with that of `a` capped at `h` such that the spliced profile `(p, β)` is LOW.  Some labelling lawful
below `(univ, K)` in the LOW layer reads `p` at the old cells of grade at most `K` and agrees with
the LOW row of `a` capped at `h` at every cell below `(univ, K)`: the LOW row of the orbit code
`b` of `(p, β)`, read by the orbit decoder at `h`. -/
theorem exists_extension_lowLayer {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, K) fun d ↦ p d) {a : Fin S.card ⊕ Unit → Label.{u}}
    (ha : a ∈ S.lowCatalogue K N T o r) {h : Label.{u}} (hh : IsSelfVisible K h)
    (hs : IsShort K h) (hbot : ⊥ < h)
    (hag : ∀ d, S.toCellScheme.grade d ≤ K → min (p d) h = min (a (Sum.inl d)) h)
    {β : Label.{u}} (hβ : min β h = min (a (Sum.inr ())) h)
    (hlow : IsLowAt K N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) (S.lowSplice K p β)) :
    ∃ q : (𝓛).toCellScheme.below (univ, K) → Label.{u},
      (𝓛).rows.IsLawfulBelow (univ, K) q ∧
        (∀ d (hd : S.toCellScheme.grade d ≤ K), q ⟨_, castAdd_mem_below_lowLayerCat hd⟩ = p d) ∧
          ∀ x, min (q x) h = min (ρ a x) h := by
  set t := S.lowSplice K p β with ht_def
  set b := orbitCode K t with hb_def
  have hb : b ∈ S.lowCatalogue K N T o r := orbitCode_lowSplice_mem_lowCatalogue hp hlow
  obtain ⟨-, haup, haa, -⟩ := mem_lowCatalogue.mp ha
  -- the spliced profile agrees with `a` capped at `h` on every field, the cutoff included
  have hagt (f : Fin S.card ⊕ Unit) : min (t f) h = min (a f) h := by
    rcases f with d | z
    · by_cases hd : S.toCellScheme.grade d ≤ K
      · rw [ht_def, lowSplice_inl_of_le p β hd]
        exact hag d hd
      · rw [ht_def, lowSplice_inl_of_lt p β (not_le.mp hd), haup d (not_le.mp hd)]
    · exact hβ
  -- relative room, and its transfer to the agreement heights
  have hba (f : Fin S.card ⊕ Unit) : min (b f) h = min (a f) h :=
    min_orbitCode_eq hh hs haa hagt f
  have hrowh (x : Fin (S.card + (S.lowCatalogue K N T o r).card)) :
      min (ρ b x) h = min (ρ a x) h := by
    induction x using Fin.addCases with
    | left d => rw [lowRow_castAdd, lowRow_castAdd]; exact hba _
    | right j =>
      rw [lowRow_natAdd, lowRow_natAdd]
      exact min_agreementHeight_eq_of_isShort hh hs
        (fun f ↦ ⟨codeGrid_mono (by omega) (mem_codeGrid_of_mem_lowCatalogue hb f),
          codeGrid_mono (by omega) (mem_codeGrid_of_mem_lowCatalogue ha f)⟩) hba _
  -- the decoder reads the old cells literally and keeps the cap at the agreement heights
  have hread (f : Fin S.card ⊕ Unit) : orbitDecoder K t h (b f) = t f :=
    orbitDecoder_orbitCode (fun e ↦ (hba e).trans (hagt e).symm) f
  have hcapr (x : Fin (S.card + (S.lowCatalogue K N T o r).card)) :
      min (orbitDecoder K t h (ρ b x)) h = min (ρ a x) h := by
    induction x using Fin.addCases with
    | left d => rw [lowRow_castAdd, lowRow_castAdd, hread]; exact hagt _
    | right j =>
      rw [min_orbitDecoder_eq (by
          rw [lowRow_natAdd]
          exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1)]
      exact hrowh _
  refine ⟨fun x ↦ orbitDecoder K t h (ρ b x), ?_, fun d hd ↦ ?_, fun x ↦ hcapr x.1⟩
  · exact ((isLawful_lowRow_lowCatalogue (hS := hS) hb).isLawfulBelow _).map_of_min_eq
      ((isLawful_lowRow_lowCatalogue (hS := hS) ha).isLawfulBelow _) (fun x ↦ x.2.2)
      (isWitness_orbitDecoder hh hbot.ne') hbot.ne' fun x ↦ hcapr x.1
  · change orbitDecoder K t h (ρ b (Fin.castAdd _ d)) = p d
    rw [lowRow_castAdd, hread, ht_def, lowSplice_inl_of_le p β hd]

/-- **Extension through the LOW layer under the frontier condition.**  Under the hypotheses of
`Scheme.exists_extension_lowLayer` on `p`, `a` and `h`, with the cutoff `min (a β) h`, the only
remaining hypothesis is the **frontier condition** on the old labels: when the donor maximum of the
spliced profile is below `min (a β) h`, every donor top is at least its frontier.  The LOW clause
of the spliced profile then follows from that of `a` (`Label.isLowAt_of_min_eq`). -/
theorem exists_extension_lowLayer_of_frontier {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, K) fun d ↦ p d) {a : Fin S.card ⊕ Unit → Label.{u}}
    (ha : a ∈ S.lowCatalogue K N T o r) {h : Label.{u}} (hh : IsSelfVisible K h)
    (hs : IsShort K h) (hbot : ⊥ < h)
    (hag : ∀ d, S.toCellScheme.grade d ≤ K → min (p d) h = min (a (Sum.inl d)) h)
    (hfr : donorMax N (S.lowSplice K p (min (a (Sum.inr ())) h)) < min (a (Sum.inr ())) h →
      ∀ x ∈ T, frontier K (Sum.inl o) (Sum.inl r) (S.lowSplice K p (min (a (Sum.inr ())) h)) ≤
        S.lowSplice K p (min (a (Sum.inr ())) h) x) :
    ∃ q : (𝓛).toCellScheme.below (univ, K) → Label.{u},
      (𝓛).rows.IsLawfulBelow (univ, K) q ∧
        (∀ d (hd : S.toCellScheme.grade d ≤ K), q ⟨_, castAdd_mem_below_lowLayerCat hd⟩ = p d) ∧
          ∀ x, min (q x) h = min (ρ a x) h := by
  obtain ⟨-, haup, -, hlowa⟩ := mem_lowCatalogue.mp ha
  have hβ : min (min (a (Sum.inr ())) h) h = min (a (Sum.inr ())) h := by
    rw [min_assoc, min_self]
  refine exists_extension_lowLayer hp ha hh hs hbot hag hβ
    (isLowAt_of_min_eq hlowa (fun f ↦ ?_) (min_le_right _ _) hfr)
  rcases f with d | z
  · by_cases hd : S.toCellScheme.grade d ≤ K
    · rw [lowSplice_inl_of_le p _ hd]
      exact hag d hd
    · rw [lowSplice_inl_of_lt p _ (not_le.mp hd), haup d (not_le.mp hd)]
  · exact hβ

/-- **Extension through the LOW layer at the cap `⊥`**: every labelling lawful below `(univ, K)`
in `S` extends, unchanged at the old cells of grade at most `K`, to a labelling lawful below
`(univ, K)` in the LOW layer: the LOW row of the orbit code of the spliced profile with cutoff `⊥`
(inactive, so LOW), read by the orbit decoder at the least grid point. -/
theorem exists_isLawfulBelow_lowLayerCat {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, K) fun d ↦ p d) :
    ∃ q : (𝓛).toCellScheme.below (univ, K) → Label.{u},
      (𝓛).rows.IsLawfulBelow (univ, K) q ∧
        ∀ d (hd : S.toCellScheme.grade d ≤ K), q ⟨_, castAdd_mem_below_lowLayerCat hd⟩ = p d := by
  set t := S.lowSplice K p ⊥ with ht_def
  have hlow : IsLowAt K N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) t := fun hact ↦
    absurd (hact.trans_le (le_of_eq (lowSplice_inr p ⊥ ()))) not_lt_bot
  have hb := orbitCode_lowSplice_mem_lowCatalogue hp hlow
  refine ⟨fun x ↦ orbitDecoder K t (gridPoint K 0) (ρ (orbitCode K t) x),
    ((isLawful_lowRow_lowCatalogue (hS := hS) hb).isLawfulBelow _).map_of_apply_eq_bot
      (fun x ↦ x.2.2) (isWitness_orbitDecoder (isSelfVisible_gridPoint K 0) (gridPoint_ne_bot K 0))
      fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot K 0), fun d hd ↦ ?_⟩
  change orbitDecoder K t (gridPoint K 0) (ρ (orbitCode K t) (Fin.castAdd _ d)) = p d
  rw [lowRow_castAdd, orbitDecoder_orbitCode (fun e ↦ min_orbitCode_gridPoint_zero e), ht_def,
    lowSplice_inl_of_le p ⊥ hd]

/-- **The values of a LOW row lie in the code grid** with block bound `2 (N + 1) + 2`: the entry on
the old cells, grid points on the controllers.  So the LOW rows are short at `K` and never the
formal top. -/
theorem lowRow_mem_codeGrid {a : Fin S.card ⊕ Unit → Label.{u}}
    (ha : a ∈ S.lowCatalogue K N T o r) (x : Fin (S.card + (S.lowCatalogue K N T o r).card)) :
    ρ a x ∈ codeGrid K (2 * (S.card + 1) + 2) := by
  induction x using Fin.addCases with
  | left d =>
    rw [lowRow_castAdd]
    exact codeGrid_mono (by omega) (mem_codeGrid_of_mem_lowCatalogue ha _)
  | right j =>
    rw [lowRow_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

end VaughtConjecture.Scheme

/-! ### The capped lift into the layer from a coatom -/

namespace VaughtConjecture.Scheme

open Finset Label CellScheme

variable {n : ℕ} {S : Scheme.{u} n} {j : ℕ} {N : Finset (Fin S.card ⊕ Unit)}
  {T : Set (Fin S.card ⊕ Unit)} {o r : Fin S.card}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), j + 1) ≤ S.toCellScheme.gradedIndex d}

local notation "𝓛" => Scheme.lowLayerCat S (j + 1) N T o r hS
local notation "ρ" => lowRow S (S.lowGrid (j + 1)) (S.lowCatalogue (j + 1) N T o r)

/-- **The capped lift from a face into the LOW layer reduces to the old cells.**  Let `S` be
consistent, `C` a face other than `univ` with a cell of graded index `(C, j + 1)` in the layer,
the LOW catalogue nonempty, and `S` lift capped from `(C, j)` to `(univ, j)`.  Suppose:

* at the cap `⊥`, every labelling lawful below `(C, j + 1)` in the layer is, on the old cells
  below `(C, j + 1)`, a labelling of `S` lawful below `(univ, j + 1)`;
* (**the LOW step**) at every entry `a` and every cap `h` self-visible and short at `j + 1` with
  `⊥ < h`, every labelling `w` lawful below `(C, j + 1)` in the layer agreeing there with the LOW
  row of `a` capped at `h` is, on the old cells below `(C, j + 1)`, a labelling `p` of `S` lawful
  below `(univ, j + 1)` that agrees with `a` capped at `h` at the old cells of grade at most
  `j + 1` and satisfies the frontier condition at the cutoff `min (a β) h`.

Then the LOW layer lifts capped from `(C, j + 1)` to `(univ, j + 1)`.  This is the one-grade lift
`CellScheme.Rows.cappedLift_of_boundary_short` with the boundary triple `(C, j + 1)` three times:
the extension from the boundary is the labelling of the old cells given by the two hypotheses,
followed by the extension through the controllers (`Scheme.exists_isLawfulBelow_lowLayerCat` at
`⊥`, `Scheme.exists_extension_lowLayer_of_frontier` at a positive cap along the row of a serving
controller); the LOW rows are lawful, short at `j + 1` and never the formal top. -/
theorem cappedLift_lowLayerCat (hcons : S.rows.IsConsistent) {C : Finset (Fin n)}
    (hC : C ≠ univ) (hX : ∃ c, (𝓛).toCellScheme.gradedIndex c = (C, j + 1))
    (hne : (S.lowCatalogue (j + 1) N T o r).Nonempty)
    (hlift : S.rows.CappedLift (X := (C, j)) (Y := ((univ : Finset (Fin n)), j))
      ⟨subset_univ _, le_rfl⟩)
    (hbot : ∀ w : Fin (𝓛).card → Label.{u}, (𝓛).rows.IsLawfulBelow (C, j + 1) (fun d ↦ w d) →
      ∃ p : Fin S.card → Label.{u}, S.rows.IsLawfulBelow (univ, j + 1) (fun d ↦ p d) ∧
        ∀ d, Fin.castAdd _ d ∈ (𝓛).toCellScheme.below (C, j + 1) → p d = w (Fin.castAdd _ d))
    (hstep : ∀ a ∈ S.lowCatalogue (j + 1) N T o r, ∀ h : Label.{u}, IsSelfVisible (j + 1) h →
      IsShort (j + 1) h → ⊥ < h → ∀ w : Fin (𝓛).card → Label.{u},
        (𝓛).rows.IsLawfulBelow (C, j + 1) (fun d ↦ w d) →
        (∀ d ∈ (𝓛).toCellScheme.below (C, j + 1), min (w d) h = min (ρ a d) h) →
        ∃ p : Fin S.card → Label.{u}, S.rows.IsLawfulBelow (univ, j + 1) (fun d ↦ p d) ∧
          (∀ d, Fin.castAdd _ d ∈ (𝓛).toCellScheme.below (C, j + 1) →
            p d = w (Fin.castAdd _ d)) ∧
          (∀ d, S.toCellScheme.grade d ≤ j + 1 → min (p d) h = min (a (Sum.inl d)) h) ∧
          (donorMax N (S.lowSplice (j + 1) p (min (a (Sum.inr ())) h)) <
              min (a (Sum.inr ())) h →
            ∀ x ∈ T, frontier (j + 1) (Sum.inl o) (Sum.inl r)
              (S.lowSplice (j + 1) p (min (a (Sum.inr ())) h)) ≤
                S.lowSplice (j + 1) p (min (a (Sum.inr ())) h) x)) :
    (𝓛).rows.CappedLift (X := (C, j + 1)) (Y := ((univ : Finset (Fin n)), j + 1))
      ⟨subset_univ _, le_rfl⟩ := by
  classical
  have hCY : ¬ ((univ : Finset (Fin n)), j + 1) ≤ (C, j + 1) := fun h ↦ hC (univ_subset_iff.mp h.1)
  -- the old cells below `(C, j + 1)`
  have hold {d : Fin (𝓛).card} (hd : d ∈ (𝓛).toCellScheme.below (C, j + 1)) :
      ∃ e : Fin S.card, Fin.castAdd _ e = d ∧ S.toCellScheme.grade e ≤ j + 1 := by
    refine ⟨⟨d, lt_card_of_mem_below hCY hd⟩, rfl, ?_⟩
    have h2 : (S.appendFullCellsScheme (j + 1) (S.lowCatalogue (j + 1) N T o r).card).grade
        (Fin.castAdd _ ⟨d, lt_card_of_mem_below hCY hd⟩) ≤ j + 1 := hd.2
    rwa [appendFullCellsScheme_grade_castAdd] at h2
  -- the lift at the grade `j`, from `S`
  have hlift' : (𝓛).rows.CappedLift (X := (C, j)) (Y := ((univ : Finset (Fin n)), j))
      ⟨subset_univ _, le_rfl⟩ := by
    have hY : ¬ ((univ : Finset (Fin n)), j + 1) ≤ ((univ : Finset (Fin n)), j) :=
      fun h ↦ by have := h.2; simp at this
    have hpre : S.toCellScheme.IsSourcePrefix (𝓛).toCellScheme (Fin.castAdd _)
        ((univ : Finset (Fin n)), j) :=
      ⟨isLowerEmbedding_castAdd (S := S) (j + 1) _
          (fun i ↦ ρ (lowEntry S (S.lowCatalogue (j + 1) N T o r) i)) hS,
        appendFullCellsScheme_scope_castAdd S (j + 1) _,
        fun d hd ↦ ⟨⟨d, lt_card_of_mem_below hY hd⟩, rfl⟩⟩
    rw [← hpre.cappedLift_iff _ le_rfl]
    convert hlift
    exact comap_rows_castAdd (S := S) (k := j + 1)
      (r := fun i ↦ ρ (lowEntry S (S.lowCatalogue (j + 1) N T o r) i)) (h := hS)
  have hle : ((C, j + 1) : Finset (Fin n) × ℕ) ≤ ((univ : Finset (Fin n)), j + 1) :=
    ⟨subset_univ _, le_rfl⟩
  refine Rows.cappedLift_of_boundary_short (U := (C, j + 1)) (V := (C, j + 1)) (O := (C, j + 1))
    (subset_univ _) hX hlift' le_rfl le_rfl le_rfl hle hle (fun _ hd _ ↦ hd)
    (Rows.cappedLift_refl _) (Rows.cappedLift_refl _) ?_ ?_ fun u hu ↦ ?_
  · -- the extension from the boundary at `⊥`
    intro w hw _ _
    obtain ⟨p, hp, hpw⟩ := hbot w hw
    obtain ⟨q, hq, hqp⟩ := exists_isLawfulBelow_lowLayerCat (N := N) (T := T) (o := o) (r := r)
      (hS := hS) hp
    refine ⟨q, hq, fun d hd ↦ ?_, fun _ ↦ by simp⟩
    have hd' : (d : Fin (𝓛).card) ∈ (𝓛).toCellScheme.below (C, j + 1) := hd.elim id id
    obtain ⟨e, he, heg⟩ := hold hd'
    have := hqp e heg
    rw [hpw e (he ▸ hd')] at this
    convert this using 2
    · exact Subtype.ext he.symm
    · exact he.symm
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨i, -⟩ := exists_lowEntry_eq S _ ha
    exact ⟨Fin.natAdd _ i, appendFullCellsScheme_gradedIndex_natAdd _ _ _ i⟩
  · -- the serving controller and its row
    obtain ⟨i, rfl⟩ := exists_natAdd_eq_lowLayer hu
    set a := lowEntry S (S.lowCatalogue (j + 1) N T o r) i with ha_def
    have ha : a ∈ S.lowCatalogue (j + 1) N T o r := lowEntry_mem S _ i
    have hrowB (d : (𝓛).toCellScheme.below ((univ : Finset (Fin n)), j + 1)) :
        (𝓛).rows.rowBelow _ hu d = ρ a d := by
      exact appendFullCells_row_natAdd (S := S) (k := j + 1)
        (r := fun i ↦ ρ (lowEntry S (S.lowCatalogue (j + 1) N T o r) i)) (h := hS) i _
    refine ⟨isConsistent_lowLayerCat hcons _, fun d ↦ ?_, fun d ↦ ?_, fun h hh hs hb ↦ ?_⟩
    · rw [hrowB]; exact isShort_of_mem_codeGrid (lowRow_mem_codeGrid ha _)
    · rw [hrowB]; exact ne_top_of_mem_codeGrid (lowRow_mem_codeGrid ha _)
    · intro w hw _ hwS
      have hwa (d : Fin (𝓛).card) (hd : d ∈ (𝓛).toCellScheme.below (C, j + 1)) :
          min (w d) h = min (ρ a d) h := by
        have := hwS ⟨d, (𝓛).toCellScheme.below_mono hle hd⟩ (.inl hd)
        rwa [hrowB] at this
      obtain ⟨p, hp, hpw, hpa, hfr⟩ := hstep a ha h hh hs hb w hw hwa
      obtain ⟨q, hq, hqp, hqa⟩ := exists_extension_lowLayer_of_frontier (hS := hS) hp ha hh hs hb
        hpa hfr
      refine ⟨q, hq, fun d hd ↦ ?_, fun d ↦ by rw [hrowB]; exact hqa d⟩
      have hd' : (d : Fin (𝓛).card) ∈ (𝓛).toCellScheme.below (C, j + 1) := hd.elim id id
      obtain ⟨e, he, heg⟩ := hold hd'
      have := hqp e heg
      rw [hpw e (he ▸ hd')] at this
      convert this using 2
      · exact Subtype.ext he.symm
      · exact he.symm

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.AdmittedFieldLayerCells
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AdmittedFieldLayer

/-!
# Coding, consistency and the full cell of the admitted field layer

Roadmap, Layer 3, 3.1, under "(R6)": three facts about the admitted field layer
(`Scheme.admittedFieldLayer`) used by the continuation modules, stated for the admitted catalogue
from the corresponding facts of the field layer on a sub-catalogue
(`Scheme.isConsistent_fieldLayerOn`, `Scheme.isCoded_fieldLayerOn`, `Scheme.exists_entryOn_eq`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} {S : Scheme.{u} n} {k : ℕ}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}
  {A : (Fin S.card → Label.{u}) → Prop}

/-- **The admitted field layer is consistent.** -/
theorem isConsistent_admittedFieldLayer (hcons : S.rows.IsConsistent) :
    (S.admittedFieldLayer k A hS).rows.IsConsistent :=
  isConsistent_fieldLayerOn hcons admittedCatalogue_subset

/-- **The admitted field layer is coded.** -/
theorem isCoded_admittedFieldLayer (hc : S.IsCoded) : (S.admittedFieldLayer k A hS).IsCoded :=
  isCoded_fieldLayerOn hc admittedCatalogue_subset

/-- **The admitted field layer carries a cell at `(univ, k)`** when `A` holds at the constant `⊥`.
-/
theorem exists_gradedIndex_eq_admittedFieldLayer (hA : A fun _ ↦ ⊥) :
    ∃ u, (S.admittedFieldLayer k A hS).toCellScheme.gradedIndex u = (univ, k) := by
  obtain ⟨i, -⟩ := exists_entryOn_eq (bot_mem_admittedCatalogue (S := S) (k := k) hA)
  exact ⟨Fin.natAdd _ i, appendFullCellsScheme_gradedIndex_natAdd _ _ _ i⟩

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.AdmittedFieldLayerLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AdmittedFieldLayerCells
-- import VaughtConjecture.Extension.OwnerCappedLift
-- import VaughtConjecture.Extension.Restoration

/-!
# Extension and lifts through an admitted field layer

Roadmap, Layer 3, 3.1, (R6) (the completion below the full grade with a restricted catalogue at the
reading grades); the admitted field layer of `VaughtConjecture.Extension.AdmittedFieldLayer`.

**Extension through a field layer on a sub-catalogue, by a chosen template.**  The lifts of the
canonical field layer extend a boundary labelling by the field row of the orbit code of the
labelling itself.  On a sub-catalogue `C` the same proofs go through as soon as that orbit code
lies in `C`: `Scheme.exists_isLawfulBelow_fieldLayerOn` (cap `⊥`) and
`Scheme.exists_extension_fieldLayerOn` (short positive cap), and for the admitted field layer
`Scheme.exists_lift_bot_admittedFieldLayer` and `Scheme.exists_lift_admittedFieldLayer`.

**The coatom lift into an admitted field layer** (`Scheme.cappedLift_admittedFieldLayer`): under
the two lift provisions at a face `U` (at the cap `⊥` and at the short positive caps), the
admitted field layer lifts capped from `(U, j + 1)` to `(univ, j + 1)`, by the one-grade lift
`CellScheme.Rows.cappedLift_of_ownerCappedLift`.

These statements quantify over arbitrary schemes, sub-catalogues and admissions; their instances
at the private type `P` are in `VaughtConjecture.Continuation.StableRecoveryAdmittedLayerP` and
`VaughtConjecture.Continuation.StableRecoveryAdmittedBountiful`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

/-! ### Extension through a field layer on a sub-catalogue -/

namespace Scheme

section SubCatalogue

variable {n k : ℕ} {S : Scheme.{u} n} {C : Finset (Fin S.card → Label.{u})}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- An old cell of grade at most `k` lies below `(univ, k)` in the field layer on `C`. -/
theorem castAdd_mem_below_fieldLayerOn {d : Fin S.card} (hd : S.toCellScheme.grade d ≤ k) :
    Fin.castAdd C.card d ∈ (S.fieldLayerOn k C hS).toCellScheme.below (univ, k) :=
  ⟨subset_univ _, (appendFullCellsScheme_grade_castAdd S k _ d).trans_le hd⟩

/-- **Extension at the cap `⊥` through a field layer on a sub-catalogue**: a labelling of `S` whose
orbit code (of its splice) lies in `C` (so the splice is lawful below `(univ, k)`) extends,
unchanged at the old cells
of grade at most `k`, to a labelling lawful below `(univ, k)` in the field layer on `C`: the field
row of that code, read by the orbit decoder at the least grid point. -/
theorem exists_isLawfulBelow_fieldLayerOn (hC : C ⊆ S.catalogue k) {p : Fin S.card → Label.{u}}
    (hb : orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) p) ∈ C) :
    ∃ r : (S.fieldLayerOn k C hS).toCellScheme.below (univ, k) → Label.{u},
      (S.fieldLayerOn k C hS).rows.IsLawfulBelow (univ, k) r ∧
        ∀ d (hd : S.toCellScheme.grade d ≤ k),
          r ⟨Fin.castAdd _ d, castAdd_mem_below_fieldLayerOn hd⟩ = p d := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) p
  refine ⟨fun x ↦ orbitDecoder k t (gridPoint k 0) (S.fieldRowOn k C (orbitCode k t) x),
    ((isLawful_fieldRowOn (hS := hS) (hC hb) hb).isLawfulBelow _).map_of_apply_eq_bot
      (fun x ↦ x.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint k 0) (gridPoint_ne_bot k 0))
      fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot k 0), fun d hd ↦ ?_⟩
  change orbitDecoder k t (gridPoint k 0) (S.fieldRowOn k C (orbitCode k t) (Fin.castAdd _ d)) =
    p d
  rw [fieldRowOn_castAdd, orbitDecoder_orbitCode (fun e ↦ min_orbitCode_gridPoint_zero e)]
  exact CellScheme.splice_of_le hd

/-- **Extension through a field layer on a sub-catalogue at a short positive cap.**  Let `p` be a
labelling of `S` with its orbit code in `C`, `a ∈ C` a catalogue entry, and `h`
self-visible and short at `k` with `⊥ < h`, such that `p` agrees with `a` capped at `h` at the
cells of grade at most `k`.  Then some labelling lawful below `(univ, k)` in the field layer on `C`
reads `p` at the old cells of grade at most `k` and agrees with the field row of `a` capped at `h`
at every cell below `(univ, k)` (the proof of `Scheme.exists_extension_fieldLayer`, short case). -/
theorem exists_extension_fieldLayerOn (hC : C ⊆ S.catalogue k) {p : Fin S.card → Label.{u}}
    (hb : orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) p) ∈ C)
    {a : Fin S.card → Label.{u}} (haC : a ∈ C) {h : Label.{u}} (hh : IsSelfVisible k h)
    (hs : IsShort k h) (hbot : ⊥ < h)
    (hag : ∀ d, S.toCellScheme.grade d ≤ k → min (p d) h = min (a d) h) :
    ∃ r : (S.fieldLayerOn k C hS).toCellScheme.below (univ, k) → Label.{u},
      (S.fieldLayerOn k C hS).rows.IsLawfulBelow (univ, k) r ∧
        (∀ d (hd : S.toCellScheme.grade d ≤ k),
          r ⟨Fin.castAdd _ d, castAdd_mem_below_fieldLayerOn hd⟩ = p d) ∧
          ∀ x, min (r x) h = min (S.fieldRowOn k C a x) h := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) p with ht_def
  have htle (d : Fin S.card) (hd : S.toCellScheme.grade d ≤ k) : t d = p d :=
    CellScheme.splice_of_le hd
  have htgt (d : Fin S.card) (hd : ¬ S.toCellScheme.grade d ≤ k) : t d = ⊥ :=
    CellScheme.splice_of_lt (not_le.mp hd)
  set b := orbitCode k t
  have ha : a ∈ S.catalogue k := hC haC
  obtain ⟨-, haup, haa⟩ := mem_catalogue.mp ha
  have hagt (d : Fin S.card) : min (t d) h = min (a d) h := by
    by_cases hd : S.toCellScheme.grade d ≤ k
    · rw [htle d hd]
      exact hag d hd
    · rw [htgt d hd, haup d (not_le.mp hd)]
  have hba (d : Fin S.card) : min (b d) h = min (a d) h := min_orbitCode_eq hh hs haa hagt d
  have hrowh (x : Fin (S.card + C.card)) :
      min (S.fieldRowOn k C b x) h = min (S.fieldRowOn k C a x) h := by
    induction x using Fin.addCases with
    | left d => rw [fieldRowOn_castAdd, fieldRowOn_castAdd]; exact hba d
    | right j =>
      rw [fieldRowOn_natAdd, fieldRowOn_natAdd]
      exact min_agreementHeight_eq_of_isShort hh hs
        (fun d ↦ ⟨codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue (hC hb) d),
          codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue ha d)⟩) hba _
  have hread (d : Fin S.card) : orbitDecoder k t h (b d) = t d :=
    orbitDecoder_orbitCode (fun e ↦ (hba e).trans (hagt e).symm) d
  have hcapr (x : Fin (S.card + C.card)) :
      min (orbitDecoder k t h (S.fieldRowOn k C b x)) h = min (S.fieldRowOn k C a x) h := by
    induction x using Fin.addCases with
    | left d => rw [fieldRowOn_castAdd, fieldRowOn_castAdd, hread]; exact hagt d
    | right j =>
      rw [min_orbitDecoder_eq (by
          rw [fieldRowOn_natAdd]
          exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1)]
      exact hrowh _
  refine ⟨fun x ↦ orbitDecoder k t h (S.fieldRowOn k C b x),
    ((isLawful_fieldRowOn (hS := hS) (hC hb) hb).isLawfulBelow _).map_of_min_eq
      ((isLawful_fieldRowOn (hS := hS) ha haC).isLawfulBelow _) (fun x ↦ x.2.2)
      (isWitness_orbitDecoder hh hbot.ne') hbot.ne' fun x ↦ hcapr x.1, fun d hd ↦ ?_,
    fun x ↦ hcapr x.1⟩
  change orbitDecoder k t h (S.fieldRowOn k C b (Fin.castAdd _ d)) = p d
  rw [fieldRowOn_castAdd, hread, htle d hd]

/-! ### The admitted field layer: extension by an admitted template -/

variable {A : (Fin S.card → Label.{u}) → Prop}

/-- **Extension through the admitted field layer at the cap `⊥`**: a labelling lawful below
`(univ, k)` whose orbit code is admitted extends, unchanged at the old cells of grade at most `k`,
to a labelling lawful below `(univ, k)` in the admitted field layer. -/
theorem exists_lift_bot_admittedFieldLayer {g : Fin S.card → Label.{u}}
    (hg : S.rows.IsLawfulBelow (univ, k) fun d ↦ g d)
    (hA : A (orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) g))) :
    ∃ v : Fin (S.card + (S.admittedCatalogue k A).card) → Label.{u},
      (S.admittedFieldLayer k A hS).rows.IsLawfulBelow (univ, k) (fun x ↦ v x) ∧
        ∀ d, S.toCellScheme.grade d ≤ k → v (Fin.castAdd _ d) = g d := by
  classical
  obtain ⟨r, hr, hre⟩ := exists_isLawfulBelow_fieldLayerOn (hS := hS) admittedCatalogue_subset
    (mem_admittedCatalogue.mpr ⟨orbitCode_splice_bot_mem_catalogue hg, hA⟩)
  refine ⟨fun x ↦ if hx : x ∈ (S.admittedFieldLayer k A hS).toCellScheme.below (univ, k)
    then r ⟨x, hx⟩ else ⊥, ?_, fun d hd ↦ ?_⟩
  · convert hr using 1
    funext x
    exact dite_eq_left x.2
  · exact (dite_eq_left (castAdd_mem_below_fieldLayerOn hd)).trans (hre d hd)

/-- **Extension through the admitted field layer at a short positive cap**: if moreover the orbit
code `a` of a labelling `g₄` lawful below `(univ, k)` is admitted and agrees with `g` capped at
`h`, the extension agrees with the field row of `a` capped at `h`. -/
theorem exists_lift_admittedFieldLayer {g g₄ : Fin S.card → Label.{u}}
    (hg : S.rows.IsLawfulBelow (univ, k) fun d ↦ g d)
    (hA : A (orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) g)))
    (hg₄ : S.rows.IsLawfulBelow (univ, k) fun d ↦ g₄ d)
    (hA₄ : A (orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) g₄)))
    {h : Label.{u}} (hh : IsSelfVisible k h) (hs : IsShort k h) (hbot : ⊥ < h)
    (hag : ∀ d, S.toCellScheme.grade d ≤ k →
      min (g d) h = min (orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) g₄) d) h) :
    ∃ v : Fin (S.card + (S.admittedCatalogue k A).card) → Label.{u},
      (S.admittedFieldLayer k A hS).rows.IsLawfulBelow (univ, k) (fun x ↦ v x) ∧
        (∀ d, S.toCellScheme.grade d ≤ k → v (Fin.castAdd _ d) = g d) ∧
        ∀ x ∈ (S.admittedFieldLayer k A hS).toCellScheme.below (univ, k),
          min (v x) h = min (S.fieldRowOn k (S.admittedCatalogue k A)
            (orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) g₄)) x) h := by
  classical
  obtain ⟨r, hr, hre, hcap⟩ := exists_extension_fieldLayerOn (hS := hS) admittedCatalogue_subset
    (mem_admittedCatalogue.mpr ⟨orbitCode_splice_bot_mem_catalogue hg, hA⟩)
    (mem_admittedCatalogue.mpr ⟨orbitCode_splice_bot_mem_catalogue hg₄, hA₄⟩) hh hs hbot hag
  refine ⟨fun x ↦ if hx : x ∈ (S.admittedFieldLayer k A hS).toCellScheme.below (univ, k)
    then r ⟨x, hx⟩ else ⊥, ?_, fun d hd ↦ ?_, fun x hx ↦ ?_⟩
  · convert hr using 1
    funext x
    exact dite_eq_left x.2
  · exact (dite_eq_left (castAdd_mem_below_fieldLayerOn hd)).trans (hre d hd)
  · exact (congrArg (min · h) (dite_eq_left hx)).trans (hcap ⟨x, hx⟩)

end SubCatalogue

/-! ### The coatom lift into an admitted field layer -/

section Lift

variable {n j : ℕ} {S : Scheme.{u} n} {A : (Fin S.card → Label.{u}) → Prop}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), j + 1) ≤ S.toCellScheme.gradedIndex d}

/-- **The coatom lift into an admitted field layer**, under the lift provisions at the cap `⊥` and
at the short positive caps. -/
theorem cappedLift_admittedFieldLayer (hcons : S.rows.IsConsistent) (hA0 : A fun _ ↦ ⊥)
    {U : Finset (Fin n)} (hU : U ≠ univ)
    (hX : ∃ c, S.toCellScheme.gradedIndex c = (U, j + 1))
    (hlift : S.rows.CappedLift (X := (U, j)) (Y := ((univ : Finset (Fin n)), j))
      ⟨subset_univ _, le_rfl⟩)
    (hbot : ∀ f : Fin S.card → Label.{u}, S.rows.IsLawfulBelow (U, j + 1) (fun d ↦ f d) →
      ∃ W : Fin S.card → Label.{u},
        S.rows.IsLawfulBelow ((univ : Finset (Fin n)), j + 1) (fun d ↦ W d) ∧
        (∀ d ∈ S.toCellScheme.below (U, j + 1), W d = f d) ∧
        A (orbitCode (j + 1) (S.toCellScheme.splice (j + 1) (fun _ ↦ ⊥) W)))
    (hcap : ∀ h : Label.{u}, IsSelfVisible (j + 1) h → IsShort (j + 1) h → ⊥ < h →
      ∀ a : Fin S.card → Label.{u}, S.rows.IsLawful a → A a →
      ∀ f : Fin S.card → Label.{u}, S.rows.IsLawfulBelow (U, j + 1) (fun d ↦ f d) →
      (∀ d ∈ S.toCellScheme.below (U, j + 1), min (f d) h = min (a d) h) →
      ∃ W : Fin S.card → Label.{u},
        S.rows.IsLawfulBelow ((univ : Finset (Fin n)), j + 1) (fun d ↦ W d) ∧
        (∀ d ∈ S.toCellScheme.below (U, j + 1), W d = f d) ∧
        (∀ d, S.toCellScheme.grade d ≤ j + 1 → min (W d) h = min (a d) h) ∧
        A (orbitCode (j + 1) (S.toCellScheme.splice (j + 1) (fun _ ↦ ⊥) W))) :
    (S.admittedFieldLayer (j + 1) A hS).rows.CappedLift (X := (U, j + 1))
      (Y := ((univ : Finset (Fin n)), j + 1)) ⟨subset_univ _, le_rfl⟩ := by
  classical
  set C := S.admittedCatalogue (j + 1) A
  have hC : C ⊆ S.catalogue (j + 1) := admittedCatalogue_subset
  have hmem {W : Fin S.card → Label.{u}}
      (hW : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), j + 1) (fun d ↦ W d))
      (hAW : A (orbitCode (j + 1) (S.toCellScheme.splice (j + 1) (fun _ ↦ ⊥) W))) :
      orbitCode (j + 1) (S.toCellScheme.splice (j + 1) (fun _ ↦ ⊥) W) ∈ C :=
    mem_admittedCatalogue.mpr ⟨orbitCode_splice_bot_mem_catalogue hW, hAW⟩
  have hUk : ¬ ((univ : Finset (Fin n)), j + 1) ≤ (U, j + 1) :=
    fun h ↦ hU (univ_subset_iff.mp h.1)
  -- the lift at the grade `j`, through the old cells
  have hsp : S.toCellScheme.IsSourcePrefix (S.admittedFieldLayer (j + 1) A hS).toCellScheme
      (Fin.castAdd _) ((univ : Finset (Fin n)), j) :=
    ⟨isLowerEmbedding_castAdd (j + 1) (S.admittedCatalogue (j + 1) A).card
      (fun i ↦ S.fieldRowOn (j + 1) _ (entryOn _ i)) hS, appendFullCellsScheme_scope_castAdd S _ _,
      fun d hd ↦ ⟨⟨d, lt_card_of_mem_below (fun h ↦ absurd h.2 (by omega)) hd⟩, rfl⟩⟩
  have hlift' : (S.admittedFieldLayer (j + 1) A hS).rows.CappedLift (X := (U, j))
      (Y := ((univ : Finset (Fin n)), j)) ⟨subset_univ _, le_rfl⟩ := by
    refine (hsp.cappedLift_iff _ le_rfl).mp ?_
    have hc : (S.admittedFieldLayer (j + 1) A hS).rows.comap hsp.isLowerEmbedding = S.rows :=
      comap_rows_castAdd (S := S) (k := j + 1) (M := C.card)
        (r := fun i ↦ S.fieldRowOn (j + 1) C (entryOn C i)) (h := hS)
    rw [hc]
    exact hlift
  obtain ⟨c₀, hc₀⟩ := hX
  have hXF : ∃ c, (S.admittedFieldLayer (j + 1) A hS).toCellScheme.gradedIndex c = (U, j + 1) :=
    ⟨Fin.castAdd _ c₀, (appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans hc₀⟩
  -- the prescription below the coatom, read on the old cells
  have hold (p : (S.admittedFieldLayer (j + 1) A hS).toCellScheme.below (U, j + 1) → Label.{u})
      (hp : (S.admittedFieldLayer (j + 1) A hS).rows.IsLawfulBelow (U, j + 1) p) :
      S.rows.IsLawfulBelow (U, j + 1)
        (fun d ↦ Rows.extendBot (U, j + 1) p (Fin.castAdd C.card d)) :=
    (isLawfulBelow_appendFullCells_iff (S := S) (k := j + 1) (M := C.card)
      (r := fun i ↦ S.fieldRowOn (j + 1) C (entryOn C i)) (h := hS) hUk).mp
        (Rows.isLawfulBelow_extendBot.mpr hp)
  have hread (p : (S.admittedFieldLayer (j + 1) A hS).toCellScheme.below (U, j + 1) → Label.{u})
      (e : (S.admittedFieldLayer (j + 1) A hS).toCellScheme.below (U, j + 1)) :
      ∃ d ∈ S.toCellScheme.below (U, j + 1), ∃ hd : S.toCellScheme.grade d ≤ j + 1,
        (⟨Fin.castAdd C.card d, castAdd_mem_below_fieldLayerOn hd⟩ :
          (S.admittedFieldLayer (j + 1) A hS).toCellScheme.below
            ((univ : Finset (Fin n)), j + 1)) =
          Set.inclusion ((S.admittedFieldLayer (j + 1) A hS).toCellScheme.below_mono
            (show ((U, j + 1) : Finset (Fin n) × ℕ) ≤ (univ, j + 1) from
              ⟨subset_univ _, le_rfl⟩)) e ∧
        Rows.extendBot (U, j + 1) p (Fin.castAdd C.card d) = p e := by
    have hlt := lt_card_of_mem_below hUk e.2
    set d : Fin S.card := ⟨e.1, hlt⟩
    have hde : Fin.castAdd C.card d = e.1 := rfl
    have hdb : d ∈ S.toCellScheme.below (U, j + 1) := by
      have h := e.2
      rw [← hde, CellScheme.mem_below, appendFullCellsScheme_gradedIndex_castAdd] at h
      exact h
    refine ⟨d, hdb, hdb.2, Subtype.ext hde, ?_⟩
    rw [hde]
    exact Rows.extendBot_of_mem p e.2
  refine Rows.cappedLift_of_ownerCappedLift (subset_univ U) hXF hlift' fun c hc ↦ ?_
  rcases eq_bot_or_bot_lt c with rfl | hcbot
  · -- the cap `⊥`: the owner-capped prescription, extended through the provision
    intro p _ hp _ _ o ho hop _
    have hp' := hp.min_const_of_isSelfVisible (hp.isSelfVisible_of_gradedIndex_eq ho)
    obtain ⟨W, hW, hWf, hWA⟩ := hbot (fun d ↦ Rows.extendBot (U, j + 1)
      (fun e ↦ min (p e) (p o)) (Fin.castAdd C.card d)) (hold _ hp')
    obtain ⟨r, hr, hrW⟩ := exists_isLawfulBelow_fieldLayerOn (hS := hS) hC (hmem hW hWA)
    refine ⟨r, hr, fun e ↦ ?_, fun _ ↦ by simp⟩
    obtain ⟨d, hdb, hd, hde, hdp⟩ := hread _ e
    rw [← hde, hrW d hd, hWf d hdb, hdp]
  · -- the positive caps: owner-capped lifts from the serving rows
    obtain ⟨i₀, -⟩ := exists_entryOn_eq (bot_mem_admittedCatalogue (S := S) (k := j + 1) hA0)
    have hY : ∃ t, (S.admittedFieldLayer (j + 1) A hS).toCellScheme.gradedIndex t =
        ((univ : Finset (Fin n)), j + 1) :=
      ⟨Fin.natAdd _ i₀, appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩
    refine Rows.hasOwnerCappedLifts_of_rows_short (subset_univ U) hcbot hc hY fun u hu ↦ ?_
    obtain ⟨i, rfl⟩ := exists_natAdd_eq_fieldLayerOn hu
    have hPC : entryOn C i ∈ C := entryOn_mem i
    obtain ⟨hPcat, hPA⟩ := mem_admittedCatalogue.mp hPC
    have hrowB (z : (S.admittedFieldLayer (j + 1) A hS).toCellScheme.below
        ((univ : Finset (Fin n)), j + 1)) :
        (S.admittedFieldLayer (j + 1) A hS).rows.rowBelow _ hu z =
          S.fieldRowOn (j + 1) C (entryOn C i) z :=
      fieldLayerOn_row_natAdd (hS := hS) i _
    have hcode := fieldRowOn_mem_codeGrid (C := C) hPcat
    refine ⟨isConsistent_fieldLayerOn hcons hC _, fun z ↦ ?_, fun z ↦ ?_, ?_⟩
    · rw [hrowB]; exact isShort_of_mem_codeGrid (hcode _)
    · rw [hrowB]; exact ne_top_of_mem_codeGrid (hcode _)
    · intro h hh hhs hhb f hf _ hfS
      have hfP (d : Fin S.card) (hd : d ∈ S.toCellScheme.below (U, j + 1)) :
          min (Rows.extendBot (U, j + 1) f (Fin.castAdd C.card d)) h =
            min (entryOn C i d) h := by
        have hdb : Fin.castAdd C.card d ∈
            (S.admittedFieldLayer (j + 1) A hS).toCellScheme.below (U, j + 1) := by
          rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_castAdd]
          exact hd
        have h1 := hfS ⟨_, hdb⟩
        rw [Rows.extendBot_of_mem f hdb]
        refine h1.trans ?_
        rw [hrowB]
        exact congrArg (min · h) (fieldRowOn_castAdd _ d)
      obtain ⟨W, hW, hWf, hWP, hWA⟩ := hcap h hh hhs hhb _ (mem_catalogue.mp hPcat).1 hPA
        (fun d ↦ Rows.extendBot (U, j + 1) f (Fin.castAdd C.card d)) (hold f hf) hfP
      obtain ⟨r, hr, hrW, hrP⟩ := exists_extension_fieldLayerOn (hS := hS) hC (hmem hW hWA)
        hPC hh hhs hhb hWP
      refine ⟨r, hr, fun e ↦ ?_, fun z ↦ by rw [hrowB]; exact hrP z⟩
      obtain ⟨d, hdb, hd, hde, hdp⟩ := hread f e
      rw [← hde, hrW d hd, hWf d hdb, hdp]

end Lift

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapAdmittedEngine
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapDoubledCompletion
-- import VaughtConjecture.Extension.AdmittedFieldLayerLift

/-!
# The admitted field layer over the doubled lower layer

Roadmap, Layer 3, 3.1, (R6) (the completion below the full grade with a restricted catalogue at the
reading grades).

The engine of the admitted field layer at the arity one, for a seed on one point with equal coatom
types: the doubled lower layer (`Seed.doubledLower`) is consistent, well formed and coded
(`Seed.isConsistent_doubledLower`, `Seed.isWellFormed_doubledLower`, `Seed.isCoded_doubledLower`);
the admitted layer at the grade `2` over it is bountiful from the lifts of the lower layer at the
grade `1` and the two coatom lifts at the grade `2` (`Seed.isBountiful_admittedDoubledLower`), and
then legal below the full grade when the admission holds at `⊥`
(`Seed.isLegalBelowFullGrade_admittedDoubledLower`).  The coatom lifts come from the lift into an
admitted field layer (`Scheme.cappedLift_admittedFieldLayer`, in
`VaughtConjecture.Extension.AdmittedFieldLayerLift`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

/-! ### The admitted layer over the doubled lower layer, for a seed with equal coatom types -/

namespace Seed

variable {α : Ordinal.{u}} (I : Seed.{u} α 1) (hLR : I.left = I.right)
  {A : (Fin (I.doubledLower hLR).card → Label.{u}) → Prop}

/-- The doubled lower layer is consistent. -/
theorem isConsistent_doubledLower (hI : I.left.IsLegal) : (I.doubledLower hLR).rows.IsConsistent :=
  Scheme.isConsistent_appendFullCells I.isConsistent fun i ↦
    (I.isDoubling_doubledLower hLR).isLawful_comp
      (Scheme.isLawful_rowAt hI.isConsistent (Scheme.gradedIndex_fullCell 1 i))

/-- The doubled lower layer is well formed. -/
theorem isWellFormed_doubledLower : (I.doubledLower hLR).IsWellFormed :=
  Scheme.isWellFormed_appendFullCells I.amalgam.isWellFormed one_pos (by omega)

/-- The doubled lower layer is coded. -/
theorem isCoded_doubledLower : (I.doubledLower hLR).IsCoded :=
  Scheme.isCoded_appendFullCells I.amalgam.isCoded fun _ _ ↦ I.left.isCoded.rowAt_lt _ _

/-- The admitted layer over the doubled lower layer is well formed. -/
theorem isWellFormed_admittedDoubledLower :
    ((I.doubledLower hLR).admittedFieldLayer 2 A
      (I.not_univ_two_le_doubledLower hLR)).IsWellFormed :=
  Scheme.isWellFormed_fieldLayerOn (I.isWellFormed_doubledLower hLR) two_pos (by omega)

/-- **Bountifulness of the admitted layer over the doubled lower layer**, from the lifts of the
lower layer at the grade `1` and the lifts from the two coatoms at the grade `2`: off the full face
by the amalgam (a source prefix), and from either coatom into the full face at every grade. -/
theorem isBountiful_admittedDoubledLower
    (h1L : (I.doubledLower hLR).rows.CappedLift (X := (univ.erase (Fin.last 2), 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩)
    (h1R : (I.doubledLower hLR).rows.CappedLift
      (X := (univ.erase (Fin.castSucc (Fin.last 1)), 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩)
    (hL : ((I.doubledLower hLR).admittedFieldLayer 2 A
      (I.not_univ_two_le_doubledLower hLR)).rows.CappedLift
        (X := (univ.erase (Fin.last 2), 2)) (Y := ((univ : Finset (Fin 3)), 2))
          ⟨erase_subset _ _, le_rfl⟩)
    (hR : ((I.doubledLower hLR).admittedFieldLayer 2 A
      (I.not_univ_two_le_doubledLower hLR)).rows.CappedLift
        (X := (univ.erase (Fin.castSucc (Fin.last 1)), 2)) (Y := ((univ : Finset (Fin 3)), 2))
          ⟨erase_subset _ _, le_rfl⟩) :
    ((I.doubledLower hLR).admittedFieldLayer 2 A
      (I.not_univ_two_le_doubledLower hLR)).rows.IsBountiful := by
  set F := (I.doubledLower hLR).admittedFieldLayer 2 A (I.not_univ_two_le_doubledLower hLR)
  have hemb := Scheme.isLowerEmbedding_castAdd (S := I.doubledLower hLR) 2
    ((I.doubledLower hLR).admittedCatalogue 2 A).card
    (fun i ↦ (I.doubledLower hLR).fieldRowOn 2 ((I.doubledLower hLR).admittedCatalogue 2 A)
      (Scheme.entryOn _ i)) (I.not_univ_two_le_doubledLower hLR)
  have hlow := Scheme.isLowerEmbedding_castAdd (S := I.amalgam.toScheme) 1 (I.nFull 1)
    (I.lowerRow hLR) (I.not_univ_le 1)
  have e1 : F.rows.comap hemb = (I.doubledLower hLR).rows :=
    Scheme.comap_rows_castAdd (S := I.doubledLower hLR) (k := 2)
      (M := ((I.doubledLower hLR).admittedCatalogue 2 A).card)
      (r := fun i ↦ (I.doubledLower hLR).fieldRowOn 2 ((I.doubledLower hLR).admittedCatalogue 2 A)
        (Scheme.entryOn _ i)) (h := I.not_univ_two_le_doubledLower hLR)
  have e2 : (I.doubledLower hLR).rows.comap hlow = I.amalgam.rows :=
    Scheme.comap_rows_castAdd (S := I.amalgam.toScheme) (k := 1) (M := I.nFull 1)
      (r := I.lowerRow hLR) (h := I.not_univ_le 1)
  -- the lower layer is a source prefix below `(univ, 1)`
  have hsp1 : (I.doubledLower hLR).toCellScheme.IsSourcePrefix F.toCellScheme (Fin.castAdd _)
      ((univ : Finset (Fin 3)), 1) :=
    ⟨hemb, Scheme.appendFullCellsScheme_scope_castAdd _ _ _,
      fun d hd ↦ ⟨⟨d, Scheme.lt_card_of_mem_below (fun h ↦ absurd h.2 (by omega)) hd⟩, rfl⟩⟩
  have hone (U : Finset (Fin 3)) (hU : (I.doubledLower hLR).rows.CappedLift (X := (U, 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨subset_univ _, le_rfl⟩) : F.rows.CappedLift
        (X := (U, 1)) (Y := ((univ : Finset (Fin 3)), 1)) ⟨subset_univ _, le_rfl⟩ := by
    refine (hsp1.cappedLift_iff _ le_rfl).mp ?_
    change (F.rows.comap hemb).CappedLift _
    rw [e1]
    exact hU
  have hle (z : Fin 3) (j : ℕ) (hj : j ≤ #(univ.erase z)) : j ≤ 2 := by
    rw [card_erase_of_mem (mem_univ z)] at hj
    simpa using hj
  have hfull (z : Fin 3) (hlift1 : (I.doubledLower hLR).rows.CappedLift (X := (univ.erase z, 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩)
      (hlift2 : F.rows.CappedLift (X := (univ.erase z, 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩) (j : ℕ) (hj : j ≤ 2) :
      F.rows.CappedLift (X := (univ.erase z, j)) (Y := ((univ : Finset (Fin 3)), j))
        ⟨erase_subset _ _, le_rfl⟩ := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact (I.isWellFormed_admittedDoubledLower hLR).isWellFormed.cappedLift _ (Or.inl rfl) _
    · exact hone _ hlift1
    · exact hlift2
  refine CellScheme.Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last 2)
    (b := Fin.castSucc (Fin.last 1)) (mem_univ _) (mem_univ _) I.subset_or_subset
    I.erase_last_mem_faces I.erase_castSucc_mem_faces (fun X Y hX hY hXY hYne ↦ ?_)
    (fun j hj ↦ hfull _ h1L hL j (hle _ j hj)) (fun j hj ↦ hfull _ h1R hR j (hle _ j hj))
  -- off the full face: the amalgam is a source prefix
  have h : I.amalgam.toCellScheme.IsSourcePrefix F.toCellScheme
      (fun d ↦ Fin.castAdd _ (Fin.castAdd _ d)) Y := by
    refine ⟨hemb.comp hlow, fun t ↦
        (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _), fun d hd ↦ ?_⟩
    have hsc : F.toCellScheme.scope d ≠ univ := fun he ↦
      hYne (subset_antisymm (subset_univ _) (he ▸ hd.1))
    induction d using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hsc
    | left d =>
      induction d using Fin.addCases with
      | right i =>
        exact absurd ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i)) hsc
      | left a => exact ⟨a, rfl⟩
  refine h.cappedLift_of_isBountiful ?_ hX hY hXY le_rfl
  have hc : F.rows.comap h.isLowerEmbedding = I.amalgam.rows := by
    change ((F.rows.comap hemb).comap hlow) = _
    rw [e1, e2]
  rw [hc]
  exact I.isBountiful

/-- **Legality below the full grade of the admitted layer over the doubled lower layer**, when it
is bountiful and the constant `⊥` is admitted. -/
theorem isLegalBelowFullGrade_admittedDoubledLower (hI : I.left.IsLegal) (hA0 : A fun _ ↦ ⊥)
    (hb : ((I.doubledLower hLR).admittedFieldLayer 2 A
      (I.not_univ_two_le_doubledLower hLR)).rows.IsBountiful) :
    ((I.doubledLower hLR).admittedFieldLayer 2 A
      (I.not_univ_two_le_doubledLower hLR)).IsLegalBelowFullGrade where
  isWellFormed := I.isWellFormed_admittedDoubledLower hLR
  isCoded := Scheme.isCoded_admittedFieldLayer (I.isCoded_doubledLower hLR)
  isConsistent := Scheme.isConsistent_admittedFieldLayer (I.isConsistent_doubledLower hLR hI)
  isBountiful := hb
  grade_lt d := by
    induction d using Fin.addCases with
    | left e =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd]
      induction e using Fin.addCases with
      | left a =>
        rw [Scheme.appendFullCellsScheme_grade_castAdd]
        exact I.grade_lt a
      | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
    | right i =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd]
      omega
  exists_gradedIndex_eq X hX hX2 := by
    obtain ⟨C, j⟩ := X
    by_cases hC : C = univ
    · subst hC
      have hj0 : 0 < j := hX.2.1
      have hj3 : j < 3 := hX2
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · obtain ⟨c, hc⟩ := hI.isComplete ((univ : Finset (Fin 2)), 1)
          ⟨I.left.univ_mem_faces, one_pos, by simp⟩
        obtain ⟨i₀, -⟩ := Scheme.exists_fullCell_eq hc
        exact ⟨Fin.castAdd _ (Fin.natAdd _ i₀),
          (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
            (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀)⟩
      · exact Scheme.exists_gradedIndex_eq_admittedFieldLayer hA0
    · obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq _ hX hC
      exact ⟨Fin.castAdd _ (Fin.castAdd _ d),
        ((Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _)).trans hd⟩

end Seed

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapDetermination
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapContext

/-!
# Cutoff determination for source-gap contexts, from separated pinned extensions

Roadmap, Layer 3 ((R2) of the table of 3.4: exact residual receiving, reduced in
`VaughtConjecture.Continuation.ExactReceiving` to residual acquisition and cutoff determination,
with residual acquisition for source-gap contexts compiled in
`VaughtConjecture.Continuation.SourceGapContext`); semantic contract, items 4 and 8.

**Reading a top through a top.**  In a lawful section `τ`, if a cell `w` is labelled `⊤` and its
row reads a cell `x` at least as a cell `s` labelled `⊤` (both below `w`), then `x` is labelled
`⊤` (`CellScheme.Rows.IsLawful.label_eq_top_of_row_le`): the witness of locality at `w` has
suppressor `⊤` up to the grade of `w` and shifter `⊤` at the row value of `s`.  In a legal stage
type the reading cell need not be given: if `w` is labelled `⊤` and every cell of graded index
`(univ, grade w)` reads `x` at least as `s`, with `s` and `x` of grade at most that of `w`, then
`x` is labelled `⊤` (`StageType.label_eq_top_of_forall_rowAt_le`, compiled in this repository);
completeness gives a cell of that graded index and availability makes one of them `⊤`.  The
grade of `x` is bounded by the grade of the witness `w`, not by that of `s`.

**Determination over a separating coface** (`StageType.isDeterminedWithin_receivingFamily_of_
forall_rowAt_le`, compiled in this repository).  Let a legal `D'` on `k + 1` points have face `t'`
along the initial segment and `d` along `h` followed by the new point, and let every new cell `x`
of `D'` visible in that face and labelled `⊤` be read, by every cell of graded index
`(univ, grade w)`, at least as a cell `s`, for two cells `w` and `s` of `t'` labelled `⊤` with
`grade s ≤ grade w` and `grade x ≤ grade w`.  Then `d` is determined over `t'` along `h` within
the receiving family of `D'` at every cutoff above the labels of `D'` other than `⊤`: those labels
are kept by the cutoff, the cells of `t'` by the face, and the new tops by the reading.

**Separated pinned extensions** (`StageType.HasSeparatedPinnedExtensions α`, a hypothesis here,
not a theorem).  At stage `α`: for every legal source-gap context `t'` of grade `K` along `h`,
with lost top `r`, and every legal one-point coface `d` of top grade at most `K` of the face of
`t'` along `h`, some legal one-point coface `D'` of `t'` has face `d` along `h` followed by the new
point (a pinned extension exact over `h`, as in `VaughtConjecture.Extension.PinnedExtension`), and
every cell of `D'` of graded index `(univ, K)` reads every new cell visible in that face and
labelled `⊤` at least as it reads the lost top.  With the owner as the witness `w` (grade `K`) and
the lost top as `s`, the reading above applies, so **cutoff determination for source-gap contexts
follows from separated pinned extensions at every limit stage**
(`Realization.cutoffDetermination_isSourceGapContext`, compiled in this repository), and with
(R1) for every model at every limit stage, **(R2) follows**
(`Realization.residualReceiving_of_hasSeparatedPinnedExtensions`, compiled in this repository,
both hypotheses explicit).

**One model at a time.**  The same argument works in a single model: in a model `R` at a limit
stage `α` with finite-cut receiving ((R1) for `R` alone), with no cover that is a globally rigid
core and with top-grade supremum `K`, the separated pinned extension property at `α` gives exact
one-point receiving of the cofaces of top grade at most `K`
(`Realization.exists_covers_snoc_of_hasSeparatedPinnedExtensions`, compiled in this repository).
Neither (R1) for other models nor the property at other stages is used.

Status of the hypothesis: **false at every stage**
(`SeparationObstruction.not_hasSeparatedPinnedExtensions`, in
`VaughtConjecture.Continuation.SourceGapSeparationObstruction`): a legal source-gap context with a
lawful labelling that keeps the lost top at `⊤` and lowers a root top, and a donor bounding a new
top by that root top, have no separating coface.  The reductions above are correct, with a false
hypothesis; determination for source-gap contexts is not refuted.  The coatom extension property
`StageType.HasCoatomExtensions α` gives the pinned extension (`StageType.exists_pinned_extension`)
but says nothing about the rows of the cells of full scope; it gives the separated pinned
extension at donors without a new top, where the reading is vacuous
(`StageType.exists_separated_of_hasCoatomExtensions`, in
`VaughtConjecture.Continuation.SourceGapPinned`).  The strict source gaps of the
context are not used by the determination; they are what the legality of such a `D'` is expected
to need (argued, not formalized): in a lawful labelling of `D'` in which a cell of graded index
`(univ, K)` dominates the lost top and a new top, the reading keeps the lost top at most the new
top, so a donor labelling lowering a new top must be met by a labelling of `t'` lowering the lost
top while the retained top cells stay `⊤`; below the owner, the strict gaps give such a labelling
(`StageType.IsSourceGapContextAt.exists_isLawfulBelow`, in
`VaughtConjecture.Continuation.SourceGapLowering`).

**The compiled determination counterexamples.**  The hypothesis is stated only over source-gap
contexts, which exclude the apex point over the empty root and the top-free contexts
(`StageType.not_isSourceGapContext_of_isTopFree`, `StageType.not_isSourceGapContext_of_surjective`,
`StageType.not_isSourceGapContext_addApex`).  The determination itself needs a cell `w` of `t'`
labelled `⊤` with every new top of grade at most the grade of `w`; at a top-free context there is
no such `w`, and at a context of top grade below the grade of a new top there is none of large
enough grade; this is where the counterexamples fail, and the source-gap context provides `w` (the
owner, of grade `K`, with `d.topGrade ≤ K`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Finset Label

/-! ### Reading a top through a top -/

namespace CellScheme.Rows.IsLawful

variable {ι β : Type*} {D : CellScheme ι β} {R : D.Rows} {τ : ι → Label.{u}}

/-- **A top read at least as a top is a top**: in a lawful section `τ`, if `τ w = ⊤`, a cell `s`
below `w` has `τ s = ⊤`, and the row of `w` reads a cell `x` below `w` at least as `s`, then
`τ x = ⊤`.  The witness of locality at `w` has suppressor `⊤` up to the grade of `w` and shifter
`⊤` at the row value of `s`; the shifter is monotone and the suppressor antitone. -/
theorem label_eq_top_of_row_le (hτ : R.IsLawful τ) {w : ι} (hw : τ w = ⊤)
    {s x : D.below (D.gradedIndex w)} (hs : τ s = ⊤) (hsx : R.row w s ≤ R.row w x) : τ x = ⊤ := by
  obtain ⟨g, σ, hwit, heq⟩ := hτ.locality w
  -- below `w`, the target of locality is `τ` itself, since `τ w = ⊤`
  have hq (d : D.below (D.gradedIndex w)) : τ d = min (σ (R.row w d)) (g (D.grade d)) := by
    have := heq d
    simp only [hw, min_top_right] at this
    exact this
  have hgw : g (D.grade w) = ⊤ :=
    (_root_.min_eq_top.mp ((hq ⟨w, D.mem_below_gradedIndex w⟩).symm.trans hw)).2
  have hσs : σ (R.row w s) = ⊤ := (_root_.min_eq_top.mp ((hq s).symm.trans hs)).1
  rw [hq x, _root_.min_eq_top]
  exact ⟨top_le_iff.mp (hσs ▸ hwit.monotone hsx), top_le_iff.mp (hgw ▸ hwit.antitone x.2.2)⟩

end CellScheme.Rows.IsLawful

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ}

/-- **A top read at least as a top, through a witness of larger grade**: in a legal stage type
`D`, let `w` and `s` be labelled `⊤`, with `s` and `x` of grade at most that of `w`.  If every cell
of graded index `(univ, grade w)` reads `x` at least as `s` (`Scheme.rowAt`), then `x` is labelled
`⊤`.  Completeness gives a cell of that graded index, availability of the labelling makes one of
them `⊤`, and `CellScheme.Rows.IsLawful.label_eq_top_of_row_le` applies to it.  The grade of `x` is
bounded by that of `w`, not by that of `s`. -/
theorem label_eq_top_of_forall_rowAt_le {D : StageType.{u} α m} (hD : D.IsLegal)
    {w s x : Fin D.card} (hw : D.label w = ⊤) (hs : D.label s = ⊤)
    (hsw : D.toCellScheme.grade s ≤ D.toCellScheme.grade w)
    (hxw : D.toCellScheme.grade x ≤ D.toCellScheme.grade w)
    (hread : ∀ u, D.toCellScheme.gradedIndex u = (univ, D.toCellScheme.grade w) →
      D.rowAt u s ≤ D.rowAt u x) : D.label x = ⊤ := by
  have hg : D.toCellScheme.grade w ≤ #(univ : Finset (Fin m)) := by
    rw [card_univ, Fintype.card_fin]
    exact D.grade_le w
  obtain ⟨u₀, hu₀⟩ := (isLegal_iff.mp hD).2.2 (univ, D.toCellScheme.grade w)
    ⟨D.univ_mem_faces, D.isWellFormed.isWellFormed.grade_pos w, hg⟩
  have hsc : D.toCellScheme.scope w ⊆ D.toCellScheme.scope u₀ := by
    have hsu₀ : D.toCellScheme.scope u₀ = univ := congrArg Prod.fst hu₀
    rw [hsu₀]
    exact subset_univ _
  obtain ⟨u, hu, hwu⟩ := D.isLawful.availability w u₀ hsc (congrArg Prod.snd hu₀).symm
  rw [hu₀] at hu
  rw [hw, top_le_iff] at hwu
  have hb {y : Fin D.card} (hy : D.toCellScheme.grade y ≤ D.toCellScheme.grade w) :
      y ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) := by
    rw [CellScheme.mem_below, hu]
    exact ⟨subset_univ _, hy⟩
  have hr := hread u hu
  rw [Scheme.rowAt_of_mem (hb hsw), Scheme.rowAt_of_mem (hb hxw)] at hr
  exact D.isLawful.label_eq_top_of_row_le (s := ⟨s, hb hsw⟩) (x := ⟨x, hb hxw⟩) hwu hs hr

/-! ### Determination over a separating coface -/

/-- **Stage types on one scheme with a common face agree at the cells visible through it.** -/
private theorem label_eq_of_restrictFace_eq {S : Scheme.{u} m}
    {ℓ ℓ' : Fin S.card → Label.{u}} {hw hw' : S.IsWellFormed} {hc hc' : S.IsCoded}
    {hl : S.rows.IsLawful ℓ} {hl' : S.rows.IsLawful ℓ'} {ha : ∀ d, AtStage α (ℓ d)}
    {ha' : ∀ d, AtStage α (ℓ' d)} {g : Fin n ↪ Fin m} {t : StageType.{u} α n}
    (hq : restrictFace g (⟨S, ℓ, hw, hc, hl, ha⟩ : StageType.{u} α m) = some t)
    (hD : restrictFace g (⟨S, ℓ', hw', hc', hl', ha'⟩ : StageType.{u} α m) = some t)
    {y : Fin S.card} (hy : y ∈ S.visibleCells g) : ℓ y = ℓ' y := by
  obtain ⟨hfq, hq⟩ := (restrictFace_eq_some_iff _ g).mp hq
  obtain ⟨hfD, hD⟩ := (restrictFace_eq_some_iff _ g).mp hD
  obtain ⟨i, rfl⟩ : y ∈ Set.range (S.cellMap g) := by
    rw [Scheme.range_cellMap]
    exact hy
  exact label_congr (hq.trans hD.symm) (i := i) (j := i) rfl

/-- **Determination over a separating coface.**  Let a legal `D'` have face `t'` along the initial
segment and `d` along `h` followed by the new point, and suppose that for every new cell `x` of
`D'` visible in that face and labelled `⊤` there are cells `w` and `s` avoiding the new point and
labelled `⊤`, with `s` and `x` of grade at most that of `w`, such that every cell of graded index
`(univ, grade w)` reads `x` at least as `s`.  Then `d` is determined over `t'` along `h` within the
receiving family of `D'` at a cutoff above every label of `D'` other than `⊤`: the labels other
than `⊤` are kept by the cutoff, the cells avoiding the new point by the face `t'`, and the new
tops by `label_eq_top_of_forall_rowAt_le`. -/
theorem isDeterminedWithin_receivingFamily_of_forall_rowAt_le {t' : StageType.{u} α k}
    {D' : StageType.{u} α (k + 1)} (hD' : D'.IsLegal)
    (hD't' : restrictFace Fin.castSuccEmb D' = some t') {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (hD'd : restrictFace (extendByLast h) D' = some d)
    (hread : ∀ x ∈ D'.visibleCells (extendByLast h), Fin.last k ∈ D'.toCellScheme.scope x →
      D'.label x = ⊤ → ∃ w s, Fin.last k ∉ D'.toCellScheme.scope w ∧
        Fin.last k ∉ D'.toCellScheme.scope s ∧ D'.label w = ⊤ ∧ D'.label s = ⊤ ∧
        D'.toCellScheme.grade s ≤ D'.toCellScheme.grade w ∧
        D'.toCellScheme.grade x ≤ D'.toCellScheme.grade w ∧
        ∀ u, D'.toCellScheme.gradedIndex u = (univ, D'.toCellScheme.grade w) →
          D'.rowAt u s ≤ D'.rowAt u x)
    {δ : Ordinal.{u}} (hδ : ∀ j, D'.label j ≠ ⊤ → D'.label j < (δ : Label.{u})) :
    IsDeterminedWithin (receivingFamily D' δ) t' h d := fun q hq hqt ↦ by
  obtain ⟨hs, hl⟩ := hq
  obtain ⟨S, ℓ, hw, hc, hlaw, hat⟩ := q
  obtain ⟨S', ℓ', hw', hc', hlaw', hat'⟩ := D'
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
  -- the cells avoiding the new point are kept
  have hpriv (y : Fin S.card) (hy : Fin.last k ∉ S.toCellScheme.scope y) : ℓ y = ℓ' y :=
    label_eq_of_restrictFace_eq hqt hD't' (Scheme.mem_visibleCells.mpr fun z hz ↦
      Fin.exists_castSucc_eq.mpr fun hzl ↦ hy (hzl ▸ hz))
  -- legality concerns only the scheme
  have hq' : (⟨S, ℓ, hw, hc, hlaw, hat⟩ : StageType.{u} α (k + 1)).IsLegal := hD'
  have hvis (x : Fin S.card) (hx : x ∈ S.visibleCells (extendByLast h)) : ℓ x = ℓ' x := by
    by_cases hxt : ℓ' x = ⊤
    · by_cases hxl : Fin.last k ∈ S.toCellScheme.scope x
      · obtain ⟨w, s, hwl, hsl, hwt, hst, hsw, hxw, hrd⟩ := hread x hx hxl hxt
        rw [hxt]
        exact label_eq_top_of_forall_rowAt_le (D := ⟨S, ℓ, hw, hc, hlaw, hat⟩) hq'
          ((hpriv w hwl).trans hwt) ((hpriv s hsl).trans hst) hsw hxw hrd
      · exact hpriv x hxl
    · exact hnt x hxt
  rw [← hD'd]
  by_cases hfm : univ.map (extendByLast h) ∈ S.toCellScheme.faces
  · rw [restrictFace_of_mem _ _ hfm, restrictFace_of_mem _ _ hfm]
    refine congrArg some (ext rfl fun i j hij ↦ ?_)
    obtain rfl : i = j := Fin.ext hij
    exact hvis _ (S.cellMap_mem _ i)
  · rw [restrictFace_of_notMem _ _ hfm, restrictFace_of_notMem _ _ hfm]

/-! ### Separated pinned extensions -/

/-- A one-point coface `D'` of `t'` (with `hD'` its face along the initial segment) **separates the
new tops along `h` through the cell `r` of `t'` at grade `K`**: every cell of `D'` of graded index
`(univ, K)` reads every new cell visible through `h` followed by the new point and labelled `⊤` at
least as it reads `r`. -/
def SeparatesThrough {t' : StageType.{u} α k} {D' : StageType.{u} α (k + 1)}
    (hD' : restrictFace Fin.castSuccEmb D' = some t') (h : Fin n ↪ Fin k) (K : ℕ)
    (r : Fin t'.card) : Prop :=
  ∀ x ∈ D'.visibleCells (extendByLast h), Fin.last k ∈ D'.toCellScheme.scope x →
    D'.label x = ⊤ → ∀ u, D'.toCellScheme.gradedIndex u = (univ, K) →
      D'.rowAt u (faceCell hD' r) ≤ D'.rowAt u x

variable (α) in
/-- The **separated pinned extension property** at stage `α`: for every legal source-gap context
`t'` of grade `K` along `h`, with lost top `r`, and every legal one-point coface `d` of top grade at
most `K` of the face `t` of `t'` along `h`, some legal one-point coface `D'` of `t'` has face `d`
along `h` followed by the new point and separates the new tops along `h` through `r` at grade `K`
(`StageType.SeparatesThrough`).  False at every stage
(`SeparationObstruction.not_hasSeparatedPinnedExtensions`); from the coatom extension property it
is compiled only at donors without a new top. -/
def HasSeparatedPinnedExtensions : Prop :=
  ∀ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (l : Fin k) (o r : Fin t'.card),
    t'.IsLegal → t'.IsSourceGapContextAt K h l o r → ∀ t : StageType.{u} α n,
      restrictFace h t' = some t → ∀ d ∈ t.cofaces, d.topGrade ≤ K →
        ∃ (D' : StageType.{u} α (k + 1)) (hD' : D' ∈ t'.cofaces),
          restrictFace (extendByLast h) D' = some d ∧ SeparatesThrough hD'.2 h K r

/-- **Determination over a separated pinned extension of a source-gap context**: with the owner
as the witness and the lost top as the cell read, every new top is read through cells of `t'`
labelled `⊤`; its grade is at most the top grade of `d`, hence at most `K`. -/
theorem isDeterminedWithin_of_separatesThrough {K : ℕ} {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} {l : Fin k} {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt K h l o r)
    {D' : StageType.{u} α (k + 1)} (hD' : D' ∈ t'.cofaces) {d : StageType.{u} α (n + 1)}
    (hdK : d.topGrade ≤ K) (hD'd : restrictFace (extendByLast h) D' = some d)
    (hsep : SeparatesThrough hD'.2 h K r) {δ : Ordinal.{u}}
    (hδ : ∀ j, D'.label j ≠ ⊤ → D'.label j < (δ : Label.{u})) :
    IsDeterminedWithin (receivingFamily D' δ) t' h d := by
  refine isDeterminedWithin_receivingFamily_of_forall_rowAt_le hD'.1 hD'.2 hD'd
    (fun x hx hxl hxt ↦ ⟨faceCell hD'.2 o, faceCell hD'.2 r, last_notMem_scope_faceCell _ _,
      last_notMem_scope_faceCell _ _, by rw [label_faceCell, hs.label_owner],
      by rw [label_faceCell, hs.label_lost], ?_, ?_, ?_⟩) hδ
  · rw [grade_faceCell, grade_faceCell, hs.grade_owner, ← hs.topGrade_eq]
    exact grade_le_topGrade hs.label_lost
  · -- a new top is a top of `d`
    obtain ⟨y, rfl⟩ := D'.toScheme.exists_faceCell_eq
      (comap_toScheme_of_restrictFace hD'd) hx
    have hy : d.label y = ⊤ := (label_faceCell hD'd y).symm.trans hxt
    rw [grade_faceCell hD'.2 o, hs.grade_owner]
    exact ((D'.toScheme.grade_faceCell _ y).trans_le (grade_le_topGrade hy)).trans hdK
  · intro u hu
    rw [grade_faceCell, hs.grade_owner] at hu
    exact hsep x hx hxl hxt u hu

end StageType

namespace Realization

/-- **Cutoff determination for source-gap contexts from separated pinned extensions**: if the
separated pinned extension property holds at every limit stage, cutoff determination holds for
source-gap contexts, at a cutoff above every label of the separating coface other than `⊤`. -/
theorem cutoffDetermination_isSourceGapContext
    (hsep : ∀ ⦃α : Ordinal.{u}⦄, Order.IsSuccLimit α → StageType.HasSeparatedPinnedExtensions α) :
    CutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContext K h where
  exists_coface _ _ _ _ t' h hα ht' hP t ht d hd hdK := by
    obtain ⟨l, o, r, hs⟩ := hP
    obtain ⟨D', hD', hD'd, hsp⟩ := hsep hα t' h l o r ht' hs t ht d hd hdK
    obtain ⟨δ, hδα, hδ⟩ := D'.exists_lt_forall_label_lt hα
    exact ⟨D', hD', δ, isPermittedCutoff_iff.mpr ⟨δ, hδα, rfl⟩,
      StageType.isDeterminedWithin_of_separatesThrough hs hD' hdK hD'd hsp hδ⟩

variable {α : Ordinal.{u}} {M : Type w} {R : Realization.{u, w} α M} {n : ℕ}

/-- **Exact residual receiving in one model, from separated pinned extensions at its stage**: in a
model `R` at a limit stage `α` with finite-cut receiving ((R1) for `R` alone), with no cover that is
a globally rigid core and with top-grade supremum `K`, if the separated pinned extension property
holds at `α`, then every one-point coface of top grade at most `K` of the type of a cover is the
type of the cover extended by one point.  The compiled acquisition of a source-gap context, the
determination over a separated pinned extension, and finite-cut receiving of `R`. -/
theorem exists_covers_snoc_of_hasSeparatedPinnedExtensions (hα : Order.IsSuccLimit α)
    (hR : R.IsModel) (hrec : R.HasFiniteCutReceiving)
    (hsep : StageType.HasSeparatedPinnedExtensions α)
    (hcore : ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c)
    {K : ℕ} (hK : R.topGradeSup = K) {t : StageType.{u} α n} {c : Fin n → M} (hc : R.Covers t c)
    {d : StageType.{u} α (n + 1)} (hd : d ∈ t.cofaces) (hdK : d.topGrade ≤ K) :
    ∃ y : M, R.Covers d (Fin.snoc c y) := by
  obtain ⟨k, t', c', e, hc', hcc', -, o, r, hs⟩ :=
    exists_covers_isSourceGapContextAt hα hR hcore hK hc
  obtain ⟨D', hD', hD'd, hsp⟩ := hsep t' _ _ o r (hR.isLegal _ _ hc'.eval_eq) hs t
    (restrictFace_of_covers hR.isConsistent hc hc' hcc') d hd hdK
  obtain ⟨δ, hδα, hδ⟩ := D'.exists_lt_forall_label_lt hα
  rw [← hcc']
  exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
    (hrec.realizesOver_receivingFamily hc' hD' (isPermittedCutoff_iff.mpr ⟨δ, hδα, rfl⟩))
    (StageType.isDeterminedWithin_of_separatesThrough hs hD' hdK hD'd hsp hδ)

/-- **(R2) from (R1) and separated pinned extensions**: (R1) for every model at every limit stage
and the separated pinned extension property at every limit stage give (R2), through the compiled
residual acquisition of source-gap contexts.  The second hypothesis is false
(`SeparationObstruction.not_hasSeparatedPinnedExtensions`). -/
theorem residualReceiving_of_hasSeparatedPinnedExtensions
    (hrec : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving)
    (hsep : ∀ ⦃α : Ordinal.{u}⦄, Order.IsSuccLimit α → StageType.HasSeparatedPinnedExtensions α) :
    ResidualReceiving.{u, w} :=
  residualReceiving_of_cutoffDetermination_isSourceGapContext hrec
    (cutoffDetermination_isSourceGapContext hsep)

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapSeparatedInstance
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fin.VecNotation
-- import Mathlib.Tactic.FinCases
-- import VaughtConjecture.Continuation.SourceGapDetermination
-- import VaughtConjecture.Extension.Coding
-- import VaughtConjecture.Geometry.IntervalPlan
-- import VaughtConjecture.Label.StepWitness

/-!
# A separated pinned extension of a source-gap context, and determination over it

Roadmap, Layer 3 ((R2) of the table of 3.4); the separated pinned extensions of
`VaughtConjecture.Continuation.SourceGapDetermination`.

**The display** (`SeparatedInstance.D α`, `SeparatedInstance.isLegal_D`).  On two points with the
interval plan, five cells:

| cell | scope    | grade | row on the cells `0`–`3`    | label |
|------|----------|-------|-----------------------------|-------|
| 0    | `{0}`    | 1     | `(1, ω + 2, 1, ω + 2)`      | `⊤`   |
| 1    | `{0}`    | 1     | the same                    | `⊤`   |
| 2    | `{1}`    | 1     | the same                    | `⊤`   |
| 3    | `univ`   | 1     | the same                    | `⊤`   |
| 4    | `univ`   | 2     | `⊥`                         | `⊥`   |

(each row is read at the cells below its cell).  Every row reads the cells `0` and `2` at `1` and
the cells `1` and `3` at `ω + 2`; the cell `4` is dead.  The labellings `(a, b, a, b, ⊥)` with
`a ≤ b` self-visible at `1` are lawful (`SeparatedInstance.isLawful_lab`), through the shifter
sending the labels below `ω` other than `⊥` to `a` and those at least `ω` to `b`
(`SeparatedInstance.isWitness_twoLevel`); conversely, in a labelling lawful below `(univ, 1)`,
availability puts every cell below the cell `3`, which reads `0` and `2` alike and `1` and `3`
alike, so `0` and `2` agree and `1` and `3` agree.  The
rows are these labellings; bountifulness reduces to the lifts from `({0}, 1)` and `({1}, 1)` to
`(univ, 1)`, which copy the prescription along the pairs `(0, 2)` and `(1, 3)`.

**The context and the donor.**  The face of the display on `{0}` (`SeparatedInstance.context α`,
cells `0` and `1`, both `⊤`) is a source-gap context of grade `1` along the empty root, with lost
point `0`, owner `1` and lost top `0`: the gap at the owner is `visibilityReplace 1 1 1 = 1 <
ω + 2`, and no top cell avoids the lost point.  The face on `{1}` (`SeparatedInstance.donor α`,
the cell `2`, `⊤`) is a legal one-point coface of the empty type with a new top.

**Separation and determination** (`SeparatedInstance.separatesThrough_D`,
`SeparatedInstance.isDeterminedWithin_donor`, compiled in this repository).  The display is a
legal one-point coface of the context with face the donor along the empty root followed by the new
point, and its only cell of graded index `(univ, 1)`, the cell `3`, reads the new top `2` as it
reads the lost top `0`.  So the conclusion of the separated pinned extension property
(`StageType.HasSeparatedPinnedExtensions`) holds at this context and this donor, and the donor is
determined over the context at every cutoff: every member of the receiving family of the display
with face the context has face the donor, the new top included.  This is one input, with the
empty root and grade `1`; the property itself is false
(`SeparationObstruction.not_hasSeparatedPinnedExtensions`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.SeparatedInstance

open Finset Label CellScheme StageType
open scoped Ordinal

/-! ### A shifter with two values -/

/-- The label `ω + 2`. -/
noncomputable abbrev omegaAddTwo : Label.{u} :=
  ((ω + ((2 : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})

private theorem one_lt_coe_omega0 : (1 : Label.{u}) < ((ω : Ordinal.{u}) : Label.{u}) := by
  simp

private theorem not_omegaAddTwo_lt : ¬ omegaAddTwo.{u} < ((ω : Ordinal.{u}) : Label.{u}) :=
  fun h ↦ (not_lt.mpr le_self_add) (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h))

private theorem one_lt_omegaAddTwo : (1 : Label.{u}) < omegaAddTwo.{u} :=
  one_lt_coe_omega0.trans_le (not_lt.mp not_omegaAddTwo_lt)

private theorem isSelfVisible_omegaAddTwo : IsSelfVisible 1 omegaAddTwo.{u} :=
  isSelfVisible_coe_add Ordinal.isSuccLimit_omega0.isSuccPrelimit (by omega)

private theorem isSelfVisible_one' : IsSelfVisible 1 (1 : Label.{u}) := isSelfVisible_one.mpr le_rfl

/-- The shifter sending `⊥` to `⊥`, every other label below `ω` to `a`, and every label at least
`ω` to `b`. -/
noncomputable def twoLevel (a b x : Label.{u}) : Label.{u} :=
  if x < ((ω : Ordinal.{u}) : Label.{u}) then (if x = ⊥ then ⊥ else a) else b

/-- The shifter is invariant under visibility replacement. -/
private theorem twoLevel_visibilityReplace (a b x : Label.{u}) (k i : ℕ) :
    twoLevel a b (visibilityReplace k i x) = twoLevel a b x := by
  simp only [twoLevel, Label.visibilityReplace_lt_iff Ordinal.isSuccLimit_omega0.isSuccPrelimit,
    visibilityReplace_eq_bot_iff]

/-- **The two-valued shifter is a witness** with the step suppressor at `1`, for `a ≤ b`
self-visible at `1`. -/
theorem isWitness_twoLevel {a b : Label.{u}} (ha : IsSelfVisible 1 a) (hb : IsSelfVisible 1 b)
    (hab : a ≤ b) : IsWitness (stepSuppressor 1) (twoLevel a b) where
  antitone := (IsWitness.id_step 1).antitone
  isSelfVisible := (IsWitness.id_step 1).isSelfVisible
  map_bot := by simp [twoLevel, WithBot.bot_lt_coe]
  monotone := by
    intro x y hxy
    simp only [twoLevel]
    by_cases hy : y < ((ω : Ordinal.{u}) : Label.{u})
    · rw [ite_eq_left (hxy.trans_lt hy), ite_eq_left hy]
      by_cases hx0 : x = ⊥
      · rw [ite_eq_left hx0]
        exact bot_le
      · rw [ite_eq_right hx0,
          ite_eq_right (show ¬ y = ⊥ from fun h ↦ hx0 (le_bot_iff.mp (h ▸ hxy)))]
    · rw [ite_eq_right hy]
      split_ifs <;> first | exact bot_le | exact hab | exact le_rfl
  visibilityReplace_comm x k hx i hi := by
    rw [twoLevel_visibilityReplace]
    have hsv : IsSelfVisible 1 (twoLevel a b x) := by
      simp only [twoLevel]
      split_ifs
      exacts [isSelfVisible_bot _, ha, hb]
    by_cases hk : k ≤ 1
    · exact ((hsv.mono hk).visibilityReplace_eq i).symm
    · rw [stepSuppressor_of_lt (by omega), le_bot_iff] at hx
      rw [hx, visibilityReplace_bot]

/-- Rows of grade `1` with values `⊥`, `1`, `ω + 2` transform to sections with values `⊥`, `a`,
`b` at the same cells. -/
theorem transformsTo_twoLevel {E : Type*} {grade : E → ℕ} (hg : ∀ d, grade d = 1)
    {r t : E → Label.{u}} {a b : Label.{u}} (ha : IsSelfVisible 1 a) (hb : IsSelfVisible 1 b)
    (hab : a ≤ b)
    (h : ∀ d, (r d = ⊥ ∧ t d = ⊥) ∨ (r d = 1 ∧ t d = a) ∨ (r d = omegaAddTwo ∧ t d = b)) :
    TransformsTo grade r t :=
  ⟨_, _, isWitness_twoLevel ha hb hab, fun d ↦ by
    rw [hg d, stepSuppressor_of_le le_rfl, min_top_right]
    rcases h d with ⟨hr, ht⟩ | ⟨hr, ht⟩ | ⟨hr, ht⟩ <;> rw [hr, ht, twoLevel]
    · simp [WithBot.bot_lt_coe]
    · rw [ite_eq_left one_lt_coe_omega0, ite_eq_right (by simp)]
    · rw [ite_eq_right not_omegaAddTwo_lt]⟩

/-! ### The display -/

/-- The cells on `Fin 2`, with faces the intervals: `0`, `1` of scope `{0}`, `2` of scope `{1}`,
`3` of scope `univ`, all of grade `1`, and `4` of scope `univ` and grade `2`. -/
def cells : CellScheme (Fin 5) (Fin 2) :=
  ⟨univ, Geometry.intervalPlan univ, ![{0}, {0}, {1}, univ, univ], ![1, 1, 1, 1, 2]⟩

/-- The value read at a cell: `1` at `0` and `2`, `ω + 2` at `1` and `3`, `⊥` at `4`. -/
noncomputable def val : Fin 5 → Label.{u} := ![1, omegaAddTwo, 1, omegaAddTwo, ⊥]

/-- The rows: the dead cell `4` reads `⊥`; every other cell reads `val`. -/
noncomputable def rowValue (s t : Fin 5) : Label.{u} := if s = 4 then ⊥ else val t

/-- The scheme of the display. -/
noncomputable abbrev S : Scheme.{u} 2 := ⟨5, cells, ⟨fun s d ↦ rowValue s d.1⟩⟩

/-- The labelling `(a, b, a, b, ⊥)`. -/
noncomputable def lab (a b : Label.{u}) : Fin 5 → Label.{u} := ![a, b, a, b, ⊥]

/-- Every cell other than `4` has grade `1`. -/
private theorem grade_eq_one : ∀ d : Fin 5, d ≠ 4 → cells.grade d = 1 := by decide

/-- The cells below a cell other than `4` are among `0`–`3`. -/
private theorem ne_four_of_le : ∀ s d : Fin 5, s ≠ 4 → cells.gradedIndex d ≤ cells.gradedIndex s →
    d ≠ 4 := by decide

/-- **Lawful sections**: `(a, b, a, b, ⊥)` is lawful for `a ≤ b` self-visible at `1`. -/
theorem isLawful_lab {a b : Label.{u}} (ha : IsSelfVisible 1 a) (hb : IsSelfVisible 1 b)
    (hab : a ≤ b) : S.{u}.rows.IsLawful (lab a b) where
  orderly d := by
    fin_cases d
    exacts [ha, hb, ha, hb, isSelfVisible_bot _]
  locality s := by
    by_cases hs : s = 4
    · subst hs
      convert TransformsTo.bot _ _ using 1
      funext d
      -- the transformed section at the dead cell `4`
      change min _ (lab a b 4) = ⊥
      simp [lab]
    · -- the label at `s`, `a` or `b`, caps the section below `s`
      have hcap : ∀ d : Fin 5, d ≠ 4 → cells.gradedIndex d ≤ cells.gradedIndex s →
          min (lab a b d) (lab a b s) = if val.{u} d = 1 then min a (lab a b s)
            else min b (lab a b s) := by
        intro d hd _
        fin_cases d <;> simp_all [lab, val, (one_lt_omegaAddTwo.{u}).ne']
      have hls : lab a b s = a ∨ lab a b s = b := by
        fin_cases s <;> simp_all [lab]
      rcases hls with hla | hlb
      · refine transformsTo_twoLevel (a := a) (b := a)
          (fun d : cells.below (cells.gradedIndex s) ↦ grade_eq_one d.1
            (ne_four_of_le s d.1 hs d.2)) ha ha le_rfl fun ⟨d, hd⟩ ↦ ?_
        have hd4 := ne_four_of_le s d hs hd
        have h := hcap d hd4 hd
        rw [hla, min_self, min_eq_right hab] at h
        right
        -- the row of `s` at `d` is `val d`
        change (rowValue s d = 1 ∧ _) ∨ (rowValue s d = omegaAddTwo ∧ _)
        simp only [rowValue, hs, ite_false]
        fin_cases d <;> simp_all [val]
      · refine transformsTo_twoLevel (a := a) (b := b)
          (fun d : cells.below (cells.gradedIndex s) ↦ grade_eq_one d.1
            (ne_four_of_le s d.1 hs d.2)) ha hb hab fun ⟨d, hd⟩ ↦ ?_
        have hd4 := ne_four_of_le s d hs hd
        have h := hcap d hd4 hd
        rw [hlb, min_eq_left hab, min_self] at h
        right
        -- the row of `s` at `d` is `val d`
        change (rowValue s d = 1 ∧ _) ∨ (rowValue s d = omegaAddTwo ∧ _)
        simp only [rowValue, hs, ite_false]
        fin_cases d <;> simp_all [val]
  availability s t hst hg := by
    have key : ∀ s t : Fin 5, cells.scope s ⊆ cells.scope t → cells.grade s = cells.grade t →
        ∃ u : Fin 5, cells.gradedIndex u = cells.gradedIndex t ∧
          (u = s ∨ (s ≠ 4 ∧ (u = 1 ∨ u = 3))) := by decide
    obtain ⟨u, hu, hu'⟩ := key s t hst hg
    refine ⟨u, hu, ?_⟩
    rcases hu' with rfl | ⟨h4, rfl | rfl⟩
    · exact le_rfl
    · fin_cases s <;> simp_all [lab]
    · fin_cases s <;> simp_all [lab]

/-- **Lawful sections below `({0}, 1)`**, necessary conditions: self-visible at `1` at `0` and `1`,
and `0` at most `1` (the cell `0` reads `0` at `1` and `1` at `ω + 2`). -/
private theorem conditions_zero {w : Fin 5 → Label.{u}}
    (hq : S.{u}.rows.IsLawfulBelow (({0} : Finset (Fin 2)), 1) (fun d ↦ w d)) :
    IsSelfVisible 1 (w 0) ∧ IsSelfVisible 1 (w 1) ∧ w 0 ≤ w 1 := by
  obtain ⟨ho, hl, -⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hq
  have m : ∀ i : Fin 5, i = 0 ∨ i = 1 → cells.gradedIndex i ≤ (({0} : Finset (Fin 2)), 1) := by
    decide
  refine ⟨ho 0 (m 0 (.inl rfl)), ho 1 (m 1 (.inr rfl)), ?_⟩
  have := (hl 0 (m 0 (.inl rfl))).le_of_le
    (d := ⟨0, show cells.gradedIndex 0 ≤ cells.gradedIndex 0 from le_rfl⟩)
    (d' := ⟨1, show cells.gradedIndex 1 ≤ cells.gradedIndex 0 by decide⟩)
    (by
      -- the row of `0` reads `0` at `1` and `1` at `ω + 2`
      change rowValue 0 0 ≤ rowValue 0 1
      simp only [rowValue, val]
      exact one_lt_omegaAddTwo.le) le_rfl
  simpa using this

/-- **Lawful sections below `(univ, 1)`**, necessary conditions: self-visible at `1` at `0`–`3`,
`0` and `2` equal, `1` and `3` equal, and `0` at most `1`.  Availability puts each of `0`–`3`
below the cell `3`, the only cell of graded index `(univ, 1)`, which reads `0`, `2` alike and `1`,
`3` alike. -/
private theorem conditions_univ {w : Fin 5 → Label.{u}}
    (hq : S.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) (fun d ↦ w d)) :
    IsSelfVisible 1 (w 0) ∧ IsSelfVisible 1 (w 1) ∧ w 0 = w 2 ∧ w 1 = w 3 ∧ w 0 ≤ w 1 := by
  obtain ⟨ho, hl, ha⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hq
  have m : ∀ i : Fin 5, i ≠ 4 → cells.gradedIndex i ≤ ((univ : Finset (Fin 2)), 1) := by decide
  have only3 : ∀ u : Fin 5, cells.gradedIndex u = cells.gradedIndex 3 → u = 3 := by decide
  have below3 : ∀ i : Fin 5, i ≠ 4 → cells.gradedIndex i ≤ cells.gradedIndex 3 := by decide
  -- availability: every cell `i ≠ 4` lies below the cell `3`
  have hav (i : Fin 5) (hi : i ≠ 4) : w i ≤ w 3 := by
    obtain ⟨u, hu, hle⟩ := ha i 3 (m 3 (by decide)) ((below3 i hi).1) (by
      revert i; decide)
    rwa [only3 u hu] at hle
  -- locality at `3`: equal row values give equal capped labels
  have hloc (i j : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (hv : val.{u} i = val.{u} j) :
      min (w i) (w 3) = min (w j) (w 3) := by
    have h1 := (hl 3 (m 3 (by decide))).le_of_le (d := ⟨i, below3 i hi⟩) (d' := ⟨j, below3 j hj⟩)
      (by
        -- the row of `3` is `val`
        change rowValue 3 i ≤ rowValue 3 j
        simp only [rowValue, show (3 : Fin 5) ≠ 4 by decide, ite_false, hv, le_refl])
      (by rw [grade_eq_one j hj, grade_eq_one i hi])
    have h2 := (hl 3 (m 3 (by decide))).le_of_le (d := ⟨j, below3 j hj⟩) (d' := ⟨i, below3 i hi⟩)
      (by
        -- the row of `3` is `val`
        change rowValue 3 j ≤ rowValue 3 i
        simp only [rowValue, show (3 : Fin 5) ≠ 4 by decide, ite_false, hv, le_refl])
      (by rw [grade_eq_one j hj, grade_eq_one i hi])
    exact le_antisymm h1 h2
  have h02 := hloc 0 2 (by decide) (by decide) rfl
  have h13 := hloc 1 3 (by decide) (by decide) rfl
  rw [min_eq_left (hav 0 (by decide)), min_eq_left (hav 2 (by decide))] at h02
  rw [min_eq_left (hav 1 (by decide)), min_self] at h13
  exact ⟨ho 0 (m 0 (by decide)), ho 1 (m 1 (by decide)), h02, h13,
    h13 ▸ hav 0 (by decide)⟩

/-- **The capped lift from `({0}, 1)` to `(univ, 1)`**: the prescription `(a, b)` at `0`, `1`
lifts to `(a, b, a, b, ⊥)`. -/
private theorem cappedLift_zero
    (h : (({0} : Finset (Fin 2)), 1) ≤ ((univ : Finset (Fin 2)), 1)) :
    S.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨-, -, hq02, hq13, -⟩ := conditions_univ (CellScheme.Rows.isLawfulBelow_extendBot.mpr hq)
  obtain ⟨hv0, hv1, h01⟩ := conditions_zero (CellScheme.Rows.isLawfulBelow_extendBot.mpr hp)
  set wq := CellScheme.Rows.extendBot ((univ : Finset (Fin 2)), 1) q
  set wp := CellScheme.Rows.extendBot (({0} : Finset (Fin 2)), 1) p
  have hqw : ∀ d, q d = wq d := fun d ↦ (CellScheme.Rows.extendBot_of_mem q d.2).symm
  have hpw : ∀ d, p d = wp d := fun d ↦ (CellScheme.Rows.extendBot_of_mem p d.2).symm
  have m0 : cells.gradedIndex 0 ≤ (({0} : Finset (Fin 2)), 1) := by decide
  have m1 : cells.gradedIndex 1 ≤ (({0} : Finset (Fin 2)), 1) := by decide
  have hc0 : min (wq 0) c = min (wp 0) c := by
    have := hpq ⟨0, m0⟩; rwa [hqw, hpw] at this
  have hc1 : min (wq 1) c = min (wp 1) c := by
    have := hpq ⟨1, m1⟩; rwa [hqw, hpw] at this
  refine ⟨fun d ↦ lab (wp 0) (wp 1) d,
    CellScheme.Rows.IsLawful.isLawfulBelow (isLawful_lab hv0 hv1 h01) _,
    fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [hqw]
    have hd' : cells.gradedIndex d ≤ ((univ : Finset (Fin 2)), 1) := hd
    fin_cases d
    · exact hc0.symm
    · exact hc1.symm
    · -- the lift at `2` is the prescription at `0`
      change min (wp 0) c = min (wq 2) c
      rw [← hq02, hc0]
    · -- the lift at `3` is the prescription at `1`
      change min (wp 1) c = min (wq 3) c
      rw [← hq13, hc1]
    · exact absurd hd' (by decide)
  · have hd' : cells.gradedIndex d ≤ (({0} : Finset (Fin 2)), 1) := hd
    have key : ∀ d : Fin 5, cells.gradedIndex d ≤ (({0} : Finset (Fin 2)), 1) → d = 0 ∨ d = 1 := by
      decide
    rw [hpw]
    rcases key d hd' with rfl | rfl <;> rfl

/-- **The capped lift from `({1}, 1)` to `(univ, 1)`**: the prescription `x` at `2` lifts to
`(x, max b x, x, max b x, ⊥)`, for `b` the ambient label at `1`. -/
private theorem cappedLift_one
    (h : (({1} : Finset (Fin 2)), 1) ≤ ((univ : Finset (Fin 2)), 1)) :
    S.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨-, hv1, hq02, hq13, hq01⟩ :=
    conditions_univ (CellScheme.Rows.isLawfulBelow_extendBot.mpr hq)
  set wq := CellScheme.Rows.extendBot ((univ : Finset (Fin 2)), 1) q
  set wp := CellScheme.Rows.extendBot (({1} : Finset (Fin 2)), 1) p
  have hqw : ∀ d, q d = wq d := fun d ↦ (CellScheme.Rows.extendBot_of_mem q d.2).symm
  have hpw : ∀ d, p d = wp d := fun d ↦ (CellScheme.Rows.extendBot_of_mem p d.2).symm
  have m2 : cells.gradedIndex 2 ≤ (({1} : Finset (Fin 2)), 1) := by decide
  have hv2 : IsSelfVisible 1 (wp 2) := by
    rw [← hpw ⟨2, m2⟩]; exact hp.orderly ⟨2, m2⟩
  have hc2 : min (wq 2) c = min (wp 2) c := by
    have := hpq ⟨2, m2⟩; rwa [hqw, hpw] at this
  -- the ambient label at `1`, raised to the prescription
  have hmax : min (max (wq 1) (wp 2)) c = min (wq 1) c := by
    rw [min_max_distrib_right, ← hc2, ← hq02, max_eq_left (min_le_min_right c hq01)]
  refine ⟨fun d ↦ lab (wp 2) (max (wq 1) (wp 2)) d,
    CellScheme.Rows.IsLawful.isLawfulBelow (isLawful_lab hv2 (hv1.max hv2) (le_max_right _ _)) _,
    fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [hqw]
    have hd' : cells.gradedIndex d ≤ ((univ : Finset (Fin 2)), 1) := hd
    fin_cases d
    · -- the lift at `0` is the prescription at `2`
      change min (wp 2) c = min (wq 0) c
      rw [hq02, hc2]
    · exact hmax
    · exact hc2.symm
    · -- the lift at `3` is the raised label at `1`
      change min (max (wq 1) (wp 2)) c = min (wq 3) c
      rw [← hq13, hmax]
    · exact absurd hd' (by decide)
  · have hd' : cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) := hd
    have key : ∀ d : Fin 5, cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) → d = 2 := by
      decide
    obtain rfl := key d hd'
    rw [hpw]
    rfl

/-- **The scheme of the display is legal.** -/
theorem isLegal_S : S.{u}.IsLegal where
  isWellFormed := ⟨rfl, ⟨inferInstance, Geometry.isPlan_intervalPlan _, fun d ↦ by
    have key : ∀ d : Fin 5, cells.scope d ∈ cells.faces ∧ 0 < cells.grade d ∧
        cells.grade d ≤ #(cells.scope d) := by decide
    exact key d⟩⟩
  isCoded s t := by
    have key : ∀ s d : Fin 5, rowValue.{u} s d = ⊥ ∨ rowValue.{u} s d = 1 ∨
        rowValue.{u} s d = omegaAddTwo := by
      intro s d
      fin_cases s <;> fin_cases d <;> simp [rowValue, val]
    -- the rows of `S` are `rowValue`
    change rowValue s t.1 < _
    rcases key s t.1 with h | h | h <;> rw [h]
    · exact WithBot.bot_lt_coe _
    · exact lt_omega0_sq_iff.mpr (.inr ⟨0, 1, by simp⟩)
    · exact lt_omega0_sq_iff.mpr (.inr ⟨1, 2, by simp [omegaAddTwo]⟩)
  isConsistent s := by
    by_cases hs : s = 4
    · subst hs
      have hrow : S.{u}.rows.row 4 = fun _ ↦ ⊥ := by
        funext d
        -- the row of the dead cell is `⊥`
        change rowValue 4 d.1 = ⊥
        simp [rowValue]
      -- consistency at `4` is lawfulness of its row below its graded index
      change S.{u}.rows.IsLawfulBelow (cells.gradedIndex 4) (S.{u}.rows.row 4)
      rw [hrow]
      exact CellScheme.Rows.isLawfulBelow_const_bot _
    · have hrow : S.{u}.rows.row s = fun d ↦ lab 1 omegaAddTwo d.1 := by
        funext ⟨d, hd⟩
        have hd4 := ne_four_of_le s d hs hd
        -- the row of `s` at `d` is `val d`
        change rowValue s d = _
        simp only [rowValue, hs, ite_false]
        fin_cases d <;> simp_all [val, lab]
      -- consistency at `s` is lawfulness of its row below its graded index
      change S.{u}.rows.IsLawfulBelow (cells.gradedIndex s) (S.{u}.rows.row s)
      rw [hrow]
      exact CellScheme.Rows.IsLawful.isLawfulBelow
        (isLawful_lab isSelfVisible_one' isSelfVisible_omegaAddTwo one_lt_omegaAddTwo.le) _
  isBountiful := by
    refine CellScheme.Rows.isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY h ↦ ?_
    obtain ⟨B, j⟩ := X
    obtain ⟨C, k⟩ := Y
    obtain ⟨-, hj0, hjB⟩ := hX
    obtain ⟨hBC, -⟩ := h
    have key : ∀ B C : Finset (Fin 2), B ⊆ C → B ≠ ∅ →
        B = C ∨ (B = {0} ∧ C = Finset.univ) ∨ (B = {1} ∧ C = Finset.univ) := by decide
    have hB : B ≠ ∅ := by
      rintro rfl
      simp at hjB
      omega
    rcases key B C hBC hB with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact CellScheme.Rows.cappedLift_of_fst_eq _ rfl
    · obtain rfl : j = 1 := by simp at hjB; omega
      exact cappedLift_zero _
    · obtain rfl : j = 1 := by simp at hjB; omega
      exact cappedLift_one _
  isComplete X hX := by
    obtain ⟨B, j⟩ := X
    obtain ⟨-, hj0, hjB⟩ := hX
    have hj2 : j ≤ 2 := hjB.trans (by simpa using card_le_univ B)
    have key : ∀ B : Finset (Fin 2), ∀ j : Fin 3, 0 < (j : ℕ) → (j : ℕ) ≤ #B →
        ∃ d : Fin 5, cells.gradedIndex d = (B, (j : ℕ)) := by decide
    exact key B ⟨j, by omega⟩ hj0 hjB

/-! ### The display as a stage type, its faces, and determination -/

/-- **The display**: the scheme `S` labelled `⊤` at the cells `0`–`3` and `⊥` at the dead cell. -/
noncomputable def D (α : Ordinal.{u}) : StageType.{u} α 2 where
  toScheme := S
  label := lab ⊤ ⊤
  isWellFormed := isLegal_S.isWellFormed
  isCoded := isLegal_S.isCoded
  isLawful := isLawful_lab (isSelfVisible_top 1) (isSelfVisible_top 1) le_rfl
  atStage d := by fin_cases d <;> simp [lab]

/-- The cells of the display, by their index. -/
abbrev cellD (α : Ordinal.{u}) (i : Fin 5) : Fin (D α).card := i

/-- **The display is legal.** -/
theorem isLegal_D (α : Ordinal.{u}) : (D α).IsLegal := isLegal_S

/-- The empty root on one point. -/
def emptyRoot : Fin 0 ↪ Fin 1 := ⟨Fin.elim0, fun a ↦ a.elim0⟩

/-- The face `{0}` is a face of the display. -/
theorem mem_faces_castSuccEmb (α : Ordinal.{u}) :
    univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (D α).toCellScheme.faces := by
  -- the faces of the display are the interval plan
  change _ ∈ Geometry.intervalPlan univ
  decide +kernel

/-- The empty root followed by the new point spans `{1}`. -/
theorem univ_map_extendByLast : univ.map (extendByLast emptyRoot) = ({1} : Finset (Fin 2)) := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    obtain rfl : i = Fin.last 0 := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [extendByLast_last]
    rfl
  · rintro rfl
    exact ⟨Fin.last 0, by rw [extendByLast_last]; rfl⟩

/-- The face `{1}`, the empty root followed by the new point, is a face of the display. -/
theorem mem_faces_extendByLast (α : Ordinal.{u}) :
    univ.map (extendByLast emptyRoot) ∈ (D α).toCellScheme.faces := by
  rw [univ_map_extendByLast]
  -- the faces of the display are the interval plan
  change _ ∈ Geometry.intervalPlan univ
  decide +kernel

/-- **The context**: the face `{0}` of the display, the cells `0` and `1`, both `⊤`. -/
noncomputable def context (α : Ordinal.{u}) : StageType.{u} α 1 :=
  (D α).comap Fin.castSuccEmb (mem_faces_castSuccEmb α)

/-- **The donor**: the face `{1}` of the display, the cell `2`, `⊤`. -/
noncomputable def donor (α : Ordinal.{u}) : StageType.{u} α 1 :=
  (D α).comap (extendByLast emptyRoot) (mem_faces_extendByLast α)

theorem restrictFace_context (α : Ordinal.{u}) :
    restrictFace Fin.castSuccEmb (D α) = some (context α) := restrictFace_of_mem _ _ _

theorem restrictFace_donor (α : Ordinal.{u}) :
    restrictFace (extendByLast emptyRoot) (D α) = some (donor α) := restrictFace_of_mem _ _ _

/-- The empty root is a face of the context. -/
theorem mem_faces_emptyRoot (α : Ordinal.{u}) :
    univ.map emptyRoot ∈ (context α).toCellScheme.faces := by
  rw [show (context α).toCellScheme = ((D α).toScheme.comap Fin.castSuccEmb).toCellScheme from rfl,
    Scheme.mem_comap_faces]
  -- the faces of the display are the interval plan
  change _ ∈ Geometry.intervalPlan univ
  decide +kernel

/-- The type of the empty root. -/
noncomputable def root (α : Ordinal.{u}) : StageType.{u} α 0 :=
  (context α).comap emptyRoot (mem_faces_emptyRoot α)

theorem restrictFace_root (α : Ordinal.{u}) :
    restrictFace emptyRoot (context α) = some (root α) := restrictFace_of_mem _ _ _

/-- **The donor is a legal one-point coface of the type of the empty root.** -/
theorem donor_mem_cofaces (α : Ordinal.{u}) : donor α ∈ (root α).cofaces := by
  refine ⟨(isLegal_D α).comap _ _, ?_⟩
  rw [restrictFace_trans _ _ _ (restrictFace_donor α), castSuccEmb_trans_extendByLast,
    ← restrictFace_trans _ _ _ (restrictFace_context α), restrictFace_root]

/-- The donor has top grade at most `1`. -/
theorem topGrade_donor_le (α : Ordinal.{u}) : (donor α).topGrade ≤ 1 :=
  topGrade_le_iff.mpr fun d _ ↦ (donor α).grade_le d

/-- The cells `0` and `1` of the display are cells of the context. -/
private theorem exists_context_cell (α : Ordinal.{u}) (i : Fin 5) (hi : i = 0 ∨ i = 1) :
    ∃ z, faceCell (restrictFace_context α) z = cellD α i := by
  refine exists_faceCell_eq_of_last_notMem (restrictFace_context α) ?_
  -- the scopes of the display are those of `cells`
  change Fin.last 1 ∉ cells.scope i
  rcases hi with rfl | rfl <;> decide

/-- A cell of a stage type on one point has full scope. -/
private theorem scope_eq_univ {β : Ordinal.{u}} (t : StageType.{u} β 1) (z : Fin t.card) :
    t.toCellScheme.scope z = univ := by
  have hwf := t.isWellFormed.isWellFormed
  refine Finset.Nonempty.eq_univ (Finset.card_pos.mp ?_)
  exact (hwf.grade_pos z).trans_le (hwf.grade_le_card z)

/-- The row of the display at two of the cells `0`–`3`. -/
private theorem rowAt_D (α : Ordinal.{u}) (s d : Fin 5) (hs : s ≠ 4)
    (hd : cells.gradedIndex d ≤ cells.gradedIndex s) :
    (D α).rowAt (cellD α s) (cellD α d) = val d := by
  rw [Scheme.rowAt_of_mem (show cellD α d ∈ (D α).toCellScheme.below
    ((D α).toCellScheme.gradedIndex (cellD α s)) from hd)]
  -- the rows of the display are `rowValue`
  change rowValue s d = _
  simp [rowValue, hs]

/-- **The context is a source-gap context** of grade `1` along the empty root, with lost point `0`,
owner the cell `1` of the display and lost top the cell `0`. -/
theorem isSourceGapContextAt_context (α : Ordinal.{u}) {o r : Fin (context α).card}
    (ho : faceCell (restrictFace_context α) o = cellD α 1)
    (hr : faceCell (restrictFace_context α) r = cellD α 0) :
    (context α).IsSourceGapContextAt 1 emptyRoot 0 o r where
  notMem_range := fun ⟨i, _⟩ ↦ i.elim0
  topGrade_eq := by
    refine le_antisymm (topGrade_le_iff.mpr fun d _ ↦ (context α).grade_le d) ?_
    have := grade_le_topGrade (t := context α) (d := o) (by
      rw [← label_faceCell (restrictFace_context α), ho]; rfl)
    rwa [← grade_faceCell (restrictFace_context α), ho] at this
  scope_owner := scope_eq_univ _ o
  grade_owner := by rw [← grade_faceCell (restrictFace_context α), ho]; rfl
  label_owner := by rw [← label_faceCell (restrictFace_context α), ho]; rfl
  label_lost := by rw [← label_faceCell (restrictFace_context α), hr]; rfl
  mem_scope_lost := (scope_eq_univ _ r).symm ▸ mem_univ _
  gap_owner := by
    rw [← StageType.rowAt_faceCell (restrictFace_context α),
      ← StageType.rowAt_faceCell (restrictFace_context α), ho, hr,
      rowAt_D α 1 0 (by decide) (by decide), rowAt_D α 1 1 (by decide) le_rfl]
    simpa [val] using one_lt_omegaAddTwo.{u}
  gap_retained a _ ha := absurd (scope_eq_univ _ a ▸ mem_univ _) ha

/-- **The display separates the new top through the lost top**: its only cell of graded index
`(univ, 1)`, the cell `3`, reads the new top `2` as it reads the lost top `0`. -/
theorem separatesThrough_D (α : Ordinal.{u}) {r : Fin (context α).card}
    (hr : faceCell (restrictFace_context α) r = cellD α 0) :
    SeparatesThrough (restrictFace_context α) emptyRoot 1 r := by
  intro x hx _ _ u hu
  have hx' : cells.scope x ⊆ {1} := by
    rw [← univ_map_extendByLast]
    exact (mem_filter.mp hx).2
  have key2 : ∀ y : Fin 5, cells.scope y ⊆ {1} → y = 2 := by decide
  have key3 : ∀ y : Fin 5, cells.gradedIndex y = (Finset.univ, 1) → y = 3 := by decide
  have hx2 : x = cellD α 2 := key2 x hx'
  have hu3 : u = cellD α 3 := key3 u hu
  rw [hr, hx2, hu3, rowAt_D α 3 0 (by decide) (by decide), rowAt_D α 3 2 (by decide) (by decide)]
  rfl

/-- **The conclusion of the separated pinned extension property at this input**: the display is a
legal one-point coface of the context with face the donor along the empty root followed by the new
point, separating its new top through the lost top. -/
theorem exists_separatesThrough (α : Ordinal.{u}) {r : Fin (context α).card}
    (hr : faceCell (restrictFace_context α) r = cellD α 0) :
    ∃ (D' : StageType.{u} α 2) (hD' : D' ∈ (context α).cofaces),
      restrictFace (extendByLast emptyRoot) D' = some (donor α) ∧
        SeparatesThrough hD'.2 emptyRoot 1 r :=
  ⟨D α, ⟨isLegal_D α, restrictFace_context α⟩, restrictFace_donor α, separatesThrough_D α hr⟩

/-- The donor has a new top: its only cell, the cell `2` of the display, is labelled `⊤`. -/
theorem not_isTopFree_donor (α : Ordinal.{u}) : ¬ (donor α).IsTopFree := by
  obtain ⟨z, hz⟩ : ∃ z, faceCell (restrictFace_donor α) z = cellD α 2 :=
    (D α).toScheme.exists_faceCell_eq (comap_toScheme_of_restrictFace (restrictFace_donor α))
      (mem_filter.mpr ⟨mem_univ _, by
        rw [univ_map_extendByLast]
        exact show cells.scope (2 : Fin 5) ⊆ {1} by decide⟩)
  intro h
  exact h z (by rw [← label_faceCell (restrictFace_donor α), hz]; rfl)

/-- **The donor is determined over the context** along the empty root within the receiving family
of the display at every ordinal cutoff: every member of the family whose face on `{0}` is the
context has face the donor on `{1}`, its new top included. -/
theorem isDeterminedWithin_donor (α : Ordinal.{u}) (δ : Ordinal.{u}) :
    IsDeterminedWithin (receivingFamily (D α) δ) (context α) emptyRoot (donor α) := by
  obtain ⟨o, ho⟩ := exists_context_cell α 1 (.inr rfl)
  obtain ⟨r, hr⟩ := exists_context_cell α 0 (.inl rfl)
  refine isDeterminedWithin_of_separatesThrough (isSourceGapContextAt_context α ho hr)
    ⟨isLegal_D α, restrictFace_context α⟩ (topGrade_donor_le α) (restrictFace_donor α)
    (separatesThrough_D α hr) fun j hj ↦ ?_
  -- the only label other than `⊤` is `⊥`, at the dead cell
  have : (D α).label j = ⊥ := by
    change lab ⊤ ⊤ j = ⊥
    change lab ⊤ ⊤ j ≠ ⊤ at hj
    fin_cases j <;> first | exact absurd rfl hj | rfl
  rw [this]
  exact WithBot.bot_lt_coe _

end VaughtConjecture.SeparatedInstance

end
