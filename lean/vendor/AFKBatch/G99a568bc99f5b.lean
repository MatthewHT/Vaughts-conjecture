-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.G2fbf0719f4b32
import AFKBatch.G9f2121f25062a
import AFKBatch.G3b71da7504669
import AFKBatch.G9f744b0346994
import AFKBatch.G348036b02106f
import AFKBatch.Ge511a2af664c6
import AFKBatch.Gf4ea621f161c7
import VaughtConjecture.Label.Visibility
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases


-- VaughtConjecture.Continuation.SourceGapFieldUniversal
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapAdmittedEngine
-- import VaughtConjecture.Continuation.SourceGapFieldAdmission

/-!
# The LOW clause with a separate field: the provisions for arbitrary faces

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3); the state-level test of
`VaughtConjecture.Continuation.SourceGapFieldAdmission`, for arbitrary inputs.

**Faces in general.**  A state is a context face `L : ιC → Label`, a donor face `R : ιD → Label`
and a field `b`, the faces agreeing on a root `ιR` (through `rc : ιR → ιC`, `rd : ιR → ιD`).  The
clause (`FieldAdmission.LowAtG`) is that of `FieldAdmission.LowAt` with the owner `o`, the lost top
`r`, the grade `K`, the designated cells `Lo` below the top and the designated tops `Tops`, and the
frontier `min (L o) (visibilityReplace K K (L r))` (`FieldAdmission.frontierAt`).  The provisions
(`FieldAdmission.IsFieldAdmissionG`) are those of `FieldAdmission.IsFieldAdmission`, with the root
in place of the cell `y`.

**The frontier is at most the retained tops** (`StageType.IsSourceGapContextAt.frontier_le`), in
every lawful labelling of every source-gap context, with no further hypothesis: the witness at the
owner reads the lost top through the gap below every top cell `a` avoiding the lost point; either
`a` is at least the owner, or it is the shifted row value at `a`, which bounds the shifted row value
at `r` and, below the suppressor at `K`, its replacement at `K`.

**The universal provisions** (`FieldAdmission.isFieldAdmissionG_of`): the clause is a field
admission for the context lawfulness `C` and the donor lawfulness `D` as soon as
* the owner is self-visible at `K` in every lawful context face (the order law at the owner);
* **the frontier is at most the root** at a set `A` of root cells (for a source-gap context, the
  root cells labelled `⊤`: `StageType.IsSourceGapContextAt.frontier_le`);
* **donor raising** (`FieldAdmission.DonorRaising`): a lawful donor face, a lawful context face
  agreeing with it on the root capped at `h`, and a label `c` self-visible at `K` at most the
  context face at `A`, give a lawful donor face with the root of the context face, agreeing with
  the donor face capped at `h`, and at least `c` at every designated top at least `h`;
* **owner lowering** (`FieldAdmission.OwnerLowering`): a lawful context face and a lawful donor
  face agreeing with it on the root capped at `h` give a lawful context face with the root of the
  donor face, agreeing with the context face capped at `h`, with frontier at most `h`.

The served faces are those of these conditions, with the field capped at `h`.

**Instances** (`FieldAdmission.isFieldAdmissionG_T`, `FieldAdmission.isFieldAdmissionG_t2`): at
`SeparationObstruction.T` and at `OwnerPartner.t2` (context), with the donor on the scheme of `T`,
for every designation with the designated tops among `z'`, `o'`, `r'`: the frontier bound from the
source-gap clauses of the two inputs, donor raising on the scheme of `T`
(`FieldAdmission.donorRaising_S`), owner lowering on both schemes
(`FieldAdmission.ownerLowering_S`, `FieldAdmission.ownerLowering_S2`).

**A field bounded below by the root fails** (`FieldAdmission.not_exists_field_ge_root`,
`FieldAdmission.not_fieldAboveRoot`): with the root at `ω + 1` (self-visible at `1`, not at `2`)
and the cap `⊥`, no lawful donor face with that root and a field at least it satisfies the clause
(`o' < y'`, and `r'` cannot carry the low maximum).  So a field cell whose lawful values are forced
at least the root cannot carry the field; a free field, or one at most the root, is not refuted.

**Owner lowering from legality** (`FieldAdmission.ownerLowering_of_isLegal`): at a legal
context whose top grade `K` exceeds the dimension `n > 0` of the root and bounds every grade, the
capped lift from the root face (bountifulness) capped at `h` at the cells of grade `K`
(`CellScheme.Rows.IsLawful.capTopGrade`) serves.  So at a legal source-gap context the clause is a
field admission up to donor raising (`FieldAdmission.isFieldAdmissionG_of_donorRaising`); on two
points with a one-point root and `K = 2`, `FieldAdmission.isFieldAdmissionG_two`.

**Status.**  Donor raising is the one remaining hypothesis (named, not derived from legality: the
capped lift controls the donor face only up to the cap, and raising the tops above it needs a
construction that capping does not give); it holds at `T` and `t2`.  No input violating it is
compiled.  The case `K = 1` on two points (owner at the grade of the root) is not covered by owner
lowering from legality.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label SeparationObstruction

/-! ### The frontier at a source-gap context -/

namespace StageType.IsSourceGapContextAt

variable {α : Ordinal.{u}} {n k K : ℕ} {t' : StageType.{u} α k} {g₀ : Fin n ↪ Fin k}
  {l : Fin k} {o r : Fin t'.card}

/-- **The frontier is at most every retained top** in every lawful labelling of a source-gap
context: `min (f o) (visibilityReplace K K (f r)) ≤ f a` for every cell `a` labelled `⊤` whose scope
avoids the lost point. -/
theorem frontier_le (hs : t'.IsSourceGapContextAt K g₀ l o r) {f : Fin t'.card → Label.{u}}
    (hf : t'.rows.IsLawful f) {a : Fin t'.card} (ha : t'.label a = ⊤)
    (hla : l ∉ t'.toCellScheme.scope a) :
    min (f o) (visibilityReplace K K (f r)) ≤ f a := by
  have hga : t'.toCellScheme.grade a ≤ K := hs.topGrade_eq ▸ grade_le_topGrade ha
  have hgr : t'.toCellScheme.grade r ≤ K := hs.topGrade_eq ▸ grade_le_topGrade hs.label_lost
  have hbelow (d : Fin t'.card) (hd : t'.toCellScheme.grade d ≤ K) :
      d ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex o) :=
    (CellScheme.mem_below _).mpr ⟨show t'.toCellScheme.scope d ⊆ t'.toCellScheme.scope o by
      rw [hs.scope_owner]; exact subset_univ _,
      show t'.toCellScheme.grade d ≤ t'.toCellScheme.grade o by rw [hs.grade_owner]; exact hd⟩
  have hgap := hs.gap_retained a ha hla
  rw [Scheme.rowAt_of_mem (hbelow r hgr), Scheme.rowAt_of_mem (hbelow a hga)] at hgap
  set x := t'.rows.row o ⟨r, hbelow r hgr⟩
  set y := t'.rows.row o ⟨a, hbelow a hga⟩
  obtain ⟨g, σ, hw, he⟩ := hf.locality o
  have eo := he ⟨o, hbelow o hs.grade_owner.le⟩
  have er := he ⟨r, hbelow r hgr⟩
  have ea := he ⟨a, hbelow a hga⟩
  change min (f o) (f o) = min (σ (t'.rows.row o ⟨o, _⟩)) (g (t'.toCellScheme.grade o)) at eo
  change min (f r) (f o) = min (σ x) (g (t'.toCellScheme.grade r)) at er
  change min (f a) (f o) = min (σ y) (g (t'.toCellScheme.grade a)) at ea
  rw [min_self] at eo
  have hfo : f o ≤ g K :=
    (eo.le.trans (min_le_right _ _)).trans (hw.antitone hs.grade_owner.ge)
  have hσxy : σ x ≤ σ y := hw.monotone ((le_visibilityReplace (by omega) x).trans hgap.le)
  by_cases hao : f o ≤ f a
  · exact (min_le_left _ _).trans hao
  have hao' : f a < f o := not_le.mp hao
  have hga' : f o ≤ g (t'.toCellScheme.grade a) := hfo.trans (hw.antitone hga)
  have hfa : f a = σ y := by
    rw [min_eq_left hao'.le] at ea
    rcases le_total (σ y) (g (t'.toCellScheme.grade a)) with h1 | h1
    · rw [min_eq_left h1] at ea; exact ea
    · rw [min_eq_right h1] at ea; exact absurd (ea ▸ hga') (not_le.mpr hao')
  by_cases hro : f o ≤ f r
  · rw [min_eq_right hro] at er
    exact absurd ((er ▸ min_le_left _ _ : f o ≤ σ x).trans (hσxy.trans hfa.ge)) (not_le.mpr hao')
  have hro' : f r < f o := not_le.mp hro
  rw [min_eq_left hro'.le] at er
  by_cases hσx : σ x ≤ g K
  · have hc := hw.visibilityReplace_comm x K hσx K le_rfl
    refine (min_le_right _ _).trans ?_
    calc visibilityReplace K K (f r) ≤ visibilityReplace K K (σ x) :=
          monotone_visibilityReplace le_rfl (er ▸ min_le_left _ _)
      _ = σ (visibilityReplace K K x) := hc.symm
      _ ≤ σ y := hw.monotone hgap.le
      _ = f a := hfa.symm
  · have hlt : f r < σ x := hro'.trans_le (hfo.trans (not_le.mp hσx).le)
    have hfr : f r = g (t'.toCellScheme.grade r) := by
      rcases le_total (σ x) (g (t'.toCellScheme.grade r)) with h1 | h1
      · rw [min_eq_left h1] at er; exact absurd er hlt.ne
      · rw [min_eq_right h1] at er; exact er
    have : g K ≤ g (t'.toCellScheme.grade r) := hw.antitone hgr
    exact absurd (hfr ▸ this) (not_le.mpr (hro'.trans_le hfo))

end StageType.IsSourceGapContextAt

namespace FieldAdmission

/-! ### The clause and the provisions for arbitrary faces -/

section General

variable {ιC ιD ιR : Type*} (rc : ιR → ιC) (rd : ιR → ιD) (o r : ιC) (K : ℕ)

/-- The **frontier** of a context face at the grade `K`. -/
noncomputable def frontierAt (L : ιC → Label.{u}) : Label.{u} :=
  min (L o) (visibilityReplace K K (L r))

/-- **The LOW clause at the field `b`** for arbitrary faces. -/
def LowAtG (Lo Tops : Finset ιD) (L : ιC → Label.{u}) (R : ιD → Label.{u}) (b : Label.{u}) :
    Prop :=
  Lo.sup R < b → ∀ t ∈ Tops, max b (frontierAt o r K L) ≤ R t

/-- **A field admission of states** for arbitrary faces sharing a root. -/
structure IsFieldAdmissionG (C : (ιC → Label.{u}) → Prop) (D : (ιD → Label.{u}) → Prop)
    (Adm : (ιC → Label.{u}) → (ιD → Label.{u}) → Label.{u} → Prop) : Prop where
  bot : Adm (fun _ ↦ ⊥) (fun _ ↦ ⊥) ⊥
  comp {σ : Label.{u} → Label.{u}} (hσ : Monotone σ) (hσ0 : σ ⊥ = ⊥)
    (hsv : ∀ x, IsSelfVisible K (σ x)) {L : ιC → Label.{u}} {R : ιD → Label.{u}}
    {b : Label.{u}} (h : Adm L R b) : Adm (fun z ↦ σ (L z)) (fun z ↦ σ (R z)) (σ b)
  context {h b : Label.{u}} (hh : IsSelfVisible K h) (hb : IsSelfVisible K b)
    {L f : ιC → Label.{u}} {R : ιD → Label.{u}} (hL : C L) (hR : D R)
    (hy : ∀ x, L (rc x) = R (rd x)) (hadm : Adm L R b) (hf : C f)
    (hfL : ∀ d, min (f d) h = min (L d) h) :
    ∃ W : ιD → Label.{u}, ∃ b' : Label.{u}, D W ∧ (∀ x, W (rd x) = f (rc x)) ∧
      (∀ d, min (W d) h = min (R d) h) ∧ IsSelfVisible K b' ∧ min b' h = min b h ∧ Adm f W b'
  donor {h b : Label.{u}} (hh : IsSelfVisible K h) (hb : IsSelfVisible K b)
    {L : ιC → Label.{u}} {R f : ιD → Label.{u}} (hL : C L) (hR : D R)
    (hy : ∀ x, L (rc x) = R (rd x)) (hadm : Adm L R b) (hf : D f)
    (hfR : ∀ d, min (f d) h = min (R d) h) :
    ∃ W : ιC → Label.{u}, ∃ b' : Label.{u}, C W ∧ (∀ x, W (rc x) = f (rd x)) ∧
      (∀ d, min (W d) h = min (L d) h) ∧ IsSelfVisible K b' ∧ min b' h = min b h ∧ Adm W f b'

/-- **Donor raising** at the designated tops `Tops`, up to labels at most the context face at the
root cells `A`. -/
def DonorRaising (C : (ιC → Label.{u}) → Prop) (D : (ιD → Label.{u}) → Prop) (A : Set ιR)
    (Tops : Finset ιD) : Prop :=
  ∀ {h c : Label.{u}}, IsSelfVisible K h → IsSelfVisible K c → ∀ {R : ιD → Label.{u}}
    {f : ιC → Label.{u}}, D R → C f → (∀ x, min (f (rc x)) h = min (R (rd x)) h) →
    (∀ a ∈ A, c ≤ f (rc a)) →
    ∃ W : ιD → Label.{u}, D W ∧ (∀ x, W (rd x) = f (rc x)) ∧ (∀ d, min (W d) h = min (R d) h) ∧
      ∀ t ∈ Tops, h ≤ R t → c ≤ W t

/-- **Owner lowering**: the frontier lowered to the cap with the root of a donor face. -/
def OwnerLowering (C : (ιC → Label.{u}) → Prop) (D : (ιD → Label.{u}) → Prop) : Prop :=
  ∀ {h : Label.{u}}, IsSelfVisible K h → ∀ {L : ιC → Label.{u}} {g : ιD → Label.{u}}, C L → D g →
    (∀ x, min (g (rd x)) h = min (L (rc x)) h) →
    ∃ W : ιC → Label.{u}, C W ∧ (∀ x, W (rc x) = g (rd x)) ∧ (∀ d, min (W d) h = min (L d) h) ∧
      frontierAt o r K W ≤ h

variable {rc rd o r K}

theorem isSelfVisible_frontierAt {L : ιC → Label.{u}} (ho : IsSelfVisible K (L o)) :
    IsSelfVisible K (frontierAt o r K L) :=
  ho.min (visibilityReplace_self_visibilityReplace le_rfl (L r))

/-- The frontier capped at a self-visible `h` depends only on the face capped at `h`. -/
theorem frontierAt_cap {h : Label.{u}} (hh : IsSelfVisible K h) {L f : ιC → Label.{u}}
    (hfL : ∀ d, min (f d) h = min (L d) h) :
    min (frontierAt o r K f) h = min (frontierAt o r K L) h := by
  unfold frontierAt
  calc min (min (f o) (visibilityReplace K K (f r))) h
      = min (min (f o) h) (min (visibilityReplace K K (f r)) h) := min_min_cap _ _ _
    _ = min (min (f o) h) (visibilityReplace K K (min (f r) h)) := by
        rw [visibilityReplace_min_of_isSelfVisible le_rfl hh]
    _ = min (min (L o) h) (visibilityReplace K K (min (L r) h)) := by rw [hfL o, hfL r]
    _ = min (min (L o) (visibilityReplace K K (L r))) h := by
        rw [visibilityReplace_min_of_isSelfVisible le_rfl hh, ← min_min_cap]

private theorem sup_lt_of_agreeG {Lo : Finset ιD} {W R : ιD → Label.{u}} {b h : Label.{u}}
    (hWR : ∀ d, min (W d) h = min (R d) h) (hlt : Lo.sup W < min b h) : Lo.sup R < b := by
  have hb0 : ⊥ < min b h := bot_le.trans_lt hlt
  have hbb : (⊥ : Label.{u}) < b := hb0.trans_le (min_le_left _ _)
  refine (Finset.sup_lt_iff hbb).mpr fun d hd ↦ ?_
  have hWd : W d < min b h := (Finset.sup_lt_iff hb0).mp hlt d hd
  have hRd : R d = W d := Label.eq_of_min_eq_of_lt (hWR d) (hWd.trans_le (min_le_right _ _))
  rw [hRd]
  exact hWd.trans_le (min_le_left _ _)

/-- Images of the clause under a monotone map fixing `⊥` with values self-visible at `K`. -/
theorem lowAtG_comp {Lo Tops : Finset ιD} {σ : Label.{u} → Label.{u}} (hσ : Monotone σ)
    (hσ0 : σ ⊥ = ⊥) (hsv : ∀ x, IsSelfVisible K (σ x)) {L : ιC → Label.{u}}
    {R : ιD → Label.{u}} {b : Label.{u}} (h : LowAtG o r K Lo Tops L R b) :
    LowAtG o r K Lo Tops (fun z ↦ σ (L z)) (fun z ↦ σ (R z)) (σ b) := by
  intro hlt t ht
  have hlt' : Lo.sup R < b := by
    by_contra hc
    refine hlt.not_ge ?_
    have hc' : b ≤ Lo.sup R := not_lt.mp hc
    rcases Lo.eq_empty_or_nonempty with he | hne
    · subst he
      rw [Finset.sup_empty, le_bot_iff] at hc'
      rw [hc', hσ0]
      exact bot_le
    · obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup Lo hne R
      exact (hσ (hc'.trans hdeq.le)).trans (Finset.le_sup (f := fun z ↦ σ (R z)) hd)
  refine le_trans ?_ (hσ (h hlt' t ht))
  rw [hσ.map_max]
  refine max_le_max le_rfl ?_
  rw [frontierAt, frontierAt, (hsv (L r)).visibilityReplace_eq, hσ.map_min]
  exact min_le_min le_rfl (hσ (le_visibilityReplace (by omega) _))

/-- **The universal provisions**: under the order law at the owner, the frontier bound at the root
cells `A`, donor raising and owner lowering, the LOW clause with a separate field is a field
admission, for every designation. -/
theorem isFieldAdmissionG_of {C : (ιC → Label.{u}) → Prop} {D : (ιD → Label.{u}) → Prop}
    {Lo Tops : Finset ιD} (A : Set ιR) (hCo : ∀ f, C f → IsSelfVisible K (f o))
    (hCF : ∀ f, C f → ∀ a ∈ A, frontierAt o r K f ≤ f (rc a))
    (hDR : DonorRaising rc rd K C D A Tops) (hOL : OwnerLowering rc rd o r K C D) :
    IsFieldAdmissionG rc rd K C D (LowAtG o r K Lo Tops) where
  bot := fun h ↦ absurd h (not_lt.mpr bot_le)
  comp hσ hσ0 hsv _ _ _ h := lowAtG_comp hσ hσ0 hsv h
  context := fun {h b} hh hb {L f R} hL hR hy hadm hf hfL ↦ by
    have hroot (x : ιR) : min (f (rc x)) h = min (R (rd x)) h := by rw [hfL, hy]
    obtain ⟨W, hW, hWr, hWR, hWt⟩ := hDR hh (isSelfVisible_frontierAt (hCo f hf)) hR hf hroot
      (hCF f hf)
    refine ⟨W, min b h, hW, hWr, hWR, hb.min hh, by rw [min_assoc, min_self],
      fun hlt t ht ↦ ?_⟩
    have horig := hadm (sup_lt_of_agreeG hWR hlt) t ht
    by_cases hRt : R t < h
    · rw [Label.eq_of_min_eq_of_lt (hWR t).symm hRt]
      have hfr : frontierAt o r K L < h := ((le_max_right _ _).trans horig).trans_lt hRt
      have hFF : frontierAt o r K f = frontierAt o r K L :=
        Label.eq_of_min_eq_of_lt (frontierAt_cap hh hfL).symm hfr
      rw [hFF]
      exact max_le ((min_le_left _ _).trans ((le_max_left _ _).trans horig))
        ((le_max_right _ _).trans horig)
    · have hRt' := not_lt.mp hRt
      exact max_le ((min_le_right _ _).trans (le_of_min_eq_of_le (hWR t) hRt'))
        (hWt t ht hRt')
  donor := fun {h b} hh hb {L R f} hL hR hy hadm hf hfR ↦ by
    have hroot (x : ιR) : min (f (rd x)) h = min (L (rc x)) h := by rw [hfR, hy]
    obtain ⟨W, hW, hWr, hWL, hWF⟩ := hOL hh hL hf hroot
    refine ⟨W, min b h, hW, hWr, hWL, hb.min hh, by rw [min_assoc, min_self],
      fun hlt t ht ↦ ?_⟩
    have horig := hadm (sup_lt_of_agreeG hfR hlt) t ht
    have hFW : frontierAt o r K W ≤ min (frontierAt o r K L) h := by
      rw [← frontierAt_cap hh hWL]
      exact le_min le_rfl hWF
    by_cases hRt : R t < h
    · rw [Label.eq_of_min_eq_of_lt (hfR t).symm hRt]
      exact max_le ((min_le_left _ _).trans ((le_max_left _ _).trans horig))
        (hFW.trans ((min_le_left _ _).trans ((le_max_right _ _).trans horig)))
    · have hft : h ≤ f t := le_of_min_eq_of_le (hfR t) (not_lt.mp hRt)
      exact max_le ((min_le_right _ _).trans hft) (hFW.trans ((min_le_right _ _).trans hft))

end General

/-! ### The two conditions at the inputs `T` and `t2` -/

/-- The root of the faces on five cells: the cell `y`. -/
abbrev root5 : Fin 1 → Fin 5 := fun _ ↦ 0

/-- **Donor raising on the scheme of `T`**, at the designated tops among `z'`, `o'`, `r'`, for
every context whose lawful faces have the root self-visible at `1`: the donor face
`(f y, ⊥, f y, o', r')` with `o'`, `r'` of the given donor face below `h`, and `max h c`,
`max h o'` at or above it. -/
theorem donorRaising_S {C : (Fin 5 → Label.{u}) → Prop} {Tops : Finset (Fin 5)}
    (hTops : ∀ t ∈ Tops, t = 2 ∨ t = 3 ∨ t = 4) (hC0 : ∀ f, C f → IsSelfVisible 1 (f 0)) :
    DonorRaising root5 root5 2 C S.{u}.rows.IsLawful Set.univ Tops := by
  intro h c hh hc R f hR hf hroot hcf
  have hc0 : c ≤ f 0 := hcf 0 (Set.mem_univ _)
  obtain ⟨hRe, hw'a, has'⟩ := eq_lab_of_isLawful hR
  set a := R 0
  set w' := R 3
  set s' := R 4
  have ha : min (f 0) h = min a h := hroot 0
  have hfa_lt (hah : a < h) : f 0 = a := Label.eq_of_min_eq_of_lt ha.symm hah
  have hfa_ge (hah : h ≤ a) : h ≤ f 0 := le_of_min_eq_of_le ha hah
  have hR1 : R 1 = ⊥ := by rw [hRe]; rfl
  have hR2 : R 2 = a := by rw [hRe]; rfl
  set w2 := if w' < h then w' else max h c with hw2def
  set s2 := if s' < h then s' else max h w2 with hs2def
  have hw2a : w2 ≤ f 0 := by
    by_cases hw : w' < h
    · rw [hw2def, ite_eq_left hw]
      by_cases hah : a < h
      · rw [hfa_lt hah]; exact hw'a
      · exact hw.le.trans (hfa_ge (not_lt.mp hah))
    · rw [hw2def, ite_eq_right hw]
      exact max_le (hfa_ge ((not_lt.mp hw).trans hw'a)) hc0
  have hw2sv : IsSelfVisible 2 w2 := by
    rw [hw2def]; split_ifs
    exacts [hR.orderly 3, hh.max hc]
  have hs2sv : IsSelfVisible 2 s2 := by
    rw [hs2def]; split_ifs
    exacts [hR.orderly 4, hh.max hw2sv]
  have hroot' (hs : h ≤ s') (hw : w' < h) : a = w' := by
    have e : min a s' = w' := by rw [has', min_eq_left (hw.le.trans hs)]
    by_contra hne
    rcases le_total a s' with has | has
    · rw [min_eq_left has] at e; exact hne e
    · rw [min_eq_right has] at e; exact absurd (e ▸ hs) (not_le.mpr hw)
  have hlaw : min (f 0) s2 = min w2 s2 := by
    by_cases hs : s' < h
    · rw [hs2def, ite_eq_left hs]
      by_cases hw : w' < h
      · rw [hw2def, ite_eq_left hw]
        by_cases hah : a < h
        · rw [hfa_lt hah]; exact has'
        · have hfa := hfa_ge (not_lt.mp hah)
          rw [min_eq_right (hs.le.trans hfa)]
          rw [min_eq_right (hs.le.trans (not_lt.mp hah))] at has'
          exact has'
      · rw [hw2def, ite_eq_right hw, min_eq_right (hs.le.trans (le_max_left _ _)),
          min_eq_right (hs.le.trans (hfa_ge ((not_lt.mp hw).trans hw'a)))]
    · have hs' := not_lt.mp hs
      rw [hs2def, ite_eq_right hs]
      by_cases hw2h : h ≤ w2
      · rw [max_eq_right hw2h, min_eq_right hw2a, min_self]
      · have hw : w' < h := by
          by_contra hw
          rw [hw2def, ite_eq_right hw] at hw2h
          exact hw2h (le_max_left _ _)
        have haw := hroot' hs' hw
        have hw2 : w2 = w' := by rw [hw2def, ite_eq_left hw]
        rw [max_eq_left (not_le.mp hw2h).le, hw2, hfa_lt (haw ▸ hw), haw]
  have hagree (d : Fin 5) : min (lab (f 0) w2 s2 d) h = min (R d) h := by
    fin_cases d
    · exact ha
    · change min ⊥ h = min (R 1) h; rw [hR1]
    · change min (f 0) h = min (R 2) h; rw [hR2]; exact ha
    · change min w2 h = min w' h
      by_cases hw : w' < h
      · rw [hw2def, ite_eq_left hw]
      · rw [hw2def, ite_eq_right hw, min_eq_right (le_max_left _ _), min_eq_right (not_lt.mp hw)]
    · change min s2 h = min s' h
      by_cases hs : s' < h
      · rw [hs2def, ite_eq_left hs]
      · rw [hs2def, ite_eq_right hs, min_eq_right (le_max_left _ _), min_eq_right (not_lt.mp hs)]
  refine ⟨lab (f 0) w2 s2, isLawful_lab (hC0 f hf) hw2sv hs2sv hw2a hlaw, fun _ ↦ rfl, hagree,
    fun t ht hRt ↦ ?_⟩
  rcases hTops t ht with rfl | rfl | rfl
  · exact hc0
  · change c ≤ w2
    rw [hw2def, ite_eq_right (not_lt.mpr hRt)]
    exact le_max_right _ _
  · change c ≤ s2
    rw [hs2def, ite_eq_right (not_lt.mpr hRt)]
    by_cases hw : w' < h
    · have haw := hroot' hRt hw
      exact hc0.trans ((hfa_lt (haw ▸ hw)).le.trans ((haw ▸ hw).le.trans (le_max_left _ _)))
    · rw [hw2def, ite_eq_right hw]
      exact (le_max_right _ _).trans (le_max_right _ _)

/-- The frontier of the context face capped at `h` at `o` and `r` is at most `h`. -/
theorem frontierAt_lab_le (f0 w s h : Label.{u}) :
    frontierAt (3 : Fin 5) 4 2 (lab f0 (min w h) (min s h)) ≤ h := by
  rw [frontierAt]
  exact (min_le_left _ _).trans (min_le_right _ _)

/-- **Owner lowering on the scheme of `T`**: the context face capped at `h` at `o` and `r`, with
the root of the donor face. -/
theorem ownerLowering_S :
    OwnerLowering root5 root5 (3 : Fin 5) 4 2 S.{u}.rows.IsLawful S.{u}.rows.IsLawful := by
  intro h hh L g hL hg hroot
  obtain ⟨hLe, hwa, has⟩ := eq_lab_of_isLawful hL
  have ha : min (g 0) h = min (L 0) h := hroot 0
  have hagree (d : Fin 5) : min (lab (g 0) (min (L 3) h) (min (L 4) h) d) h = min (L d) h := by
    fin_cases d
    · exact ha
    · change min ⊥ h = min (L 1) h; rw [hLe]; rfl
    · change min (g 0) h = min (L 2) h; rw [hLe]; exact ha
    · change min (min (L 3) h) h = min (L 3) h; rw [min_assoc, min_self]
    · change min (min (L 4) h) h = min (L 4) h; rw [min_assoc, min_self]
  refine ⟨_, isLawful_lab (hg.orderly 0) ((hL.orderly 3).min hh) ((hL.orderly 4).min hh) ?_ ?_,
    fun _ ↦ rfl, hagree, frontierAt_lab_le _ _ _ _⟩
  · by_cases hah : L 0 < h
    · rw [Label.eq_of_min_eq_of_lt ha.symm hah]
      exact (min_le_left _ _).trans hwa
    · exact (min_le_right _ _).trans (le_of_min_eq_of_le ha (not_lt.mp hah))
  · by_cases hah : L 0 < h
    · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_assoc, has, min_min_cap]
    · have hf0 := le_of_min_eq_of_le ha (not_lt.mp hah)
      rw [min_eq_right ((min_le_right _ _).trans hf0), ← min_min_cap,
        ← has, min_comm (L 0), min_assoc, min_eq_right (not_lt.mp hah)]

/-- **Owner lowering on the scheme of `t2`**, as on that of `T`. -/
theorem ownerLowering_S2 :
    OwnerLowering root5 root5 (3 : Fin 5) 4 2 OwnerPartner.S2.{u}.rows.IsLawful
      S.{u}.rows.IsLawful := by
  intro h hh L g hL hg hroot
  obtain ⟨hLe, hsw, has, hsv⟩ := OwnerPartner.eq_lab2_of_isLawful hL
  have ha : min (g 0) h = min (L 0) h := hroot 0
  have hagree (d : Fin 5) : min (lab (g 0) (min (L 3) h) (min (L 4) h) d) h = min (L d) h := by
    fin_cases d
    · exact ha
    · change min ⊥ h = min (L 1) h; rw [hLe]; rfl
    · change min (g 0) h = min (L 2) h; rw [hLe]; exact ha
    · change min (min (L 3) h) h = min (L 3) h; rw [min_assoc, min_self]
    · change min (min (L 4) h) h = min (L 4) h; rw [min_assoc, min_self]
  refine ⟨_, OwnerPartner.isLawful_lab2 (hg.orderly 0) ((hL.orderly 3).min hh)
    ((hL.orderly 4).min hh) ?_ ?_ ?_, fun _ ↦ rfl, hagree, frontierAt_lab_le _ _ _ _⟩
  · by_cases hah : L 0 < h
    · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_assoc]
      exact hsv.min hh
    · rw [min_eq_right ((min_le_right _ _).trans (le_of_min_eq_of_le ha (not_lt.mp hah)))]
      exact (hL.orderly 3).min hh
  · by_cases hah : L 0 < h
    · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_min_cap, ← min_assoc]
      exact min_le_min_right _ hsw
    · rw [min_eq_right ((min_le_right _ _).trans (le_of_min_eq_of_le ha (not_lt.mp hah)))]
      exact min_le_right _ _
  · by_cases hah : L 0 < h
    · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_assoc, has, min_min_cap]
    · have hf0 := le_of_min_eq_of_le ha (not_lt.mp hah)
      rw [min_eq_right ((min_le_right _ _).trans hf0), ← min_min_cap,
        ← has, min_comm (L 0), min_assoc, min_eq_right (not_lt.mp hah)]

/-! ### `T` and `t2` as instances -/

/-- The frontier bound at the input `T`, from its source-gap clauses. -/
theorem frontierAt_le_T {f : Fin 5 → Label.{u}} (hf : S.{u}.rows.IsLawful f) :
    frontierAt (3 : Fin 5) 4 2 f ≤ f 0 :=
  (isSourceGapContextAt_T 0).frontier_le (f := f) hf rfl (by decide)

/-- The frontier bound at the input `t2`, from its source-gap clauses. -/
theorem frontierAt_le_t2 {f : Fin 5 → Label.{u}} (hf : OwnerPartner.S2.{u}.rows.IsLawful f) :
    frontierAt (3 : Fin 5) 4 2 f ≤ f 0 :=
  (OwnerPartner.isSourceGapContextAt_t2 0).frontier_le (f := f) hf rfl (by decide)

/-- **`T` is an instance** of the universal provisions, for every designation with the designated
tops among `z'`, `o'`, `r'` (so for both of its donors). -/
theorem isFieldAdmissionG_T {Lo Tops : Finset (Fin 5)} (hTops : ∀ t ∈ Tops, t = 2 ∨ t = 3 ∨ t = 4) :
    IsFieldAdmissionG root5 root5 2 S.{u}.rows.IsLawful S.{u}.rows.IsLawful
      (LowAtG (3 : Fin 5) 4 2 Lo Tops) :=
  isFieldAdmissionG_of Set.univ (fun _ hf ↦ hf.orderly 3)
    (fun _ hf _ _ ↦ frontierAt_le_T hf) (donorRaising_S hTops fun _ hf ↦ hf.orderly 0)
    ownerLowering_S

/-- **`t2` is an instance** of the universal provisions (context on the scheme of `t2`, donor on
that of `T`). -/
theorem isFieldAdmissionG_t2 {Lo Tops : Finset (Fin 5)}
    (hTops : ∀ t ∈ Tops, t = 2 ∨ t = 3 ∨ t = 4) :
    IsFieldAdmissionG root5 root5 2 OwnerPartner.S2.{u}.rows.IsLawful S.{u}.rows.IsLawful
      (LowAtG (3 : Fin 5) 4 2 Lo Tops) :=
  isFieldAdmissionG_of Set.univ (fun _ hf ↦ hf.orderly 3)
    (fun _ hf _ _ ↦ frontierAt_le_t2 hf) (donorRaising_S hTops fun _ hf ↦ hf.orderly 0)
    ownerLowering_S2

/-! ### A field bounded below by the root fails -/

/-- **A field at least the root is not served from the context coatom**: for a root value `a`
self-visible at `1` but not at `2`, every lawful donor face with root `a` has `o' < a`, so with a
field `b' ≥ a` the clause asks `o' ≥ b'` unless the low maximum reaches `b'`, which `r'` cannot
(`min a r' = min o' r'`); for every designation with `o'` a top, the designated cells below the top
among `e'`, `r'`. -/
theorem not_exists_field_ge_root {a : Label.{u}} (ha : IsSelfVisible 1 a)
    (ha2 : ¬ IsSelfVisible 2 a) {Lo Tops : Finset (Fin 5)}
    (hLo : ∀ d ∈ Lo, d = 1 ∨ d = 4) (h3 : (3 : Fin 5) ∈ Tops) :
    S.{u}.rows.IsLawful (lab a ⊥ ⊥) ∧
      ¬ ∃ W : Fin 5 → Label.{u}, ∃ b' : Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = a ∧ a ≤ b' ∧
        LowAt Lo Tops (lab a ⊥ ⊥) W b' := by
  refine ⟨isLawful_lab ha (isSelfVisible_bot 2) (isSelfVisible_bot 2) bot_le (by simp), ?_⟩
  rintro ⟨W, b', hW, hW0, hab, hlow⟩
  obtain ⟨hWe, hwa, has⟩ := eq_lab_of_isLawful hW
  rw [hW0] at hwa has
  have hwlt : W 3 < a := lt_of_le_of_ne hwa fun he ↦ ha2 (he ▸ hW.orderly 3)
  have ha0 : ⊥ < a := by
    by_contra h0
    rw [not_lt, le_bot_iff] at h0
    exact ha2 (h0 ▸ isSelfVisible_bot 2)
  have hW1 : W 1 = ⊥ := by rw [hWe]; rfl
  by_cases hlt : Lo.sup W < b'
  · exact absurd (((le_max_left _ _).trans (hlow hlt 3 h3)).trans_lt (hwlt.trans_le hab))
      (lt_irrefl _)
  · obtain ⟨d, hd, hdb⟩ : ∃ d ∈ Lo, b' ≤ W d := by
      by_contra hne
      simp only [not_exists, not_and, not_le] at hne
      exact hlt ((Finset.sup_lt_iff (ha0.trans_le hab)).mpr hne)
    rcases hLo d hd with rfl | rfl
    · rw [hW1] at hdb
      exact absurd (ha0.trans_le (hab.trans hdb)) (lt_irrefl _)
    · have has' : min a (W 4) = a := min_eq_left (hab.trans hdb)
      rw [has'] at has
      exact absurd (has.le.trans (min_le_left _ _)) (not_le.mpr hwlt)

/-- The label `ω + 1`, self-visible at `1` and not at `2`. -/
noncomputable abbrev omegaAddOne : Label.{u} :=
  (((Ordinal.omega0 : Ordinal.{u}) + (1 : ℕ) : Ordinal.{u}) : Label.{u})

/-- **The instance**: at the cap `⊥`, the state of `⊥` labels (field `⊥`, at least the root) is
admitted, the context face `(ω + 1, ⊥, ω + 1, ⊥, ⊥)` is lawful and agrees with it, and no donor
face with a field at least its root serves it, for the twisted and the self designations. -/
theorem not_fieldAboveRoot :
    LowAt loU topsU (fun _ ↦ (⊥ : Label.{u})) (fun _ ↦ ⊥) ⊥ ∧
      S.{u}.rows.IsLawful (lab omegaAddOne ⊥ ⊥) ∧
      (¬ ∃ W : Fin 5 → Label.{u}, ∃ b' : Label.{u}, S.{u}.rows.IsLawful W ∧
        W 0 = omegaAddOne ∧ omegaAddOne ≤ b' ∧ LowAt loU topsU (lab omegaAddOne ⊥ ⊥) W b') ∧
      ¬ ∃ W : Fin 5 → Label.{u}, ∃ b' : Label.{u}, S.{u}.rows.IsLawful W ∧
        W 0 = omegaAddOne ∧ omegaAddOne ≤ b' ∧
        LowAt loSelf topsSelf (lab omegaAddOne ⊥ ⊥) W b' := by
  have hω := Ordinal.isSuccLimit_omega0.isSuccPrelimit
  have h1 : IsSelfVisible 1 omegaAddOne.{u} := isSelfVisible_coe_add hω (le_refl 1)
  have h2 : ¬ IsSelfVisible 2 omegaAddOne.{u} :=
    not_isSelfVisible_coe_add_natCast hω (show 1 < 2 by omega)
  exact ⟨fun h ↦ absurd h (not_lt.mpr bot_le),
    (not_exists_field_ge_root h1 h2 (Lo := loU) (Tops := topsU) (by decide) (by decide)).1,
    (not_exists_field_ge_root h1 h2 (by decide) (by decide)).2,
    (not_exists_field_ge_root h1 h2 (by decide) (by decide)).2⟩

/-! ### Every source-gap context with a donor over its root -/

/-- **The universal provisions at a source-gap context**: for a source-gap context `t'` along `g`
with root face `s`, and a donor `tb` with the same root face along `gb`, the LOW clause with a
separate field is a field admission (faces the lawful labellings of `t'` and of `tb`, root the
cells of `s`), for every designation, as soon as donor raising (up to the root cells labelled `⊤`)
and owner lowering hold.  The order law at the owner and the frontier bound
(`StageType.IsSourceGapContextAt.frontier_le`) come from the context. -/
theorem isFieldAdmissionG_of_isSourceGapContextAt {α : Ordinal.{u}} {k n p K : ℕ}
    {t' : StageType.{u} α k} {g : Fin n ↪ Fin k} {l : Fin k} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K g l o r) {s : StageType.{u} α n}
    (ht : StageType.restrictFace g t' = some s) {tb : StageType.{u} α p} {gb : Fin n ↪ Fin p}
    (htb : StageType.restrictFace gb tb = some s) {Lo Tops : Finset (Fin tb.card)}
    (hDR : DonorRaising (StageType.faceCell ht) (StageType.faceCell htb) K t'.rows.IsLawful
      tb.rows.IsLawful {x | s.label x = ⊤} Tops)
    (hOL : OwnerLowering (StageType.faceCell ht) (StageType.faceCell htb) o r K
      t'.rows.IsLawful tb.rows.IsLawful) :
    IsFieldAdmissionG (StageType.faceCell ht) (StageType.faceCell htb) K t'.rows.IsLawful
      tb.rows.IsLawful (LowAtG o r K Lo Tops) := by
  refine isFieldAdmissionG_of {x | s.label x = ⊤} (fun f hf ↦ ?_) (fun f hf x hx ↦ ?_) hDR hOL
  · have := hf.orderly o
    rwa [hs.grade_owner] at this
  · refine hs.frontier_le hf ((StageType.label_faceCell ht x).trans hx) fun hl ↦ ?_
    rw [StageType.scope_faceCell ht x] at hl
    obtain ⟨i, -, hi⟩ := mem_map.mp hl
    exact hs.notMem_range ⟨i, hi⟩

/-! ### Owner lowering from legality -/

/-- **Owner lowering holds at every legal context of top grade `K` above the dimension of its root
whose cells have grade at most `K`** (on two points with a one-point root: `K = 2`).  The capped
lift of the context from the root face, with the root of the donor face and the context face as
ambient at the cap `h` (bountifulness), capped at `h` at the cells of grade `K`
(`CellScheme.Rows.IsLawful.capTopGrade`): the root has grade at most its dimension, below `K`, so it
is kept; the owner has grade `K`, so it is at most `h`. -/
theorem ownerLowering_of_isLegal {α : Ordinal.{u}} {k n p K : ℕ} {t' : StageType.{u} α k}
    (hleg : t'.IsLegal) {g : Fin n ↪ Fin k} {s : StageType.{u} α n}
    (ht : StageType.restrictFace g t' = some s) {tb : StageType.{u} α p} {gb : Fin n ↪ Fin p}
    (htb : StageType.restrictFace gb tb = some s) {o r : Fin t'.card}
    (ho : t'.toCellScheme.grade o = K) (hn : 0 < n) (hnK : n < K)
    (hK : ∀ d, t'.toCellScheme.grade d ≤ K) :
    OwnerLowering (StageType.faceCell ht) (StageType.faceCell htb) o r K t'.rows.IsLawful
      tb.rows.IsLawful := by
  classical
  intro h hh L gd hL hg hroot
  obtain ⟨hf, -⟩ := (StageType.restrictFace_eq_some_iff (t := t') (f := g)).mp ht
  have he := StageType.comap_toScheme_of_restrictFace ht
  have hinj : Function.Injective (StageType.faceCell ht) := by
    intro i j hij
    have := (t'.toScheme.cellMap g).injective hij
    exact Fin.cast_injective _ this
  -- the root of the donor face, on the cells of the context
  set x : Fin t'.card → Label.{u} :=
    Function.extend (StageType.faceCell ht) (fun i ↦ gd (StageType.faceCell htb i)) (fun _ ↦ ⊥)
  have hx (i : Fin s.card) : x (StageType.faceCell ht i) = gd (StageType.faceCell htb i) :=
    hinj.extend_apply _ _ i
  have hgs : s.rows.IsLawful fun i ↦ gd (StageType.faceCell htb i) :=
    StageType.isLawful_comp_faceCell htb hg
  have hpX : t'.rows.IsLawfulBelow (Prod.map (Finset.map g) id ((univ : Finset (Fin n)), n))
      (fun d ↦ x d) := by
    refine (Scheme.isLawfulBelow_faceCell_iff he _ x).mp ?_
    convert hgs.isLawfulBelow ((univ : Finset (Fin n)), n) using 2 with i
    exact hx i.1
  have hKk : K ≤ k := ho ▸ t'.grade_le o
  have hXY : Prod.map (Finset.map g) id ((univ : Finset (Fin n)), n) ≤
      ((univ : Finset (Fin k)), K) := ⟨subset_univ _, hnK.le⟩
  have hX : Prod.map (Finset.map g) id ((univ : Finset (Fin n)), n) ∈
      t'.toCellScheme.gradedFaces := ⟨hf, hn, by simp⟩
  have hY : ((univ : Finset (Fin k)), K) ∈ t'.toCellScheme.gradedFaces :=
    ⟨t'.univ_mem_faces, hn.trans hnK, by simpa using hKk⟩
  have hlift := (CellScheme.Rows.cappedLift_iff_forall_exists hXY).mp
    (hleg.isBountiful hX hY hXY) h hh (fun d ↦ x d) (fun d ↦ L d) hpX
    (hL.isLawfulBelow _) (fun d ↦ ?_)
  rotate_left
  · -- the prescription agrees with the context face capped at `h` on the root
    have hvis : d.1 ∈ t'.toScheme.visibleCells g := by
      refine Scheme.mem_visibleCells.mpr fun y hy ↦ ?_
      have hy' : y ∈ (univ : Finset (Fin n)).map g := d.2.1 (mem_coe.mp hy)
      obtain ⟨i, -, hi⟩ := mem_map.mp hy'
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := Scheme.exists_faceCell_eq he hvis
    change min (L d.1) h = min (x d.1) h
    rw [← hi]
    change min (L (StageType.faceCell ht i)) h = min (x (StageType.faceCell ht i)) h
    rw [hx]
    exact (hroot i).symm
  obtain ⟨q', hq', hq'L, hq'p⟩ := hlift
  have hmem (d : Fin t'.card) : d ∈ t'.toCellScheme.below ((univ : Finset (Fin k)), K) :=
    ⟨subset_univ _, hK d⟩
  set W1 : Fin t'.card → Label.{u} := fun d ↦ q' ⟨d, hmem d⟩
  have hW1 : t'.rows.IsLawful W1 := hq'.isLawful fun d ↦ hmem d
  refine ⟨fun d ↦ if t'.toCellScheme.grade d = K then min (W1 d) h else W1 d,
    hW1.capTopGrade hK hh, fun i ↦ ?_, fun d ↦ ?_, ?_⟩
  · have hgi : t'.toCellScheme.grade (StageType.faceCell ht i) ≠ K := by
      rw [StageType.grade_faceCell]
      exact (lt_of_le_of_lt (s.grade_le i) hnK).ne
    change (if t'.toCellScheme.grade (StageType.faceCell ht i) = K then
      min (W1 (StageType.faceCell ht i)) h else W1 (StageType.faceCell ht i)) = _
    rw [ite_eq_right hgi]
    have hvX : StageType.faceCell ht i ∈ t'.toCellScheme.below
        (Prod.map (Finset.map g) id ((univ : Finset (Fin n)), n)) :=
      (CellScheme.mem_below _).mpr
        ⟨show t'.toCellScheme.scope (StageType.faceCell ht i) ⊆ (univ : Finset (Fin n)).map g by
          rw [StageType.scope_faceCell]; exact map_subset_map.mpr (subset_univ _),
        show t'.toCellScheme.grade (StageType.faceCell ht i) ≤ n by
          rw [StageType.grade_faceCell]; exact s.grade_le i⟩
    have := hq'p ⟨_, hvX⟩
    change q' ⟨StageType.faceCell ht i, _⟩ = x (StageType.faceCell ht i) at this
    exact this.trans (hx i)
  · have e := hq'L ⟨d, hmem d⟩
    change min (W1 d) h = min (L d) h at e
    change min (if t'.toCellScheme.grade d = K then min (W1 d) h else W1 d) h = min (L d) h
    split_ifs
    · rw [min_assoc, min_self, e]
    · exact e
  · refine (min_le_left _ _).trans ?_
    simp only [ho, ite_true]
    exact min_le_right _ _

/-- **The universal provisions at a legal source-gap context, up to donor raising**: at a legal
source-gap context of top grade `K` above the dimension `n > 0` of its root, with every cell of
grade at most `K`, and a donor with the same root face, the LOW clause with a separate field is a
field admission for every designation as soon as donor raising holds; owner lowering is
`FieldAdmission.ownerLowering_of_isLegal`. -/
theorem isFieldAdmissionG_of_donorRaising {α : Ordinal.{u}} {k n p K : ℕ}
    {t' : StageType.{u} α k} (hleg : t'.IsLegal) {g : Fin n ↪ Fin k} {l : Fin k}
    {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt K g l o r) {s : StageType.{u} α n}
    (ht : StageType.restrictFace g t' = some s) {tb : StageType.{u} α p} {gb : Fin n ↪ Fin p}
    (htb : StageType.restrictFace gb tb = some s) (hn : 0 < n) (hnK : n < K)
    (hK : ∀ d, t'.toCellScheme.grade d ≤ K) {Lo Tops : Finset (Fin tb.card)}
    (hDR : DonorRaising (StageType.faceCell ht) (StageType.faceCell htb) K t'.rows.IsLawful
      tb.rows.IsLawful {x | s.label x = ⊤} Tops) :
    IsFieldAdmissionG (StageType.faceCell ht) (StageType.faceCell htb) K t'.rows.IsLawful
      tb.rows.IsLawful (LowAtG o r K Lo Tops) :=
  isFieldAdmissionG_of_isSourceGapContextAt hs ht htb hDR
    (ownerLowering_of_isLegal hleg ht htb hs.grade_owner hn hnK hK)

/-- **On two points**: at every legal source-gap context of top grade `2` on two points with a
one-point root, and every donor with the same root face, the clause is a field admission for every
designation as soon as donor raising holds. -/
theorem isFieldAdmissionG_two {α : Ordinal.{u}} {p : ℕ} {t' : StageType.{u} α 2}
    (hleg : t'.IsLegal) {g : Fin 1 ↪ Fin 2} {l : Fin 2} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt 2 g l o r) {s : StageType.{u} α 1}
    (ht : StageType.restrictFace g t' = some s) {tb : StageType.{u} α p} {gb : Fin 1 ↪ Fin p}
    (htb : StageType.restrictFace gb tb = some s) {Lo Tops : Finset (Fin tb.card)}
    (hDR : DonorRaising (StageType.faceCell ht) (StageType.faceCell htb) 2 t'.rows.IsLawful
      tb.rows.IsLawful {x | s.label x = ⊤} Tops) :
    IsFieldAdmissionG (StageType.faceCell ht) (StageType.faceCell htb) 2 t'.rows.IsLawful
      tb.rows.IsLawful (LowAtG o r 2 Lo Tops) :=
  isFieldAdmissionG_of_donorRaising hleg hs ht htb Nat.one_pos (by omega) t'.grade_le hDR

end FieldAdmission

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapFieldCellObstruction
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapFieldUniversal

/-!
# A field cell beside the doubling copies is not free down to `⊥`

Roadmap, Layer 3 ((R2) of the table of 3.4); the field cell of the LOW clause with a separate field
(`VaughtConjecture.Continuation.SourceGapFieldUniversal`), in the completion at the seed of the
input `SeparationObstruction.T` with itself (`VaughtConjecture.Continuation.SourceGapAdmittedSeed`).

**The placement.**  The field cell `φ` must be invisible in both coatom faces, so its scope contains
both new points; the faces of the amalgam are the ground set and the faces of the two coatoms, so
its scope is the ground set.  At grade `2` it would be an old cell of graded index `(univ, 2)`,
which the admitted field layer excludes; so it has graded index `(univ, 1)`, the graded index of
the doubling copies of `z`, and the row of each copy reads it.  A copy reads the root-type cells at
`2`; reading `φ` at `⊥` forces `φ` to `⊥`, and at `2` or above forces `φ` at least the root
(refuted as a field: `FieldAdmission.not_fieldAboveRoot`); so it reads `φ` at a nonzero label below
`2`.

**Such a reading forces `φ` above `⊥`** (`FieldAdmission.eq_bot_of_transformsTo_one_two`): a
witness sending a row value `1` to `⊥` sends `2` to `⊥` (`visibilityReplace 2 2 1 = 2`, and the
commutation condition at the grade `2` holds at `⊥`), so a section `⊥` at the cell read at `1` is
`⊥` at every cell of no lower grade read at `2`.  At the copies (equal to the root) this says:
`φ` is `⊥` only when the root is.

**A field above `⊥` at a root above `⊥` is not served** (`FieldAdmission.not_lowAt_field_ne_bot`):
at the donor face `(1, ⊥, 1, ⊥, ⊥)` (cap `⊥`), every field other than `⊥` makes the clause ask
`o' ≠ ⊥`, for every designation with `o'` a top and the designated cells below the top among
`e'`, `r'`.  So the provision from the donor coatom at the cap `⊥` fails for a field cell placed
beside the copies (whatever its own row), and the engine build with the field cell stops here:
the field cell needs a placement outside `(univ, 1)` — a scope that is not a face of the amalgam,
or an old cell at `(univ, 2)` in a generalized admitted field layer — neither of which the current
completion framework (`CompletionBelowFullGrade`, faces equal to those of the amalgam) allows.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.FieldAdmission

open Finset Label SeparationObstruction

/-- Replacement at `2` with value `2` sends `1` to `2`. -/
theorem visibilityReplace_two_two_one :
    visibilityReplace 2 2 ((1 : ℕ) : Label.{u}) = ((2 : ℕ) : Label.{u}) := by
  simp

/-- **A reading at `1` beside readings at `2`**: if a row reads `d` at `1` and `d'` at `2`, with
`d` of grade at most that of `d'`, and the transformed section is `⊥` at `d`, then it is `⊥` at
`d'`. -/
theorem eq_bot_of_transformsTo_one_two {E : Type*} {grade : E → ℕ} {p q : E → Label.{u}}
    (h : TransformsTo grade p q) {d d' : E} (hd : p d = ((1 : ℕ) : Label.{u}))
    (hd' : p d' = ((2 : ℕ) : Label.{u})) (hg : grade d ≤ grade d') (hq : q d = ⊥) :
    q d' = ⊥ := by
  obtain ⟨g, σ, hw, he⟩ := h
  rw [he d, hd, min_eq_bot] at hq
  rw [he d', hd']
  rcases hq with hσ | hg0
  · have hc := hw.visibilityReplace_comm ((1 : ℕ) : Label.{u}) 2 (by rw [hσ]; exact bot_le) 2
      le_rfl
    rw [visibilityReplace_two_two_one, hσ, visibilityReplace_bot] at hc
    rw [hc, min_eq_bot]
    exact .inl rfl
  · rw [min_eq_bot]
    exact .inr (le_bot_iff.mp (hg0 ▸ hw.antitone hg))

/-- **A field other than `⊥` is not served at the donor face `(1, ⊥, 1, ⊥, ⊥)`**: the clause at a
field above `⊥` asks `o' ≠ ⊥` there, for every designation with `o'` a top and the designated
cells below the top among `e'`, `r'`; the face is lawful, and at the cap `⊥` it agrees with every
donor face. -/
theorem not_lowAt_field_ne_bot {Lo Tops : Finset (Fin 5)} (hLo : ∀ d ∈ Lo, d = 1 ∨ d = 4)
    (h3 : (3 : Fin 5) ∈ Tops) :
    S.{u}.rows.IsLawful (lab ((1 : ℕ) : Label.{u}) ⊥ ⊥) ∧
      ∀ (W : Fin 5 → Label.{u}) (b : Label.{u}), b ≠ ⊥ →
        ¬ LowAt Lo Tops W (lab ((1 : ℕ) : Label.{u}) ⊥ ⊥) b := by
  refine ⟨isLawful_lab (by rw [Nat.cast_one]; exact isSelfVisible_one.mpr le_rfl)
    (isSelfVisible_bot 2) (isSelfVisible_bot 2) bot_le (by simp), fun W b hb hlow ↦ ?_⟩
  have hsup : Lo.sup (lab ((1 : ℕ) : Label.{u}) ⊥ ⊥) = ⊥ := by
    refine le_bot_iff.mp (Finset.sup_le fun d hd ↦ ?_)
    rcases hLo d hd with rfl | rfl <;> exact le_rfl
  have := hlow (by rw [hsup]; exact bot_lt_iff_ne_bot.mpr hb) 3 h3
  exact hb (le_bot_iff.mp ((le_max_left _ _).trans this))

end VaughtConjecture.FieldAdmission

end

-- VaughtConjecture.Continuation.SourceGapFieldFace
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapFieldCellObstruction

/-!
# A field cell on a new face: the restrictions to the coatoms are unchanged

Roadmap, Layer 3 ((R2) of the table of 3.4); the way out of
`VaughtConjecture.Continuation.SourceGapFieldCellObstruction`: a field cell of scope `{1, 2}` and
grade `2` (below it only the cells of scope in `{1, 2}`), on the face `{1, 2}` added to the faces.

**Appending a cell on a new face** (`Scheme.appendCell S F k r h`): the cells of `S`, in their
order, followed by one cell of scope `F` and grade `k` with row `r`, and the faces of `S` with `F`
added; the hypothesis `h` says that no cell of `S` lies above `(F, k)`, so the old rows see only
old cells.

**The restrictions are unchanged** (`Scheme.comap_appendCell`): along every `f` whose range does
not contain `F`, the restriction of `S.appendCell F k r h` is that of `S`: the new cell is not
visible, the new face is not the image of a face, and the old cells keep their scopes, grades and
rows.  On three points with `F = {1, 2}`, the two coatoms `Fin.castSuccEmb` and
`extendByLast Fin.castSuccEmb` do not contain `F` (`Scheme.comap_appendCell_pair_left`,
`Scheme.comap_appendCell_pair_right`): a field cell on the face `{1, 2}` leaves both faces of a
coface, the context and the donor, as they are.

**What blocks it in the current framework** (`Scheme.faces_appendCell_ne`,
`Coatom.pair_notMem_amalgamFaces`): the face `{1, 2}` is not a face of the amalgam of two coatom
schemes on two points, so the faces of the scheme with the field cell differ from those of the
amalgam, against the face condition `CompletionBelowFullGrade.faces_eq`.  The completion framework
must allow faces strictly containing those of the amalgam (and the plan laws of the enlarged faces
must be checked); the restrictions themselves are not the obstacle.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset

namespace Scheme

variable {n m : ℕ} (S : Scheme.{u} n) (F : Finset (Fin n)) (k : ℕ)

/-- The cell scheme of `S` with one cell of scope `F` and grade `k` appended, and the face `F`. -/
def appendCellScheme : CellScheme (Fin (S.card + 1)) (Fin n) where
  ground := S.toCellScheme.ground
  faces := insert F S.toCellScheme.faces
  scope := Fin.append S.toCellScheme.scope fun _ ↦ F
  grade := Fin.append S.toCellScheme.grade fun _ ↦ k

@[simp] theorem appendCellScheme_scope_castAdd (d : Fin S.card) :
    (S.appendCellScheme F k).scope (Fin.castAdd 1 d) = S.toCellScheme.scope d :=
  Fin.append_left (u := S.toCellScheme.scope) (v := fun _ ↦ F) d

@[simp] theorem appendCellScheme_scope_natAdd (i : Fin 1) :
    (S.appendCellScheme F k).scope (Fin.natAdd S.card i) = F :=
  Fin.append_right (u := S.toCellScheme.scope) (v := fun _ ↦ F) i

@[simp] theorem appendCellScheme_grade_castAdd (d : Fin S.card) :
    (S.appendCellScheme F k).grade (Fin.castAdd 1 d) = S.toCellScheme.grade d :=
  Fin.append_left (u := S.toCellScheme.grade) (v := fun _ ↦ k) d

@[simp] theorem appendCellScheme_grade_natAdd (i : Fin 1) :
    (S.appendCellScheme F k).grade (Fin.natAdd S.card i) = k :=
  Fin.append_right (u := S.toCellScheme.grade) (v := fun _ ↦ k) i

@[simp] theorem appendCellScheme_gradedIndex_castAdd (d : Fin S.card) :
    (S.appendCellScheme F k).gradedIndex (Fin.castAdd 1 d) = S.toCellScheme.gradedIndex d := by
  simp [CellScheme.gradedIndex]

@[simp] theorem appendCellScheme_gradedIndex_natAdd (i : Fin 1) :
    (S.appendCellScheme F k).gradedIndex (Fin.natAdd S.card i) = (F, k) := by
  simp [CellScheme.gradedIndex]

variable {S F k}

/-- Below a pair not above `(F, k)`, every cell is old. -/
theorem lt_card_of_mem_below_appendCell {X : Finset (Fin n) × ℕ} (hX : ¬ (F, k) ≤ X)
    {d : Fin (S.card + 1)} (hd : d ∈ (S.appendCellScheme F k).below X) : (d : ℕ) < S.card := by
  by_contra hlt
  have hd' : d = Fin.natAdd S.card ⟨d - S.card, by omega⟩ := Fin.ext (by simp; omega)
  rw [hd', CellScheme.mem_below, appendCellScheme_gradedIndex_natAdd] at hd
  exact hX hd

/-- The cells below an old cell are old, and lie below it in `S`. -/
theorem mem_below_of_lt_appendCell (h : ∀ d, ¬ (F, k) ≤ S.toCellScheme.gradedIndex d)
    {s : Fin (S.card + 1)} (hs : (s : ℕ) < S.card)
    (t : (S.appendCellScheme F k).below ((S.appendCellScheme F k).gradedIndex s)) :
    (⟨t.1, lt_card_of_mem_below_appendCell (by
        rw [show s = Fin.castAdd 1 ⟨s, hs⟩ from Fin.ext rfl,
          appendCellScheme_gradedIndex_castAdd]
        exact h _) t.2⟩ : Fin S.card) ∈
      S.toCellScheme.below (S.toCellScheme.gradedIndex ⟨s, hs⟩) := by
  have hgs : (S.appendCellScheme F k).gradedIndex s = S.toCellScheme.gradedIndex ⟨s, hs⟩ :=
    appendCellScheme_gradedIndex_castAdd S F k ⟨s, hs⟩
  have hlt : (t.1 : ℕ) < S.card := lt_card_of_mem_below_appendCell (by rw [hgs]; exact h _) t.2
  have hgt : (S.appendCellScheme F k).gradedIndex t.1 =
      S.toCellScheme.gradedIndex ⟨t.1, hlt⟩ :=
    appendCellScheme_gradedIndex_castAdd S F k ⟨t.1, hlt⟩
  exact (CellScheme.mem_below _).mpr (hgt.symm.le.trans (t.2.trans hgs.le))

variable (S F k) in
/-- **Appending a cell on a new face**: the cells of `S` followed by one cell of scope `F` and
grade `k` with row `r`, and the face `F` added. -/
abbrev appendCell (r : Fin (S.card + 1) → Label.{u})
    (h : ∀ d, ¬ (F, k) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n where
  card := S.card + 1
  toCellScheme := S.appendCellScheme F k
  rows := ⟨fun s t ↦ if hs : (s : ℕ) < S.card then
      S.rows.row ⟨s, hs⟩ ⟨_, mem_below_of_lt_appendCell h hs t⟩
    else r t.1⟩

variable {r : Fin (S.card + 1) → Label.{u}} {h : ∀ d, ¬ (F, k) ≤ S.toCellScheme.gradedIndex d}

/-- The row of an old cell is its row in `S`. -/
theorem appendCell_row_castAdd (s : Fin S.card)
    (t : (S.appendCellScheme F k).below ((S.appendCellScheme F k).gradedIndex (Fin.castAdd 1 s))) :
    (S.appendCell F k r h).rows.row (Fin.castAdd 1 s) t =
      S.rows.row s ⟨_, mem_below_of_lt_appendCell h s.isLt t⟩ :=
  dite_eq_left s.isLt

/-- **The restrictions along faces not containing `F` are unchanged.** -/
theorem comap_appendCell (f : Fin m ↪ Fin n) (hF : ¬ F ⊆ univ.map f) :
    (S.appendCell F k r h).comap f = S.comap f := by
  set S' := S.appendCell F k r h
  have he : StrictMono fun i : Fin (S.comap f).card ↦ Fin.castAdd 1 (S.cellMap f i) :=
    fun _ _ hij ↦ Fin.lt_def.mpr (by simpa using Fin.lt_def.mp ((S.cellMap f).strictMono hij))
  have hr (d : Fin S'.card) :
      d ∈ Set.range (fun i : Fin (S.comap f).card ↦ Fin.castAdd 1 (S.cellMap f i)) ↔
        d ∈ S'.visibleCells f := by
    rw [Scheme.mem_visibleCells]
    constructor
    · rintro ⟨i, rfl⟩
      change ((S'.toCellScheme.scope (Fin.castAdd 1 (S.cellMap f i)) : Set (Fin n)) ⊆ _)
      rw [show S'.toCellScheme.scope (Fin.castAdd 1 (S.cellMap f i)) =
        S.toCellScheme.scope (S.cellMap f i) from appendCellScheme_scope_castAdd S F k _]
      exact Scheme.mem_visibleCells.mp (S.cellMap_mem f i)
    · intro hd
      induction d using Fin.addCases with
      | right i =>
        exfalso
        rw [show S'.toCellScheme.scope (Fin.natAdd S.card i) = F from
          appendCellScheme_scope_natAdd S F k i] at hd
        refine hF fun x hx ↦ ?_
        obtain ⟨y, hy⟩ := hd (mem_coe.mpr hx)
        exact mem_map.mpr ⟨y, mem_univ _, hy⟩
      | left x =>
        rw [show S'.toCellScheme.scope (Fin.castAdd 1 x) = S.toCellScheme.scope x from
          appendCellScheme_scope_castAdd S F k x] at hd
        have hx : x ∈ Set.range (S.cellMap f) := by
          rw [Scheme.range_cellMap]
          exact Scheme.mem_visibleCells.mpr hd
        obtain ⟨i, rfl⟩ := hx
        exact ⟨i, rfl⟩
  have hcm {i : Fin (S.comap f).card} {j : Fin (S'.comap f).card} (hij : (i : ℕ) = j) :
      Fin.castAdd 1 (S.cellMap f i) = S'.cellMap f j :=
    S'.cellMap_eq_of_strictMono f he hr hij
  refine Scheme.ext (S'.card_visibleCells_eq_of_strictMono f he hr) rfl ?_
    (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (fun s s' t t' hs ht ↦ ?_)
  · ext C
    simp only [Scheme.comap, CellScheme.reindex, CellScheme.comap, mem_preimage]
    change Finset.map f C ∈ insert F S.toCellScheme.faces ↔ Finset.map f C ∈ S.toCellScheme.faces
    rw [mem_insert, or_iff_right]
    rintro hC
    exact hF (hC ▸ map_subset_map.mpr (subset_univ C))
  · rw [comap_scope, comap_scope, ← hcm hij.symm]
    exact congrArg (fun B ↦ B.preimage f f.injective.injOn) (appendCellScheme_scope_castAdd S F k _)
  · rw [comap_grade, comap_grade, ← hcm hij.symm]
    exact appendCellScheme_grade_castAdd S F k _
  · rw [comap_row, comap_row]
    have e1 := hcm hs.symm
    have e2 := hcm ht.symm
    refine (S'.rows.row_congr e1.symm (t' := ⟨Fin.castAdd 1 (S.cellMap f t'.1), ?_⟩)
      e2.symm).trans ?_
    · rw [e1, e2]
      exact ((S'.isLowerEmbedding_comap f).le_iff t s).mpr t.2
    · rw [appendCell_row_castAdd]
      exact S.rows.row_congr rfl rfl

/-- On three points, the face `{1, 2}` does not lie in the first coatom `{0, 1}`. -/
theorem pair_not_subset_left :
    ¬ ({1, 2} : Finset (Fin 3)) ⊆ univ.map (Fin.castSuccEmb : Fin 2 ↪ Fin 3) := by
  decide

/-- On three points, the face `{1, 2}` does not lie in the second coatom `{0, 2}`. -/
theorem pair_not_subset_right :
    ¬ ({1, 2} : Finset (Fin 3)) ⊆ univ.map (extendByLast (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) := by
  decide

/-- **The context face is unchanged** by a field cell on the face `{1, 2}`. -/
theorem comap_appendCell_pair_left {S : Scheme.{u} 3} {k : ℕ} {r : Fin (S.card + 1) → Label.{u}}
    {h : ∀ d, ¬ (({1, 2} : Finset (Fin 3)), k) ≤ S.toCellScheme.gradedIndex d} :
    (S.appendCell {1, 2} k r h).comap Fin.castSuccEmb = S.comap Fin.castSuccEmb :=
  comap_appendCell _ pair_not_subset_left

/-- **The donor face is unchanged** by a field cell on the face `{1, 2}`. -/
theorem comap_appendCell_pair_right {S : Scheme.{u} 3} {k : ℕ}
    {r : Fin (S.card + 1) → Label.{u}}
    {h : ∀ d, ¬ (({1, 2} : Finset (Fin 3)), k) ≤ S.toCellScheme.gradedIndex d} :
    (S.appendCell {1, 2} k r h).comap (extendByLast Fin.castSuccEmb) =
      S.comap (extendByLast Fin.castSuccEmb) :=
  comap_appendCell _ pair_not_subset_right

/-- The faces change when `F` is a new face. -/
theorem faces_appendCell_ne (hF : F ∉ S.toCellScheme.faces) :
    (S.appendCell F k r h).toCellScheme.faces ≠ S.toCellScheme.faces := fun he ↦
  hF (he ▸ mem_insert_self F S.toCellScheme.faces)

end Scheme

namespace Coatom

/-- **The face `{1, 2}` is not a face of the amalgam** of two coatom schemes on two points. -/
theorem pair_notMem_amalgamFaces (Sa Sb : Scheme.{u} 2) :
    ({1, 2} : Finset (Fin 3)) ∉ amalgamFaces Sa Sb := by
  rw [mem_amalgamFaces]
  rintro (h | ⟨C, -, hC⟩ | ⟨C, -, hC⟩)
  · exact absurd (h ▸ mem_univ (0 : Fin 3)) (by decide)
  · have : (2 : Fin 3) ∈ C.map (left 1) := hC ▸ (by decide)
    obtain ⟨i, -, hi⟩ := mem_map.mp this
    revert hi
    revert i
    decide
  · have : (1 : Fin 3) ∈ C.map (right 1) := hC ▸ (by decide)
    obtain ⟨i, -, hi⟩ := mem_map.mp this
    revert hi
    revert i
    decide

end Coatom

end VaughtConjecture

end

-- VaughtConjecture.Continuation.H2ArityOne
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapAdmittedDetermination
-- import VaughtConjecture.Continuation.SourceGapFieldFace

/-!
# h2 at two points: coatom cutoff determination for source-gap contexts

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved; the completion with the reading property is a hypothesis of the
assembly (`H2.exists_coface_two`, `VaughtConjecture.Continuation.H2Two`).

**The clause** (`H2.SelfLowG`): the LOW clause with every designated top as its own field:
`∀ t ∈ Tops, Lo.sup R < R t → frontierAt o r K L ≤ R t`.  At a reader with the context at its
labels the frontier is `⊤`, and every top is at least the cutoff while the cells below the top are
below it, so every top is `⊤`; no field cell is needed.

**The route at two points.**  For a legal source-gap context `t'` on two points with root in the
first point, and a legal coface `tb` of its coatom face `p`:
* a completion below the full grade of the seed `Seed.ofCoatoms` of `t'` and `tb` whose lawful
  labellings with the owner at `⊤` satisfy the clause on their old cells
  (`H2.RecProp`; `H2.exists_completion_recProp`);
* the coface `F.completion` (faces `t'` and `tb`);
* a permitted cutoff above the labels of `tb` other than `⊤` (`H2.exists_cutoff`);
* determination of the donor face from the clause (`H2.key_completion`) and the generic
  passage to `IsDeterminedWithin` (`H2.isDeterminedWithin_addApex`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission

/-! ### The clause -/

/-- **The LOW clause with every designated top its own field.** -/
def SelfLowG {ιC ιD : Type*} (o r : ιC) (K : ℕ) (Lo Tops : Finset ιD) (L : ιC → Label.{u})
    (R : ιD → Label.{u}) : Prop :=
  ∀ t ∈ Tops, visibilityReplace K K (Lo.sup R) < R t → frontierAt o r K L ≤ R t

/-! ### The statement at two points -/

/-- **Coatom cutoff determination for source-gap contexts on two points** (the clause of
`Realization.CoatomCutoffDetermination` at `k = 1`). -/
def CoatomCutoffDeterminationTwo : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α 2) (g : Fin n ↪ Fin 1)
    (p : StageType.{u} α 1), Order.IsSuccLimit α → t'.IsLegal →
    t'.IsSourceGapContext K (g.trans Fin.castSuccEmb) →
    restrictFace Fin.castSuccEmb t' = some p → ∀ tb ∈ p.cofaces, ∀ d : StageType.{u} α (n + 1),
      restrictFace (extendByLast g) tb = some d → d.topGrade ≤ K →
        ∃ D' ∈ t'.cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some tb ∧
          ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
            IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d

/-! ### The state-level provisions of the clause -/

section StateLevel

variable {ιC ιD ιR : Type*} (rc : ιR → ιC) (rd : ιR → ιD) (K : ℕ)

/-- **An admission of states** (faces sharing a root): it holds at `⊥`, passes to images under
monotone maps fixing `⊥` and commuting with replacement at `K`, and has the lift provisions from
both coatoms at every cap self-visible at `K`. -/
structure IsStateAdmission (C : (ιC → Label.{u}) → Prop) (D : (ιD → Label.{u}) → Prop)
    (Adm : (ιC → Label.{u}) → (ιD → Label.{u}) → Prop) : Prop where
  bot : Adm (fun _ ↦ ⊥) (fun _ ↦ ⊥)
  comp {σ : Label.{u} → Label.{u}} (hσ : Monotone σ) (hσ0 : σ ⊥ = ⊥)
    (hc : ∀ x, σ (visibilityReplace K K x) = visibilityReplace K K (σ x))
    {L : ιC → Label.{u}} {R : ιD → Label.{u}} (h : Adm L R) :
    Adm (fun z ↦ σ (L z)) (fun z ↦ σ (R z))
  context {h : Label.{u}} (hh : IsSelfVisible K h) {L f : ιC → Label.{u}} {R : ιD → Label.{u}}
    (hL : C L) (hR : D R) (hy : ∀ x, L (rc x) = R (rd x)) (hadm : Adm L R) (hf : C f)
    (hfL : ∀ d, min (f d) h = min (L d) h) :
    ∃ W : ιD → Label.{u}, D W ∧ (∀ x, W (rd x) = f (rc x)) ∧
      (∀ d, min (W d) h = min (R d) h) ∧ Adm f W
  donor {h : Label.{u}} (hh : IsSelfVisible K h) {L : ιC → Label.{u}} {R f : ιD → Label.{u}}
    (hL : C L) (hR : D R) (hy : ∀ x, L (rc x) = R (rd x)) (hadm : Adm L R) (hf : D f)
    (hfR : ∀ d, min (f d) h = min (R d) h) :
    ∃ W : ιC → Label.{u}, C W ∧ (∀ x, W (rc x) = f (rd x)) ∧
      (∀ d, min (W d) h = min (L d) h) ∧ Adm W f

variable {rc rd K}

/-- The designated cells below the top of an agreeing face, below a top under the cap, agree. -/
private theorem sup_lt_of_lt_cap {Lo : Finset ιD} {W R : ιD → Label.{u}} {h v : Label.{u}}
    (hWR : ∀ d, min (W d) h = min (R d) h) (hvh : v < h) (hlt : Lo.sup W < v) : Lo.sup R < v := by
  have hv0 : ⊥ < v := bot_le.trans_lt hlt
  refine (Finset.sup_lt_iff hv0).mpr fun d hd ↦ ?_
  have hWd : W d < v := (Finset.sup_lt_iff hv0).mp hlt d hd
  rw [Label.eq_of_min_eq_of_lt (hWR d) (hWd.trans hvh)]
  exact hWd

variable (rc rd K) in
/-- **Donor raising, refined**: as `FieldAdmission.DonorRaising`, except that a designated top
may also end at most the replacement at `K` of the low maximum of the served face (then the clause
asks nothing there). -/
def DonorRaisingV (C : (ιC → Label.{u}) → Prop) (D : (ιD → Label.{u}) → Prop) (A : Set ιR)
    (Lo Tops : Finset ιD) : Prop :=
  ∀ {h c : Label.{u}}, IsSelfVisible K h → IsSelfVisible K c → ∀ {R : ιD → Label.{u}}
    {f : ιC → Label.{u}}, D R → C f → (∀ x, min (f (rc x)) h = min (R (rd x)) h) →
    (∀ a ∈ A, c ≤ f (rc a)) →
    ∃ W : ιD → Label.{u}, D W ∧ (∀ x, W (rd x) = f (rc x)) ∧ (∀ d, min (W d) h = min (R d) h) ∧
      ∀ t ∈ Tops, h ≤ R t → c ≤ W t ∨ W t ≤ visibilityReplace K K (Lo.sup W)

variable (rc rd K) in
/-- **Donor raising with the gap**: as `H2.DonorRaisingV`, given in addition that every designated
top of the served face above the replaced low maximum is at least `min c h` (at a state of the
clause, `c` the frontier cap of the context face, this is the clause itself). -/
def DonorRaisingGap (C : (ιC → Label.{u}) → Prop) (D : (ιD → Label.{u}) → Prop) (A : Set ιR)
    (Lo Tops : Finset ιD) : Prop :=
  ∀ {h c : Label.{u}}, IsSelfVisible K h → IsSelfVisible K c → ∀ {R : ιD → Label.{u}}
    {f : ιC → Label.{u}}, D R → C f → (∀ x, min (f (rc x)) h = min (R (rd x)) h) →
    (∀ a ∈ A, c ≤ f (rc a)) →
    (∀ t ∈ Tops, visibilityReplace K K (Lo.sup R) < R t → min c h ≤ R t) →
    ∃ W : ιD → Label.{u}, D W ∧ (∀ x, W (rd x) = f (rc x)) ∧ (∀ d, min (W d) h = min (R d) h) ∧
      ∀ t ∈ Tops, h ≤ R t → c ≤ W t ∨ W t ≤ visibilityReplace K K (Lo.sup W)

/-- Refined donor raising gives donor raising with the gap. -/
theorem donorRaisingGap_of_V {C : (ιC → Label.{u}) → Prop} {D : (ιD → Label.{u}) → Prop}
    {A : Set ιR} {Lo Tops : Finset ιD} (hDR : DonorRaisingV rc rd K C D A Lo Tops) :
    DonorRaisingGap rc rd K C D A Lo Tops :=
  fun hh hc _ _ hR hf hroot hA _ ↦ hDR hh hc hR hf hroot hA

/-- Donor raising gives the refined donor raising. -/
theorem donorRaisingV_of {C : (ιC → Label.{u}) → Prop} {D : (ιD → Label.{u}) → Prop}
    {A : Set ιR} {Lo Tops : Finset ιD} (hDR : DonorRaising rc rd K C D A Tops) :
    DonorRaisingV rc rd K C D A Lo Tops := fun {_ _} hh hc {_ _} hR hf hroot hA ↦ by
  obtain ⟨W, hW, hWr, hWR, hWt⟩ := hDR hh hc hR hf hroot hA
  exact ⟨W, hW, hWr, hWR, fun t ht hRt ↦ .inl (hWt t ht hRt)⟩

/-- A map fixing `⊥` sends the maximum over `Lo` below the maximum of the images. -/
theorem le_sup_comp {Lo : Finset ιD} {σ : Label.{u} → Label.{u}} (hσ0 : σ ⊥ = ⊥)
    (R : ιD → Label.{u}) : σ (Lo.sup R) ≤ Lo.sup fun z ↦ σ (R z) := by
  rcases Lo.eq_empty_or_nonempty with he | hne
  · subst he
    rw [Finset.sup_empty, hσ0]
    exact bot_le
  · obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup Lo hne R
    rw [hdeq]
    exact Finset.le_sup (f := fun z ↦ σ (R z)) hd

/-- Faces agreeing capped at `h`, with the replaced low maximum of one below a value under `h`,
have the same low maximum. -/
theorem sup_eq_of_lt_cap {Lo : Finset ιD} {W R : ιD → Label.{u}} {h v : Label.{u}}
    (hWR : ∀ d, min (W d) h = min (R d) h) (hvh : v < h)
    (hlt : visibilityReplace K K (Lo.sup W) < v) : Lo.sup R = Lo.sup W := by
  refine Finset.sup_congr rfl fun d hd ↦ ?_
  have hWd : W d < h := (((Finset.le_sup hd).trans (le_visibilityReplace (by omega) _)).trans_lt
    hlt).trans hvh
  exact Label.eq_of_min_eq_of_lt (hWR d) hWd

/-- **The clause is an admission of states** under the order law at the owner, the frontier bound
at the root cells `A`, donor raising with the gap, and owner lowering. -/
theorem selfLow_isStateAdmissionGap {o r : ιC} {C : (ιC → Label.{u}) → Prop}
    {D : (ιD → Label.{u}) → Prop} {Lo Tops : Finset ιD} (A : Set ιR)
    (hCo : ∀ f, C f → IsSelfVisible K (f o))
    (hCF : ∀ f, C f → ∀ a ∈ A, frontierAt o r K f ≤ f (rc a))
    (hDR : DonorRaisingGap rc rd K C D A Lo Tops) (hOL : OwnerLowering rc rd o r K C D) :
    IsStateAdmission rc rd K C D (SelfLowG o r K Lo Tops) where
  bot := fun _ _ h ↦ absurd h (by simp)
  comp := fun {σ} hσ hσ0 hc {L R} h t ht hlt ↦ by
    have hlt' : visibilityReplace K K (Lo.sup R) < R t := by
      by_contra hcon
      refine hlt.not_ge ?_
      have hc' : R t ≤ visibilityReplace K K (Lo.sup R) := not_lt.mp hcon
      calc σ (R t) ≤ σ (visibilityReplace K K (Lo.sup R)) := hσ hc'
        _ = visibilityReplace K K (σ (Lo.sup R)) := hc _
        _ ≤ visibilityReplace K K (Lo.sup fun z ↦ σ (R z)) :=
          monotone_visibilityReplace le_rfl (le_sup_comp hσ0 R)
    have := hσ (h t ht hlt')
    refine le_trans (le_of_eq ?_) this
    rw [frontierAt, frontierAt, hσ.map_min, hc]
  context := fun {h} hh {L f R} hL hR hy hadm hf hfL ↦ by
    have hroot (x : ιR) : min (f (rc x)) h = min (R (rd x)) h := by rw [hfL, hy]
    have hsv : IsSelfVisible K (frontierAt o r K f) :=
      (hCo f hf).min (visibilityReplace_self_visibilityReplace le_rfl (f r))
    have hgap : ∀ t ∈ Tops, visibilityReplace K K (Lo.sup R) < R t →
        min (frontierAt o r K f) h ≤ R t := fun t ht hlt ↦ by
      rw [frontierAt_cap (o := o) (r := r) hh hfL]
      exact (min_le_left _ _).trans (hadm t ht hlt)
    obtain ⟨W, hW, hWr, hWR, hWt⟩ := hDR hh hsv hR hf hroot (hCF f hf) hgap
    refine ⟨W, hW, hWr, hWR, fun t ht hlt ↦ ?_⟩
    by_cases hRt : R t < h
    · have hWt' : W t = R t := Label.eq_of_min_eq_of_lt (hWR t).symm hRt
      rw [hWt'] at hlt ⊢
      have hsup := sup_eq_of_lt_cap (Lo := Lo) hWR hRt hlt
      have horig := hadm t ht (by rw [hsup]; exact hlt)
      have hFF : frontierAt o r K f = frontierAt o r K L :=
        Label.eq_of_min_eq_of_lt (frontierAt_cap (o := o) (r := r) hh hfL).symm (horig.trans_lt hRt)
      rw [hFF]
      exact horig
    · rcases hWt t ht (not_lt.mp hRt) with h1 | h1
      · exact h1
      · exact absurd hlt (not_lt.mpr h1)
  donor := fun {h} hh {L R f} hL hR hy hadm hf hfR ↦ by
    have hroot (x : ιR) : min (f (rd x)) h = min (L (rc x)) h := by rw [hfR, hy]
    obtain ⟨W, hW, hWr, hWL, hWF⟩ := hOL hh hL hf hroot
    refine ⟨W, hW, hWr, hWL, fun t ht hlt ↦ ?_⟩
    by_cases hRt : R t < h
    · have hft : f t = R t := Label.eq_of_min_eq_of_lt (hfR t).symm hRt
      rw [hft] at hlt ⊢
      have hsup := sup_eq_of_lt_cap (Lo := Lo) hfR hRt hlt
      have horig := hadm t ht (by rw [hsup]; exact hlt)
      have hFL : frontierAt o r K L < h := horig.trans_lt hRt
      have hcap := frontierAt_cap (o := o) (r := r) hh hWL
      rw [min_eq_left hWF, min_eq_left hFL.le] at hcap
      rw [hcap]
      exact horig
    · have hft : h ≤ f t := by
        have e := hfR t
        rw [min_eq_right (not_lt.mp hRt)] at e
        exact min_eq_right_iff.mp e
      exact hWF.trans hft

/-- **The clause is an admission of states** under the refined donor raising. -/
theorem selfLow_isStateAdmissionV {o r : ιC} {C : (ιC → Label.{u}) → Prop}
    {D : (ιD → Label.{u}) → Prop} {Lo Tops : Finset ιD} (A : Set ιR)
    (hCo : ∀ f, C f → IsSelfVisible K (f o))
    (hCF : ∀ f, C f → ∀ a ∈ A, frontierAt o r K f ≤ f (rc a))
    (hDR : DonorRaisingV rc rd K C D A Lo Tops) (hOL : OwnerLowering rc rd o r K C D) :
    IsStateAdmission rc rd K C D (SelfLowG o r K Lo Tops) :=
  selfLow_isStateAdmissionGap A hCo hCF (donorRaisingGap_of_V hDR) hOL

/-- **The clause is an admission of states** under donor raising (the unrefined form). -/
theorem selfLow_isStateAdmission {o r : ιC} {C : (ιC → Label.{u}) → Prop}
    {D : (ιD → Label.{u}) → Prop} {Lo Tops : Finset ιD} (A : Set ιR)
    (hCo : ∀ f, C f → IsSelfVisible K (f o))
    (hCF : ∀ f, C f → ∀ a ∈ A, frontierAt o r K f ≤ f (rc a))
    (hDR : DonorRaising rc rd K C D A Tops) (hOL : OwnerLowering rc rd o r K C D) :
    IsStateAdmission rc rd K C D (SelfLowG o r K Lo Tops) :=
  selfLow_isStateAdmissionV A hCo hCF (donorRaisingV_of hDR) hOL

end StateLevel

/-! ### Generic: determination over a stage type with the apex -/

variable {α : Ordinal.{u}}

/-- **Determination from agreement on the donor face**, for any stage type `D`: if every lawful
labelling of its scheme agreeing with it on the context face and capped at `δ` agrees with it on
the donor face, the donor face is determined within the receiving family at `δ`. -/
theorem isDeterminedWithin_of_key {k p : ℕ} {D : StageType.{u} α (k + 1)}
    {t' : StageType.{u} α k} {h : Fin p ↪ Fin k} {d : StageType.{u} α (p + 1)} {δ : Label.{u}}
    (hT : restrictFace Fin.castSuccEmb D = some t')
    (hd : restrictFace (extendByLast h) D = some d)
    (key : ∀ ℓ : Fin D.card → Label.{u}, D.rows.IsLawful ℓ →
      (∀ x ∈ D.toScheme.visibleCells Fin.castSuccEmb, ℓ x = D.label x) →
      (∀ x, min (ℓ x) δ = min (D.label x) δ) →
      ∀ y ∈ D.toScheme.visibleCells (extendByLast h), ℓ y = D.label y) :
    IsDeterminedWithin (receivingFamily D δ) t' h d := by
  obtain ⟨S, ℓ0, hw, hc, hl, ha⟩ := D
  intro Q hQ hQT
  obtain ⟨hs, hlab⟩ := hQ
  obtain ⟨S', ℓ', hw', hc', hl', ha'⟩ := Q
  obtain rfl : S' = S := hs
  have hleft (x) (hx : x ∈ S'.visibleCells Fin.castSuccEmb) : ℓ' x = ℓ0 x :=
    label_eq_of_restrictFace_eq_some hQT hT hx
  rw [← hd]
  exact restrictFace_eq_of_label_eq (key ℓ' hl' hleft fun x ↦ hlab x x rfl)

/-! ### The cutoff -/

/-- **A permitted cutoff above a self-visible bound of the labels other than `⊤`** of a stage type,
at a limit stage. -/
theorem exists_cutoff {n : ℕ} (K : ℕ) (hα : Order.IsSuccLimit α) (t : StageType.{u} α n) :
    ∃ c δ : Label.{u}, IsSelfVisible K c ∧ (∀ x, t.label x ≠ ⊤ → t.label x ≤ c) ∧
      IsPermittedCutoff α δ ∧ c < δ := by
  obtain ⟨c, -, hcα, hcK, hc⟩ := exists_isSelfVisible_bound hα.isSuccPrelimit K
    (WithBot.bot_lt_coe _ : (⊥ : Label.{u}) < α) t.label
  obtain ⟨δ, hδ, hcδ⟩ := MixedSeed.exists_permittedCutoff_gt hα hcα
  exact ⟨c, δ, hcK, fun x hx ↦ hc x ((t.atStage x).resolve_right hx), hδ, hcδ⟩

/-! ### Generic: cells of a stage type with the apex visible through a proper face -/

/-- A cell of a stage type with the apex visible through a face missing a point is an old cell
visible through it. -/
theorem exists_castSucc_of_mem_visibleCells_addApex {k p : ℕ} {t : StageType.{u} α k}
    (ht : t.IsLegalBelowFullGrade) (hn : 0 < k) {f : Fin p ↪ Fin k}
    (hf : ∃ a, a ∉ Set.range f) {y : Fin (t.card + 1)}
    (hy : y ∈ (t.addApex ht hn).toScheme.visibleCells f) :
    ∃ x ∈ t.toScheme.visibleCells f, y = Fin.castSucc x := by
  have hy' := Scheme.mem_visibleCells.mp hy
  induction y using Fin.lastCases with
  | last =>
    obtain ⟨a, ha⟩ := hf
    have hsl : (t.addApex ht hn).toCellScheme.scope (Fin.last t.card) = univ :=
      Scheme.appendFullCellScheme_scope_last _ _
    exact absurd (hy' (show a ∈ (((t.addApex ht hn).toCellScheme.scope (Fin.last t.card)) :
      Set (Fin k)) from mem_coe.mpr (hsl ▸ mem_univ a))) ha
  | cast x =>
    refine ⟨x, Scheme.mem_visibleCells.mpr ?_, rfl⟩
    have hsc : (t.addApex ht hn).toCellScheme.scope (Fin.castSucc x) = t.toCellScheme.scope x :=
      Scheme.appendFullCellScheme_scope_castSucc _ _ x
    exact (congrArg (fun s : Finset (Fin k) ↦ (s : Set (Fin k))) hsc).symm.subset.trans hy'

/-- An old cell visible through a face stays visible after adding the apex. -/
theorem castSucc_mem_visibleCells_addApex {k p : ℕ} {t : StageType.{u} α k}
    (ht : t.IsLegalBelowFullGrade) (hn : 0 < k) {f : Fin p ↪ Fin k} {x : Fin t.card}
    (hx : x ∈ t.toScheme.visibleCells f) :
    (Fin.castSucc x : Fin (t.card + 1)) ∈ (t.addApex ht hn).toScheme.visibleCells f := by
  have hsc : (t.addApex ht hn).toCellScheme.scope (Fin.castSucc x) = t.toCellScheme.scope x :=
    Scheme.appendFullCellScheme_scope_castSucc _ _ x
  exact Scheme.mem_visibleCells.mpr ((congrArg (fun s : Finset (Fin k) ↦ (s : Set (Fin k)))
    hsc).subset.trans (Scheme.mem_visibleCells.mp hx))

/-! ### The cells of the two coatoms in the amalgam -/

section Seed

variable {m : ℕ} {I : Seed.{u} α m}

variable (I) in
/-- The cell of the amalgam over a cell of the context (the first coatom). -/
noncomputable abbrev ctx (x : Fin I.left.card) : Fin I.amalgam.card :=
  StageType.faceCell I.restrictFace_left x

variable (I) in
/-- The cell of the amalgam over a cell of the donor (the second coatom). -/
noncomputable abbrev don (x : Fin I.right.card) : Fin I.amalgam.card :=
  StageType.faceCell I.restrictFace_right x

/-- **The reading property of a completion**: in every lawful labelling with the owner at `⊤`,
the old cells satisfy the clause. -/
def RecProp (F : CompletionBelowFullGrade I) (o r : Fin I.left.card) (K : ℕ)
    (Lo Tops : Finset (Fin I.right.card)) : Prop :=
  ∀ q : Fin F.scheme.card → Label.{u}, F.scheme.rows.IsLawful q → q (F.embed (ctx I o)) = ⊤ →
    SelfLowG o r K Lo Tops (fun x ↦ q (F.embed (ctx I x))) (fun x ↦ q (F.embed (don I x)))

end Seed

/-! ### The key step: the clause determines the donor face -/

/-- A cell **determined by the root**: two lawful labellings agreeing at the root cells (visible
through `Fin.castSuccEmb`) agree at it.  Such a cell is read from the root, literal in the members
of a receiving family, and need not be designated. -/
def RootDet {n : ℕ} (t : StageType.{u} α (n + 1)) (x : Fin t.card) : Prop :=
  ∀ s s' : Fin t.card → Label.{u}, t.rows.IsLawful s → t.rows.IsLawful s' →
    (∀ y ∈ t.toScheme.visibleCells Fin.castSuccEmb, s y = s' y) → s x = s' x


section Key

variable {m : ℕ} {I : Seed.{u} α m}

/-- The last point of the first coatom is not on a face through the second coatom. -/
theorem last_notMem_range {m n : ℕ} (g : Fin n ↪ Fin m) :
    (Fin.last m).castSucc ∉
      Set.range (extendByLast (g.trans (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)))) := by
  rintro ⟨i, hi⟩
  induction i using Fin.lastCases with
  | last =>
    rw [extendByLast_last] at hi
    exact Fin.castSucc_ne_last _ hi.symm
  | cast j =>
    rw [extendByLast_castSucc] at hi
    exact Fin.castSucc_ne_last _ (Fin.castSucc_injective _ hi)

/-- The middle point is not on a face through the second coatom (two points). -/
theorem one_notMem_range {n : ℕ} (g : Fin n ↪ Fin 1) :
    (1 : Fin 3) ∉ Set.range (extendByLast (g.trans (Fin.castSuccEmb : Fin 1 ↪ Fin 2))) :=
  last_notMem_range g

/-- **The key step at two points.**  In the coface `F.completion` of a completion with the reading
property, a lawful labelling agreeing with it on the context face and capped at a cutoff above the
labels of the donor other than `⊤` agrees with it on the donor face along `extendByLast g`. -/
theorem key_completion (F : CompletionBelowFullGrade I) (hα : Order.IsSuccPrelimit α) {K : ℕ}
    {o r : Fin I.left.card} (hlo : I.left.label o = ⊤) (hlr : I.left.label r = ⊤)
    {Lo Tops : Finset (Fin I.right.card)} (hrec : RecProp F o r K Lo Tops) {δ : Label.{u}}
    {c : Label.{u}} (hc : IsSelfVisible K c)
    (hlabc : ∀ x, I.right.label x ≠ ⊤ → I.right.label x ≤ c) (hcδ : c < δ)
    (hLo : ∀ x ∈ Lo, I.right.label x ≠ ⊤) {n : ℕ} {g : Fin n ↪ Fin m}
    (hTops : ∀ x, I.right.label x = ⊤ → x ∈ I.right.toScheme.visibleCells (extendByLast g) →
      x ∉ I.right.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDet I.right x → x ∈ Tops)
    (ℓ : Fin (F.completion hα).card → Label.{u}) (hℓ : (F.completion hα).rows.IsLawful ℓ)
    (hleft : ∀ x ∈ (F.completion hα).toScheme.visibleCells Fin.castSuccEmb,
      ℓ x = (F.completion hα).label x)
    (hcap : ∀ x, min (ℓ x) δ = min ((F.completion hα).label x) δ) :
    ∀ y ∈ (F.completion hα).toScheme.visibleCells
      (extendByLast (g.trans (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)))),
      ℓ y = (F.completion hα).label y := by
  set T := F.truncate hα
  have hδ (x : Fin I.right.card) (hx : I.right.label x ≠ ⊤) : I.right.label x < δ :=
    (hlabc x hx).trans_lt hcδ
  have hn : 0 < m + 2 := by omega
  have hlab (x : Fin F.scheme.card) : (F.completion hα).label (Fin.castSucc x) = T.label x :=
    addApex_label_castSucc (t := T) F.isLegalBelowFullGrade (Nat.succ_pos _) x
  have hTe (e : Fin I.amalgam.card) : T.label (F.embed e) = I.amalgam.label e :=
    F.truncate_label_embed hα e
  have hqL : T.rows.IsLawful fun x ↦ ℓ (Fin.castSucc x) :=
    isLawful_castSucc_addApex (t := T) F.isLegalBelowFullGrade (Nat.succ_pos _) hℓ
  -- the context cells are visible through the first coatom, and carry the labels of `I.left`
  have hctx (x : Fin I.left.card) : ℓ (Fin.castSucc (F.embed (ctx I x))) = I.left.label x := by
    have hv : F.embed (ctx I x) ∈ T.toScheme.visibleCells Fin.castSuccEmb := by
      refine Scheme.mem_visibleCells.mpr ?_
      change ((F.scheme.toCellScheme.scope (F.embed (ctx I x)) : Set (Fin (m + 2))) ⊆ _)
      rw [F.scope_embed, StageType.scope_faceCell]
      intro a ha
      obtain ⟨b, -, rfl⟩ := mem_map.mp (mem_coe.mp ha)
      exact ⟨b, rfl⟩
    rw [hleft _ (castSucc_mem_visibleCells_addApex (t := T) F.isLegalBelowFullGrade
      (Nat.succ_pos _) hv), hlab, hTe, StageType.label_faceCell]
  -- the root cells of the donor are read from the context face
  have hrootcell (z : Fin I.right.card)
      (hroot : z ∈ I.right.toScheme.visibleCells Fin.castSuccEmb) :
      ℓ (Fin.castSucc (F.embed (don I z))) = I.right.label z := by
    have hv : F.embed (don I z) ∈ T.toScheme.visibleCells Fin.castSuccEmb := by
      refine Scheme.mem_visibleCells.mpr ?_
      change ((F.scheme.toCellScheme.scope (F.embed (don I z)) : Set (Fin (m + 2))) ⊆ _)
      rw [F.scope_embed, StageType.scope_faceCell]
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp ha)
      obtain ⟨c, rfl⟩ := Scheme.mem_visibleCells.mp hroot (mem_coe.mpr hb)
      exact ⟨Fin.castSucc c, by simp [Coatom.right, Coatom.face]⟩
    rw [hleft _ (castSucc_mem_visibleCells_addApex (t := T) F.isLegalBelowFullGrade
      (Nat.succ_pos _) hv), hlab, hTe, StageType.label_faceCell]
  -- the donor face of `ℓ` is lawful
  have hdonL : I.right.rows.IsLawful fun z ↦ ℓ (Fin.castSucc (F.embed (don I z))) := by
    have h2 : I.amalgam.rows.IsLawful fun d ↦ ℓ (Fin.castSucc (F.embed d)) := by
      have h1 := (show F.scheme.rows.IsLawful fun x ↦ ℓ (Fin.castSucc x) from hqL).comap
        F.isLowerEmbedding
      rw [F.comap_rows] at h1
      exact h1
    exact StageType.isLawful_comp_faceCell I.restrictFace_right h2
  intro y hy
  obtain ⟨x, hx, rfl⟩ := exists_castSucc_of_mem_visibleCells_addApex (t := T)
    F.isLegalBelowFullGrade (Nat.succ_pos _) ⟨_, last_notMem_range g⟩ hy
  have hx' := Scheme.mem_visibleCells.mp hx
  have hxu : F.scheme.toCellScheme.scope x ≠ univ := by
    intro he
    have h1 : (Fin.last m).castSucc ∈
        ((F.scheme.toCellScheme.scope x : Finset (Fin (m + 2))) : Set (Fin (m + 2))) := by
      rw [he]; exact mem_coe.mpr (mem_univ _)
    exact last_notMem_range g (hx' h1)
  obtain ⟨e, rfl⟩ := F.mem_range_embed x hxu
  have he' : ((I.amalgam.toCellScheme.scope e : Finset (Fin (m + 2))) : Set (Fin (m + 2))) ⊆
      Set.range (extendByLast (g.trans (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)))) := by
    have := hx'
    change ((F.scheme.toCellScheme.scope (F.embed e) : Set (Fin (m + 2))) ⊆ _) at this
    rwa [F.scope_embed] at this
  have hrange : Set.range (extendByLast (g.trans (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)))) =
      (fun i ↦ Coatom.right m i) '' Set.range (extendByLast g) := by
    rw [← extendByLast_trans]
    ext a
    simp [Coatom.right, Coatom.face]
  have hvR : e ∈ I.amalgam.toScheme.visibleCells (Coatom.right m) := by
    refine Scheme.mem_visibleCells.mpr (he'.trans ?_)
    rw [hrange]
    rintro _ ⟨b, -, rfl⟩
    exact ⟨b, rfl⟩
  obtain ⟨z, rfl⟩ := Scheme.exists_faceCell_eq
    (StageType.comap_toScheme_of_restrictFace I.restrictFace_right) hvR
  change ℓ (Fin.castSucc (F.embed (don I z))) = (F.completion hα).label
    (Fin.castSucc (F.embed (don I z)))
  rw [hlab, hTe, StageType.label_faceCell]
  by_cases hz : I.right.label z = ⊤
  · by_cases hroot : z ∈ I.right.toScheme.visibleCells Fin.castSuccEmb
    · -- a root cell: visible through the first coatom
      exact hrootcell z hroot
    by_cases hdet : RootDet I.right z
    · -- a cell determined by the root
      exact hdet _ _ hdonL I.right.isLawful fun y hy ↦ hrootcell y hy
    · -- a new top: the clause at the reader
      have hzv : z ∈ I.right.toScheme.visibleCells (extendByLast g) := by
        refine Scheme.mem_visibleCells.mpr fun a ha ↦ ?_
        have hmem : Coatom.right m a ∈ ((I.amalgam.toCellScheme.scope (don I z) :
            Finset (Fin (m + 2))) : Set (Fin (m + 2))) := by
          rw [StageType.scope_faceCell]
          exact mem_coe.mpr (mem_map_of_mem _ (mem_coe.mp ha))
        obtain ⟨b, hb, hba⟩ := (hrange ▸ he' hmem :
          Coatom.right m a ∈ (fun i ↦ Coatom.right m i) '' Set.range (extendByLast g))
        exact (Coatom.right m).injective hba ▸ hb
      have hTz := hTops z hz hzv hroot hdet
      have hqo : (fun x ↦ ℓ (Fin.castSucc x)) (F.embed (ctx I o)) = ⊤ := by
        change ℓ (Fin.castSucc (F.embed (ctx I o))) = ⊤
        rw [hctx, hlo]
      have hcl := hrec _ hqL hqo z hTz
      have hδz : δ ≤ ℓ (Fin.castSucc (F.embed (don I z))) := by
        have := hcap (Fin.castSucc (F.embed (don I z)))
        rw [hlab, hTe, StageType.label_faceCell, hz, min_eq_right le_top] at this
        exact min_eq_right_iff.mp this
      have hsup : visibilityReplace K K
          (Lo.sup (fun x ↦ ℓ (Fin.castSucc (F.embed (don I x))))) < δ := by
        refine (visibilityReplace_le_of_le le_rfl hc (Finset.sup_le fun x hxL ↦ ?_)).trans_lt hcδ
        have hxl := hδ x (hLo x hxL)
        have := hcap (Fin.castSucc (F.embed (don I x)))
        rw [hlab, hTe, StageType.label_faceCell] at this
        exact (Label.eq_of_min_eq_of_lt this.symm hxl).trans_le (hlabc x (hLo x hxL))
      have hfr := hcl (hsup.trans_le hδz)
      change min (ℓ (Fin.castSucc (F.embed (ctx I o))))
        (visibilityReplace K K (ℓ (Fin.castSucc (F.embed (ctx I r))))) ≤ _ at hfr
      rw [hctx, hctx, hlo, hlr, visibilityReplace_top, min_self, top_le_iff] at hfr
      rw [hz]
      exact hfr
  · have hzl := hδ z hz
    have := hcap (Fin.castSucc (F.embed (don I z)))
    rw [hlab, hTe, StageType.label_faceCell] at this
    exact Label.eq_of_min_eq_of_lt this.symm hzl

end Key


end VaughtConjecture.H2

end

-- VaughtConjecture.Continuation.H2Collapse
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2ArityOne
-- import VaughtConjecture.Extension.CapTransport

/-!
# h2: donor raising by a band raise

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved; the tie at the cap (`H2.TieAtCap`) is a hypothesis where it enters.

**The band raise** (`H2.bandRaise B h c`): the label `c` on the band of labels above `B`, at least
`h` and below `c`; the identity elsewhere.  For `B` and `c` self-visible at `K` and either `h ≤ B`
or `h` self-visible at `K + 1`, it is a witness bounded by the grade `K` (`H2.isWitness_bandRaise`).

**Refined donor raising from capped lifts** (`H2.donorRaisingV_of_cappedLift`), at any grade `K`:
from a capped lift `W₁` of the served face with the root of the context face, the band raise with
`B` the replaced low maximum of `W₁` and `c` the frontier cap fixes the root (every root cell is a
low cell or a designated root top, at least `c`), keeps the agreement capped at `h`, and sends
every designated top at least `h` to at least `c` or keeps it at most `B`.  For a cap `h` above
`B` not self-visible at `K + 1`, the band raise above `h` itself leaves only the tops at exactly
`h`; that case is a separate hypothesis (`H2.TieAtCap`).

**Donor raising with the gap, no tie** (`H2.donorRaisingGap_of_cappedLift`): at a state of the
clause every designated top above the replaced low maximum is at least `min c h`
(`H2.DonorRaisingGap`).  If every cell is low, designated, a root cell, or determined by the root
(`H2.IsRootDet`), then at a cap `h = μ + K` and a frontier cap `c > h` no cell of the capped lift
has a label in `[μ, h)`, and the band raise of `[μ, c)` to `c` (a witness: replacement does not
cross `μ`, `H2.coe_le_visibilityReplace_iff`) finishes; at `c ≤ h` the capped lift finishes.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label

/-! ### The band raise -/

/-- Replacement at `k ≤ K` with value `i ≤ k` does not cross a label self-visible at `K` from
above. -/
theorem visibilityReplace_le_iff_of_isSelfVisible {K k i : ℕ} {B : Label.{u}}
    (hB : IsSelfVisible K B) (hk : k ≤ K) (hi : i ≤ k) (x : Label.{u}) :
    visibilityReplace k i x ≤ B ↔ x ≤ B := by
  refine ⟨fun hle ↦ (le_visibilityReplace (k := k) (i := k) (by omega) x).trans ?_,
    fun hle ↦ visibilityReplace_le_of_le hi (hB.mono hk) hle⟩
  have := visibilityReplace_le_of_le le_rfl (hB.mono hk) hle
  rw [visibilityReplace_visibilityReplace_of_le le_rfl] at this
  split_ifs at this with hik
  · exact this
  · obtain rfl : i = k := by omega
    exact this

/-- **The band raise**: `c` at the labels above `B`, at least `h` and below `c`. -/
noncomputable def bandRaise (B h c x : Label.{u}) : Label.{u} :=
  if B < x ∧ h ≤ x ∧ x < c then c else x

variable {B h c x : Label.{u}}

theorem le_bandRaise (B h c x : Label.{u}) : x ≤ bandRaise B h c x := by
  unfold bandRaise
  split_ifs with hx
  exacts [hx.2.2.le, le_rfl]

theorem bandRaise_of_mem (hx : B < x ∧ h ≤ x ∧ x < c) : bandRaise B h c x = c := ite_eq_left hx

theorem bandRaise_of_not_mem (hx : ¬ (B < x ∧ h ≤ x ∧ x < c)) : bandRaise B h c x = x :=
  ite_eq_right hx

theorem bandRaise_of_le (hx : x ≤ B) : bandRaise B h c x = x :=
  bandRaise_of_not_mem fun h' ↦ h'.1.not_ge hx

theorem bandRaise_of_ge (hx : c ≤ x) : bandRaise B h c x = x :=
  bandRaise_of_not_mem fun h' ↦ h'.2.2.not_ge hx

/-- The band raise does not change a label capped at `h`. -/
theorem min_bandRaise (B h c x : Label.{u}) : min (bandRaise B h c x) h = min x h := by
  unfold bandRaise
  split_ifs with hx
  · rw [min_eq_right (hx.2.1.trans hx.2.2.le), min_eq_right hx.2.1]
  · rfl

/-- **The band raise is a witness bounded by the grade `K`**, for `B` and `c` self-visible at `K`
and either `h ≤ B` or `h` not crossed by replacement at thresholds `k ≤ K`. -/
theorem isWitness_bandRaise_of_stable {K : ℕ} (hB : IsSelfVisible K B) (hc : IsSelfVisible K c)
    (hh : h ≤ B ∨ ∀ k ≤ K, ∀ i ≤ k, ∀ x : Label.{u}, h ≤ visibilityReplace k i x ↔ h ≤ x) :
    IsWitness (stepSuppressor K) (bandRaise B h c) where
  antitone := (IsWitness.id_step K).antitone
  isSelfVisible := (IsWitness.id_step K).isSelfVisible
  map_bot := bandRaise_of_not_mem fun h' ↦ not_lt_bot h'.1
  monotone := by
    intro x y hxy
    unfold bandRaise
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact not_lt.mp fun hyc ↦ h2 ⟨h1.1.trans_le hxy, h1.2.1.trans hxy, hyc⟩
    · exact hxy.trans h2.2.2.le
    · exact hxy
  visibilityReplace_comm x k hx i hi := by
    by_cases hk : k ≤ K
    · have hlow : ∀ y, (B < visibilityReplace k i y ∧ h ≤ visibilityReplace k i y) ↔
          (B < y ∧ h ≤ y) := by
        intro y
        have e1 : B < visibilityReplace k i y ↔ B < y := by
          rw [← not_le, ← not_le, visibilityReplace_le_iff_of_isSelfVisible hB hk hi]
        rcases hh with hhB | hh3
        · constructor
          · rintro ⟨h1, -⟩
            exact ⟨e1.mp h1, hhB.trans (e1.mp h1).le⟩
          · rintro ⟨h1, -⟩
            exact ⟨e1.mpr h1, hhB.trans (e1.mpr h1).le⟩
        · rw [e1, hh3 k hk i hi]
      have hcc : visibilityReplace k i c = c := (hc.mono hk).visibilityReplace_eq i
      by_cases hJ : B < x ∧ h ≤ x ∧ x < c
      · rw [bandRaise_of_mem hJ, hcc]
        have hle : visibilityReplace k i x ≤ c :=
          visibilityReplace_le_of_le hi (hc.mono hk) hJ.2.2.le
        obtain ⟨h1, h2⟩ := (hlow x).mpr ⟨hJ.1, hJ.2.1⟩
        rcases hle.lt_or_eq with hlt | heq
        · exact bandRaise_of_mem ⟨h1, h2, hlt⟩
        · rw [heq]
          exact bandRaise_of_ge le_rfl
      · rw [bandRaise_of_not_mem hJ]
        refine bandRaise_of_not_mem fun ⟨h1, h2, h3⟩ ↦ ?_
        obtain ⟨h1', h2'⟩ := (hlow x).mp ⟨h1, h2⟩
        have hxc : c ≤ x := not_lt.mp fun hxc ↦ hJ ⟨h1', h2', hxc⟩
        exact h3.not_ge (hcc ▸ monotone_visibilityReplace hi hxc)
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
      have hx0 : x = ⊥ := le_bot_iff.mp (hx ▸ le_bandRaise B h c x)
      subst hx0
      rw [visibilityReplace_bot, hx, visibilityReplace_bot]

/-- **The band raise is a witness bounded by the grade `K`**, for `B` and `c` self-visible at `K`
and either `h ≤ B` or `h` self-visible at `K + 1`. -/
theorem isWitness_bandRaise {K : ℕ} (hB : IsSelfVisible K B) (hc : IsSelfVisible K c)
    (hh : h ≤ B ∨ IsSelfVisible (K + 1) h) : IsWitness (stepSuppressor K) (bandRaise B h c) :=
  isWitness_bandRaise_of_stable hB hc
    (hh.imp id fun hh3 _ hk _ hi x ↦ hh3.le_visibilityReplace_iff hk hi x)

/-- Replacement does not cross an ordinal that is zero or a limit. -/
theorem coe_le_visibilityReplace_iff {μ : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ) (k i : ℕ)
    (x : Label.{u}) : (μ : Label.{u}) ≤ visibilityReplace k i x ↔ (μ : Label.{u}) ≤ x := by
  induction x using recBotCoeTop with
  | bot => simp
  | top => simp
  | coe o =>
    rw [visibilityReplace_coe, WithBot.coe_le_coe, WithTop.coe_le_coe, WithBot.coe_le_coe,
      WithTop.coe_le_coe, ← not_lt, ← not_lt, Ordinal.visibilityReplace_lt_iff hμ]

/-! ### Refined donor raising from capped lifts -/

section Raising

variable {ιC ιD ιR : Type*} {rc : ιR → ιC} {rd : ιR → ιD} {K : ℕ}

/-- **The capped-lift provision**: a lawful served face `R` and a lawful context face `f` agreeing
on the root capped at `h` (self-visible at `K`) have a lawful served face with the root of `f`,
agreeing with `R` capped at `h`. -/
def HasCappedLifts (rc : ιR → ιC) (rd : ιR → ιD) (K : ℕ) (C : (ιC → Label.{u}) → Prop)
    (D : (ιD → Label.{u}) → Prop) : Prop :=
  ∀ {h : Label.{u}}, IsSelfVisible K h → ∀ {R : ιD → Label.{u}} {f : ιC → Label.{u}}, D R → C f →
    (∀ x, min (f (rc x)) h = min (R (rd x)) h) →
    ∃ W : ιD → Label.{u}, D W ∧ (∀ x, W (rd x) = f (rc x)) ∧ ∀ d, min (W d) h = min (R d) h

/-- **The tie at a cap not self-visible at `K + 1`**: the refined donor raising at a cap `h` not
self-visible at `K + 1`, given a capped lift `W₁` whose replaced low maximum is below `h` and whose
designated tops at least `h` are at least `c` or exactly `h` (the case the band raise leaves
open). -/
def TieAtCap (rc : ιR → ιC) (rd : ιR → ιD) (K : ℕ) (C : (ιC → Label.{u}) → Prop)
    (D : (ιD → Label.{u}) → Prop) (A : Set ιR) (Lo Tops : Finset ιD) : Prop :=
  ∀ {h c : Label.{u}}, IsSelfVisible K h → ¬ IsSelfVisible (K + 1) h → IsSelfVisible K c →
    ∀ {R : ιD → Label.{u}} {f : ιC → Label.{u}} {W₁ : ιD → Label.{u}}, D R → C f →
    (∀ x, min (f (rc x)) h = min (R (rd x)) h) → (∀ a ∈ A, c ≤ f (rc a)) →
    D W₁ → (∀ x, W₁ (rd x) = f (rc x)) → (∀ d, min (W₁ d) h = min (R d) h) →
    (∀ t ∈ Tops, h ≤ R t → c ≤ W₁ t ∨ W₁ t = h) → visibilityReplace K K (Lo.sup W₁) < h →
    ∃ W : ιD → Label.{u}, D W ∧ (∀ x, W (rd x) = f (rc x)) ∧ (∀ d, min (W d) h = min (R d) h) ∧
      ∀ t ∈ Tops, h ≤ R t → c ≤ W t ∨ W t ≤ visibilityReplace K K (Lo.sup W)

/-- **Refined donor raising from capped lifts and the band raise**, at any grade `K`: every root
cell is a low cell or a designated root top, the served faces are closed under witnesses bounded by
`K` above the identity, and the tie at caps not self-visible at `K + 1` holds. -/
theorem donorRaisingV_of_cappedLift {C : (ιC → Label.{u}) → Prop}
    {D : (ιD → Label.{u}) → Prop} {A : Set ιR} {Lo Tops : Finset ιD}
    (hlift : HasCappedLifts rc rd K C D)
    (hmap : ∀ {ν : Label.{u} → Label.{u}}, IsWitness (stepSuppressor K) ν → (∀ x, x ≤ ν x) →
      ∀ {W : ιD → Label.{u}}, D W → D fun d ↦ ν (W d))
    (hroot : ∀ x, rd x ∈ Lo ∨ x ∈ A) (htie : TieAtCap rc rd K C D A Lo Tops) :
    DonorRaisingV rc rd K C D A Lo Tops := by
  intro h c hh hc R f hR hf hagr hA
  obtain ⟨W₁, hW₁, hW₁r, hW₁R⟩ := hlift hh hR hf hagr
  set B := visibilityReplace K K (Lo.sup W₁) with hBdef
  have hW₁t : ∀ t, h ≤ R t → h ≤ W₁ t := fun t hRt ↦ by
    have e := hW₁R t
    rw [min_eq_right hRt] at e
    exact min_eq_right_iff.mp e
  by_cases hgood : h ≤ B ∨ IsSelfVisible (K + 1) h
  swap
  · -- the band raise above `h` itself, leaving the tops at exactly `h`
    push Not at hgood
    obtain ⟨hBh, hh3⟩ := hgood
    have hlo : ∀ d ∈ Lo, W₁ d < h := fun d hd ↦
      ((Finset.le_sup (f := W₁) hd).trans (le_visibilityReplace (by omega) _)).trans_lt hBh
    refine htie hh hh3 hc hR hf hagr hA
      (hmap (isWitness_bandRaise hh hc (.inl le_rfl)) (le_bandRaise h h c) hW₁) (fun x ↦ ?_)
      (fun d ↦ ?_) (fun t _ hRt ↦ ?_) ?_
    · rw [hW₁r]
      rcases hroot x with hx | hx
      · refine bandRaise_of_le ?_
        rw [← hW₁r]
        exact (hlo _ hx).le
      · exact bandRaise_of_ge (hA x hx)
    · rw [min_bandRaise, hW₁R]
    · by_cases hJ : h < W₁ t ∧ h ≤ W₁ t ∧ W₁ t < c
      · exact .inl (bandRaise_of_mem hJ).ge
      · rw [bandRaise_of_not_mem hJ]
        rcases (hW₁t t hRt).lt_or_eq with hlt | heq
        · exact .inl (not_lt.mp fun hc' ↦ hJ ⟨hlt, hlt.le, hc'⟩)
        · exact .inr heq.symm
    · rw [Finset.sup_congr rfl fun d hd ↦ bandRaise_of_le (B := h) (h := h) (c := c) (hlo d hd).le]
      exact hBh
  have hB : IsSelfVisible K B := visibilityReplace_self_visibilityReplace le_rfl _
  have hν := isWitness_bandRaise hB hc hgood
  refine ⟨fun d ↦ bandRaise B h c (W₁ d), hmap hν (le_bandRaise B h c) hW₁, fun x ↦ ?_,
    fun d ↦ ?_, fun t _ hRt ↦ ?_⟩
  · change bandRaise B h c (W₁ (rd x)) = f (rc x)
    rw [hW₁r]
    rcases hroot x with hx | hx
    · refine bandRaise_of_le ?_
      rw [← hW₁r]
      exact (Finset.le_sup (f := W₁) hx).trans (le_visibilityReplace (by omega) _)
    · exact bandRaise_of_ge (hA x hx)
  · change min (bandRaise B h c (W₁ d)) h = min (R d) h
    rw [min_bandRaise, hW₁R]
  · have hsup : B ≤ visibilityReplace K K (Lo.sup fun d ↦ bandRaise B h c (W₁ d)) :=
      monotone_visibilityReplace le_rfl
        (Finset.sup_mono_fun fun d _ ↦ le_bandRaise B h c (W₁ d))
    by_cases hJ : B < W₁ t ∧ h ≤ W₁ t ∧ W₁ t < c
    · left
      change c ≤ bandRaise B h c (W₁ t)
      rw [bandRaise_of_mem hJ]
    · by_cases hle : W₁ t ≤ B
      · right
        change bandRaise B h c (W₁ t) ≤ _
        rw [bandRaise_of_le hle]
        exact hle.trans hsup
      · left
        have : c ≤ W₁ t := not_lt.mp fun hlt ↦ hJ ⟨not_le.mp hle, hW₁t t hRt, hlt⟩
        exact this.trans (le_bandRaise _ _ _ _)

/-- A cell of the served face is **determined by the root** when lawful served faces agreeing on
the root agree at it. -/
def IsRootDet (rd : ιR → ιD) (D : (ιD → Label.{u}) → Prop) (d : ιD) : Prop :=
  ∀ W W' : ιD → Label.{u}, D W → D W' → (∀ x, W (rd x) = W' (rd x)) → W d = W' d

/-- **Donor raising with the gap from capped lifts**, at any grade `K`, with no tie hypothesis:
every root cell is a low cell or a designated root top, every cell of the served face is a low
cell, a designated top, a root cell, or determined by the root, and the served faces are closed
under witnesses bounded by `K` above the identity.

At a cap `h = μ + K` (`μ` zero or a limit) above the replaced low maximum `B` of the capped lift
`W₁`, with the frontier cap `c` above `h`: the band raise of `[μ, c)` to `c` is a witness, and no
cell of `W₁` has a label in `[μ, h)` (a low cell is at most `B < μ`; a designated top there is at
least `min c h = h` by the gap; a root cell is low or at least `c`; a cell determined by the root
is fixed by the band raise, which fixes the root).  So the band raise of `W₁` keeps the agreement
capped at `h` and raises every designated top at least `h` to at least `c`. -/
theorem donorRaisingGap_of_cappedLift {C : (ιC → Label.{u}) → Prop}
    {D : (ιD → Label.{u}) → Prop} {A : Set ιR} {Lo Tops : Finset ιD}
    (hlift : HasCappedLifts rc rd K C D)
    (hmap : ∀ {ν : Label.{u} → Label.{u}}, IsWitness (stepSuppressor K) ν → (∀ x, x ≤ ν x) →
      ∀ {W : ιD → Label.{u}}, D W → D fun d ↦ ν (W d))
    (hroot : ∀ x, rd x ∈ Lo ∨ x ∈ A)
    (hcls : ∀ d, d ∈ Lo ∨ d ∈ Tops ∨ (∃ x, rd x = d) ∨ IsRootDet rd D d) :
    DonorRaisingGap rc rd K C D A Lo Tops := by
  intro h c hh hc R f hR hf hagr hA hgap
  obtain ⟨W₁, hW₁, hW₁r, hW₁R⟩ := hlift hh hR hf hagr
  set B := visibilityReplace K K (Lo.sup W₁) with hBdef
  have hB : IsSelfVisible K B := visibilityReplace_self_visibilityReplace le_rfl _
  have hW₁t : ∀ t, h ≤ R t → h ≤ W₁ t := fun t hRt ↦ by
    have e := hW₁R t
    rw [min_eq_right hRt] at e
    exact min_eq_right_iff.mp e
  have hloB : ∀ d ∈ Lo, W₁ d ≤ B := fun d hd ↦
    (Finset.le_sup (f := W₁) hd).trans (le_visibilityReplace (by omega) _)
  by_cases hgood : h ≤ B ∨ IsSelfVisible (K + 1) h
  · -- the band raise of `(B, c) ∩ [h, c)`
    have hν := isWitness_bandRaise hB hc hgood
    refine ⟨fun d ↦ bandRaise B h c (W₁ d), hmap hν (le_bandRaise B h c) hW₁, fun x ↦ ?_,
      fun d ↦ ?_, fun t _ hRt ↦ ?_⟩
    · change bandRaise B h c (W₁ (rd x)) = f (rc x)
      rw [hW₁r]
      rcases hroot x with hx | hx
      · refine bandRaise_of_le ?_
        rw [← hW₁r]
        exact hloB _ hx
      · exact bandRaise_of_ge (hA x hx)
    · change min (bandRaise B h c (W₁ d)) h = min (R d) h
      rw [min_bandRaise, hW₁R]
    · have hsup : B ≤ visibilityReplace K K (Lo.sup fun d ↦ bandRaise B h c (W₁ d)) :=
        monotone_visibilityReplace le_rfl
          (Finset.sup_mono_fun fun d _ ↦ le_bandRaise B h c (W₁ d))
      by_cases hJ : B < W₁ t ∧ h ≤ W₁ t ∧ W₁ t < c
      · left
        change c ≤ bandRaise B h c (W₁ t)
        rw [bandRaise_of_mem hJ]
      · by_cases hle : W₁ t ≤ B
        · right
          change bandRaise B h c (W₁ t) ≤ _
          rw [bandRaise_of_le hle]
          exact hle.trans hsup
        · left
          have : c ≤ W₁ t := not_lt.mp fun hlt ↦ hJ ⟨not_le.mp hle, hW₁t t hRt, hlt⟩
          exact this.trans (le_bandRaise _ _ _ _)
  push Not at hgood
  obtain ⟨hBh, hh3⟩ := hgood
  -- a frontier cap at most `h`: the capped lift itself
  by_cases hch : c ≤ h
  · exact ⟨W₁, hW₁, hW₁r, hW₁R, fun t _ hRt ↦ .inl (hch.trans (hW₁t t hRt))⟩
  have hhc : h < c := not_le.mp hch
  -- the cap is `μ + K` with `μ` zero or a limit
  have hhbot : h ≠ ⊥ := ne_bot_of_gt hBh
  have hhtop : h ≠ ⊤ := fun e ↦ hh3 (e ▸ isSelfVisible_top _)
  obtain ⟨o, rfl⟩ : ∃ o : Ordinal.{u}, h = (o : Label.{u}) := by
    induction h using recBotCoeTop with
    | bot => exact absurd rfl hhbot
    | top => exact absurd rfl hhtop
    | coe o => exact ⟨o, rfl⟩
  obtain ⟨μ, hμ, j, rfl⟩ := exists_eq_add_natCast_isSuccPrelimit o
  have hjK : j = K := by
    have h1 := (isSelfVisible_coe_add_natCast_iff hμ).mp hh
    have h2 : ¬ K + 1 ≤ j := fun h' ↦ hh3 ((isSelfVisible_coe_add_natCast_iff hμ).mpr h')
    omega
  subst j
  set a : Label.{u} := (μ : Label.{u}) with ha
  have hah : a ≤ ((μ + K : Ordinal.{u}) : Label.{u}) :=
    WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr le_self_add)
  have hBa : B < a := by
    refine not_le.mp fun haB ↦ hBh.not_ge ?_
    have e : visibilityReplace K K a = ((μ + K : Ordinal.{u}) : Label.{u}) := by
      have := visibilityReplace_coe_add hμ K K 0
      simp only [Nat.cast_zero, add_zero] at this
      rcases Nat.eq_zero_or_pos K with hK0 | hK0
      · subst hK0
        rw [ha, visibilityReplace_coe, Ordinal.visibilityReplace_of_le (by simp)]
        simp
      · simpa only [hK0, ↓reduceIte] using this
    rw [← e, ← hB.visibilityReplace_eq K]
    exact monotone_visibilityReplace le_rfl haB
  have hν := isWitness_bandRaise_of_stable (h := a) hB hc
    (.inr fun k _ i _ x ↦ coe_le_visibilityReplace_iff hμ k i x)
  set ψ := bandRaise B a c with hψ
  have hψD : D fun d ↦ ψ (W₁ d) := hmap hν (le_bandRaise B a c) hW₁
  have hrootfix : ∀ x, ψ (W₁ (rd x)) = W₁ (rd x) := fun x ↦ by
    rcases hroot x with hx | hx
    · exact bandRaise_of_le (hloB _ hx)
    · exact bandRaise_of_ge ((hA x hx).trans (hW₁r x).ge)
  -- no label of the capped lift in `[μ, h)`
  have hwin : ∀ d, a ≤ W₁ d → ((μ + K : Ordinal.{u}) : Label.{u}) ≤ W₁ d := by
    intro d had
    by_contra hdh
    push Not at hdh
    have hRd : R d = W₁ d := Label.eq_of_min_eq_of_lt (hW₁R d) hdh
    rcases hcls d with hd | hd | ⟨x, rfl⟩ | hd
    · exact (hloB d hd).not_gt (hBa.trans_le had)
    · have hsupR : Lo.sup R = Lo.sup W₁ := Finset.sup_congr rfl fun e he ↦
        Label.eq_of_min_eq_of_lt (hW₁R e) (((hloB e he).trans_lt hBa).trans_le hah)
      have := hgap d hd (by rw [hsupR, hRd]; exact hBa.trans_le had)
      rw [min_eq_right hhc.le, hRd] at this
      exact hdh.not_ge this
    · rcases hroot x with hx | hx
      · exact (hloB _ hx).not_gt (hBa.trans_le had)
      · exact hdh.not_ge (hhc.le.trans ((hA x hx).trans (hW₁r x).ge))
    · have e := hd _ _ hψD hW₁ hrootfix
      rw [show ψ (W₁ d) = c from bandRaise_of_mem ⟨hBa.trans_le had, had, hdh.trans hhc⟩] at e
      exact (hdh.trans hhc).ne' e
  refine ⟨fun d ↦ ψ (W₁ d), hψD, fun x ↦ (hrootfix x).trans (hW₁r x), fun d ↦ ?_,
    fun t _ hRt ↦ .inl ?_⟩
  · change min (ψ (W₁ d)) _ = min (R d) _
    by_cases had : a ≤ W₁ d
    · have h1 := hwin d had
      rw [← hW₁R d, min_eq_right h1, min_eq_right (h1.trans (le_bandRaise B a c (W₁ d)))]
    · rw [show ψ (W₁ d) = W₁ d from bandRaise_of_not_mem fun h' ↦ had h'.2.1, hW₁R]
  · change c ≤ ψ (W₁ t)
    have h1 := hW₁t t hRt
    by_cases htc : W₁ t < c
    · rw [show ψ (W₁ t) = c from bandRaise_of_mem ⟨hBa.trans_le (hah.trans h1), hah.trans h1, htc⟩]
    · exact (not_lt.mp htc).trans (le_bandRaise B a c (W₁ t))

end Raising

/-! ### Capped lifts at a legal stage type from a face -/

/-- **Capped lifts from a face of a legal stage type**: for a face on `n > 0` points, `n < K ≤ k`,
every cell of grade at most `K`, and a cap `h` self-visible at `K`, a lawful labelling `L` and a
lawful labelling `y` of the face agreeing with `L` capped at `h` have a lawful labelling with face
`y`, agreeing with `L` capped at `h` (bountifulness). -/
theorem exists_isLawful_cappedLift_face {α : Ordinal.{u}} {k n K : ℕ} {t : StageType.{u} α k}
    (hleg : t.IsLegal) {g : Fin n ↪ Fin k} {s : StageType.{u} α n}
    (ht : StageType.restrictFace g t = some s) (hn : 0 < n) (hnK : n < K) (hKk : K ≤ k)
    (hK : ∀ d, t.toCellScheme.grade d ≤ K) {h : Label.{u}} (hh : IsSelfVisible K h)
    {L : Fin t.card → Label.{u}} (hL : t.rows.IsLawful L) {y : Fin s.card → Label.{u}}
    (hy : s.rows.IsLawful y) (hroot : ∀ i, min (y i) h = min (L (StageType.faceCell ht i)) h) :
    ∃ W : Fin t.card → Label.{u}, t.rows.IsLawful W ∧ (∀ i, W (StageType.faceCell ht i) = y i) ∧
      ∀ d, min (W d) h = min (L d) h := by
  classical
  obtain ⟨hf, -⟩ := (StageType.restrictFace_eq_some_iff (t := t) (f := g)).mp ht
  have he := StageType.comap_toScheme_of_restrictFace ht
  have hinj : Function.Injective (StageType.faceCell ht) := by
    intro i j hij
    have := (t.toScheme.cellMap g).injective hij
    exact Fin.cast_injective _ this
  set x : Fin t.card → Label.{u} := Function.extend (StageType.faceCell ht) y (fun _ ↦ ⊥)
  have hx (i : Fin s.card) : x (StageType.faceCell ht i) = y i := hinj.extend_apply _ _ i
  have hpX : t.rows.IsLawfulBelow (Prod.map (Finset.map g) id ((univ : Finset (Fin n)), n))
      (fun d ↦ x d) := by
    refine (Scheme.isLawfulBelow_faceCell_iff he _ x).mp ?_
    convert hy.isLawfulBelow ((univ : Finset (Fin n)), n) using 2 with i
    exact hx i.1
  have hXY : Prod.map (Finset.map g) id ((univ : Finset (Fin n)), n) ≤
      ((univ : Finset (Fin k)), K) := ⟨subset_univ _, hnK.le⟩
  have hX : Prod.map (Finset.map g) id ((univ : Finset (Fin n)), n) ∈
      t.toCellScheme.gradedFaces := ⟨hf, hn, by simp⟩
  have hY : ((univ : Finset (Fin k)), K) ∈ t.toCellScheme.gradedFaces :=
    ⟨t.univ_mem_faces, hn.trans hnK, by simpa using hKk⟩
  have hlift := (CellScheme.Rows.cappedLift_iff_forall_exists hXY).mp
    (hleg.isBountiful hX hY hXY) h hh (fun d ↦ x d) (fun d ↦ L d) hpX
    (hL.isLawfulBelow _) (fun d ↦ ?_)
  rotate_left
  · have hvis : d.1 ∈ t.toScheme.visibleCells g := by
      refine Scheme.mem_visibleCells.mpr fun y hy ↦ ?_
      have hy' : y ∈ (univ : Finset (Fin n)).map g := d.2.1 (mem_coe.mp hy)
      obtain ⟨i, -, hi⟩ := mem_map.mp hy'
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := Scheme.exists_faceCell_eq he hvis
    change min (L d.1) h = min (x d.1) h
    rw [← hi]
    change min (L (StageType.faceCell ht i)) h = min (x (StageType.faceCell ht i)) h
    rw [hx]
    exact (hroot i).symm
  obtain ⟨q', hq', hq'L, hq'p⟩ := hlift
  have hmem (d : Fin t.card) : d ∈ t.toCellScheme.below ((univ : Finset (Fin k)), K) :=
    ⟨subset_univ _, hK d⟩
  refine ⟨fun d ↦ q' ⟨d, hmem d⟩, hq'.isLawful fun d ↦ hmem d, fun i ↦ ?_, fun d ↦ ?_⟩
  · have hvX : StageType.faceCell ht i ∈ t.toCellScheme.below
        (Prod.map (Finset.map g) id ((univ : Finset (Fin n)), n)) :=
      (CellScheme.mem_below _).mpr
        ⟨show t.toCellScheme.scope (StageType.faceCell ht i) ⊆ (univ : Finset (Fin n)).map g by
          rw [StageType.scope_faceCell]; exact map_subset_map.mpr (subset_univ _),
        show t.toCellScheme.grade (StageType.faceCell ht i) ≤ n by
          rw [StageType.grade_faceCell]; exact s.grade_le i⟩
    have := hq'p ⟨_, hvX⟩
    change q' ⟨StageType.faceCell ht i, _⟩ = x (StageType.faceCell ht i) at this
    exact this.trans (hx i)
  · exact hq'L ⟨d, hmem d⟩

/-- **Capped lifts between two legal stage types sharing a face** (`H2.HasCappedLifts`), lifting
into the second. -/
theorem hasCappedLifts_of_isLegal {α : Ordinal.{u}} {k n K : ℕ} {t' : StageType.{u} α k}
    {g : Fin n ↪ Fin k} {s : StageType.{u} α n} (ht : StageType.restrictFace g t' = some s)
    {tb : StageType.{u} α k} (htbleg : tb.IsLegal) (htb : StageType.restrictFace g tb = some s)
    (hn : 0 < n) (hnK : n < K) (hKk : K ≤ k) (hK : ∀ d, tb.toCellScheme.grade d ≤ K) :
    HasCappedLifts (StageType.faceCell ht) (StageType.faceCell htb) K t'.rows.IsLawful
      tb.rows.IsLawful := fun hh _ _ hR hf hagr ↦
  exists_isLawful_cappedLift_face htbleg htb hn hnK hKk hK hh hR
    (StageType.isLawful_comp_faceCell ht hf) hagr

end VaughtConjecture.H2

end

-- VaughtConjecture.Continuation.StableRecoveryProfileObstruction
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryCoatom
-- import VaughtConjecture.Extension.TowerProfileCompletion

/-!
# The profile completion does not read through the cap

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), and Layer 3,
3.1 (the completion of the coatom extension, at `m = 3`); semantic contract, item 8.

The reading coatom completion (`StageType.HasReadingCoatomCompletions`, a named hypothesis, open)
asks for a completion of the last coatom pair whose every cell at `(univ, N)` reads the new cells of
the coface `D` through the cap (`StageType.IsCapReadingExtension`).  At `m = 3` every seed has a
compiled completion below the full grade (`TowerProfile.completion`): the tower `T 2`, a layer at
the grade `3` with one cell per rank-normalized profile (`RankProfile.rankCat`), and the canonical
field layer at the grade `4` with one cell per catalogue entry (`Scheme.catalogue`).  This file
shows that, as built, it never reads an ordinally labelled new cell through a cap of grade `3` or
`4`.  Each item below is compiled in this repository (theorem named), unless marked otherwise.

**A row reading `⊥` reads no ordinal through the cap**
(`StageType.not_readsThroughCap_of_row_eq_bot`): the ordinal clause of `StageType.ReadsThroughCap`
asks for the value `ω · c + n`.

**The constant `⊥` labelling is an entry of both catalogues** (`Scheme.bot_mem_catalogue`, in
`VaughtConjecture.Extension.FieldLayer`; `TowerProfile.bot_mem_rankCat`, in
`VaughtConjecture.Extension.TowerProfileScheme`): it is lawful (below both coatoms), bottom above
every grade, and fixed by the orbit code (`Label.orbitCode_eq_bot_iff`), with values in the code
grid.  So the field layer at the grade `k` has a cell at `(univ, k)` whose row is `⊥` at every old
cell (`Scheme.exists_fieldLayer_row_eq_bot`, in `VaughtConjecture.Extension.FieldLayer`), and the
profile layer has a cell at `(univ, 3)` whose row is `⊥` at every cell of the amalgam
(`TowerProfile.exists_scheme_row_eq_bot`; at the grades `3` and `4` of the top layer,
`TowerProfile.exists_top_row_eq_bot`; both in `VaughtConjecture.Extension.TowerProfileCompletion`).

**The obstruction** (`TowerProfile.not_isCapReadingExtension_completion`).  Let `I` be the seed of
two legal coatom types `T⁺`, `tb` on four points over a common face, at a stage zero or a limit,
and let `D` be a coface reached along `f` followed by the new point inside the second coatom, with
a new cell labelled `μ + n` (`μ` zero or a limit).  For every cell `b` of `T⁺` of grade `3` or `4`
above the arity of the root, the coatom extension with apex built from `TowerProfile.completion I`
(`CompletionBelowFullGrade.completion`) is not a cap-reading extension of `T⁺` along
`f.trans Fin.castSuccEmb` for `D` and `b`: the cell of the `⊥` entry at `(univ, N)` reads the new
cell as `⊥`.  So the unrestricted catalogue layers lose the reading at the layer of the grade of the
cap, at both grades `3` and `4`.  This refutes the reading for this completion only; it is not a
refutation of `StageType.HasReadingCoatomCompletions`, which asks for some completion.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

/-! ### A row reading `⊥` -/

namespace StageType

/-- **A row reading `⊥` reads no ordinal through the cap**: if the row of `u` reads `e` as `⊥`
and both `e` and the cap lie below `u`, then `u` does not read `e` through the cap as a cell
labelled `μ + n`. -/
theorem not_readsThroughCap_of_row_eq_bot {α : Ordinal.{u}} {m : ℕ} {Tp : StageType.{u} α m}
    {E : Scheme.{u} (m + 1)} {b : Fin (E.comap Fin.castSuccEmb).card} {u e : Fin E.card}
    (he : e ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u))
    (hb : E.cellMap Fin.castSuccEmb b ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u))
    (hrow : E.rows.row u ⟨e, he⟩ = ⊥) {μ : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ) (n : ℕ) :
    ¬ Tp.ReadsThroughCap E b u e ((μ + n : Ordinal.{u}) : Label.{u}) := by
  intro h
  obtain ⟨-, -, hord⟩ := h he hb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hre⟩ := hord μ n hμ rfl
  rw [hrow] at hre
  exact WithBot.bot_ne_coe hre

end StageType

/-! ### The profile completion -/

namespace TowerProfile

open ProfileCatalogue (Profile)

variable {α : Ordinal.{u}}

/-- **The profile completion is not a cap-reading extension** at a cap of grade `3` or `4`.  Let `I`
be a seed on five points at a stage zero or a limit, `f` an embedding of `k` points into the
common face, `D` a stage type on `k + 1` points with a new cell labelled `μ + n` (`μ` zero or a
limit), and `b` a cell of the first coatom type of grade `N ∈ {3, 4}` with `k < N`.  Then the
coatom extension with apex built from the profile completion
(`CompletionBelowFullGrade.completion` of `TowerProfile.completion I`) is not a cap-reading
extension of the first coatom type along `f.trans Fin.castSuccEmb` for `D` and `b`: the cell of the
`⊥` entry at `(univ, N)` (`TowerProfile.exists_top_row_eq_bot`) reads the new cell as `⊥`. -/
theorem not_isCapReadingExtension_completion (hα : Order.IsSuccPrelimit α) (I : Seed.{u} α 3)
    {k : ℕ} (f : Fin k ↪ Fin 3) (D : StageType.{u} α (k + 1)) (b : Fin I.left.card)
    (hN : I.left.toCellScheme.grade b = 3 ∨ I.left.toCellScheme.grade b = 4)
    (hk : k < I.left.toCellScheme.grade b) {j : Fin D.card}
    (hj : Fin.last k ∈ D.toCellScheme.scope j) {μ : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ)
    {n : ℕ} (hD : D.label j = ((μ + n : Ordinal.{u}) : Label.{u})) :
    ¬ StageType.IsCapReadingExtension I.left (f.trans Fin.castSuccEmb) D b
      ((completion I).completion hα).toScheme := by
  intro hcap
  set E := ((completion I).completion hα).toScheme with hEdef
  set N := I.left.toCellScheme.grade b
  obtain ⟨hE, -, hT, hf, hED, b', hb'b, hread⟩ := hcap
  obtain ⟨u₀, hu₀, hrow₀⟩ := exists_top_row_eq_bot (I := I) hN
  -- the cell `u₀` of the top layer, as a cell of the coatom extension
  have hu : E.toCellScheme.gradedIndex (Fin.castSucc u₀) = ((univ : Finset (Fin 5)), N) :=
    (Scheme.appendFullCellScheme_gradedIndex_castSucc _ _ u₀).trans hu₀
  -- the new cell `j` of `D`, as a cell of the face along `f` followed by the new point
  have hcard : (E.comap (extendByLast (f.trans Fin.castSuccEmb))).card = D.card :=
    congrArg Scheme.card hED
  set i : Fin (E.comap (extendByLast (f.trans Fin.castSuccEmb))).card := Fin.cast hcard.symm j
  have hr := hread (Fin.castSucc u₀) hu i j rfl hj
  rw [hD] at hr
  set e := E.cellMap (extendByLast (f.trans Fin.castSuccEmb)) i with he_def
  -- the grade of `e` is at most `k + 1 ≤ N`, and its scope is not the ground set
  have hwf := hE.isWellFormed.comap (extendByLast (f.trans Fin.castSuccEmb)) hf
  have hge : E.toCellScheme.grade e ≤ N := by
    have h1 := (hwf.isWellFormed.grade_le_card i).trans
      ((card_le_univ _).trans_eq (Fintype.card_fin (k + 1)))
    -- the grade of a cell of the face is the grade of its image
    change (E.comap (extendByLast (f.trans Fin.castSuccEmb))).toCellScheme.grade i ≤ N
    omega
  have hscope : E.toCellScheme.scope e ≠ univ := by
    intro hu'
    have hsub := E.cellMap_mem (extendByLast (f.trans Fin.castSuccEmb)) i
    rw [Scheme.visibleCells, Finset.mem_filter, ← he_def, hu'] at hsub
    have hc := card_le_card hsub.2
    rw [card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    omega
  have he : e ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex (Fin.castSucc u₀)) := by
    rw [CellScheme.mem_below, hu]
    exact ⟨subset_univ _, hge⟩
  have hgb : E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b') = N :=
    Scheme.grade_congr hT hb'b
  have hb : E.cellMap Fin.castSuccEmb b' ∈
      E.toCellScheme.below (E.toCellScheme.gradedIndex (Fin.castSucc u₀)) := by
    rw [CellScheme.mem_below, hu]
    exact ⟨subset_univ _, hgb.le⟩
  refine StageType.not_readsThroughCap_of_row_eq_bot he hb ?_ hμ n hr
  -- `e` is an old cell of the top layer, of scope other than the ground set
  have hne : e ≠ Fin.last _ := by
    intro hl
    apply hscope
    rw [hl]
    exact Scheme.appendFullCellScheme_scope_last _ _
  obtain ⟨z, hz⟩ : ∃ z : Fin (top I).card, Fin.castSucc z = e :=
    ⟨e.castPred hne, Fin.castSucc_castPred e hne⟩
  have hzs : (top I).toCellScheme.scope z ≠ univ := by
    rw [← Scheme.appendFullCellScheme_scope_castSucc (top I) 5 z]
    rw [hz]
    exact hscope
  obtain ⟨d, rfl⟩ := mem_range_embed4 z hzs
  have hd : embed4 I d ∈ (top I).toCellScheme.below ((top I).toCellScheme.gradedIndex u₀) := by
    -- the cell scheme of the coatom extension is the top layer with the apex appended
    have h1 : ((top I).appendFullCellScheme 5).gradedIndex (Fin.castSucc (embed4 I d)) ≤
        ((top I).appendFullCellScheme 5).gradedIndex (Fin.castSucc u₀) := hz ▸ he
    rw [Scheme.appendFullCellScheme_gradedIndex_castSucc,
      Scheme.appendFullCellScheme_gradedIndex_castSucc] at h1
    exact h1
  have key := Scheme.appendFullCell_row_castSucc_castSucc (S := top I) (j := 5)
    (h := (completion I).isLegalBelowFullGrade.not_le) u₀ (embed4 I d) hd (hz ▸ he)
  rw [hrow₀ d hd] at key
  exact (E.rows.row_congr rfl hz.symm).trans key

end TowerProfile

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryMarkedGate
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryProfileObstruction
-- import VaughtConjecture.Extension.MarkedCatalogueCompletion

/-!
# No reading gate in the leaf-and-marked completion

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), and Layer 3,
3.1 (the leaf-and-marked completion at `m = 3`); semantic contract, item 8.

The reading clause of a cap-reading extension (`StageType.IsCapReadingExtension`) asks every cell
at `(univ, N)` to read the new cells of `D` through the cap.  The leaf-and-marked layer
(`Scheme.markedLayer`, `TowerProfile.markedTop`) keeps one **leaf** for every entry of the
canonical catalogue, the constant `⊥` included (`Scheme.bot_mem_catalogue`), so at the grade `4`
the clause fails as in `VaughtConjecture.Continuation.StableRecoveryProfileObstruction`; the
profile layer at the grade `3` is unchanged.  A **gate** (`CellScheme.Rows.ReadsOnly`,
`CellScheme.Rows.IsLawful.recover_of_readsOnly`) would confine availability to chosen readers: a
cell `G` at `(univ, N)` whose row is `⊥` at every other cell there except the readers, provided
the label of `G` is not `⊥` in every lawful labelling that recovery has to serve.  This file shows
that a marked cell cannot be such a gate.  Each item below is compiled in this repository (theorem
named), unless marked otherwise.

**A marked gate has cap `⊥`** (`Scheme.markedLayer_cap_eq_bot_of_row_leaf`,
`Scheme.markedLayer_cap_eq_bot_of_readsOnly`, in `VaughtConjecture.Extension.MarkedCatalogue`).  If
the row of the marked cell `m` is `⊥` at every leaf (in particular if it reads only marked cells),
its cap is `⊥`: the leaf with the same entry is read at the cross height
`min (agreement height) (cap)`, and the agreement height of an entry with itself is the top point
`gridPoint k (2 * S.card + 2)` of the field grid, above every cap.

**A marked cell of cap `⊥` is `⊥` in a lawful extension of every labelling**
(`Scheme.exists_isLawfulBelow_markedLayer_eq_bot`, in `VaughtConjecture.Extension.MarkedCatalogue`).
The extension at `⊥` through the leaf whose
entry is the orbit code of the splice (`Scheme.exists_isLawfulBelow_sheetLayer`) labels the marked
cell by the orbit decoder of the cross height of the leaf and the marked cell, which is `⊥`: the
agreement height `A` of the two entries is `⊥`, or else the two entries agree capped at the grid
point `A`, short and self-visible, so their caps agree capped at `A`
(`Scheme.CapRespects`) and the cap of the leaf is `⊥` too.

**The obstruction** (`TowerProfile.exists_isLawful_markedTop_eq_bot`, in
`VaughtConjecture.Extension.MarkedCatalogueCompletion`, with the cells reading `⊥` at the grades
`3` and `4`, `TowerProfile.exists_markedTop_row_eq_bot`).  For every marked
specification `D` of a seed on five points and every marked cell whose row is `⊥` at every leaf,
some lawful labelling of the marked top extends the glued labelling of the amalgam (so has the
first coatom type as its face) and is `⊥` at that marked cell.  So the hypothesis `q G ≠ ⊥` of
`CellScheme.Rows.IsLawful.recover_of_readsOnly` fails for every marked gate, for every choice of
marks and cap: availability for the reading escapes through the leaves.  Turning this labelling
into a stage type at the stage (stage reduction, the apex labelled `⊥`) is argued, not formalized.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

namespace TowerProfile

variable {α : Ordinal.{u}} {I : Seed.{u} α 3} (D : MarkedSpec I)

/-- **The leaf-and-marked completion is not a cap-reading extension** at a cap of grade `3` or `4`,
for every marked specification: the cell of `TowerProfile.exists_markedTop_row_eq_bot` reads the
new cell as `⊥` (as in `TowerProfile.not_isCapReadingExtension_completion`). -/
theorem not_isCapReadingExtension_markedCompletion (hα : Order.IsSuccPrelimit α)
    {k : ℕ} (f : Fin k ↪ Fin 3) (Dn : StageType.{u} α (k + 1)) (b : Fin I.left.card)
    (hN : I.left.toCellScheme.grade b = 3 ∨ I.left.toCellScheme.grade b = 4)
    (hk : k < I.left.toCellScheme.grade b) {j : Fin Dn.card}
    (hj : Fin.last k ∈ Dn.toCellScheme.scope j) {μ : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ)
    {n : ℕ} (hD : Dn.label j = ((μ + n : Ordinal.{u}) : Label.{u})) :
    ¬ StageType.IsCapReadingExtension I.left (f.trans Fin.castSuccEmb) Dn b
      ((markedCompletion I D).completion hα).toScheme := by
  intro hcap
  set E := ((markedCompletion I D).completion hα).toScheme with hEdef
  set N := I.left.toCellScheme.grade b
  obtain ⟨hE, -, hT, hf, hED, b', hb'b, hread⟩ := hcap
  obtain ⟨u₀, hu₀, hrow₀⟩ := exists_markedTop_row_eq_bot D hN
  -- the cell `u₀` of the top layer, as a cell of the coatom extension
  have hu : E.toCellScheme.gradedIndex (Fin.castSucc u₀) = ((univ : Finset (Fin 5)), N) :=
    (Scheme.appendFullCellScheme_gradedIndex_castSucc _ _ u₀).trans hu₀
  -- the new cell `j` of `D`, as a cell of the face along `f` followed by the new point
  have hcard : (E.comap (extendByLast (f.trans Fin.castSuccEmb))).card = Dn.card :=
    congrArg Scheme.card hED
  set i : Fin (E.comap (extendByLast (f.trans Fin.castSuccEmb))).card := Fin.cast hcard.symm j
  have hr := hread (Fin.castSucc u₀) hu i j rfl hj
  rw [hD] at hr
  set e := E.cellMap (extendByLast (f.trans Fin.castSuccEmb)) i with he_def
  -- the grade of `e` is at most `k + 1 ≤ N`, and its scope is not the ground set
  have hwf := hE.isWellFormed.comap (extendByLast (f.trans Fin.castSuccEmb)) hf
  have hge : E.toCellScheme.grade e ≤ N := by
    have h1 := (hwf.isWellFormed.grade_le_card i).trans
      ((card_le_univ _).trans_eq (Fintype.card_fin (k + 1)))
    -- the grade of a cell of the face is the grade of its image
    change (E.comap (extendByLast (f.trans Fin.castSuccEmb))).toCellScheme.grade i ≤ N
    omega
  have hscope : E.toCellScheme.scope e ≠ univ := by
    intro hu'
    have hsub := E.cellMap_mem (extendByLast (f.trans Fin.castSuccEmb)) i
    rw [Scheme.visibleCells, Finset.mem_filter, ← he_def, hu'] at hsub
    have hc := card_le_card hsub.2
    rw [card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    omega
  have he : e ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex (Fin.castSucc u₀)) := by
    rw [CellScheme.mem_below, hu]
    exact ⟨subset_univ _, hge⟩
  have hgb : E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b') = N :=
    Scheme.grade_congr hT hb'b
  have hb : E.cellMap Fin.castSuccEmb b' ∈
      E.toCellScheme.below (E.toCellScheme.gradedIndex (Fin.castSucc u₀)) := by
    rw [CellScheme.mem_below, hu]
    exact ⟨subset_univ _, hgb.le⟩
  refine StageType.not_readsThroughCap_of_row_eq_bot he hb ?_ hμ n hr
  -- `e` is an old cell of the top layer, of scope other than the ground set
  have hne : e ≠ Fin.last _ := by
    intro hl
    apply hscope
    rw [hl]
    exact Scheme.appendFullCellScheme_scope_last _ _
  obtain ⟨z, hz⟩ : ∃ z : Fin (markedTop I D).card, Fin.castSucc z = e :=
    ⟨e.castPred hne, Fin.castSucc_castPred e hne⟩
  have hzs : (markedTop I D).toCellScheme.scope z ≠ univ := by
    rw [← Scheme.appendFullCellScheme_scope_castSucc (markedTop I D) 5 z]
    rw [hz]
    exact hscope
  obtain ⟨d, rfl⟩ := mem_range_markedEmbed D z hzs
  have hd : markedEmbed I D d ∈
      (markedTop I D).toCellScheme.below ((markedTop I D).toCellScheme.gradedIndex u₀) := by
    -- the cell scheme of the coatom extension is the top layer with the apex appended
    have h1 : ((markedTop I D).appendFullCellScheme 5).gradedIndex
        (Fin.castSucc (markedEmbed I D d)) ≤
        ((markedTop I D).appendFullCellScheme 5).gradedIndex (Fin.castSucc u₀) := hz ▸ he
    rw [Scheme.appendFullCellScheme_gradedIndex_castSucc,
      Scheme.appendFullCellScheme_gradedIndex_castSucc] at h1
    exact h1
  have key := Scheme.appendFullCell_row_castSucc_castSucc (S := markedTop I D) (j := 5)
    (h := (markedCompletion I D).isLegalBelowFullGrade.not_le) u₀ (markedEmbed I D d) hd (hz ▸ he)
  rw [hrow₀ d hd] at key
  exact (E.rows.row_congr rfl hz.symm).trans key

end TowerProfile

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryGatedReading
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryMarkedGate
-- import VaughtConjecture.Extension.Gate

/-!
# Gated reading extensions, and the readers forced in the leaf-and-marked layer

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), Layer 3, 3.3
(the private cap and the decoder of (R4)) and 3.1 (the leaf-and-marked completion); semantic
contract, items 8 and 12.

**Gated reading extensions** (`StageType.IsGatedReadingExtension`, a predicate on one extension).
The reading clause of a cap-reading extension (`StageType.IsCapReadingExtension`) asks every cell
at `(univ, N)` to read the new cells of `D` through the cap.  The gated form asks it only of the
**readers**, a set `S` of cells at `(univ, N)`, and adds a **gate**: a cell `G` at `(univ, N)`
whose row is `⊥` at every other cell there outside `S` (`CellScheme.Rows.ReadsOnly`), reading a
reader (the **ceiling**) at least as itself, and a **display**: a coface of `T⁺↓λ_ξ` on the scheme
labelled other than `⊥` at `G`.  In a lawful labelling not `⊥` at `G`, availability against the cap
reaches a reader (`CellScheme.Rows.IsLawful.exists_mem_le_of_readsOnly`), which decodes; the
bottom-pattern clause of a model applied to the display makes the realized labelling not `⊥` at the
gate (argued here, as for `Realization.IsModel.exists_attachedGate`).  What (R4) would ask of a
construction in this form is the goal (not a named statement, not assumed anywhere): for every
legal `T⁺` at `λ_{ξ+1}`, embedding `f` with face `P`, coface `D` of `P`, `γ < λ_{ξ+1}` and
full-scope graded cap `b`, some scheme, gate and readers form a gated reading extension.

**The readers forced in the leaf-and-marked layer** (`Scheme.markedLayer_gate_false`).  In a
leaf-and-marked layer at the grade `k` with marked closure (`Scheme.MarkedClosed`), let `G` be a
gate reading only a set `T` of cells of `(univ, k)`, with a ceiling `K ∈ T`.  The ceiling has the
entry `e` of `G` (its row reads `G`'s own reading at the ceiling of the field grid).  Let `x` be an
old cell that `e` reads at a value at least the least grid point `k` (outside the natural strip).
Then some cell read by `G` above `⊥`, other than `G`, has as entry the orbit code `b` of `e` capped
at `k` (in the catalogue, agreeing with `e` below `k`, `Scheme.orbitCode_min_gridPoint_zero_mem`),
whose value at `x` is self-visible at `k` (`Label.isSelfVisible_orbitMap`): a mark by marked closure
when the cap of `e` is `⊥`, a leaf otherwise.  So if every member of `T` reads `x` at a value that
is not self-visible at `k` — as the ordinal clause of `StageType.ReadsThroughCap` asks, `ω · c + n`
with `n < N ≤ k` — there is no such gate.  The natural strip (values below `k`) is the only escape.

**In the leaf-and-marked completion**
(`TowerProfile.lt_of_isGatedReadingExtension_markedCompletion`).  On the coatom extension with
apex built from `TowerProfile.markedCompletion`, every ceiling of a gated reading extension for a
cap of grade `4` reads every ordinally labelled new cell of `D` at a natural number below the
least grid point `4`.

**Natural-strip readings keep the labels in one block**
(`CellScheme.Rows.IsLawful.not_natural_strip_of_lt_block`).  If a row reads two cells in the
natural strip, a lawful section cannot label them in two different `ω`-blocks below the label of a
cap at most the label of the reading cell.  So natural-strip readings fail when the labels of the
new cells (on the face at `λ_ξ`) lie in two blocks below the gate's label; when the gate's label is
at most those labels, this argument forces nothing.

**Two blocks in the leaf-and-marked completion**
(`StageType.IsGatedReadingExtension.label_lt_of_lt_omega0`,
`TowerProfile.label_lt_of_isGatedReadingExtension_markedCompletion`).  A reader reading two new
cells of `D` from blocks `μ₁ < μ₂` in the natural strip is labelled below `μ₂ + N` by every stage
type with face `T⁺`.  In the leaf-and-marked completion every ceiling reads in the natural strip,
so the ceilings and the gate are labelled below `μ₂ + 4`: the guard of the one-block lemma fails
at the ceilings in every such labelling, and the escape stays open.  Recovery from a graded cap
must pass through a reader that is not a ceiling and reads outside the natural strip; the wall
constrains ceilings only.  Whether a gated reading extension over the leaf-and-marked completion
exists at such an input is open: no seed with labels in two blocks below `λ_ξ` is constructed
here.

**The full catalogue at the reading grade.**  Each obstruction above, and those of
`VaughtConjecture.Continuation.StableRecoveryProfileObstruction` and
`VaughtConjecture.Continuation.StableRecoveryMarkedGate`, goes through a cell that the canonical
catalogue at the grade `N` forces into the layer: the leaf whose row is `⊥` at the old cells, or
the leaf or mark of the orbit code of an entry capped at the least grid point.  A layer over a
restricted catalogue (for instance a symmetric one) avoids them if it gives the reading of (R4)
the following, which are the fields of `StageType.IsGatedReadingExtension` and do not depend on
the arity or on the shape of the catalogue:

* readers only at `(univ, N)`: the reading clause is asked of a set `S` of cells there, not of
  every cell there;
* a gate at `(univ, N)` whose row is `⊥` at every other cell of `(univ, N)` outside `S`, with a
  ceiling in `S`: the catalogue must not force a cell that the gate reads above `⊥` and that does
  not read the new cells;
* availability served by reading entries: in a lawful labelling not `⊥` at the gate, the cell
  that availability reaches from the cap is a reader
  (`CellScheme.Rows.IsLawful.exists_mem_le_of_readsOnly`), and when the new cells lie in two
  blocks below `λ_ξ` it reads one of them outside the natural strip;
* the gate not `⊥` through the display: a coface of `T⁺↓λ_ξ` on the scheme, not `⊥` at the gate;
  the bottom-pattern clause of a model turns it into a realized labelling not `⊥` at the gate
  (as for `Realization.IsModel.exists_attachedGate`).  The gate's label may be low.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme
open Ordinal hiding univ

/-! ### The orbit map keeps self-visibility -/

namespace Label

variable {ι : Type*} [Fintype ι] {w : ι → Label.{u}} {k : ℕ}

/-- **The orbit map keeps self-visibility**: a label other than `⊥`, self-visible at `k`, is sent
to a label self-visible at `k`: off the orbit keys to a grid point, on an orbit key with its finite
part. -/
theorem isSelfVisible_orbitMap {x : Label.{u}} (hx0 : x ≠ ⊥) (hx : IsSelfVisible k x) :
    IsSelfVisible k (orbitMap k w x) := by
  by_cases hO : IsOrbitKey k w x
  · rw [orbitMap_of_isOrbitKey hO]
    induction x using recBotCoeTop with
    | bot => exact absurd rfl hx0
    | top => exact absurd rfl hO.ne_top
    | coe o =>
      -- the block move of an ordinal label keeps its finite part
      change IsSelfVisible k (((ω * blockIndex (gridPoint k (codeBlock k w (o : Label.{u}))) +
        o % ω : Ordinal.{u}) : WithTop Ordinal.{u}) : Label.{u})
      rw [isSelfVisible_coe, Ordinal.mul_add_mod_self,
        Ordinal.mod_eq_of_lt (Ordinal.mod_lt o omega0_ne_zero)]
      exact isSelfVisible_coe.mp hx
  · rw [orbitMap_of_not_isOrbitKey hx0 hO]
    exact isSelfVisible_gridPoint k _

end Label

/-! ### The orbit code of an entry capped at the least grid point -/

namespace Scheme

variable {n k : ℕ} {S : Scheme.{u} n}

/-- **The orbit code of an entry capped at the least grid point** `k` (the splice with `⊥` above
`k`): a catalogue entry, agreeing with the entry capped at `k`, and self-visible at `k` at every
cell where the entry is at least `k`. -/
theorem orbitCode_min_gridPoint_zero_mem {e : Fin S.card → Label.{u}} (he : e ∈ S.catalogue k) :
    orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) fun d ↦ min (e d) (gridPoint k 0)) ∈
        S.catalogue k ∧
      (∀ d, min (orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥)
        fun d ↦ min (e d) (gridPoint k 0)) d) (gridPoint k 0) = min (e d) (gridPoint k 0)) ∧
      ∀ x, gridPoint k 0 ≤ e x → IsSelfVisible k (orbitCode k (S.toCellScheme.splice k
        (fun _ ↦ ⊥) fun d ↦ min (e d) (gridPoint k 0)) x) := by
  obtain ⟨hlaw, hup, -⟩ := mem_catalogue.mp he
  set w := S.toCellScheme.splice k (fun _ ↦ ⊥) fun d ↦ min (e d) (gridPoint k 0) with hw
  -- the capped entry is lawful
  have hcap : S.rows.IsLawful fun d ↦ min (e d) (gridPoint k 0) := by
    refine hlaw.min_const fun d hd ↦ ?_
    have hne : e d ≠ ⊥ := ne_bot_of_le_ne_bot (gridPoint_ne_bot k 0) hd
    have hdk : S.toCellScheme.grade d ≤ k := not_lt.mp fun h ↦ hne (hup d h)
    exact (isSelfVisible_gridPoint k 0).mono hdk
  have hwd (d : Fin S.card) : w d = min (e d) (gridPoint k 0) := by
    by_cases hd : S.toCellScheme.grade d ≤ k
    · exact CellScheme.splice_of_le hd
    · rw [hw, CellScheme.splice_of_lt (not_le.mp hd), hup d (not_le.mp hd), min_eq_left bot_le]
  have hww : w = fun d ↦ min (e d) (gridPoint k 0) := funext hwd
  refine ⟨orbitCode_splice_bot_mem_catalogue (hcap.isLawfulBelow (univ, k)), fun d ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [min_orbitCode_gridPoint_zero, hwd, min_assoc, min_self]
  · rw [orbitCode_apply, hwd x, min_eq_right hx]
    exact isSelfVisible_orbitMap (gridPoint_ne_bot k 0) (isSelfVisible_gridPoint k 0)

/-! ### The gate in the leaf-and-marked layer -/

variable {Mk : Finset (Fin S.card → Label.{u})} {κ : (Fin S.card → Label.{u}) → Label.{u}}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- Two catalogue entries agreeing capped at the ceiling of the field grid are equal. -/
private theorem eq_of_le_agreementHeight {a b : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue k)
    (hb : b ∈ S.catalogue k)
    (h : gridPoint k (2 * S.card + 2) ≤ agreementHeight (S.fieldGrid k) a b) : a = b := by
  obtain ⟨-, hag⟩ := agreementHeight_spec (bot_mem_grid k (2 * S.card + 2)) a b
  have hle : agreementHeight (S.fieldGrid k) a b ≤ gridPoint k (2 * S.card + 2) :=
    agreementHeight_le fun x hx ↦ le_gridPoint_of_mem_grid hx
  have hceil {c : Fin S.card → Label.{u}} (hc : c ∈ S.catalogue k) (d : Fin S.card) :
      c d ≤ gridPoint k (2 * S.card + 2) :=
    (le_gridPoint_of_mem_codeGrid (mem_codeGrid_of_mem_catalogue hc d)).trans
      (gridPoint_le_gridPoint.mpr (by omega))
  funext d
  have := hag d
  rwa [le_antisymm hle h, min_eq_left (hceil ha d), min_eq_left (hceil hb d)] at this

/-- **No gate whose readers all read outside the natural strip.**  In the leaf-and-marked layer
at the grade `k` with marked closure, let `G` be a cell at `(univ, k)` whose row is `⊥` at every
other cell there outside `T` (`CellScheme.Rows.ReadsOnly`), with a ceiling `K ∈ T`, and let `x` be
an old cell of grade at most `k` read by `K` at a value at least `k`.  If every member of `T` reads
`x` at a value that is not self-visible at `k`, there is a contradiction: the cell with the orbit
code of the entry of `G` capped at `k` (a mark by marked closure, or a leaf) is read by `G` above
`⊥`, is not `G`, and reads `x` at a value self-visible at `k`. -/
theorem markedLayer_gate_false (hMk : Mk ⊆ S.catalogue k) (hκ : ∀ e, κ e ∈ S.fieldGrid k)
    (hcl : MarkedClosed S k Mk κ) {G K : Fin (S.markedLayer k Mk κ hS).card}
    (hG : (S.markedLayer k Mk κ hS).toCellScheme.gradedIndex G = ((univ : Finset (Fin n)), k))
    {T : Set (Fin (S.markedLayer k Mk κ hS).card)}
    (honly : (S.markedLayer k Mk κ hS).rows.ReadsOnly G T) (hK : K ∈ T)
    (hKG : (S.markedLayer k Mk κ hS).toCellScheme.gradedIndex K =
      (S.markedLayer k Mk κ hS).toCellScheme.gradedIndex G)
    (hceil : (S.markedLayer k Mk κ hS).rows.row G ⟨G, CellScheme.mem_below_gradedIndex _ G⟩ ≤
      (S.markedLayer k Mk κ hS).rows.row G ⟨K, hKG.le⟩)
    {x : Fin S.card} (hxk : S.toCellScheme.grade x ≤ k)
    (hread : ∀ u ∈ T, ∀ hx : Fin.castAdd _ x ∈ (S.markedLayer k Mk κ hS).toCellScheme.below
        ((S.markedLayer k Mk κ hS).toCellScheme.gradedIndex u),
      ¬ IsSelfVisible k ((S.markedLayer k Mk κ hS).rows.row u ⟨_, hx⟩))
    (hout : ∀ hx : Fin.castAdd _ x ∈ (S.markedLayer k Mk κ hS).toCellScheme.below
        ((S.markedLayer k Mk κ hS).toCellScheme.gradedIndex K),
      gridPoint k 0 ≤ (S.markedLayer k Mk κ hS).rows.row K ⟨_, hx⟩) : False := by
  set ε := S.markedEntry k Mk
  set σ := markedSheet (S.catalogue k).card Mk.card
  have hε : ∀ i, ε i ∈ S.catalogue k := markedEntry_mem hMk
  -- the gate and the ceiling are new cells
  obtain ⟨i, rfl⟩ := exists_natAdd_eq_sheetLayer (hS := hS) hG
  obtain ⟨j, rfl⟩ := exists_natAdd_eq_sheetLayer (hS := hS) (hKG.trans hG)
  have hxb {u : Fin ((S.catalogue k).card + Mk.card)} :
      Fin.castAdd _ x ∈ (S.markedLayer k Mk κ hS).toCellScheme.below
        ((S.markedLayer k Mk κ hS).toCellScheme.gradedIndex (Fin.natAdd _ u)) := by
    rw [appendFullCellsScheme_gradedIndex_natAdd]
    exact castAdd_mem_below_sheetLayer hxk
  -- the rows of new cells
  have hrow (u v : Fin ((S.catalogue k).card + Mk.card)) (h) :
      (S.markedLayer k Mk κ hS).rows.row (Fin.natAdd _ u) ⟨Fin.natAdd _ v, h⟩ =
        S.crossHeight k ε σ κ u v := by
    rw [sheetLayer_row_natAdd, sheetRow_natAdd]
  have hrowx (u : Fin ((S.catalogue k).card + Mk.card)) :
      (S.markedLayer k Mk κ hS).rows.row (Fin.natAdd _ u) ⟨_, hxb⟩ = ε u x := by
    rw [sheetLayer_row_natAdd, sheetRow_castAdd]
  -- the ceiling has the entry of the gate
  have hij : ε i = ε j := by
    have h1 := hceil
    rw [hrow i i, hrow i j hKG.le, crossHeight_self] at h1
    refine eq_of_le_agreementHeight (hε i) (hε j) (h1.trans ?_)
    exact min_le_left _ _
  set e := ε i
  have hex : gridPoint k 0 ≤ e x := by
    have := hout hxb
    rwa [hrowx, ← hij] at this
  have hexv : ¬ IsSelfVisible k (e x) := by
    have := hread _ hK hxb
    rwa [hrowx, ← hij] at this
  obtain ⟨hbcat, hbag, hbx⟩ := orbitCode_min_gridPoint_zero_mem (hε i)
  set b := orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) fun d ↦ min (e d) (gridPoint k 0))
  have hagr : gridPoint k 0 ≤ agreementHeight (S.fieldGrid k) e b :=
    le_agreementHeight (gridPoint_mem_grid (Nat.zero_le _)) fun d ↦ (hbag d).symm
  -- a cell with entry `b`, read by the gate above `⊥`
  obtain ⟨z, hzb, hzG⟩ : ∃ z, ε z = b ∧ gridPoint k 0 ≤ S.crossHeight k ε σ κ i z := by
    by_cases hc : σ i = true ∧ κ e = ⊥
    · -- a marked gate of cap `⊥`: the mark of `b`, by marked closure
      have hmk : e ∈ Mk := by
        obtain ⟨m, hm⟩ : ∃ m, Fin.natAdd (S.catalogue k).card m = i := by
          induction i using Fin.addCases with
          | left i' => exact absurd hc.1 (by simp [σ])
          | right m => exact ⟨m, rfl⟩
        -- the entry of the gate, at the marked cell `m`
        change S.markedEntry k Mk i ∈ Mk
        rw [← hm]
        rw [markedEntry_natAdd]
        exact markEntry_mem Mk m
      have hbMk : b ∈ Mk := hcl e hmk b hbcat (gridPoint k 0) (isSelfVisible_gridPoint k 0)
        (isShort_gridPoint k 0) (WithBot.bot_lt_coe _)
        (not_le.mpr (by rw [hc.2]; exact WithBot.bot_lt_coe _)) hbag
      obtain ⟨z, hz, hσz⟩ := exists_mark_eq (k := k) hbMk
      refine ⟨z, hz, ?_⟩
      rw [crossHeight_of_eq (hc.1.trans hσz.symm), show ε z = b from hz]
      exact hagr
    · -- otherwise: the leaf of `b`
      obtain ⟨z, hz, hσz⟩ := exists_leaf_eq (Mk := Mk) hbcat
      refine ⟨z, hz, ?_⟩
      by_cases hs : σ i = σ z
      · rw [crossHeight_of_eq hs, show ε z = b from hz]
        exact hagr
      · rw [crossHeight_of_ne hs, show ε z = b from hz]
        refine le_min hagr ?_
        -- the gate is marked, so its cap is not `⊥`, hence at least the least grid point
        have hmark : σ i = true := by
          have hs' : σ i ≠ false := fun h ↦ hs (h.trans hσz.symm)
          simpa using hs'
        have hne : κ e ≠ ⊥ := fun h ↦ hc ⟨hmark, h⟩
        rcases mem_grid.mp (hκ e) with h | ⟨c, -, hc'⟩
        · exact absurd h hne
        · rw [hc']
          exact gridPoint_le_gridPoint.mpr (Nat.zero_le _)
  -- `z` is not the gate: its value at `x` is self-visible, the gate's is not
  have hzne : Fin.natAdd S.card z ≠ Fin.natAdd S.card i := by
    intro h
    have hzi : z = i := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    apply hexv
    have := hbx x hex
    rwa [← hzb, hzi] at this
  have hzgi : (S.markedLayer k Mk κ hS).toCellScheme.gradedIndex (Fin.natAdd _ z) =
      (S.markedLayer k Mk κ hS).toCellScheme.gradedIndex (Fin.natAdd _ i) := by
    rw [appendFullCellsScheme_gradedIndex_natAdd, appendFullCellsScheme_gradedIndex_natAdd]
  -- so `z` is in `T`, and reads `x` at a self-visible value
  have hzT : Fin.natAdd S.card z ∈ T := by
    by_contra hzT
    have h0 := honly _ hzgi hzne hzT
    rw [hrow i z hzgi.le] at h0
    rw [h0] at hzG
    exact absurd hzG (not_le.mpr (WithBot.bot_lt_coe _))
  have := hread _ hzT hxb
  rw [hrowx, hzb] at this
  exact this (hbx x hex)

end Scheme

/-! ### Gated reading extensions -/

namespace StageType

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-- A **gated reading extension** of `T⁺` along `f` for `D` and the cap `b` of grade `N`: a legal
scheme `E` with the faces of a cap-reading extension, a **gate** `G` at `(univ, N)` whose row is
`⊥` at every other cell there outside the **readers** `S` (`CellScheme.Rows.ReadsOnly`) and reads
some reader (a **ceiling**) at least as itself, readers at `(univ, N)` that read every new cell of
`D` through the cap, and a **display**: a coface of `T⁺↓λ_ξ` on `E` not `⊥` at the gate. -/
structure IsGatedReadingExtension (Tp : StageType.{u} (blockStage (ξ + 1)) m)
    (f : Fin k ↪ Fin m) (D : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (b : Fin Tp.card)
    (E : Scheme.{u} (m + 1)) (G : Fin E.card) (S : Set (Fin E.card)) : Prop where
  /-- The scheme is legal. -/
  isLegal : E.IsLegal
  /-- The first points span a face. -/
  mem_faces_castSuccEmb : univ.map Fin.castSuccEmb ∈ E.toCellScheme.faces
  /-- The face along the first points is the scheme of `T⁺`. -/
  comap_castSuccEmb : E.comap Fin.castSuccEmb = Tp.toScheme
  /-- The root and the new point span a face. -/
  mem_faces_extendByLast : univ.map (extendByLast f) ∈ E.toCellScheme.faces
  /-- The face along the root and the new point is the scheme of `D`. -/
  comap_extendByLast : E.comap (extendByLast f) = D.toScheme
  /-- The gate is at `(univ, N)`. -/
  gradedIndex_gate : E.toCellScheme.gradedIndex G =
    ((univ : Finset (Fin (m + 1))), Tp.toCellScheme.grade b)
  /-- The gate reads only the readers at its graded index. -/
  readsOnly : E.rows.ReadsOnly G S
  /-- The gate reads a reader at least as itself. -/
  exists_ceiling : ∃ K ∈ S, ∃ hKG : E.toCellScheme.gradedIndex K = E.toCellScheme.gradedIndex G,
    E.rows.row G ⟨G, CellScheme.mem_below_gradedIndex _ G⟩ ≤ E.rows.row G ⟨K, hKG.le⟩
  /-- The readers are at `(univ, N)` and read every new cell of `D` through the cap. -/
  readers : ∀ u ∈ S, E.toCellScheme.gradedIndex u = E.toCellScheme.gradedIndex G ∧
    ∃ b' : Fin (E.comap Fin.castSuccEmb).card, (b' : ℕ) = b ∧
      ∀ (i : Fin (E.comap (extendByLast f)).card) (j : Fin D.card), (i : ℕ) = j →
        Fin.last k ∈ D.toCellScheme.scope j →
          Tp.ReadsThroughCap E b' u (E.cellMap (extendByLast f) i) (D.label j)
  /-- A coface of `T⁺↓λ_ξ` on `E`, not `⊥` at the gate. -/
  display : ∃ q ∈ (Tp.reduce (isSuccPrelimit_blockStage ξ)).cofaces, q.toScheme = E ∧
    ∀ i : Fin q.card, (i : ℕ) = G → q.label i ≠ ⊥

/-- **Recovery in a gated reading extension**: for a graded cap `b`, every stage type `Q'` at
`λ_{ξ+1}` on `E` with face `T⁺` and not `⊥` at the gate has, along `f` followed by the new point,
a face on the scheme of `D` that agrees with `D` off the formal top and lies above `γ` at the
formal top.  Availability against the cap reaches a reader
(`CellScheme.Rows.IsLawful.exists_mem_le_of_readsOnly`), which decodes the new cells
(`CellScheme.Rows.IsLawful.label_eq_of_reading` and its companions), as in
`StageType.IsStableRecoveryScheme.of_readsThroughCap`. -/
theorem IsGatedReadingExtension.recover {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {P : StageType.{u} (blockStage (ξ + 1)) k}
    (hP : restrictFace f Tp = some P) {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)}
    (hD : D ∈ P.cofaces) {γ : Ordinal.{u}} {b : Fin Tp.card} (hcap : IsGradedCap ξ Tp D γ b)
    {E : Scheme.{u} (m + 1)} {G : Fin E.card} {S : Set (Fin E.card)}
    (h : IsGatedReadingExtension Tp f D b E G S) (Q' : StageType.{u} (blockStage (ξ + 1)) (m + 1))
    (hQ'E : Q'.toScheme = E) (hQ'f : restrictFace Fin.castSuccEmb Q' = some Tp)
    (hG : ∀ i : Fin Q'.card, (i : ℕ) = G → Q'.label i ≠ ⊥) :
    ∃ Q, restrictFace (extendByLast f) Q' = some Q ∧ Q.toScheme = D.toScheme ∧
      ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
        (D.label j ≠ ⊤ → Q.label i = D.label j) ∧
          (D.label j = ⊤ → (γ : Label.{u}) < Q.label i) := by
  subst hQ'E
  obtain ⟨-, -, hcT', hf, hED, hGidx, honly, ⟨K, hKS, hKG, hceil⟩, hreaders, -⟩ := h
  obtain ⟨hb, hkN, hγ, -⟩ := hcap
  refine ⟨Q'.comap (extendByLast f) hf, restrictFace_of_mem _ _ hf, hED, fun i j hij ↦ ?_⟩
  -- the labels of `Q'` at the cells of `T⁺`
  obtain ⟨_, hcT⟩ := (restrictFace_eq_some_iff _ _).mp hQ'f
  have hlab {a : Fin (Q'.toScheme.comap Fin.castSuccEmb).card} {a₀ : Fin Tp.card}
      (h : (a : ℕ) = a₀) : Q'.label (Q'.cellMap Fin.castSuccEmb a) = Tp.label a₀ :=
    label_congr hcT h
  by_cases hj : Fin.last k ∈ D.toCellScheme.scope j
  swap
  · -- an old cell: the face along `f` followed by the new point and `D` have the face `P`
    have hQP : restrictFace Fin.castSuccEmb (Q'.comap (extendByLast f) hf) = some P := by
      rw [restrictFace_trans Q' _ _ (restrictFace_of_mem Q' _ hf),
        castSuccEmb_trans_extendByLast, ← restrictFace_trans Q' _ _ hQ'f, hP]
    have hvis : j ∈ D.visibleCells Fin.castSuccEmb := by
      rw [Scheme.mem_visibleCells]
      intro x hx
      induction x using Fin.lastCases with
      | last => exact absurd hx hj
      | cast x => exact ⟨x, rfl⟩
    have hl := label_eq_of_mem_visibleCells hED hQP hD.2 hij hvis
    refine ⟨fun _ ↦ hl, fun h ↦ ?_⟩
    rw [hl, h]
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  -- the cap, as a cell of the face along the first points
  have hcard : (Q'.toScheme.comap Fin.castSuccEmb).card = Tp.card := congrArg Scheme.card hcT'
  set c : Fin (Q'.toScheme.comap Fin.castSuccEmb).card := Fin.cast hcard.symm b
  have hgc : Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c) = Tp.toCellScheme.grade b :=
    Scheme.grade_congr hcT' rfl
  have hpb : ((blockStage ξ + Tp.toCellScheme.grade b : Ordinal.{u}) : Label.{u}) ≤
      Q'.label (Q'.cellMap Fin.castSuccEmb c) := hb.trans_eq (hlab rfl).symm
  -- availability against the cap reaches a reader
  have hGne : Q'.label G ≠ ⊥ := hG G rfl
  have hCG : Q'.toCellScheme.scope (Q'.cellMap Fin.castSuccEmb c) ⊆ Q'.toCellScheme.scope G := by
    rw [show Q'.toCellScheme.scope G = univ from congrArg Prod.fst hGidx]
    exact subset_univ _
  have hgr : Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c) = Q'.toCellScheme.grade G := by
    rw [hgc, show Q'.toCellScheme.grade G = _ from congrArg Prod.snd hGidx]
  obtain ⟨u, hu, hug, hbu⟩ :=
    Q'.isLawful.exists_mem_le_of_readsOnly honly hKS hKG hceil hGne hCG hgr
  obtain ⟨-, b', hb'b, hread⟩ := hreaders u hu
  obtain rfl : b' = c := Fin.ext hb'b
  have huidx : Q'.toCellScheme.gradedIndex u =
      ((univ : Finset (Fin (m + 1))), Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c)) := by
    rw [hug, hGidx, hgc]
  have hwf := Q'.isWellFormed.comap (extendByLast f) hf
  have heb : Q'.toCellScheme.grade (Q'.cellMap (extendByLast f) i) ≤
      Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c) := by
    have h1 := (hwf.isWellFormed.grade_le_card i).trans
      ((card_le_univ _).trans_eq (Fintype.card_fin (k + 1)))
    -- the grade of a cell of the face is the grade of its image
    change (Q'.toScheme.comap (extendByLast f)).toCellScheme.grade i ≤ _
    rw [hgc]
    omega
  have he' : Q'.cellMap (extendByLast f) i ∈
      Q'.toCellScheme.below (Q'.toCellScheme.gradedIndex u) := by
    rw [CellScheme.mem_below, huidx]
    exact ⟨subset_univ _, heb⟩
  have hc : Q'.cellMap Fin.castSuccEmb c ∈
      Q'.toCellScheme.below (Q'.toCellScheme.gradedIndex u) := by
    rw [CellScheme.mem_below, huidx]
    exact ⟨subset_univ _, le_rfl⟩
  have hgu : Q'.toCellScheme.grade u = Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c) :=
    congrArg Prod.snd huidx
  have hpc : ((blockStage ξ + Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c) :
      Ordinal.{u}) : Label.{u}) ≤ Q'.label (Q'.cellMap Fin.castSuccEmb c) := by
    rw [hgc]
    exact hpb
  have hpu : Q'.label u ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) (hpc.trans hbu)
  obtain ⟨hbot, htop, hord⟩ := hread i j hij hj he' hc
  -- the label of the face at `i` is the label of `Q'` at the new cell
  change (D.label j ≠ ⊤ → Q'.label (Q'.cellMap (extendByLast f) i) = D.label j) ∧
    (D.label j = ⊤ → (γ : Label.{u}) < Q'.label (Q'.cellMap (extendByLast f) i))
  rcases atStage_iff.mp (D.atStage j) with h | ⟨o, ho, h⟩ | h
  · -- `D` is `⊥` at `j`: the row reads the new cell as `⊥`
    refine ⟨fun _ ↦ ?_, fun h' ↦ absurd (h.symm.trans h') bot_ne_top⟩
    rw [h]
    exact CellScheme.Rows.IsLawful.label_eq_bot_of_reading Q'.isLawful he' (hbot h) hpu
  · -- `D` is an ordinal `μ + n` at `j`: the decoder through a reference cell
    obtain ⟨μ, n, hμ, rfl, hμξ⟩ : ∃ (μ : Ordinal.{u}) (n : ℕ), Order.IsSuccPrelimit μ ∧
        o = μ + n ∧ (μ < blockStage ξ ∨ μ = blockStage ξ) := by
      rcases lt_or_ge o (blockStage ξ) with hlt | hge
      · obtain ⟨n, hn⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0
          (Ordinal.mul_div_le o ω) (Ordinal.lt_mul_div_add o Ordinal.omega0_ne_zero)
        exact ⟨ω * (o / ω), n, Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _),
          hn, Or.inl ((Ordinal.mul_div_le o ω).trans_lt hlt)⟩
      · rw [blockStage_add_one] at ho
        obtain ⟨n, hn⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0 hge ho
        exact ⟨blockStage ξ, n, isSuccPrelimit_blockStage ξ, hn, Or.inr rfl⟩
    obtain ⟨hnN, a, a₀, i', c', haa₀, ha₀, hiN, ha, hra, hre⟩ := hord μ n hμ h.symm
    -- every `μ + x` with `x` below the grade of the cap lies below the cap
    have hlt (x : ℕ) (hx : x < Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c)) :
        ((μ + x : Ordinal.{u}) : Label.{u}) < Q'.label (Q'.cellMap Fin.castSuccEmb c) := by
      refine lt_of_lt_of_le ?_ hpc
      have : μ + x < blockStage ξ + Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c) := by
        rcases hμξ with hμξ | rfl
        · exact ((isSuccPrelimit_blockStage ξ).add_natCast_lt hμξ x).trans_le
            le_self_add
        · exact add_lt_add_right (Nat.cast_lt.mpr hx) _
      exact_mod_cast this
    refine ⟨fun _ ↦ ?_, fun h' ↦ absurd (h.trans h') (WithBot.coe_lt_coe.mpr
      (WithTop.coe_lt_top _)).ne⟩
    rw [← h]
    exact CellScheme.Rows.IsLawful.label_eq_of_reading Q'.isLawful ha hc he' hμ
      (ha.2.trans hgu.le) hiN hnN.le heb hra hre ((hlab haa₀).trans ha₀) hbu (hlt i' hiN)
      (hlt n hnN)
  · -- `D` is the formal top at `j`: the row reads the new cell as the cap
    refine ⟨fun h' ↦ absurd h h', fun _ ↦ ?_⟩
    have hγ' : (γ : Label.{u}) <
        ((blockStage ξ + Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb c) : Ordinal.{u}) :
          Label.{u}) := by
      rw [hgc]
      exact_mod_cast hγ
    exact hγ'.trans_le (hpc.trans (CellScheme.Rows.IsLawful.le_label_of_reading Q'.isLawful hc
      he' heb (htop h) hbu))

end StageType

/-! ### Natural-strip readings keep the labels in one block -/

namespace CellScheme.Rows.IsLawful

open Ordinal

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows}

/-- **Natural-strip readings keep the labels in one block.**  In a lawful section `p`, let the
row of a cell `s` read two cells `a` and `e` in the natural strip, at naturals `i` and `o`, with
the grades of `a` and `e` at most that of a cell `b` with `p b ≤ p s`, `i < grade b` and
`o ≤ grade b`.  If `p a = μ + i` and `p e = μ' + o'` lie in two different `ω`-blocks (`μ < μ'`,
both zero or a limit) with `p e` strictly below `p b`, the section is impossible: the decoder
(`CellScheme.Rows.IsLawful.label_eq_of_reading` with block `0`) puts `p e` in the block of `μ`.
The hypothesis `p e < p b` (both labels below the cap's label) is needed: when the label of `b`
is at most the labels read, nothing is forced. -/
theorem not_natural_strip_of_lt_block {p : ι → Label.{u}} (h : R.IsLawful p) {s a b e : ι}
    (ha : a ∈ D.below (D.gradedIndex s)) (hb : b ∈ D.below (D.gradedIndex s))
    (he : e ∈ D.below (D.gradedIndex s)) {μ μ' : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ)
    (hμ' : Order.IsSuccPrelimit μ') (hμμ' : μ < μ') {i o o' : ℕ} (hab : D.grade a ≤ D.grade b)
    (hi : i < D.grade b) (ho : o ≤ D.grade b) (heb : D.grade e ≤ D.grade b)
    (hra : R.row s ⟨a, ha⟩ = ((i : Ordinal.{u}) : Label.{u}))
    (hre : R.row s ⟨e, he⟩ = ((o : Ordinal.{u}) : Label.{u}))
    (hpa : p a = ((μ + i : Ordinal.{u}) : Label.{u}))
    (hpe : p e = ((μ' + o' : Ordinal.{u}) : Label.{u})) (hbs : p b ≤ p s) (heb' : p e < p b) :
    False := by
  have hlt (n : ℕ) : ((μ + n : Ordinal.{u}) : Label.{u}) < p b := by
    refine lt_of_lt_of_le ?_ (hpe ▸ heb').le
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
      ((hμ'.add_natCast_lt hμμ' n).trans_le (le_self_add)))
  have key := h.label_eq_of_reading ha hb he hμ (c := 0) hab hi ho heb
    (by rw [mul_zero, zero_add]; exact hra) (by rw [mul_zero, zero_add]; exact hre) hpa hbs
    (hlt i) (hlt o)
  rw [hpe] at key
  have key' : μ' + o' = μ + o := WithTop.coe_injective (WithBot.coe_injective key)
  exact lt_irrefl _ ((hμ'.add_natCast_lt hμμ' o).trans_le (le_self_add.trans_eq key'))

end CellScheme.Rows.IsLawful

/-! ### Two blocks read in the natural strip keep a reader low -/

namespace StageType

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-- A label `ω · c + n` below `ω` has `c = 0`. -/
private theorem eq_zero_of_omega0_mul_add_lt {c : Ordinal.{u}} {n : ℕ}
    (h : ((ω * c + n : Ordinal.{u}) : Label.{u}) < ((ω : Ordinal.{u}) : Label.{u})) : c = 0 := by
  have h' : ω * c + n < ω := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h)
  by_contra hc
  exact absurd ((Ordinal.le_mul_left ω (pos_iff_ne_zero.mpr hc)).trans le_self_add)
    (not_le.mpr h')

/-- **Two blocks read in the natural strip keep a reader low.**  In a gated reading extension,
let a reader `u` read two new cells of `D`, labelled `μ₁ + n₁` and `μ₂ + n₂` with `μ₁ < μ₂` (both
zero or a limit), at values below `ω` (the natural strip).  Then every stage type `Q` on the scheme
with face `T⁺` labels `u` below `μ₂ + N`, `N` the grade of the cap.  The references of the two
cells are labelled `μ₁ + i₁` and `μ₂ + i₂` in `T⁺` and read by `u` at `i₁` and `i₂`
(`StageType.ReadsThroughCap`, with block `0`); a label of `u` above `μ₂ + i₂` would put both in
one block (`CellScheme.Rows.IsLawful.not_natural_strip_of_lt_block`, the cap there being `u`). -/
theorem IsGatedReadingExtension.label_lt_of_lt_omega0 {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {b : Fin Tp.card}
    {E : Scheme.{u} (m + 1)} {G : Fin E.card} {S : Set (Fin E.card)}
    (h : IsGatedReadingExtension Tp f D b E G S) {u : Fin E.card} (hu : u ∈ S)
    {j₁ j₂ : Fin D.card} (hj₁ : Fin.last k ∈ D.toCellScheme.scope j₁)
    (hj₂ : Fin.last k ∈ D.toCellScheme.scope j₂) {μ₁ μ₂ : Ordinal.{u}}
    (hμ₁ : Order.IsSuccPrelimit μ₁) (hμ₂ : Order.IsSuccPrelimit μ₂) (hμ : μ₁ < μ₂) {n₁ n₂ : ℕ}
    (hD₁ : D.label j₁ = ((μ₁ + n₁ : Ordinal.{u}) : Label.{u}))
    (hD₂ : D.label j₂ = ((μ₂ + n₂ : Ordinal.{u}) : Label.{u}))
    {i₁ i₂ : Fin (E.comap (extendByLast f)).card} (hij₁ : (i₁ : ℕ) = j₁) (hij₂ : (i₂ : ℕ) = j₂)
    (he₁ : E.cellMap (extendByLast f) i₁ ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u))
    (he₂ : E.cellMap (extendByLast f) i₂ ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u))
    (hs₁ : E.rows.row u ⟨_, he₁⟩ < ((ω : Ordinal.{u}) : Label.{u}))
    (hs₂ : E.rows.row u ⟨_, he₂⟩ < ((ω : Ordinal.{u}) : Label.{u}))
    (Q : StageType.{u} (blockStage (ξ + 1)) (m + 1)) (hQE : Q.toScheme = E)
    (hQf : restrictFace Fin.castSuccEmb Q = some Tp) (v : Fin Q.card) (hv : (v : ℕ) = u) :
    Q.label v < ((μ₂ + Tp.toCellScheme.grade b : Ordinal.{u}) : Label.{u}) := by
  subst hQE
  obtain rfl : v = u := Fin.ext hv
  obtain ⟨-, -, hcT', -, -, hGidx, -, -, hreaders, -⟩ := h
  obtain ⟨_, hcT⟩ := (restrictFace_eq_some_iff _ _).mp hQf
  obtain ⟨hug, b', hb'b, hread⟩ := hreaders v hu
  have hgc : Q.toCellScheme.grade (Q.cellMap Fin.castSuccEmb b') = Tp.toCellScheme.grade b :=
    Scheme.grade_congr hcT' hb'b
  have hvidx : Q.toCellScheme.gradedIndex v =
      ((univ : Finset (Fin (m + 1))), Tp.toCellScheme.grade b) := hug.trans hGidx
  have hgv : Q.toCellScheme.grade v = Tp.toCellScheme.grade b := congrArg Prod.snd hvidx
  have hb : Q.cellMap Fin.castSuccEmb b' ∈
      Q.toCellScheme.below (Q.toCellScheme.gradedIndex v) := by
    rw [CellScheme.mem_below, hvidx]
    exact ⟨subset_univ _, hgc.le⟩
  -- the references of the two new cells, read at block `0`
  obtain ⟨-, -, hord₁⟩ := hread i₁ j₁ hij₁ hj₁ he₁ hb
  obtain ⟨-, a₁, a₁₀, x₁, c₁, haa₁, ha₁₀, hx₁, ha₁, hra₁, hre₁⟩ := hord₁ μ₁ n₁ hμ₁ hD₁
  obtain ⟨-, -, hord₂⟩ := hread i₂ j₂ hij₂ hj₂ he₂ hb
  obtain ⟨-, a₂, a₂₀, x₂, c₂, haa₂, ha₂₀, hx₂, ha₂, hra₂, hre₂⟩ := hord₂ μ₂ n₂ hμ₂ hD₂
  have hc₁ : c₁ = 0 := eq_zero_of_omega0_mul_add_lt (hre₁ ▸ hs₁)
  have hc₂ : c₂ = 0 := eq_zero_of_omega0_mul_add_lt (hre₂ ▸ hs₂)
  subst hc₁ hc₂
  rw [hgc] at hx₁ hx₂
  by_contra hlt
  rw [not_lt] at hlt
  have hpe : Q.label (Q.cellMap Fin.castSuccEmb a₂) = ((μ₂ + x₂ : Ordinal.{u}) : Label.{u}) :=
    (label_congr hcT haa₂).trans ha₂₀
  have hlow : Q.label (Q.cellMap Fin.castSuccEmb a₂) < Q.label v := by
    refine lt_of_lt_of_le ?_ hlt
    rw [hpe]
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
      ((add_lt_add_iff_left μ₂).mpr (Nat.cast_lt.mpr hx₂)))
  exact CellScheme.Rows.IsLawful.not_natural_strip_of_lt_block Q.isLawful ha₁
    (CellScheme.mem_below_gradedIndex _ v) ha₂ hμ₁ hμ₂ hμ ha₁.2 (hx₁.trans_eq hgv.symm)
    (hx₂.trans_eq hgv.symm).le ha₂.2 (by rw [hra₁, mul_zero, zero_add])
    (by rw [hra₂, mul_zero, zero_add]) ((label_congr hcT haa₁).trans ha₁₀) hpe le_rfl hlow

/-- **The gate lies below each ceiling** in every stage type on a scheme `E`: a cell `K` of the
graded index of `G` that the row of `G` reads at least as `G` itself is labelled at least as `G`
(`CellScheme.Rows.IsLawful.le_of_row_self_le`, for a scheme given up to equality). -/
theorem label_le_of_ceiling {E : Scheme.{u} (m + 1)} {G K : Fin E.card}
    (hKG : E.toCellScheme.gradedIndex K = E.toCellScheme.gradedIndex G)
    (hceil : E.rows.row G ⟨G, CellScheme.mem_below_gradedIndex _ G⟩ ≤ E.rows.row G ⟨K, hKG.le⟩)
    (Q : StageType.{u} (blockStage (ξ + 1)) (m + 1)) (hQE : Q.toScheme = E) (v w : Fin Q.card)
    (hv : (v : ℕ) = K) (hw : (w : ℕ) = G) : Q.label w ≤ Q.label v := by
  subst hQE
  obtain rfl : v = K := Fin.ext hv
  obtain rfl : w = G := Fin.ext hw
  exact Q.isLawful.le_of_row_self_le hKG hceil

end StageType

/-! ### The leaf-and-marked completion: only the natural strip -/

namespace TowerProfile

variable {ξ : Ordinal.{u}} {I : Seed.{u} (blockStage (ξ + 1)) 3} (D : MarkedSpec I)

-- The scheme of the coatom extension with apex built from the leaf-and-marked completion (the
-- check of unbound identifiers is off: `I`, `D` and `ξ` are the section variables).
set_option quotPrecheck false in
local notation "𝔼" =>
  ((markedCompletion I D).completion (isSuccLimit_blockStage (ξ + 1)).isSuccPrelimit).toScheme

/-- **In the leaf-and-marked completion, a gated ceiling reads in the natural strip.**  Let the
scheme `𝔼` of the coatom extension with apex built from the leaf-and-marked completion of a seed
(`CompletionBelowFullGrade.completion` of `TowerProfile.markedCompletion I D`) carry a gated
reading extension of the first coatom type along `f.trans Fin.castSuccEmb` for `Dn` and a cap of
grade `4`, with gate `G` and readers `S`.  Then every ceiling `K` of `G` in `S` reads every new
cell of `Dn` with a label `μ + n` (`μ` a limit or zero) at a value below the least grid point at
`4`.  Otherwise `Scheme.markedLayer_gate_false` applies on the marked top: the readers read that
cell at values `ω · c + n` with `n < 4`, not self-visible at `4`. -/
theorem lt_of_isGatedReadingExtension_markedCompletion {k : ℕ} (f : Fin k ↪ Fin 3)
    (Dn : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (b : Fin I.left.card)
    (hb4 : I.left.toCellScheme.grade b = 4) {G : Fin (𝔼).card} {S : Set (Fin (𝔼).card)}
    (h : StageType.IsGatedReadingExtension I.left (f.trans Fin.castSuccEmb) Dn b 𝔼 G S)
    {K : Fin (𝔼).card} (hKS : K ∈ S)
    (hKG : (𝔼).toCellScheme.gradedIndex K = (𝔼).toCellScheme.gradedIndex G)
    (hceil : (𝔼).rows.row G ⟨G, CellScheme.mem_below_gradedIndex _ G⟩ ≤
      (𝔼).rows.row G ⟨K, hKG.le⟩)
    {j : Fin Dn.card} (hj : Fin.last k ∈ Dn.toCellScheme.scope j) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccPrelimit μ) {n : ℕ} (hD : Dn.label j = ((μ + n : Ordinal.{u}) : Label.{u}))
    (i : Fin ((𝔼).comap (extendByLast (f.trans Fin.castSuccEmb))).card) (hij : (i : ℕ) = j)
    (he : (𝔼).cellMap (extendByLast (f.trans Fin.castSuccEmb)) i ∈
      (𝔼).toCellScheme.below ((𝔼).toCellScheme.gradedIndex K)) :
    (𝔼).rows.row K ⟨_, he⟩ < gridPoint 4 0 := by
  obtain ⟨-, -, hT, -, -, hGidx, honly, -, hreaders, -⟩ := h
  by_contra hge
  rw [not_lt] at hge
  have hlegal := (markedCompletion I D).isLegalBelowFullGrade
  -- the cells of `𝔼` at `(univ, 4)` are cells of the marked top
  have hold (z : Fin (𝔼).card) (hz : (𝔼).toCellScheme.gradedIndex z =
      ((univ : Finset (Fin 5)), 4)) : ∃ z₀ : Fin (markedTop I D).card, Fin.castSucc z₀ = z := by
    have hne : z ≠ Fin.last _ := by
      intro hl
      have h5 : (𝔼).toCellScheme.gradedIndex (Fin.last _) = ((univ : Finset (Fin 5)), 5) :=
        Scheme.appendFullCellScheme_gradedIndex_last _ _
      rw [← hl, hz] at h5
      exact absurd (congrArg Prod.snd h5) (by decide)
    exact ⟨z.castPred hne, Fin.castSucc_castPred z hne⟩
  have hgi (z₀ : Fin (markedTop I D).card) : (𝔼).toCellScheme.gradedIndex (Fin.castSucc z₀) =
      (markedTop I D).toCellScheme.gradedIndex z₀ :=
    Scheme.appendFullCellScheme_gradedIndex_castSucc _ _ z₀
  have hrowE (s t : Fin (markedTop I D).card)
      (ht : t ∈ (markedTop I D).toCellScheme.below ((markedTop I D).toCellScheme.gradedIndex s))
      (ht' : Fin.castSucc t ∈
        (𝔼).toCellScheme.below ((𝔼).toCellScheme.gradedIndex (Fin.castSucc s))) :
      (𝔼).rows.row (Fin.castSucc s) ⟨_, ht'⟩ = (markedTop I D).rows.row s ⟨t, ht⟩ :=
    Scheme.appendFullCell_row_castSucc_castSucc (S := markedTop I D) (j := 5)
      (h := hlegal.not_le) s t ht ht'
  have hG4 : (𝔼).toCellScheme.gradedIndex G = ((univ : Finset (Fin 5)), 4) := by
    rw [hGidx, hb4]
  obtain ⟨G₀, rfl⟩ := hold G hG4
  obtain ⟨K₀, rfl⟩ := hold _ (hKG.trans hG4)
  have hG₀ : (markedTop I D).toCellScheme.gradedIndex G₀ = ((univ : Finset (Fin 5)), 4) :=
    (hgi G₀).symm.trans hG4
  have hK₀G₀ : (markedTop I D).toCellScheme.gradedIndex K₀ =
      (markedTop I D).toCellScheme.gradedIndex G₀ := by
    rw [← hgi, ← hgi]
    exact hKG
  -- the new cell is an old cell of the amalgam
  have hk3 : k ≤ 3 := by simpa using Fintype.card_le_of_embedding f
  have hscope : (𝔼).toCellScheme.scope
      ((𝔼).cellMap (extendByLast (f.trans Fin.castSuccEmb)) i) ≠ univ := by
    intro hu'
    have hsub := (𝔼).cellMap_mem (extendByLast (f.trans Fin.castSuccEmb)) i
    rw [Scheme.visibleCells, Finset.mem_filter, hu'] at hsub
    have hc := card_le_card hsub.2
    rw [card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    omega
  obtain ⟨z, hz⟩ : ∃ z : Fin (markedTop I D).card,
      Fin.castSucc z = (𝔼).cellMap (extendByLast (f.trans Fin.castSuccEmb)) i := by
    have hne : (𝔼).cellMap (extendByLast (f.trans Fin.castSuccEmb)) i ≠ Fin.last _ := by
      intro hl
      apply hscope
      rw [hl]
      exact Scheme.appendFullCellScheme_scope_last _ _
    exact ⟨_, Fin.castSucc_castPred _ hne⟩
  have hzs : (markedTop I D).toCellScheme.scope z ≠ univ := by
    rw [← Scheme.appendFullCellScheme_scope_castSucc (markedTop I D) 5 z, hz]
    exact hscope
  obtain ⟨d, rfl⟩ := mem_range_markedEmbed D z hzs
  have hxk : (scheme I).toCellScheme.grade (embed3 I d) ≤ 4 := by
    have h1 := (isLowerEmbedding_embed3 (I := I)).grade_eq d
    have h2 := I.grade_lt d
    omega
  -- membership below a cell at `(univ, 4)`
  have hbelow (s : Fin (markedTop I D).card)
      (hs : (markedTop I D).toCellScheme.gradedIndex s = ((univ : Finset (Fin 5)), 4)) :
      markedEmbed I D d ∈
        (markedTop I D).toCellScheme.below ((markedTop I D).toCellScheme.gradedIndex s) := by
    rw [hs]
    exact Scheme.castAdd_mem_below_sheetLayer (hS := not_univ_four_le) hxk
  have hbelowE (s : Fin (markedTop I D).card)
      (hs : (markedTop I D).toCellScheme.gradedIndex s = ((univ : Finset (Fin 5)), 4)) :
      Fin.castSucc (markedEmbed I D d) ∈
        (𝔼).toCellScheme.below ((𝔼).toCellScheme.gradedIndex (Fin.castSucc s)) := by
    exact (hgi _).trans_le ((hbelow s hs).trans_eq (hgi s).symm)
  refine Scheme.markedLayer_gate_false (S := scheme I) (k := 4) (hS := not_univ_four_le)
    D.marks_subset D.cap_mem D.closed
    (G := G₀) (K := K₀) hG₀ (T := {u₀ | Fin.castSucc u₀ ∈ S}) ?_ hKS hK₀G₀ ?_ hxk ?_ ?_
  · -- the gate reads only the readers
    intro t₀ ht₀ htne htT
    have hE0 := honly (Fin.castSucc t₀) ((hgi t₀).trans (ht₀.trans (hgi G₀).symm))
      (fun h' ↦ htne (Fin.castSucc_injective _ h')) htT
    exact (hrowE G₀ t₀ ht₀.le _).symm.trans hE0
  · -- the ceiling, on the marked top
    rw [← hrowE G₀ G₀ (CellScheme.mem_below_gradedIndex _ G₀)
      (CellScheme.mem_below_gradedIndex _ _), ← hrowE G₀ K₀ hK₀G₀.le]
    exact hceil
  · -- the readers read the new cell at a value that is not self-visible at `4`
    intro u₀ hu₀ hx
    have hu₀4 : (markedTop I D).toCellScheme.gradedIndex u₀ = ((univ : Finset (Fin 5)), 4) := by
      exact (hgi u₀).symm.trans ((hreaders _ hu₀).1.trans hG4)
    obtain ⟨-, b', hb'b, hread⟩ := hreaders _ hu₀
    have hgb : (𝔼).toCellScheme.grade ((𝔼).cellMap Fin.castSuccEmb b') = 4 :=
      (Scheme.grade_congr hT hb'b).trans hb4
    have hb : (𝔼).cellMap Fin.castSuccEmb b' ∈
        (𝔼).toCellScheme.below ((𝔼).toCellScheme.gradedIndex (Fin.castSucc u₀)) := by
      -- membership below is the order on graded indices
      change _ ≤ (𝔼).toCellScheme.gradedIndex (Fin.castSucc u₀)
      rw [(hgi u₀).trans hu₀4]
      exact ⟨subset_univ _, hgb.le⟩
    obtain ⟨-, -, hord⟩ := hread i j hij hj (hz ▸ hbelowE u₀ hu₀4) hb
    obtain ⟨hnN, _, _, _, c, _, _, _, _, _, hre⟩ := hord μ n hμ hD
    have hc : Order.IsSuccPrelimit (ω * c) :=
      Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _)
    have hval : (markedTop I D).rows.row u₀ ⟨_, hx⟩ =
        ((ω * c + n : Ordinal.{u}) : Label.{u}) := by
      rw [← hrowE u₀ _ hx (hbelowE u₀ hu₀4)]
      exact ((𝔼).rows.row_congr rfl hz).trans hre
    rw [hval]
    exact not_isSelfVisible_coe_add_natCast hc (by rw [hgb] at hnN; exact hnN)
  · -- the ceiling reads the new cell at least at `4`
    intro hx
    have hK₀4 : (markedTop I D).toCellScheme.gradedIndex K₀ = ((univ : Finset (Fin 5)), 4) :=
      hK₀G₀.trans hG₀
    rw [← hrowE K₀ _ hx (hbelowE K₀ hK₀4)]
    exact hge.trans_eq ((𝔼).rows.row_congr rfl hz.symm)

/-- **In the leaf-and-marked completion, two blocks keep the gate low.**  In the setting of
`TowerProfile.lt_of_isGatedReadingExtension_markedCompletion`, let `Dn` have two new cells
labelled `μ₁ + n₁` and `μ₂ + n₂` with `μ₁ < μ₂` (both zero or a limit).  Then every stage type
`Q` on `𝔼` with face `T⁺` labels the gate at most a ceiling `K`, and `K` below `μ₂ + 4`.  The
ceiling reads both new cells in the natural strip
(`TowerProfile.lt_of_isGatedReadingExtension_markedCompletion`), so
`StageType.IsGatedReadingExtension.label_lt_of_lt_omega0` applies at `K`.  Consequently (not
stated separately) when `μ₂ < λ_ξ`, the reader that availability reaches from a graded cap
(labelled at least `λ_ξ + 4 > μ₂ + 4`) is not a ceiling, and by the same theorem it reads one of
the two new cells outside the natural strip, where the wall `Scheme.markedLayer_gate_false` does
not apply. -/
theorem label_lt_of_isGatedReadingExtension_markedCompletion {k : ℕ} (f : Fin k ↪ Fin 3)
    (Dn : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (b : Fin I.left.card)
    (hb4 : I.left.toCellScheme.grade b = 4) {G : Fin (𝔼).card} {S : Set (Fin (𝔼).card)}
    (h : StageType.IsGatedReadingExtension I.left (f.trans Fin.castSuccEmb) Dn b 𝔼 G S)
    {K : Fin (𝔼).card} (hKS : K ∈ S)
    (hKG : (𝔼).toCellScheme.gradedIndex K = (𝔼).toCellScheme.gradedIndex G)
    (hceil : (𝔼).rows.row G ⟨G, CellScheme.mem_below_gradedIndex _ G⟩ ≤
      (𝔼).rows.row G ⟨K, hKG.le⟩)
    {j₁ j₂ : Fin Dn.card} (hj₁ : Fin.last k ∈ Dn.toCellScheme.scope j₁)
    (hj₂ : Fin.last k ∈ Dn.toCellScheme.scope j₂) {μ₁ μ₂ : Ordinal.{u}}
    (hμ₁ : Order.IsSuccPrelimit μ₁) (hμ₂ : Order.IsSuccPrelimit μ₂) (hμ : μ₁ < μ₂) {n₁ n₂ : ℕ}
    (hD₁ : Dn.label j₁ = ((μ₁ + n₁ : Ordinal.{u}) : Label.{u}))
    (hD₂ : Dn.label j₂ = ((μ₂ + n₂ : Ordinal.{u}) : Label.{u}))
    (Q : StageType.{u} (blockStage (ξ + 1)) 5) (hQE : Q.toScheme = 𝔼)
    (hQf : StageType.restrictFace Fin.castSuccEmb Q = some I.left) (v w : Fin Q.card)
    (hv : (v : ℕ) = K) (hw : (w : ℕ) = G) :
    Q.label w ≤ Q.label v ∧ Q.label v < ((μ₂ + 4 : Ordinal.{u}) : Label.{u}) := by
  refine ⟨StageType.label_le_of_ceiling hKG hceil Q hQE v w hv hw, ?_⟩
  have hK4 : (𝔼).toCellScheme.gradedIndex K = ((univ : Finset (Fin 5)), 4) := by
    rw [hKG, h.gradedIndex_gate, hb4]
  have hk3 : k ≤ 3 := by simpa using Fintype.card_le_of_embedding f
  have hf := h.mem_faces_extendByLast
  have hwf := h.isLegal.isWellFormed.comap (extendByLast (f.trans Fin.castSuccEmb)) hf
  -- every new cell lies below the ceiling
  have hbelow (i : Fin ((𝔼).comap (extendByLast (f.trans Fin.castSuccEmb))).card) :
      (𝔼).cellMap (extendByLast (f.trans Fin.castSuccEmb)) i ∈
        (𝔼).toCellScheme.below ((𝔼).toCellScheme.gradedIndex K) := by
    have h1 := (hwf.isWellFormed.grade_le_card i).trans
      ((card_le_univ _).trans_eq (Fintype.card_fin (k + 1)))
    -- membership below is the order on graded indices
    change _ ≤ (𝔼).toCellScheme.gradedIndex K
    rw [hK4]
    refine ⟨subset_univ _, ?_⟩
    -- the grade of a cell of the face is the grade of its image
    change ((𝔼).comap (extendByLast (f.trans Fin.castSuccEmb))).toCellScheme.grade i ≤ 4
    omega
  have hcard : ((𝔼).comap (extendByLast (f.trans Fin.castSuccEmb))).card = Dn.card :=
    congrArg Scheme.card h.comap_extendByLast
  have h4 : gridPoint.{u} 4 0 < ((ω : Ordinal.{u}) : Label.{u}) := by
    rw [gridPoint, Nat.cast_zero, mul_zero, zero_add]
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (Ordinal.natCast_lt_omega0 4))
  have hs (j : Fin Dn.card) (hj : Fin.last k ∈ Dn.toCellScheme.scope j) {μ : Ordinal.{u}}
      (hμ : Order.IsSuccPrelimit μ) {n : ℕ}
      (hD : Dn.label j = ((μ + n : Ordinal.{u}) : Label.{u})) :
      (𝔼).rows.row K ⟨_, hbelow (Fin.cast hcard.symm j)⟩ < ((ω : Ordinal.{u}) : Label.{u}) :=
    (lt_of_isGatedReadingExtension_markedCompletion D f Dn b hb4 h hKS hKG hceil hj hμ hD
      (Fin.cast hcard.symm j) rfl (hbelow _)).trans h4
  have key := h.label_lt_of_lt_omega0 hKS hj₁ hj₂ hμ₁ hμ₂ hμ hD₁ hD₂ (i₁ := Fin.cast hcard.symm j₁)
    (i₂ := Fin.cast hcard.symm j₂) rfl rfl (hbelow _) (hbelow _) (hs j₁ hj₁ hμ₁ hD₁)
    (hs j₂ hj₂ hμ₂ hD₂) Q hQE hQf v hv
  rwa [hb4] at key

end TowerProfile

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryDoubledGate
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapDoubledCompletion
-- import VaughtConjecture.Continuation.StableRecoveryGatedReading
-- import VaughtConjecture.Extension.GatedExtensionCounterexample
-- import VaughtConjecture.Realization.Families

/-!
# The doubled coface as a gated reading extension

Roadmap, Layer 4, output 3 of higher-stage reconstruction, Layer 3, 3.3 (the private cap and the
decoder of (R4)); the doubled completion of
`VaughtConjecture.Continuation.SourceGapDoubledCompletion` and the gated reading extensions of
`VaughtConjecture.Continuation.StableRecoveryGatedReading`.

Let `T⁺` be a legal stage type on two points with face `p` along `Fin.castSuccEmb`.  The seed of
`T⁺` with itself has equal coatom types, and its doubled completion with the labels of `T⁺` and
the apex added is **the doubled coface** `Seed.doubledApex`: a legal one-point coface of `T⁺` whose
face along `extendByLast Fin.castSuccEmb` is `T⁺` again.  So it is a candidate gated reading
extension (`StageType.IsGatedReadingExtension`) for the input `T⁺`, `f = Fin.castSuccEmb`, and the
donor `D = T⁺` (the self-donor).

**Copies.**  The cell of the doubled coface at a position `k` of either face is the copy of the
cell of `T⁺` at that position (`Seed.cellMap_doubledApex_left`,
`Seed.cellMap_doubledApex_right`), and a cell of full scope reads every cell as the cell of `T⁺`
under it reads the cell under that one (`Seed.rowAt_doubledApex_castSucc`).

**Rigidity** (`Seed.label_doubledApex_eq`).  Every stage type on the scheme of the doubled coface
with face `T⁺` along the first coatom labels every cell other than the apex as `T⁺` labels the cell
under it: a labelling lawful below the full pair is symmetric (the exclusion of the mixed
labelling).  So the gate is labelled alike in every such stage type.

**The reading transfers to `T⁺` itself** (`StageType.ReadsOwnCellThroughCap`).  A cell `c` of
`T⁺` reads a cell `j` of `T⁺` through the cap `b` when its row is `⊥` at `j` if `j` is labelled
`⊥`, reads `j` as `b` if `j` is labelled `⊤`, and reads `j` at `ω · c' + n` if `j` is labelled
`μ + n` (with `n` below the grade of `b`).  The copy of full scope over `c` reads the copy of `j`
along the second coatom through the copy of `b` along the first exactly when `c` reads `j` through
`b` in `T⁺` (the reference cell is the copy of `j` along the first coatom).

* `Seed.isGatedReadingExtension_doubledApex`: a gate, readers and a ceiling at `(univ, 2)` in
  `T⁺` whose readers read every new cell of `T⁺` through `b`, and a gate not labelled `⊥`, give a
  gated reading extension on the doubled coface, with the gate labelled as in `T⁺` by every stage
  type on it with face `T⁺`.
* `Seed.IsGatedReadingExtension.exists_readsOwnCellThroughCap_doubledApex`: conversely, a gated
  reading extension on the doubled coface (cap of grade `2`) gives a cell of `T⁺` at `(univ, 2)`
  reading every new cell of `T⁺` through `b`.
* `StageType.exists_isGatedReadingExtension_doubledApex_addApex`: **every type with an apex** is an
  instance: the apex reads every cell through its block coding, so it is its own gate, reader and
  ceiling, and the doubled coface is a gated reading extension whose gate is labelled `⊤` by every
  stage type on it with face `T⁺`.
* `GatedExtensionCounterexample.not_isGatedReadingExtension_doubledApex`: at the private type `P`
  (two cells of full scope, both `⊤`, their rows ordering them oppositely), no cell of full scope
  reads both as it reads the cap, so the doubled coface is a gated reading extension for no gate
  and readers, at either cap.  The failing clause is `readers`, the reading of a new cell labelled
  `⊤` as the cap.  `StageType.not_hasDoubledGatedReadings`: the requirement that the doubled
  coface be a gated reading extension at every legal self-donor input with a graded cap
  (`StageType.HasDoubledGatedReadings`) is false at every stage.  This refutes the doubling design
  as a universal source of gated readings, not (R4): it says nothing of other extensions of `P`.

**Recovery at the self-donor needs no reading** (`Seed.isStableRecoveryScheme_doubledApex`).  By
rigidity, the doubled coface is a stable recovery scheme (`StageType.IsStableRecoveryScheme`) for
`T⁺`, `Fin.castSuccEmb`, `D = T⁺` and every `γ`, with no gate, reader or cap: every stage type on
it with face `T⁺` has face exactly `T⁺` along the second coatom.  So at `P` the doubling recovers,
and only the reading clause of the gated form fails.

**Two blocks** (`Seed.IsGatedReadingExtension.not_lt_omega0_doubledApex`).  In a gated reading
extension on the doubled coface, a reader over a cell of `T⁺` labelled at least `μ₂ + N` does not
read two new cells of blocks `μ₁ < μ₂` both in the natural strip: the doubled coface itself
labels the reader at least `μ₂ + N`.  So, unlike the leaf-and-marked completion (whose ceilings
and gate are labelled below `μ₂ + 4` by every stage type with face `T⁺`), the doubling labels a
gate over the cap `b` as `T⁺` labels `b`, at least `λ_ξ + N`, in every stage type with face `T⁺`
(rigidity), and its reader over the cap does not read both new cells in the natural strip.  For a
type with an apex the gate is labelled `⊤`.  No type with an apex whose new cells lie in two blocks
is constructed here.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

/-! ### Rows after appending a cell of full scope -/

namespace Scheme

variable {n j : ℕ} {S : Scheme.{u} n} {r : Fin (S.card + 1) → Label.{u}}
  {h : ∀ d, ¬ ((univ : Finset (Fin n)), j) ≤ S.toCellScheme.gradedIndex d}

/-- Old cells are read after appending one cell of full scope as before. -/
private theorem rowAt_appendFullCell_castSucc' (a d : Fin S.card) :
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

end Scheme

/-! ### Reading through the cap inside a stage type -/

namespace StageType

variable {α : Ordinal.{u}} {n : ℕ}

/-- A cell `c` of a stage type `T` **reads its cell `j` through the cap `b`**, as `j` is labelled
in `T`: the row of `c` is `⊥` at `j` if `j` is labelled `⊥`; it reads `j` as it reads `b` if `j`
is labelled `⊤`; and if `j` is labelled `μ + n` with `μ` zero or a limit, then `n` is below the
grade of `b` and the row of `c` reads `j` at `ω · c' + n` for some `c'`. -/
def ReadsOwnCellThroughCap (T : StageType.{u} α n) (c b j : Fin T.card) : Prop :=
  (T.label j = ⊥ → T.rowAt c j = ⊥) ∧ (T.label j = ⊤ → T.rowAt c j = T.rowAt c b) ∧
    ∀ (μ : Ordinal.{u}) (k : ℕ), Order.IsSuccPrelimit μ →
      T.label j = ((μ + k : Ordinal.{u}) : Label.{u}) →
        k < T.toCellScheme.grade b ∧ ∃ c' : Ordinal.{u},
          T.rowAt c j = ((ω * c' + k : Ordinal.{u}) : Label.{u})

end StageType

/-! ### The doubled coface -/

namespace Seed

variable {α : Ordinal.{u}} (I : Seed.{u} α 1) (hLR : I.left = I.right) (hI : I.left.IsLegal)

/-- The doubled completion with the labels of `T` through the cell map. -/
private noncomputable abbrev doubledWithLabel : StageType.{u} α (1 + 2) :=
  (I.doubledCompletion hLR hI).withLabel (I.doubledCompletion hLR hI).isLawful
    (I.atStage_doubledCompletion hLR hI)

/-- The **doubled coface**: the doubled completion, with the labels of `T` through the cell map,
and the apex. -/
noncomputable def doubledApex : StageType.{u} α 3 :=
  (I.doubledWithLabel hLR hI).addApex (I.doubledCompletion hLR hI).isLegalBelowFullGrade
    (Nat.succ_pos _)

/-- The doubled coface is legal. -/
theorem isLegal_doubledApex : (I.doubledApex hLR hI).IsLegal :=
  StageType.isLegal_addApex _ _

/-- The face of the doubled coface along the first coatom is `T`. -/
theorem restrictFace_left_doubledApex :
    restrictFace Fin.castSuccEmb (I.doubledApex hLR hI) = some I.left :=
  (StageType.restrictFace_addApex _ _ _ Coatom.univ_map_left_ne).trans
    (((I.doubledCompletion hLR hI).restrictFace_withLabel _ _
      (I.doubledCompletion hLR hI).label_embed _ Coatom.univ_map_left_ne).trans
      I.restrictFace_left)

/-- The face of the doubled coface along the second coatom is `T`. -/
theorem restrictFace_right_doubledApex :
    restrictFace (extendByLast Fin.castSuccEmb) (I.doubledApex hLR hI) = some I.left :=
  (StageType.restrictFace_addApex _ _ _ Coatom.univ_map_right_ne).trans
    (((I.doubledCompletion hLR hI).restrictFace_withLabel _ _
      (I.doubledCompletion hLR hI).label_embed _ Coatom.univ_map_right_ne).trans
      (I.restrictFace_right_left hLR))

/-- The doubled coface is a coface of `T`. -/
theorem mem_cofaces_doubledApex : I.doubledApex hLR hI ∈ I.left.cofaces :=
  ⟨I.isLegal_doubledApex hLR hI, I.restrictFace_left_doubledApex hLR hI⟩

/-- The old cells are read in the doubled coface as in the doubled completion. -/
theorem rowAt_doubledApex_castSucc' (a d : Fin (I.doubled hLR).card) :
    (I.doubledApex hLR hI).rowAt a.castSucc d.castSucc = (I.doubled hLR).rowAt a d :=
  Scheme.rowAt_appendFullCell_castSucc'
    (h := (I.doubledCompletion hLR hI).isLegalBelowFullGrade.not_le) a d

/-- The old cells keep their graded indices. -/
theorem gradedIndex_doubledApex_castSucc (d : Fin (I.doubled hLR).card) :
    (I.doubledApex hLR hI).toCellScheme.gradedIndex d.castSucc =
      (I.doubled hLR).toCellScheme.gradedIndex d :=
  Scheme.appendFullCellScheme_gradedIndex_castSucc _ _ _

/-- The apex has graded index `(univ, 3)`. -/
theorem gradedIndex_doubledApex_last :
    (I.doubledApex hLR hI).toCellScheme.gradedIndex (Fin.last _) =
      ((univ : Finset (Fin 3)), 3) :=
  Scheme.appendFullCellScheme_gradedIndex_last _ _

/-- The labels of the old cells are those of `T` through the cell map. -/
theorem label_doubledApex_castSucc (d : Fin (I.doubled hLR).card) :
    (I.doubledApex hLR hI).label d.castSucc = I.left.label (I.doubledCell hLR d) :=
  StageType.addApex_label_castSucc (t := I.doubledWithLabel hLR hI) _ _ d

/-- **Rows of the doubled coface**: below a cell other than the apex, a cell other than the apex
is read as `T` reads the cell under it at the cell under the reading cell. -/
theorem rowAt_doubledApex_castSucc {a d : Fin (I.doubled hLR).card}
    (hd : d ∈ (I.doubled hLR).toCellScheme.below ((I.doubled hLR).toCellScheme.gradedIndex a)) :
    (I.doubledApex hLR hI).rowAt a.castSucc d.castSucc =
      I.left.rowAt (I.doubledCell hLR a) (I.doubledCell hLR d) := by
  rw [rowAt_doubledApex_castSucc', (I.isDoubling_doubled hLR).rowAt_eq a d hd]

/-- The cells of the doubled coface visible through a coatom are old cells. -/
private theorem mem_range_old_castSucc {f : Fin 2 ↪ Fin 3} (hf : univ.map f ≠ univ)
    (z : Fin (I.doubledApex hLR hI).card)
    (hz : ((I.doubledApex hLR hI).toCellScheme.scope z : Set (Fin 3)) ⊆ Set.range f) :
    z ∈ Set.range fun d ↦ (I.old hLR d).castSucc := by
  have huniv {C : Finset (Fin 3)} (hC : C = univ) (hCf : (C : Set (Fin 3)) ⊆ Set.range f) :
      False := by
    subst hC
    refine hf (eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨y, hy⟩ := hCf (mem_coe.mpr (mem_univ x))
    exact mem_map.mpr ⟨y, mem_univ _, hy⟩
  induction z using Fin.lastCases with
  | last =>
    exact (huniv (congrArg Prod.fst (I.gradedIndex_doubledApex_last hLR hI)) hz).elim
  | cast z =>
    have hs : (I.doubledApex hLR hI).toCellScheme.scope z.castSucc =
        (I.doubled hLR).toCellScheme.scope z :=
      congrArg Prod.fst (I.gradedIndex_doubledApex_castSucc hLR hI z)
    obtain ⟨a, rfl⟩ := I.exists_old_eq hLR (d := z) fun he ↦ huniv (hs.trans he) hz
    exact ⟨a, rfl⟩

/-- The enumeration of the cells visible through a coatom, through the old cells. -/
private theorem cellMap_doubledApex_eq {f : Fin 2 ↪ Fin 3} (hf : univ.map f ≠ univ)
    {k : Fin ((I.doubledApex hLR hI).toScheme.comap f).card}
    {i : Fin (I.amalgam.toScheme.comap f).card} (hik : (i : ℕ) = k) :
    (I.doubledApex hLR hI).toScheme.cellMap f k =
      (I.old hLR (I.amalgam.toScheme.cellMap f i)).castSucc := by
  refine Scheme.cellMap_eq_of_strictMono_of_mem_range (S := I.amalgam.toScheme)
    (T := (I.doubledApex hLR hI).toScheme) (φ := fun d ↦ (I.old hLR d).castSucc) f ?_ ?_
    (I.mem_range_old_castSucc hLR hI hf) hik
  · exact Fin.strictMono_castSucc.comp
      ((Fin.strictMono_castAdd _).comp (Fin.strictMono_castAdd _))
  · intro d
    exact congrArg Prod.fst ((I.gradedIndex_doubledApex_castSucc hLR hI _).trans
      (I.gradedIndex_old hLR d))

/-- **The copies along the first coatom**: the cell of the doubled coface at a position of its face
along `Fin.castSuccEmb` is the copy along the first coatom of the cell of `T` at that position. -/
theorem cellMap_doubledApex_left
    {k : Fin ((I.doubledApex hLR hI).toScheme.comap Fin.castSuccEmb).card} {z : Fin I.left.card}
    (hkz : (k : ℕ) = z) :
    (I.doubledApex hLR hI).toScheme.cellMap Fin.castSuccEmb k =
      (I.old hLR (StageType.faceCell I.restrictFace_left z)).castSucc :=
  I.cellMap_doubledApex_eq hLR hI Coatom.univ_map_left_ne (i := Fin.cast
    (congrArg Scheme.card (StageType.comap_toScheme_of_restrictFace I.restrictFace_left)).symm z)
    hkz.symm

/-- **The copies along the second coatom.** -/
theorem cellMap_doubledApex_right
    {k : Fin ((I.doubledApex hLR hI).toScheme.comap (extendByLast Fin.castSuccEmb)).card}
    {z : Fin I.left.card} (hkz : (k : ℕ) = z) :
    (I.doubledApex hLR hI).toScheme.cellMap (extendByLast Fin.castSuccEmb) k =
      (I.old hLR (StageType.faceCell (I.restrictFace_right_left hLR) z)).castSucc :=
  I.cellMap_doubledApex_eq hLR hI Coatom.univ_map_right_ne (i := Fin.cast
    (congrArg Scheme.card
      (StageType.comap_toScheme_of_restrictFace (I.restrictFace_right_left hLR))).symm z)
    hkz.symm

/-- The cells of the doubled coface other than the apex have grade at most `2`. -/
theorem grade_doubled_le_two (d : Fin (I.doubled hLR).card) :
    (I.doubled hLR).toCellScheme.grade d ≤ 2 := by
  rw [← (I.isDoubling_doubled hLR).grade_eq]
  exact I.left.grade_le _

/-- **Rigidity**: a stage type on the scheme of the doubled coface with face `T` along the first
coatom labels every cell other than the apex as `T` labels the cell under it.  Its labels on the
doubled completion are lawful, hence symmetric below the full pair
(`Seed.eq_of_isLawfulBelow_doubled`), and on the copies along the first coatom they are those of
`T`. -/
theorem label_doubledApex_eq {Q : StageType.{u} α 3}
    (hQ : Q.toScheme = (I.doubledApex hLR hI).toScheme)
    (hQf : restrictFace Fin.castSuccEmb Q = some I.left) (d : Fin (I.doubled hLR).card)
    (v : Fin Q.card) (hv : (v : ℕ) = d.castSucc) :
    Q.label v = I.left.label (I.doubledCell hLR d) := by
  obtain ⟨Qs, Ql, Qwf, Qc, Qlaw, Qat⟩ := Q
  change Qs = _ at hQ
  subst hQ
  obtain rfl : v = d.castSucc := Fin.ext hv
  -- the labels on the doubled completion are lawful
  have hw : (I.doubled hLR).rows.IsLawful fun e ↦ Ql e.castSucc := by
    have hlow := Scheme.isLowerEmbedding_castSucc (S := I.doubled hLR) 3
      (apexRow (t := I.doubledWithLabel hLR hI) (I.doubledCompletion hLR hI).isLegalBelowFullGrade)
      (I.doubledCompletion hLR hI).isLegalBelowFullGrade.not_le
    have hc : CellScheme.Rows.comap (I.doubledApex hLR hI).rows hlow = (I.doubled hLR).rows :=
      Scheme.comap_rows_castSucc (h := (I.doubledCompletion hLR hI).isLegalBelowFullGrade.not_le)
    have h := Qlaw.comap hlow
    rw [hc] at h
    exact h
  have hbelow (e : Fin (I.doubled hLR).card) :
      e ∈ (I.doubled hLR).toCellScheme.below ((univ : Finset (Fin 3)), 2) :=
    ⟨subset_univ _, I.grade_doubled_le_two hLR e⟩
  -- the copy along the first coatom
  set z := I.doubledCell hLR d
  obtain ⟨k, hkz, hlab, -⟩ := exists_cellMap_of_restrictFace_eq hQf z
  have hk := I.cellMap_doubledApex_left hLR hI hkz
  have hsym := I.eq_of_isLawfulBelow_doubled hLR hI le_rfl (w := fun e ↦ Ql e.castSucc)
    (hw.isLawfulBelow _) (hbelow d)
    (hbelow (I.old hLR (StageType.faceCell I.restrictFace_left z)))
    (by rw [doubledCell_old, doublingCell_faceCell_left])
  change Ql d.castSucc = _
  rw [hsym, ← hlab]
  change _ = Ql ((I.doubledApex hLR hI).toScheme.cellMap Fin.castSuccEmb k)
  rw [hk]

/-- The cells of the doubled completion lie below every cell of graded index `(univ, 2)`. -/
theorem mem_below_of_gradedIndex_eq {x : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2))
    (d : Fin (I.doubled hLR).card) :
    d ∈ (I.doubled hLR).toCellScheme.below ((I.doubled hLR).toCellScheme.gradedIndex x) := by
  rw [CellScheme.mem_below, hx]
  exact ⟨subset_univ _, I.grade_doubled_le_two hLR d⟩

/-- In the doubled coface, the old cells lie below every copy of graded index `(univ, 2)`. -/
theorem mem_below_doubledApex {x : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2))
    (d : Fin (I.doubled hLR).card) :
    d.castSucc ∈ (I.doubledApex hLR hI).toCellScheme.below
      ((I.doubledApex hLR hI).toCellScheme.gradedIndex x.castSucc) := by
  change (I.doubledApex hLR hI).toCellScheme.gradedIndex d.castSucc ≤
    (I.doubledApex hLR hI).toCellScheme.gradedIndex x.castSucc
  rw [I.gradedIndex_doubledApex_castSucc hLR hI, I.gradedIndex_doubledApex_castSucc hLR hI]
  exact I.mem_below_of_gradedIndex_eq hLR hx d

/-- The row of a copy of graded index `(univ, 2)` at an old cell, through `T`. -/
theorem row_doubledApex {x d : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2))
    (hd : d.castSucc ∈ (I.doubledApex hLR hI).toCellScheme.below
      ((I.doubledApex hLR hI).toCellScheme.gradedIndex x.castSucc)) :
    (I.doubledApex hLR hI).rows.row x.castSucc ⟨d.castSucc, hd⟩ =
      I.left.rowAt (I.doubledCell hLR x) (I.doubledCell hLR d) := by
  rw [← Scheme.rowAt_of_mem hd]
  exact I.rowAt_doubledApex_castSucc hLR hI (I.mem_below_of_gradedIndex_eq hLR hx d)

/-- **The reading of the doubled coface is the reading of `T`**: the copy of full scope and grade
`2` over a cell `c` of `T` reads the copy of `j` along the second coatom through the copy of `b`
along the first, as `j` is labelled in `T`, exactly when `c` reads `j` through `b` in `T`. -/
theorem readsThroughCap_doubledApex_iff {x : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2))
    {b' : Fin ((I.doubledApex hLR hI).toScheme.comap Fin.castSuccEmb).card}
    {b : Fin I.left.card} (hbb : (b' : ℕ) = b)
    {i : Fin ((I.doubledApex hLR hI).toScheme.comap (extendByLast Fin.castSuccEmb)).card}
    {j : Fin I.left.card} (hij : (i : ℕ) = j) :
    I.left.ReadsThroughCap (I.doubledApex hLR hI).toScheme b' x.castSucc
        ((I.doubledApex hLR hI).toScheme.cellMap (extendByLast Fin.castSuccEmb) i)
        (I.left.label j) ↔
      I.left.ReadsOwnCellThroughCap (I.doubledCell hLR x) b j := by
  have hT := StageType.comap_toScheme_of_restrictFace (I.restrictFace_left_doubledApex hLR hI)
  set c := I.doubledCell hLR x
  -- the cells involved, as old cells
  set e₀ := I.old hLR (StageType.faceCell (I.restrictFace_right_left hLR) j)
  set b₀ := I.old hLR (StageType.faceCell I.restrictFace_left b)
  have he : (I.doubledApex hLR hI).toScheme.cellMap (extendByLast Fin.castSuccEmb) i =
      e₀.castSucc := I.cellMap_doubledApex_right hLR hI hij
  have hb : (I.doubledApex hLR hI).toScheme.cellMap Fin.castSuccEmb b' = b₀.castSucc :=
    I.cellMap_doubledApex_left hLR hI hbb
  have hπe : I.doubledCell hLR e₀ = j := by rw [doubledCell_old, doublingCell_faceCell_right]
  have hπb : I.doubledCell hLR b₀ = b := by rw [doubledCell_old, doublingCell_faceCell_left]
  have hgb : (I.doubledApex hLR hI).toCellScheme.grade
      ((I.doubledApex hLR hI).toScheme.cellMap Fin.castSuccEmb b') = I.left.toCellScheme.grade b :=
    Scheme.grade_congr hT hbb
  have hmem := I.mem_below_doubledApex hLR hI hx
  -- the rows at the three cells, through `T`
  have hR {y : Fin (I.doubledApex hLR hI).card} {d : Fin (I.doubled hLR).card}
      (hy : y = d.castSucc) (hy' : y ∈ (I.doubledApex hLR hI).toCellScheme.below
        ((I.doubledApex hLR hI).toCellScheme.gradedIndex x.castSucc)) :
      (I.doubledApex hLR hI).rows.row x.castSucc ⟨y, hy'⟩ =
        I.left.rowAt c (I.doubledCell hLR d) := by
    subst hy
    exact I.row_doubledApex hLR hI hx hy'
  have hmemy {y : Fin (I.doubledApex hLR hI).card} {d : Fin (I.doubled hLR).card}
      (hy : y = d.castSucc) : y ∈ (I.doubledApex hLR hI).toCellScheme.below
        ((I.doubledApex hLR hI).toCellScheme.gradedIndex x.castSucc) := hy ▸ hmem d
  have hRe := hR he
  have hRb := hR hb
  rw [hπe] at hRe
  rw [hπb] at hRb
  -- a reference cell along the first coatom: the copy of a cell of `T`
  have hRa {a : Fin ((I.doubledApex hLR hI).toScheme.comap Fin.castSuccEmb).card}
      {a₀ : Fin I.left.card} (haa : (a : ℕ) = a₀) :
      (I.doubledApex hLR hI).toScheme.cellMap Fin.castSuccEmb a =
        (I.old hLR (StageType.faceCell I.restrictFace_left a₀)).castSucc ∧
      I.doubledCell hLR (I.old hLR (StageType.faceCell I.restrictFace_left a₀)) = a₀ :=
    ⟨I.cellMap_doubledApex_left hLR hI haa, by
      rw [doubledCell_old, doublingCell_faceCell_left]⟩
  constructor
  · intro h
    obtain ⟨hbot, htop, hord⟩ := h (hmemy he) (hmemy hb)
    refine ⟨fun hl ↦ ?_, fun hl ↦ ?_, fun μ k hμ hl ↦ ?_⟩
    · rw [← hRe (hmemy he)]
      exact hbot hl
    · rw [← hRe (hmemy he), ← hRb (hmemy hb)]
      exact htop hl
    · obtain ⟨hk, -, -, -, c', -, -, -, -, -, hre⟩ := hord μ k hμ hl
      exact ⟨hgb ▸ hk, c', by rw [← hRe (hmemy he)]; exact hre⟩
  · rintro ⟨hbot, htop, hord⟩ he' hb'
    refine ⟨fun hl ↦ ?_, fun hl ↦ ?_, fun μ k hμ hl ↦ ?_⟩
    · rw [hRe he']
      exact hbot hl
    · rw [hRe he', hRb hb']
      exact htop hl
    · obtain ⟨hk, c', hc'⟩ := hord μ k hμ hl
      set a : Fin ((I.doubledApex hLR hI).toScheme.comap Fin.castSuccEmb).card :=
        Fin.cast (congrArg Scheme.card hT).symm j
      have ha := hRa (a := a) (a₀ := j) rfl
      refine ⟨hgb.symm ▸ hk, a, j, k, c', rfl, hl, hgb.symm ▸ hk, hmemy ha.1, ?_, ?_⟩
      · rw [hR ha.1 (hmemy ha.1), ha.2]
        exact hc'
      · rw [hRe he']
        exact hc'

/-! ### The copies of full scope and grade `2` -/

/-- A cell of the doubled completion of graded index `(univ, 2)` is a copy of full scope. -/
theorem exists_natAdd_eq {x : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2)) :
    ∃ i, Fin.natAdd _ i = x := by
  induction x using Fin.addCases with
  | right i => exact ⟨i, rfl⟩
  | left d =>
    exfalso
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at hx
    induction d using Fin.addCases with
    | left a =>
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at hx
      exact I.scope_ne_univ a (congrArg Prod.fst hx)
    | right i =>
      rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at hx
      exact absurd (congrArg Prod.snd hx) (by decide)

/-- The cell of `T` under a copy of full scope and grade `2` has graded index `(univ, 2)`. -/
theorem gradedIndex_doubledCell {x : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2)) :
    I.left.toCellScheme.gradedIndex (I.doubledCell hLR x) = ((univ : Finset (Fin 2)), 2) := by
  rw [(I.isDoubling_doubled hLR).gradedIndex_eq, show (I.doubled hLR).toCellScheme.scope x = univ
    from congrArg Prod.fst hx, Scheme.image_collapseLast_univ,
    show (I.doubled hLR).toCellScheme.grade x = 2 from congrArg Prod.snd hx]

/-- Every cell of `T` of graded index `(univ, 2)` has a copy of full scope. -/
theorem exists_doubledCell_eq {c : Fin I.left.card}
    (hc : I.left.toCellScheme.gradedIndex c = ((univ : Finset (Fin 2)), 2)) :
    ∃ x, (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2) ∧
      I.doubledCell hLR x = c := by
  obtain ⟨i, rfl⟩ := Scheme.exists_fullCell_eq hc
  exact ⟨Fin.natAdd _ i, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i,
    by rw [doubledCell, Fin.append_right]⟩

/-- The copies of full scope and grade `2` are one for each cell of `T` under them. -/
theorem eq_of_doubledCell_eq {x x' : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2))
    (hx' : (I.doubled hLR).toCellScheme.gradedIndex x' = ((univ : Finset (Fin 3)), 2))
    (h : I.doubledCell hLR x = I.doubledCell hLR x') : x = x' := by
  obtain ⟨i, rfl⟩ := I.exists_natAdd_eq hLR hx
  obtain ⟨i', rfl⟩ := I.exists_natAdd_eq hLR hx'
  rw [doubledCell, Fin.append_right, Fin.append_right, Scheme.fullCell, Scheme.fullCell] at h
  rw [(I.left.toScheme.fullCells 2).equivFin.symm.injective (Subtype.ext h)]

/-- A cell of the doubled coface of graded index `(univ, 2)` is the copy of a cell of the doubled
completion. -/
theorem exists_castSucc_eq {u : Fin (I.doubledApex hLR hI).card}
    (hu : (I.doubledApex hLR hI).toCellScheme.gradedIndex u = ((univ : Finset (Fin 3)), 2)) :
    ∃ x, x.castSucc = u ∧
      (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2) := by
  induction u using Fin.lastCases with
  | last =>
    rw [I.gradedIndex_doubledApex_last hLR hI] at hu
    exact absurd (congrArg Prod.snd hu) (by decide)
  | cast x => exact ⟨x, rfl, (I.gradedIndex_doubledApex_castSucc hLR hI x).symm.trans hu⟩

/-! ### Gated reading extensions on the doubled coface -/

variable {ξ : Ordinal.{u}} (J : Seed.{u} (blockStage (ξ + 1)) 1) (hJ : J.left = J.right)
  (hJl : J.left.IsLegal)

/-- **The doubled coface is a gated reading extension when `T` carries the gate.**  Let `T` (the
coatom type of a seed whose two coatom types are equal) have a cap `b` of grade `2`, a gate `c_G`
at `(univ, 2)` whose row is `⊥` at every other cell there outside a set `S_T`, a ceiling in `S_T`,
and readers `S_T` at `(univ, 2)` each reading every new cell of `T` (a cell whose scope contains
the point `1`) through `b` (`StageType.ReadsOwnCellThroughCap`), with `c_G` not labelled `⊥`.  Then
the copies of full scope over `c_G` and over `S_T` are a gate and readers of a gated reading
extension on the doubled coface for `T⁺ = T`, `f = Fin.castSuccEmb` and `D = T`; and every stage
type on the doubled coface with face `T` labels the gate as `T` labels `c_G`. -/
theorem isGatedReadingExtension_doubledApex {b : Fin J.left.card}
    (hb2 : J.left.toCellScheme.grade b = 2) {cG : Fin J.left.card} {ST : Set (Fin J.left.card)}
    (hG : J.left.toCellScheme.gradedIndex cG = ((univ : Finset (Fin 2)), 2))
    (honly : J.left.rows.ReadsOnly cG ST)
    (hceil : ∃ K ∈ ST, ∃ hKG : J.left.toCellScheme.gradedIndex K =
      J.left.toCellScheme.gradedIndex cG, J.left.rows.row cG
        ⟨cG, CellScheme.mem_below_gradedIndex _ cG⟩ ≤ J.left.rows.row cG ⟨K, hKG.le⟩)
    (hreaders : ∀ c ∈ ST, J.left.toCellScheme.gradedIndex c = J.left.toCellScheme.gradedIndex cG ∧
      ∀ j, Fin.last 1 ∈ J.left.toCellScheme.scope j → J.left.ReadsOwnCellThroughCap c b j)
    (hdisp : J.left.label cG ≠ ⊥) :
    ∃ (G : Fin (J.doubledApex hJ hJl).card) (S : Set (Fin (J.doubledApex hJ hJl).card)),
      IsGatedReadingExtension J.left Fin.castSuccEmb J.left b (J.doubledApex hJ hJl).toScheme
        G S ∧
      ∀ Q : StageType.{u} (blockStage (ξ + 1)) 3, Q.toScheme = (J.doubledApex hJ hJl).toScheme →
        restrictFace Fin.castSuccEmb Q = some J.left →
          ∀ v : Fin Q.card, (v : ℕ) = G → Q.label v = J.left.label cG := by
  set E := J.doubledApex hJ hJl
  obtain ⟨xG, hxG, hπG⟩ := J.exists_doubledCell_eq hJ hG
  set S : Set (Fin E.card) := {u | ∃ x, x.castSucc = u ∧
    (J.doubled hJ).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2) ∧
      J.doubledCell hJ x ∈ ST}
  have hfL := J.restrictFace_left_doubledApex hJ hJl
  have hfR := J.restrictFace_right_doubledApex hJ hJl
  have hgi (x : Fin (J.doubled hJ).card)
      (hx : (J.doubled hJ).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2)) :
      E.toCellScheme.gradedIndex x.castSucc = ((univ : Finset (Fin 3)), 2) :=
    (J.gradedIndex_doubledApex_castSucc hJ hJl x).trans hx
  have hGidx := hgi xG hxG
  -- the row of the gate at a copy of full scope
  have hrowG (x : Fin (J.doubled hJ).card) (hx' : x.castSucc ∈ E.toCellScheme.below
      (E.toCellScheme.gradedIndex xG.castSucc)) :
      E.rows.row xG.castSucc ⟨x.castSucc, hx'⟩ = J.left.rowAt cG (J.doubledCell hJ x) := by
    rw [J.row_doubledApex hJ hJl hxG hx', hπG]
  refine ⟨xG.castSucc, S, ⟨J.isLegal_doubledApex hJ hJl,
    ((restrictFace_eq_some_iff _ _).mp hfL).1, comap_toScheme_of_restrictFace hfL,
    ((restrictFace_eq_some_iff _ _).mp hfR).1, comap_toScheme_of_restrictFace hfR,
    by rw [hGidx, hb2], ?_, ?_, ?_, ?_⟩, fun Q hQ hQf v hv ↦ ?_⟩
  · -- the gate reads only the readers
    intro t ht htG htS
    obtain ⟨x, rfl, hx⟩ := J.exists_castSucc_eq hJ hJl (ht.trans hGidx)
    have hcx := J.gradedIndex_doubledCell hJ hx
    have hne : J.doubledCell hJ x ≠ cG := fun h ↦
      htG (by rw [J.eq_of_doubledCell_eq hJ hx hxG (h.trans hπG.symm)])
    have hnS : J.doubledCell hJ x ∉ ST := fun h ↦ htS ⟨x, rfl, hx, h⟩
    refine (hrowG x _).trans ?_
    rw [Scheme.rowAt_of_mem ((hcx.trans hG.symm).le)]
    exact honly _ (hcx.trans hG.symm) hne hnS
  · -- the ceiling
    obtain ⟨K, hK, hKG, hrow⟩ := hceil
    obtain ⟨xK, hxK, hπK⟩ := J.exists_doubledCell_eq hJ (hKG.trans hG)
    have hKG' : E.toCellScheme.gradedIndex xK.castSucc = E.toCellScheme.gradedIndex xG.castSucc :=
      (hgi xK hxK).trans hGidx.symm
    refine ⟨xK.castSucc, ⟨xK, rfl, hxK, hπK ▸ hK⟩, hKG', ?_⟩
    refine le_of_eq_of_le (hrowG xG _) (le_of_le_of_eq ?_ (hrowG xK _).symm)
    rw [hπG, hπK, Scheme.rowAt_of_mem (CellScheme.mem_below_gradedIndex _ cG),
      Scheme.rowAt_of_mem hKG.le]
    exact hrow
  · -- the readers
    rintro u ⟨x, rfl, hx, hxS⟩
    obtain ⟨-, hread⟩ := hreaders _ hxS
    refine ⟨(hgi x hx).trans hGidx.symm, Fin.cast (congrArg Scheme.card
      (comap_toScheme_of_restrictFace hfL)).symm b, rfl, fun i j hij hj ↦ ?_⟩
    exact (J.readsThroughCap_doubledApex_iff hJ hJl hx rfl hij).mpr (hread j hj)
  · -- the display: the stage reduction of the doubled coface
    refine ⟨E.reduce (isSuccPrelimit_blockStage ξ),
      reduce_mem_cofaces _ (J.mem_cofaces_doubledApex hJ hJl), rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = xG.castSucc := Fin.ext hi
    change Label.reduce _ (E.label xG.castSucc) ≠ ⊥
    rw [Ne, reduce_eq_bot_iff, J.label_doubledApex_castSucc hJ hJl, hπG]
    exact hdisp
  · rw [J.label_doubledApex_eq hJ hJl hQ hQf xG v hv, hπG]

/-- **A gated reading extension on the doubled coface gives the reading in `T`**: for a cap `b` of
grade `2`, some cell of `T` at `(univ, 2)` (the cell under a ceiling) reads every new cell of `T`
through `b`. -/
theorem IsGatedReadingExtension.exists_readsOwnCellThroughCap_doubledApex {b : Fin J.left.card}
    (hb2 : J.left.toCellScheme.grade b = 2) {G : Fin (J.doubledApex hJ hJl).card}
    {S : Set (Fin (J.doubledApex hJ hJl).card)}
    (h : IsGatedReadingExtension J.left Fin.castSuccEmb J.left b (J.doubledApex hJ hJl).toScheme
      G S) :
    ∃ c, J.left.toCellScheme.gradedIndex c = ((univ : Finset (Fin 2)), 2) ∧
      ∀ j, Fin.last 1 ∈ J.left.toCellScheme.scope j → J.left.ReadsOwnCellThroughCap c b j := by
  obtain ⟨K, hK, -⟩ := h.exists_ceiling
  obtain ⟨hKG, b', hbb, hread⟩ := h.readers K hK
  have hKidx : (J.doubledApex hJ hJl).toCellScheme.gradedIndex K =
      ((univ : Finset (Fin 3)), 2) := by
    rw [hKG, h.gradedIndex_gate, hb2]
  obtain ⟨x, rfl, hx⟩ := J.exists_castSucc_eq hJ hJl hKidx
  refine ⟨J.doubledCell hJ x, J.gradedIndex_doubledCell hJ hx, fun j hj ↦ ?_⟩
  have hT := comap_toScheme_of_restrictFace (J.restrictFace_right_doubledApex hJ hJl)
  set i : Fin ((J.doubledApex hJ hJl).toScheme.comap (extendByLast Fin.castSuccEmb)).card :=
    Fin.cast (congrArg Scheme.card hT).symm j
  exact (J.readsThroughCap_doubledApex_iff hJ hJl hx hbb (i := i) rfl).mp (hread i j rfl hj)

/-- **Recovery at the self-donor without reading** (by rigidity): the doubled coface is a stable
recovery scheme for `T`, `f = Fin.castSuccEmb`, the donor `D = T` and every `γ`.  Every stage type
on it with face `T` along the first coatom has face exactly `T` along the second: it labels the
copy of a cell of `T` as `T` does.  No gate, reader or cap is used. -/
theorem isStableRecoveryScheme_doubledApex (γ : Ordinal.{u}) :
    J.left.IsStableRecoveryScheme Fin.castSuccEmb J.left γ (J.doubledApex hJ hJl).toScheme := by
  have hfR := J.restrictFace_right_doubledApex hJ hJl
  refine ⟨⟨(J.doubledApex hJ hJl).reduce (isSuccPrelimit_blockStage ξ),
    reduce_mem_cofaces _ (J.mem_cofaces_doubledApex hJ hJl), rfl⟩, fun Q' hQ' hQ'f ↦ ?_⟩
  obtain ⟨Qs, Ql, Qwf, Qc, Qlaw, Qat⟩ := Q'
  change Qs = _ at hQ'
  subst hQ'
  have hmem : univ.map (extendByLast Fin.castSuccEmb) ∈
      (J.doubledApex hJ hJl).toCellScheme.faces := ((restrictFace_eq_some_iff _ _).mp hfR).1
  refine ⟨StageType.comap ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩ _ hmem,
    restrictFace_of_mem (t := ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩) _ hmem,
    (comap_toScheme_of_restrictFace hfR : (J.doubledApex hJ hJl).toScheme.comap _ = _),
    fun i j hij ↦ ?_⟩
  -- the label at the copy along the second coatom
  have hlab : (StageType.comap ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩ _ hmem).label i = J.left.label j := by
    change Ql ((J.doubledApex hJ hJl).toScheme.cellMap (extendByLast Fin.castSuccEmb) i) = _
    rw [J.cellMap_doubledApex_right hJ hJl hij]
    refine (J.label_doubledApex_eq hJ hJl (Q := ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩) rfl hQ'f _ _
      rfl).trans ?_
    rw [doubledCell_old, doublingCell_faceCell_right]
  refine ⟨fun _ ↦ hlab, fun htop ↦ ?_⟩
  rw [hlab, htop]
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)

/-- **Two blocks**: in a gated reading extension on the doubled coface, a reader over a cell of
`T` labelled at least `μ₂ + N` (`N` the grade of the cap) does not read two new cells of blocks
`μ₁ < μ₂` both in the natural strip.  The doubled coface itself is a stage type with face `T` that
labels the reader as `T` labels the cell under it (`StageType.IsGatedReadingExtension.label_lt_of_
lt_omega0`). -/
theorem IsGatedReadingExtension.not_lt_omega0_doubledApex {b : Fin J.left.card}
    {G : Fin (J.doubledApex hJ hJl).card} {S : Set (Fin (J.doubledApex hJ hJl).card)}
    (h : IsGatedReadingExtension J.left Fin.castSuccEmb J.left b (J.doubledApex hJ hJl).toScheme
      G S) {x : Fin (J.doubled hJ).card} (hu : x.castSucc ∈ S) {j₁ j₂ : Fin J.left.card}
    (hj₁ : Fin.last 1 ∈ J.left.toCellScheme.scope j₁)
    (hj₂ : Fin.last 1 ∈ J.left.toCellScheme.scope j₂) {μ₁ μ₂ : Ordinal.{u}}
    (hμ₁ : Order.IsSuccPrelimit μ₁) (hμ₂ : Order.IsSuccPrelimit μ₂) (hμ : μ₁ < μ₂) {n₁ n₂ : ℕ}
    (hD₁ : J.left.label j₁ = ((μ₁ + n₁ : Ordinal.{u}) : Label.{u}))
    (hD₂ : J.left.label j₂ = ((μ₂ + n₂ : Ordinal.{u}) : Label.{u}))
    (hlab : ((μ₂ + J.left.toCellScheme.grade b : Ordinal.{u}) : Label.{u}) ≤
      J.left.label (J.doubledCell hJ x))
    {i₁ i₂ : Fin ((J.doubledApex hJ hJl).toScheme.comap (extendByLast Fin.castSuccEmb)).card}
    (hij₁ : (i₁ : ℕ) = j₁) (hij₂ : (i₂ : ℕ) = j₂)
    (he₁ : (J.doubledApex hJ hJl).toScheme.cellMap (extendByLast Fin.castSuccEmb) i₁ ∈
      (J.doubledApex hJ hJl).toCellScheme.below
        ((J.doubledApex hJ hJl).toCellScheme.gradedIndex x.castSucc))
    (he₂ : (J.doubledApex hJ hJl).toScheme.cellMap (extendByLast Fin.castSuccEmb) i₂ ∈
      (J.doubledApex hJ hJl).toCellScheme.below
        ((J.doubledApex hJ hJl).toCellScheme.gradedIndex x.castSucc)) :
    ¬ ((J.doubledApex hJ hJl).rows.row x.castSucc ⟨_, he₁⟩ < ((ω : Ordinal.{u}) : Label.{u}) ∧
      (J.doubledApex hJ hJl).rows.row x.castSucc ⟨_, he₂⟩ < ((ω : Ordinal.{u}) : Label.{u})) := by
  rintro ⟨hs₁, hs₂⟩
  have hlt := h.label_lt_of_lt_omega0 hu hj₁ hj₂ hμ₁ hμ₂ hμ hD₁ hD₂ hij₁ hij₂ he₁ he₂ hs₁ hs₂
    (J.doubledApex hJ hJl) rfl (J.restrictFace_left_doubledApex hJ hJl) x.castSucc rfl
  rw [J.label_doubledApex_castSucc hJ hJl] at hlt
  exact (lt_of_lt_of_le hlt hlab).false

end Seed

/-! ### Types with an apex -/

namespace StageType

variable {α ξ : Ordinal.{u}} {n : ℕ} {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade)
  (hn : 0 < n)

/-- **The apex reads every cell through itself as cap**, for a stage type whose ordinal labels
have finite parts below `2`: `⊥` as `⊥`, `⊤` as the apex reads itself, and `μ + k` at
`ω · c' + k` for the code rank `c'` of its block. -/
theorem readsOwnCellThroughCap_addApex (hcap : ∀ (j : Fin (t.addApex ht hn).card)
      (μ : Ordinal.{u}) (k : ℕ), Order.IsSuccPrelimit μ →
        (t.addApex ht hn).label j = ((μ + k : Ordinal.{u}) : Label.{u}) → k < n)
    (j : Fin (t.addApex ht hn).card) :
    (t.addApex ht hn).ReadsOwnCellThroughCap (Fin.last _) (Fin.last _) j := by
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_, fun μ k hμ hl ↦ ⟨?_, ?_⟩⟩
  · refine (rowAt_addApex_last ht hn j).trans ?_
    rw [hl, blockEncode_bot]
  · refine (rowAt_addApex_last ht hn j).trans ((rowAt_addApex_last ht hn _).trans ?_).symm
    rw [hl]
    exact congrArg _ (addApex_label_last ht hn)
  · exact lt_of_lt_of_eq (hcap j μ k hμ hl) (Scheme.appendFullCellScheme_grade_last _ _).symm
  · -- the label is a code value
    have hV : ((μ + k : Ordinal.{u}) : Label.{u}) ∈ apexCodes ht := by
      induction j using Fin.lastCases with
      | last =>
        have h' : (⊤ : Label.{u}) = ((μ + k : Ordinal.{u}) : Label.{u}) :=
          (addApex_label_last ht hn).symm.trans hl
        exact absurd h'.symm (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)).ne
      | cast d =>
        rw [addApex_label_castSucc] at hl
        rw [← hl]
        exact label_mem_apexCodes ht d
    obtain ⟨c, rfl⟩ := isSuccPrelimit_iff_omega0_dvd.mp hμ
    have hdiv : (ω * c + k) / ω = c := by
      rw [Ordinal.mul_add_div _ omega0_ne_zero, Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 k),
        add_zero]
    have hblock := div_mem_valueBlocks hV
    refine ⟨(codeRank (apexCodes ht) c : Ordinal.{u}), ?_⟩
    refine (rowAt_addApex_last ht hn j).trans ?_
    have hb' : c ∈ valueBlocks (apexCodes ht) := hdiv ▸ hblock
    rw [hl, blockEncode_coe, blockEncodeOrd, hdiv, Ordinal.mul_add_mod_self,
      Ordinal.mod_eq_of_lt (natCast_lt_omega0 k)]
    simp only [hb', ↓reduceIte]

end StageType


/-! ### Every type with an apex is an instance -/

namespace StageType

variable {ξ : Ordinal.{u}}

/-- **The doubled coface of a type with an apex is a gated reading extension.**  Let `T⁺` be a
type on two points with an apex (`t.addApex`, `t` legal below the full grade), with face `p` along
`Fin.castSuccEmb`, and let the apex be a graded cap of `T⁺` for the self-donor `D = T⁺`.  The apex
reads every cell through its block coding, so it is its own gate, reader and ceiling in `T⁺`; the
doubled coface of the seed of `T⁺` with itself is a gated reading extension for `T⁺`,
`f = Fin.castSuccEmb`, `D = T⁺` and the apex as cap, and every stage type on it with face `T⁺`
labels its gate `⊤`. -/
theorem exists_isGatedReadingExtension_doubledApex_addApex
    {t : StageType.{u} (blockStage (ξ + 1)) 2} (ht : t.IsLegalBelowFullGrade)
    {p : StageType.{u} (blockStage (ξ + 1)) 1}
    (hp : restrictFace Fin.castSuccEmb (t.addApex ht two_pos) = some p) {γ : Ordinal.{u}}
    (hcap : IsGradedCap ξ (t.addApex ht two_pos) (t.addApex ht two_pos) γ (Fin.last _)) :
    ∃ (G : Fin _) (S : Set (Fin _)),
      IsGatedReadingExtension (t.addApex ht two_pos) Fin.castSuccEmb (t.addApex ht two_pos)
        (Fin.last _) ((Seed.ofCoatoms (isLegal_addApex ht two_pos) (isLegal_addApex ht two_pos)
          hp hp).doubledApex rfl (isLegal_addApex ht two_pos)).toScheme G S ∧
      ∀ Q : StageType.{u} (blockStage (ξ + 1)) 3, Q.toScheme = ((Seed.ofCoatoms
          (isLegal_addApex ht two_pos) (isLegal_addApex ht two_pos) hp hp).doubledApex rfl
            (isLegal_addApex ht two_pos)).toScheme →
        restrictFace Fin.castSuccEmb Q = some (t.addApex ht two_pos) →
          ∀ v : Fin Q.card, (v : ℕ) = G → Q.label v = ⊤ := by
  set Tp := t.addApex ht two_pos
  have hT := isLegal_addApex ht two_pos
  have hgl : Tp.toCellScheme.gradedIndex (Fin.last _) = ((univ : Finset (Fin 2)), 2) :=
    Scheme.appendFullCellScheme_gradedIndex_last _ _
  -- the finite parts of the ordinal labels lie below `2`
  have hfin (j : Fin Tp.card) (μ : Ordinal.{u}) (k : ℕ) (hμ : Order.IsSuccPrelimit μ)
      (hl : Tp.label j = ((μ + k : Ordinal.{u}) : Label.{u})) : k < 2 := by
    obtain ⟨μ', k', -, -, hμ', he, hk', -⟩ := hcap.2.2.2 j (μ + k) hl
    obtain ⟨-, rfl⟩ := (add_natCast_eq_add_natCast_iff hμ hμ').mp he
    exact lt_of_lt_of_eq hk' (Scheme.appendFullCellScheme_grade_last _ _)
  obtain ⟨G, S, hGS, hlab⟩ := Seed.isGatedReadingExtension_doubledApex
    (Seed.ofCoatoms hT hT hp hp) rfl hT (b := Fin.last _)
    (Scheme.appendFullCellScheme_grade_last _ _) (cG := Fin.last _) (ST := {Fin.last _}) hgl
    (fun t' ht' htG _ ↦ absurd (eq_of_grade_addApex ht two_pos
      ((congrArg Prod.snd ht').trans (congrArg Prod.snd hgl))) htG)
    ⟨Fin.last _, rfl, rfl, le_rfl⟩
    (fun c hc ↦ by
      obtain rfl : c = Fin.last _ := hc
      exact ⟨rfl, fun j _ ↦ readsOwnCellThroughCap_addApex ht two_pos hfin j⟩)
    (by
      change Tp.label (Fin.last _) ≠ ⊥
      rw [addApex_label_last]
      exact top_ne_bot)
  refine ⟨G, S, hGS, fun Q hQ hQf v hv ↦ (hlab Q hQ hQf v hv).trans ?_⟩
  exact addApex_label_last ht two_pos

/-! ### The requirement on the doubling design, and its refutation -/

variable (ξ) in
/-- **Doubled gated readings** (the requirement on the doubling design at the self-donor, defined,
not assumed anywhere): for every legal `T⁺` on two points at `λ_{ξ+1}` with face `p` along
`Fin.castSuccEmb`, and every graded cap `b` of `T⁺` for the self-donor `D = T⁺`, the doubled coface
of the seed of `T⁺` with itself carries a gate and readers forming a gated reading extension.  One
extension per input (the doubled coface), not per labelling. -/
def HasDoubledGatedReadings : Prop :=
  ∀ (Tp : StageType.{u} (blockStage (ξ + 1)) 2) (hT : Tp.IsLegal)
    (p : StageType.{u} (blockStage (ξ + 1)) 1) (hp : restrictFace Fin.castSuccEmb Tp = some p)
    (γ : Ordinal.{u}) (b : Fin Tp.card), IsGradedCap ξ Tp Tp γ b →
      ∃ (G : Fin _) (S : Set (Fin _)), IsGatedReadingExtension Tp Fin.castSuccEmb Tp b
        ((Seed.ofCoatoms hT hT hp hp).doubledApex rfl hT).toScheme G S

end StageType

namespace GatedExtensionCounterexample

/-- The face `{0}` of the private type `P`. -/
theorem mem_faces_castSuccEmb (α : Ordinal.{u}) :
    univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (P α).toCellScheme.faces := by
  change _ ∈ Geometry.intervalPlan univ
  decide

/-- The seed of `P` with itself, along its face `{0}`. -/
noncomputable abbrev seedP (α : Ordinal.{u}) : Seed.{u} α 1 :=
  Seed.ofCoatoms (isLegal_P α) (isLegal_P α) (restrictFace_of_mem _ _ (mem_faces_castSuccEmb α))
    (restrictFace_of_mem _ _ (mem_faces_castSuccEmb α))

/-- The doubled coface of `P`. -/
noncomputable abbrev doubledP (α : Ordinal.{u}) : StageType.{u} α 3 :=
  (seedP α).doubledApex rfl (isLegal_P α)

/-- The cells of `P` of grade `2` are the two cells of full scope. -/
private theorem eq_three_or_four {x : Fin 5} (h : cellGrade x = 2) : x = 3 ∨ x = 4 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert h; decide)

/-- The rows of the two full cells of `P` at the full cells: `3` at the cell itself, `2` at the
other. -/
private theorem rowAt_P {α : Ordinal.{u}} {c d : Fin 5} (hc : cellGrade c = 2)
    (hd : cellGrade d = 2) :
    (P α).rowAt c d = if c = d then ((3 : ℕ) : Label.{u}) else ((2 : ℕ) : Label.{u}) := by
  have hmem : d ∈ (P α).toCellScheme.below ((P α).toCellScheme.gradedIndex c) := by
    change d ∈ cells.below (cells.gradedIndex c)
    rw [CellScheme.mem_below, gradedIndex_cells, gradedIndex_cells]
    fin_cases c <;> fin_cases d <;> first | decide | (exfalso; revert hc hd; decide)
  rw [Scheme.rowAt_of_mem hmem]
  fin_cases c <;> fin_cases d <;> first | rfl | (exfalso; revert hc hd; decide)

/-- **The doubled coface of `P` is a gated reading extension for no gate and readers**, at either
cap of grade `2` (the two cells of full scope, both `⊤`).  A reader is a copy over a cell `c` of
full scope, which would have to read both cells of full scope, labelled `⊤`, as it reads the cap;
the rows of `P` read them as `3` and `2`.  The failing clause is `readers`. -/
theorem not_isGatedReadingExtension_doubledApex (ξ : Ordinal.{u}) {b : Fin 5}
    (hb : cellGrade b = 2) (G : Fin (doubledP (blockStage (ξ + 1))).card)
    (S : Set (Fin (doubledP (blockStage (ξ + 1))).card)) :
    ¬ IsGatedReadingExtension (P (blockStage (ξ + 1))) Fin.castSuccEmb (P (blockStage (ξ + 1)))
      b (doubledP (blockStage (ξ + 1))).toScheme G S := by
  intro h
  obtain ⟨c, hc, hread⟩ := Seed.IsGatedReadingExtension.exists_readsOwnCellThroughCap_doubledApex
    (seedP (blockStage (ξ + 1))) rfl (isLegal_P _) (b := b) hb h
  have hc2 : cellGrade c = 2 := congrArg Prod.snd hc
  -- the cell of full scope other than the cap
  obtain ⟨j, hjb, hj2⟩ : ∃ j : Fin 5, j ≠ b ∧ cellGrade j = 2 := by
    fin_cases b
    all_goals first | (exfalso; revert hb; decide) | exact ⟨3, by decide, rfl⟩ |
      exact ⟨4, by decide, rfl⟩
  have hjs : Fin.last 1 ∈ cellScope j := by
    fin_cases j <;> first | decide | (exfalso; revert hj2; decide)
  have hjl : (P (blockStage (ξ + 1))).label j = ⊤ := by
    fin_cases j <;> first | rfl | (exfalso; revert hj2; decide)
  have heq := (hread j hjs).2.1 hjl
  change (P (blockStage (ξ + 1))).rowAt c j = (P (blockStage (ξ + 1))).rowAt c b at heq
  rw [rowAt_P hc2 hj2, rowAt_P hc2 hb] at heq
  rcases eq_three_or_four hc2 with rfl | rfl <;> rcases eq_three_or_four hb with rfl | rfl <;>
    rcases eq_three_or_four hj2 with rfl | rfl <;>
    first | exact hjb rfl | (simp at heq)

end GatedExtensionCounterexample

/-- **The requirement on the doubling design is false at every stage**: at the private type `P`
with the cap `3` (a graded cap for the self-donor, every label of `P` being `⊥` or `⊤`), the doubled
coface is a gated reading extension for no gate and readers
(`GatedExtensionCounterexample.not_isGatedReadingExtension_doubledApex`).  This refutes the
doubling design as a universal source of gated readings at the self-donor, not (R4). -/
theorem StageType.not_hasDoubledGatedReadings (ξ : Ordinal.{u}) :
    ¬ StageType.HasDoubledGatedReadings ξ := by
  intro h
  have hcap : IsGradedCap ξ (GatedExtensionCounterexample.P (blockStage (ξ + 1)))
      (GatedExtensionCounterexample.P (blockStage (ξ + 1))) 0 (3 : Fin 5) := by
    refine ⟨le_top, show 1 < 2 by omega, ?_, fun j o hj ↦ ?_⟩
    · change (0 : Ordinal.{u}) < blockStage ξ + ((2 : ℕ) : Ordinal.{u})
      exact lt_of_lt_of_le (by exact_mod_cast Nat.two_pos) le_add_self
    · exfalso
      fin_cases j <;>
        first | exact WithBot.bot_ne_coe hj | exact WithTop.top_ne_coe (WithBot.coe_injective hj)
  obtain ⟨G, S, hGS⟩ := h (GatedExtensionCounterexample.P (blockStage (ξ + 1)))
    (GatedExtensionCounterexample.isLegal_P _) _
    (restrictFace_of_mem _ _ (GatedExtensionCounterexample.mem_faces_castSuccEmb _)) 0
    (3 : Fin 5) hcap
  exact GatedExtensionCounterexample.not_isGatedReadingExtension_doubledApex ξ (b := 3) rfl G S
    hGS

end VaughtConjecture

end

-- VaughtConjecture.Extension.GatedExtensionRequests
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Label.Visibility

/-!
# The request data at the private type `P` of the gated extension counterexample

Roadmap, Layer 3, 3.3 (the private cap and the decoder of (R4)).

The private type `P` of `GatedExtensionCounterexample` lives on two points (cells `0`, `1`, `2`
dead, of grade `1`; cells `3`, `4` of full scope and grade `2`).  A state with the self-donor is a
pair `(sL, sR)` of functions on the cells of `P`, on the private copy and on the donor copy.

* The donor cells requested `⊥` (`GatedExtensionCounterexample.selfZ`, the dead cells `1`, `2` on
  the new point) and requested high (`GatedExtensionCounterexample.selfT`, the cells `3`, `4`).
* The bottom class of the private side (`GatedExtensionCounterexample.InBottomClassP`), capped
  correctness (`GatedExtensionCounterexample.IsCapCorrectP`) and admission
  (`GatedExtensionCounterexample.IsAdmittedP`).
* With the marker at the cap, correctness is the capped reading of the high cells
  (`GatedExtensionCounterexample.isCapCorrectP_self_iff`); the capped reading gives correctness
  with every marker (`GatedExtensionCounterexample.isCapCorrectP_of_le`).

These are the one definition of the request data at `P`, read as `CapRequests` in
`VaughtConjecture.Extension.CapRequestsExamples` and used by the capped-correctness results of
`VaughtConjecture.Continuation.StableRecoveryCapCorrectness`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.GatedExtensionCounterexample

open Finset Label

/-- The donor cells requested `⊥`: the dead cells on the new point. -/
def selfZ : Finset (Fin 5) := {1, 2}

/-- The donor cells requested high: the two cells of full scope. -/
def selfT : Finset (Fin 5) := {3, 4}

/-- **The bottom class** of the private side: `⊥` exactly at the dead cells. -/
def InBottomClassP (sL : Fin 5 → Label.{u}) : Prop :=
  ∀ d, sL d = ⊥ ↔ d ∈ ({0, 1, 2} : Finset (Fin 5))

/-- **Capped correctness** of a state (`sL` on the private copy, `sR` on the donor copy) for the
cap `C`, the marker `a` and the marker offset `R`, at the threshold `N = 2`: the requested-`⊥` cells
are `⊥` below the cap, and the high cells lie at least at the replaced marker, below the cap. -/
def IsCapCorrectP (C a : Fin 5) (R : ℕ) (sL sR : Fin 5 → Label.{u}) : Prop :=
  (∀ z ∈ selfZ, min (sR z) (sL C) = ⊥) ∧
    ∀ y ∈ selfT, min (visibilityReplace 2 R (sL a)) (sL C) ≤ min (sR y) (sL C)

/-- **Admission**: a state is admitted when it is correct as soon as its private side is in the
bottom class. -/
def IsAdmittedP (C a : Fin 5) (R : ℕ) (sL sR : Fin 5 → Label.{u}) : Prop :=
  InBottomClassP sL → IsCapCorrectP C a R sL sR

variable {C a : Fin 5} {R : ℕ} {sL sR : Fin 5 → Label.{u}}

/-- **With the marker at the cap, correctness is the capped reading** of the high cells, when the
cap's value is self-visible at `N = 2`. -/
theorem isCapCorrectP_self_iff (hC : IsSelfVisible 2 (sL C)) :
    IsCapCorrectP C C R sL sR ↔
      (∀ z ∈ selfZ, min (sR z) (sL C) = ⊥) ∧ ∀ y ∈ selfT, sL C ≤ sR y := by
  rw [IsCapCorrectP, hC.visibilityReplace_eq, min_self]
  refine and_congr Iff.rfl (forall₂_congr fun y _ ↦ ?_)
  exact ⟨fun h ↦ (h.trans (min_le_left _ _)), fun h ↦ le_min h le_rfl⟩

/-- **The capped reading gives correctness** with every marker and offset. -/
theorem isCapCorrectP_of_le (hZ : ∀ z ∈ selfZ, min (sR z) (sL C) = ⊥)
    (hT : ∀ y ∈ selfT, sL C ≤ sR y) : IsCapCorrectP C a R sL sR :=
  ⟨hZ, fun y hy ↦ (min_le_right _ _).trans (le_min (hT y hy) le_rfl)⟩

end VaughtConjecture.GatedExtensionCounterexample

end

-- VaughtConjecture.Continuation.StableRecoveryCapCorrectness
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryDoubledGate
-- import VaughtConjecture.Extension.GatedExtensionRequests

/-!
# Capped correctness at the private type `P`, for the self-donor

Roadmap, Layer 3, 3.3 (the private cap and the decoder of (R4)) and 3.1 (a completion whose
catalogue at the reading grade is restricted); the refutation
`GatedExtensionCounterexample.not_isGatedReadingExtension_doubledApex` of
`VaughtConjecture.Continuation.StableRecoveryDoubledGate`.

**The request data at `P`.**  The input is the private type `P` on two points (cells `0`, `1`,
`2` dead, of grade `1`; cells `3`, `4` of full scope and grade `2`, both labelled `⊤`), with
`f = Fin.castSuccEmb` and the self-donor `D = P`.  A **state** at the reading grade `N = 2` is the
row, on the old cells, of a cell of full scope and grade `2` of a completion of the seed of `P`
with itself.  Its values at the copies of the cells of `P` along the first coatom (the private
copy) and along the second (the donor copy) are two functions `sL`, `sR` on the cells of `P`.

* the cap `C` is `3` or `4` (grade `N = 2`); the marker `a` is a cell of grade `N` below the cap
  (`3` or `4`); the marker offset is any `R` (the request asks `R < N`; no value used below
  depends on it);
* the donor's cells requested `⊥` are `Z = {1, 2}`, the cells requested high are `T = {3, 4}`, and
  no cell is requested at a proper ordinal (`F = ∅`, so no reference is needed);
* the bottom class of the private side (`GatedExtensionCounterexample.InBottomClassP`): `⊥`
  exactly at the dead cells `0`, `1`, `2`.

Capped correctness (`GatedExtensionCounterexample.IsCapCorrectP`) asks `min (sR z) (sL C) = ⊥` for
`z ∈ Z`, and `min (vr_N^R (sL a)) (sL C) ≤ min (sR y) (sL C)` for `y ∈ T`; a state is admitted
(`GatedExtensionCounterexample.IsAdmittedP`) when it is correct as soon as its private side is in
the bottom class.

**Results** (compiled in this repository).

* `GatedExtensionCounterexample.isCapCorrectP_self_iff`: with the marker at the cap, and the
  cap's value self-visible at `N` (as every value of a row at its own cell is), capped
  correctness is the **capped reading** of the high cells: `sL C ≤ sR y` for `y ∈ T`.  With any
  marker, the capped reading implies correctness (`isCapCorrectP_of_le`).
* The two cells of full scope and grade `2` of the doubled coface have the states
  `(row_P c, row_P c)` for `c = 3, 4` (`Seed.rowAt_doubledApex_left`,
  `Seed.rowAt_doubledApex_right`, `rowAt_P_three`, `rowAt_P_four`); both fail the uncapped
  reading that defeats the readers of `not_isGatedReadingExtension_doubledApex`
  (`not_readsBoth_rowAt_P`).  Under admission:
  * the copy over the cap is **not admitted** when the marker is the cap
    (`not_isAdmittedP_rowAt_self`): it reads the other full cell at `2`, below its own value `3`;
  * it **is admitted** when the marker is the other full cell (`isAdmittedP_rowAt_self_of_ne`);
  * the copy over the other full cell is admitted for every marker and offset
    (`isAdmittedP_rowAt_other`): it reads both high cells at least as the cap.

  So the restricted catalogue does not drop exactly the states that defeat the uncapped reading:
  with the marker at the cap it drops exactly the copy over the cap, the one state failing the
  capped reading; with the other marker it drops neither.
* `exists_admitted_reader_P` (**feasibility at `P`**): the state `sL = (⊥, ⊥, ⊥, 3, 2)`,
  `sR = (⊥, ⊥, ⊥, 3, 3)` is lawful on each face, coded, agrees at the shared cell, is in the bottom
  class, is admitted for the cap `3` with every marker and offset, and reads both high cells of
  the donor exactly as the cap (uncapped).  Compiled in later files: that the glued state is
  lawful on the amalgam (`GatedExtensionCounterexample.exists_isLawful_glue_reader_P`, through
  `Seed.exists_isLawful_glue`, in `VaughtConjecture.Continuation.StableRecoveryAdmittedLift`), and,
  with the marker at the cap, a bountiful layer of admitted states at `P`
  (`GatedExtensionCounterexample.isBountiful_admittedLayerP`, in
  `VaughtConjecture.Continuation.StableRecoveryAdmittedBountiful`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

/-! ### The rows of the doubled coface at the copies -/

namespace Seed

variable {α : Ordinal.{u}} (I : Seed.{u} α 1) (hLR : I.left = I.right) (hI : I.left.IsLegal)

/-- A copy of full scope and grade `2` reads the private copy of a cell of `T` as the cell under
it reads that cell in `T`. -/
theorem rowAt_doubledApex_left {x : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2))
    (z : Fin I.left.card) :
    (I.doubledApex hLR hI).rowAt x.castSucc
        (I.old hLR (StageType.faceCell I.restrictFace_left z)).castSucc =
      I.left.rowAt (I.doubledCell hLR x) z := by
  rw [I.rowAt_doubledApex_castSucc hLR hI (I.mem_below_of_gradedIndex_eq hLR hx _),
    doubledCell_old, doublingCell_faceCell_left]

/-- A copy of full scope and grade `2` reads the donor copy of a cell of `T` as the cell under it
reads that cell in `T`. -/
theorem rowAt_doubledApex_right {x : Fin (I.doubled hLR).card}
    (hx : (I.doubled hLR).toCellScheme.gradedIndex x = ((univ : Finset (Fin 3)), 2))
    (z : Fin I.left.card) :
    (I.doubledApex hLR hI).rowAt x.castSucc
        (I.old hLR (StageType.faceCell (I.restrictFace_right_left hLR) z)).castSucc =
      I.left.rowAt (I.doubledCell hLR x) z := by
  rw [I.rowAt_doubledApex_castSucc hLR hI (I.mem_below_of_gradedIndex_eq hLR hx _),
    doubledCell_old, doublingCell_faceCell_right]

end Seed

namespace GatedExtensionCounterexample

variable {C a : Fin 5} {R : ℕ} {sL sR : Fin 5 → Label.{u}}

/-! ### The rows of the full cells of `P` -/

/-- The row of the full cell `3` of `P`: `3` at itself, `2` at the other full cell, `⊥` at the dead
cells. -/
theorem rowAt_P_three {β : Ordinal.{u}} :
    (P β).rowAt (3 : Fin 5) = labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u}) := by
  funext (d : Fin 5)
  have hmem : d ∈ (P β).toCellScheme.below ((P β).toCellScheme.gradedIndex (3 : Fin 5)) := by
    change d ∈ cells.below (cells.gradedIndex 3)
    rw [CellScheme.mem_below, gradedIndex_cells, gradedIndex_cells]
    fin_cases d <;> decide
  rw [Scheme.rowAt_of_mem hmem]
  fin_cases d <;> rfl

/-- The row of the full cell `4` of `P`. -/
theorem rowAt_P_four {β : Ordinal.{u}} :
    (P β).rowAt (4 : Fin 5) = labelling ((2 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) := by
  funext (d : Fin 5)
  have hmem : d ∈ (P β).toCellScheme.below ((P β).toCellScheme.gradedIndex (4 : Fin 5)) := by
    change d ∈ cells.below (cells.gradedIndex 4)
    rw [CellScheme.mem_below, gradedIndex_cells, gradedIndex_cells]
    fin_cases d <;> decide
  rw [Scheme.rowAt_of_mem hmem]
  fin_cases d <;> rfl

private theorem two_lt_three : ((2 : ℕ) : Label.{u}) < ((3 : ℕ) : Label.{u}) :=
  natCast_label_lt.mpr (by decide)

/-- The rows of the full cells are in the bottom class. -/
theorem inBottomClassP_labelling {x y : ℕ} :
    InBottomClassP (labelling ((x : ℕ) : Label.{u}) ((y : ℕ) : Label.{u})) := by
  intro d
  fin_cases d <;> simp [labelling]

/-- **The full cells defeat the uncapped reading**: the row of a full cell does not read both full
cells as it reads the cap. -/
theorem not_readsBoth_rowAt_P {β : Ordinal.{u}} {c C : Fin 5} (hc : cellGrade c = 2) :
    ¬ ((P β).rowAt c (3 : Fin 5) = (P β).rowAt c C ∧
      (P β).rowAt c (4 : Fin 5) = (P β).rowAt c C) := by
  rintro ⟨h3, h4⟩
  have h := h3.trans h4.symm
  have hc' : c = 3 ∨ c = 4 := by
    fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hc; decide)
  rcases hc' with rfl | rfl
  · rw [rowAt_P_three] at h
    exact two_lt_three.ne' h
  · rw [rowAt_P_four] at h
    exact two_lt_three.ne h

private theorem selfZ_labelling {x y : ℕ} {c : Label.{u}} :
    ∀ z ∈ selfZ, min (labelling ((x : ℕ) : Label.{u}) ((y : ℕ) : Label.{u}) z) c = ⊥ := by
  intro z hz
  simp only [selfZ, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [labelling]

/-- **The copy over the cap is not admitted when the marker is the cap**: it is in the bottom
class, and reads the other full cell at `2`, below its own value `3`. -/
theorem not_isAdmittedP_rowAt_self {β : Ordinal.{u}} (hC : C = 3 ∨ C = 4) :
    ¬ IsAdmittedP C C R ((P β).rowAt C) ((P β).rowAt C) := by
  intro h
  rcases hC with rfl | rfl
  · rw [rowAt_P_three] at h
    have hc := (isCapCorrectP_self_iff (by simp [labelling])).mp (h inBottomClassP_labelling)
    exact absurd (hc.2 4 (by simp [selfT])) (not_le.mpr two_lt_three)
  · rw [rowAt_P_four] at h
    have hc := (isCapCorrectP_self_iff (by simp [labelling])).mp (h inBottomClassP_labelling)
    exact absurd (hc.2 3 (by simp [selfT])) (not_le.mpr two_lt_three)

/-- **The copy over the cap is admitted when the marker is the other full cell**: the replaced
marker is `2`, at most every value of the row at the high cells. -/
theorem isAdmittedP_rowAt_self_of_ne {β : Ordinal.{u}} (hC : C = 3 ∨ C = 4)
    (ha : a = 3 ∨ a = 4) (haC : a ≠ C) :
    IsAdmittedP C a R ((P β).rowAt C) ((P β).rowAt C) := by
  intro _
  have hv : visibilityReplace 2 R ((2 : ℕ) : Label.{u}) = ((2 : ℕ) : Label.{u}) :=
    IsSelfVisible.visibilityReplace_eq (by simp) R
  have hle : ((2 : ℕ) : Label.{u}) ≤ (3 : ℕ) := two_lt_three.le
  rcases hC with rfl | rfl <;> rcases ha with rfl | rfl
  · exact absurd rfl haC
  · rw [rowAt_P_three]
    refine ⟨selfZ_labelling, fun y hy ↦ ?_⟩
    simp only [selfT, mem_insert, mem_singleton] at hy
    change min (visibilityReplace 2 R ((2 : ℕ) : Label.{u})) ((3 : ℕ) : Label.{u}) ≤
      min _ ((3 : ℕ) : Label.{u})
    rw [hv, min_eq_left hle]
    rcases hy with rfl | rfl
    · exact le_min hle hle
    · exact le_min le_rfl hle
  · rw [rowAt_P_four]
    refine ⟨selfZ_labelling, fun y hy ↦ ?_⟩
    simp only [selfT, mem_insert, mem_singleton] at hy
    change min (visibilityReplace 2 R ((2 : ℕ) : Label.{u})) ((3 : ℕ) : Label.{u}) ≤
      min _ ((3 : ℕ) : Label.{u})
    rw [hv, min_eq_left hle]
    rcases hy with rfl | rfl
    · exact le_min le_rfl hle
    · exact le_min hle hle
  · exact absurd rfl haC

/-- **The copy over the other full cell is admitted** for every marker and offset: its value at
the cap is `2`, and it reads both high cells at least at `2`. -/
theorem isAdmittedP_rowAt_other {β : Ordinal.{u}} {c : Fin 5} (hC : C = 3 ∨ C = 4)
    (hc : c = 3 ∨ c = 4) (hcC : c ≠ C) :
    IsAdmittedP C a R ((P β).rowAt c) ((P β).rowAt c) := by
  intro _
  have hle : ((2 : ℕ) : Label.{u}) ≤ (3 : ℕ) := two_lt_three.le
  rcases hC with rfl | rfl <;> rcases hc with rfl | rfl
  · exact absurd rfl hcC
  · rw [rowAt_P_four]
    refine isCapCorrectP_of_le selfZ_labelling fun y hy ↦ ?_
    simp only [selfT, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact hle
  · rw [rowAt_P_three]
    refine isCapCorrectP_of_le selfZ_labelling fun y hy ↦ ?_
    simp only [selfT, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hle
    · exact le_rfl
  · exact absurd rfl hcC

/-! ### Feasibility of an admitted reader at `P` -/

/-- **An admitted reader at `P`**, for the cap `3`: the state with private side `(⊥, ⊥, ⊥, 3, 2)`
and donor side `(⊥, ⊥, ⊥, 3, 3)` is lawful on each face, coded, agrees at the shared cell `0`, is
in the bottom class, is admitted for every marker and offset, and reads both high cells of the
donor exactly as the cap. -/
theorem exists_admitted_reader_P :
    ∃ sL sR : Fin 5 → Label.{u}, rows.{u}.IsLawful sL ∧ rows.{u}.IsLawful sR ∧ sL 0 = sR 0 ∧
      (∀ d, sL d < ((ω ^ 2 : Ordinal.{u}) : Label.{u})) ∧
      (∀ d, sR d < ((ω ^ 2 : Ordinal.{u}) : Label.{u})) ∧ InBottomClassP sL ∧
      (∀ a R, IsAdmittedP 3 a R sL sR) ∧ sR 3 = sL 3 ∧ sR 4 = sL 3 := by
  have hR : rows.{u}.IsLawful fun d ↦ min (labelling (⊤ : Label.{u}) ⊤ d) ((3 : ℕ) : Label.{u}) :=
    isLawful_labelling_top_top.min_const_of_isSelfVisible (K := 2)
      (fun d ↦ by fin_cases d <;> decide) (by simp)
  have hRe : (fun d ↦ min (labelling (⊤ : Label.{u}) ⊤ d) ((3 : ℕ) : Label.{u})) =
      labelling ((3 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) := by
    funext d
    fin_cases d <;> simp [labelling]
  rw [hRe] at hR
  -- the values `2` and `3` are coded: they are values of the rows of `P`
  have h3 : ((3 : ℕ) : Label.{u}) < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) :=
    isCoded_S.{u} (3 : Fin 5) ⟨(3 : Fin 5), by
      change (3 : Fin 5) ∈ cells.below (cells.gradedIndex 3)
      exact CellScheme.mem_below_gradedIndex _ _⟩
  have h2 : ((2 : ℕ) : Label.{u}) < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) :=
    isCoded_S.{u} (3 : Fin 5) ⟨(4 : Fin 5), by
      change (4 : Fin 5) ∈ cells.below (cells.gradedIndex 3)
      rw [CellScheme.mem_below, gradedIndex_cells, gradedIndex_cells]; decide⟩
  have hbot : (⊥ : Label.{u}) < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) := WithBot.bot_lt_coe _
  refine ⟨labelling (3 : ℕ) (2 : ℕ), labelling (3 : ℕ) (3 : ℕ), isLawful_labelling_three_two, hR,
    rfl, fun d ↦ ?_, fun d ↦ ?_, inBottomClassP_labelling, fun a R _ ↦ ?_, rfl, rfl⟩
  · fin_cases d <;> simp only [labelling] <;> first | exact hbot | exact h3 | exact h2
  · fin_cases d <;> simp only [labelling] <;> first | exact hbot | exact h3
  · refine isCapCorrectP_of_le selfZ_labelling fun y hy ↦ ?_
    simp only [selfT, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> exact le_rfl

end GatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryAdmittedLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryCapCorrectness

/-!
# Admitted states at `P`: gluing on the amalgam, and the raise forced on lifts

Roadmap, Layer 3, 3.1 (a completion whose catalogue at the reading grade is restricted) and 3.3;
the capped correctness at the private type `P` of
`VaughtConjecture.Continuation.StableRecoveryCapCorrectness`.

**Gluing** (`Seed.exists_isLawful_glue`, in
`VaughtConjecture.Continuation.SourceGapDoubledAmalgam`, with `Scheme.isLawfulBelow_faceCell_iff`
in `VaughtConjecture.Stage.Scheme`).  For a seed whose two coatom types are equal (`T`), two
lawful labellings `sL`, `sR` of `T` agreeing at the cells of `T` avoiding the last point glue to a
lawful labelling of the amalgam, `sL` on the copies along the first coatom and `sR` on the copies
along the second: lawful below each coatom pair through the faces
(`Scheme.isLawfulBelow_faceCell_iff`), and every cell of the amalgam lies on a coatom
(`CellScheme.Rows.IsLawfulBelow.glue`).  At `P`
(`GatedExtensionCounterexample.exists_isLawful_glue_reader_P`): the admitted reader state
`(⊥, ⊥, ⊥, 3, 2 | ⊥, ⊥, ⊥, 3, 3)` is a lawful labelling of the amalgam of the seed of `P` with
itself.

**Recognition at an admitted reader** (`CellScheme.Rows.le_of_row_le_of_locality`,
`GatedExtensionCounterexample.le_of_isAdmittedP_reader`).  If a cell `u` reads `c` at most as it
reads `y` (equal grades), every labelling satisfying locality at `u` with `q c ≤ q u` has
`q c ≤ q y`.  At `P`, with the cap `3` and the marker at the cap: a cell whose row on the old cells
is an admitted state in the bottom class reads the donor's high cells at least as the private cap,
so every lawful labelling that availability lifts above the private cap at that cell has the
donor's high cells at least the private cap.

**The raise forced on the private-coatom lift** (`CellScheme.Rows.le_of_capped_readers`, compiled
for any rows).  If every cell of graded index `(univ, 2)` lifted above the private cap reads the
donor's high cells at least as the cap (admission in the bottom class, marker at the cap), then
every labelling lawful below `(univ, 2)` has the donor's high cells at least the private cap.  So
in a layer of admitted states every lift of `P`'s lawful `(3, 2)` from the private coatom has the
donor's high cells at least `3`: the symmetric fill
`(3, 2 | 3, 2)` that the doubling uses for this lift is excluded
(`GatedExtensionCounterexample.not_isAdmittedP_rowAt_self`), and the lift must raise the donor side,
for instance to `(3, 3)`, which is an admitted, lawful glued state.  Whether a layer of admitted
states is bountiful (the lifts from both coatoms at every cap, with the cross rows of a sheet
layer) is not decided here: the compiled sheet-layer extensions
(`Scheme.extendsFromBoundary_bot_sheetLayer`) take every catalogue entry as a template, which an
admitted layer does not have.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

/-! ### Recognition at a reader -/

namespace CellScheme.Rows

variable {ι α : Type*} [Finite ι] {D : CellScheme ι α} {R : D.Rows.{u}} {q : ι → Label.{u}}

omit [Finite ι] in
/-- **Recognition at a reader**: if `u` reads `c` at most as it reads `y`, and `y` has grade at
most that of `c`, then every labelling satisfying locality at `u` with `q c ≤ q u` has
`q c ≤ q y`. -/
theorem le_of_row_le_of_locality {u : ι}
    (hloc : TransformsTo (fun d : D.below (D.gradedIndex u) ↦ D.grade d) (R.row u)
      fun d ↦ min (q d) (q u))
    {c y : D.below (D.gradedIndex u)} (hg : D.grade y ≤ D.grade c) (hrow : R.row u c ≤ R.row u y)
    (hcu : q c ≤ q u) : q c ≤ q y := by
  have h := hloc.le_of_le hrow hg
  rw [min_eq_left hcu] at h
  exact h.trans (min_le_left _ _)

omit [Finite ι] in
/-- **The raise is forced in a layer of capped readers.**  Let `w` be lawful below `Y`, with a cell
`G` of graded index `Y` below `Y`, and a cell `c` (the private cap) with scope in that of `G` and
the grade of `G`.  Suppose every cell `u` of graded index `Y` with `w c ≤ w u` reads the cells
`y₃`, `y₄` (of grade at most that of `c`) at least as it reads `c` (the capped reading, which is
admission in the bottom class with the marker at the cap,
`GatedExtensionCounterexample.isCapCorrectP_self_iff`).  Then `w c ≤ w y₃` and `w c ≤ w y₄`:
availability against `G` reaches such a cell, and locality there transfers the reading. -/
theorem le_of_capped_readers {Y : Finset α × ℕ} {w : ι → Label.{u}}
    (hw : R.IsLawfulBelow Y fun d ↦ w d) {G : ι} (hG : G ∈ D.below Y)
    {c y₃ y₄ : ι} (hcs : D.scope c ⊆ D.scope G) (hcg : D.grade c = D.grade G)
    (hread : ∀ u, D.gradedIndex u = D.gradedIndex G → w c ≤ w u →
      ∃ (hc : c ∈ D.below (D.gradedIndex u)) (h₃ : y₃ ∈ D.below (D.gradedIndex u))
        (h₄ : y₄ ∈ D.below (D.gradedIndex u)), D.grade y₃ ≤ D.grade c ∧
          D.grade y₄ ≤ D.grade c ∧ R.row u ⟨c, hc⟩ ≤ R.row u ⟨y₃, h₃⟩ ∧
            R.row u ⟨c, hc⟩ ≤ R.row u ⟨y₄, h₄⟩) :
    w c ≤ w y₃ ∧ w c ≤ w y₄ := by
  obtain ⟨-, hloc, havail⟩ := isLawfulBelow_iff_forall.mp hw
  obtain ⟨u, hu, hcu⟩ := havail c G hG hcs hcg
  have huY : u ∈ D.below Y := by
    rw [CellScheme.mem_below, hu]
    exact hG
  obtain ⟨hc, h₃, h₄, hg₃, hg₄, hr₃, hr₄⟩ := hread u hu hcu
  exact ⟨le_of_row_le_of_locality (q := w) (c := ⟨c, hc⟩) (y := ⟨y₃, h₃⟩) (hloc u huY) hg₃
      hr₃ hcu,
    le_of_row_le_of_locality (q := w) (c := ⟨c, hc⟩) (y := ⟨y₄, h₄⟩) (hloc u huY) hg₄ hr₄ hcu⟩

end CellScheme.Rows

namespace GatedExtensionCounterexample

/-- **The admitted reader state is a lawful labelling of the amalgam** of the seed of `P` with
itself: `(⊥, ⊥, ⊥, 3, 2)` on the private copy and `(⊥, ⊥, ⊥, 3, 3)` on the donor copy. -/
theorem exists_isLawful_glue_reader_P (β : Ordinal.{u}) :
    ∃ w : Fin (seedP β).amalgam.card → Label.{u}, (seedP β).amalgam.rows.IsLawful w ∧
      (∀ z, w (StageType.faceCell (seedP β).restrictFace_left z) =
        labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u}) z) ∧
      ∀ z, w (StageType.faceCell ((seedP β).restrictFace_right_left rfl) z) =
        labelling ((3 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) z := by
  obtain ⟨sL, sR, hL, hR, -, -, -, -, -, -, -⟩ := exists_admitted_reader_P.{u}
  have hR' : rows.{u}.IsLawful (labelling ((3 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u})) := by
    have h := isLawful_labelling_top_top.{u}.min_const_of_isSelfVisible (K := 2)
      (c := ((3 : ℕ) : Label.{u})) (fun d ↦ by fin_cases d <;> decide) (by simp)
    convert h using 1
    funext d
    fin_cases d <;> simp [labelling]
  refine (seedP β).exists_isLawful_glue rfl isLawful_labelling_three_two hR' ?_
  change ∀ z : Fin 5, Fin.last 1 ∉ cellScope z →
    labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u}) z =
      labelling ((3 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) z
  intro z hz
  fin_cases z
  · rfl
  all_goals exact absurd (by decide) hz

/-- **Recognition at an admitted reader of `P`** (cap `3`, marker at the cap).  Let a cell `u` read
the private cap `c₃` and the donor's high cells `y₃`, `y₄` (all of grade `2`) as an admitted state
`(sL, sR)` in the bottom class, with `sL 3` self-visible at `2`.  Every labelling satisfying
locality at `u` with `q c₃ ≤ q u` has the donor's high cells at least the private cap. -/
theorem le_of_isAdmittedP_reader {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}}
    {q : ι → Label.{u}} {u : ι}
    (hloc : TransformsTo (fun d : D.below (D.gradedIndex u) ↦ D.grade d) (R.row u)
      fun d ↦ min (q d) (q u))
    {c₃ y₃ y₄ : D.below (D.gradedIndex u)} (hg₃ : D.grade y₃ ≤ D.grade c₃)
    (hg₄ : D.grade y₄ ≤ D.grade c₃) {sL sR : Fin 5 → Label.{u}} {R' : ℕ}
    (hc : R.row u c₃ = sL 3) (hy₃ : R.row u y₃ = sR 3) (hy₄ : R.row u y₄ = sR 4)
    (hadm : IsAdmittedP 3 3 R' sL sR) (hclass : InBottomClassP sL)
    (hvis : IsSelfVisible 2 (sL 3)) (hcu : q c₃ ≤ q u) :
    q c₃ ≤ q y₃ ∧ q c₃ ≤ q y₄ := by
  have hT := ((isCapCorrectP_self_iff hvis).mp (hadm hclass)).2
  exact ⟨CellScheme.Rows.le_of_row_le_of_locality hloc hg₃
      (by rw [hc, hy₃]; exact hT 3 (by simp [selfT])) hcu,
    CellScheme.Rows.le_of_row_le_of_locality hloc hg₄
      (by rw [hc, hy₄]; exact hT 4 (by simp [selfT])) hcu⟩

end GatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryAdmittedLayerP
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AdmittedFieldLayerLift
-- import VaughtConjecture.Continuation.StableRecoveryAdmittedLift

/-!
# The admitted field layer at `P`, and the first instances of its provision

Roadmap, Layer 3, 3.1, (R6) (the completion below the full grade with a restricted catalogue at the
reading grades), 3.3; the admitted field layer of `VaughtConjecture.Extension.AdmittedFieldLayer`
and the capped correctness at `P` of
`VaughtConjecture.Continuation.StableRecoveryCapCorrectness`.

**Extension through a field layer on a sub-catalogue, by a chosen template**
(`VaughtConjecture.Extension.AdmittedFieldLayerLift`).  The lifts of the canonical field layer
extend a boundary labelling by the field row of the orbit code of the labelling itself.  On a
sub-catalogue `C` the same proofs go through as soon as that orbit code lies in `C`:

* `Scheme.exists_isLawfulBelow_fieldLayerOn` (cap `⊥`): a labelling `p` lawful below `(univ, k)`
  whose orbit code is in `C` extends, unchanged at the old cells, to a labelling lawful below
  `(univ, k)` in the field layer on `C`;
* `Scheme.exists_extension_fieldLayerOn` (short positive cap `h`): if moreover `p` agrees with a
  member `a` of `C` capped at `h`, the extension agrees with the field row of `a` capped at `h`.

So the provision for a boundary state is met by **choosing** a lawful extension (the fill) whose
orbit code is admitted.

**The admitted layer at `P`** (`GatedExtensionCounterexample.admittedLayerP`).  Over the seed of
`P` with itself, the lower scheme is the doubled lower layer (`Seed.doubledLower`: the amalgam and
one copy of full scope of `P`'s dead cell of graded index `(univ, 1)`), and the layer at the grade
`2` is the admitted field layer (`Scheme.admittedFieldLayer`) for the admission `admissionP`: in the
bottom class of the private copy, capped correctness for the cap `3` with the marker at the cap
(`GatedExtensionCounterexample.IsCapCorrectP`).

* **Cap `⊥`** (`GatedExtensionCounterexample.exists_lift_bot_admittedLayerP`): the raised fill
  `(⊥, ⊥, ⊥, 3, 2 | ⊥, ⊥, ⊥, 3, 3)` (`GatedExtensionCounterexample.exists_fillP`) is lawful on the
  lower scheme, its orbit code is admitted (`GatedExtensionCounterexample.admissionP_orbitCode`),
  and so some labelling lawful below `(univ, 2)` in the admitted layer reads `P`'s lawful `(3, 2)`
  on the private copy (and `(3, 3)` on the donor copy): the extension from the private coatom at
  the cap `⊥` of `(3, 2)`, by `Scheme.exists_lift_bot_admittedFieldLayer`.
* **Cap `2` against the copy `(2, 3 | 2, 3)`**
  (`GatedExtensionCounterexample.exists_lift_two_admittedLayerP`): the glued state `(2, 3 | 2, 3)`
  (the old part of the doubled copy over `4`) is lawful and its orbit code is admitted; the raised
  fill agrees with that code capped at the least grid point `2`; and some labelling lawful below
  `(univ, 2)` in the admitted layer reads `(3, 2 | 3, 3)` on the old cells and agrees with the row
  of that code capped at `2`, by `Scheme.exists_lift_admittedFieldLayer`.

Not proved here: the extension for every boundary state and every cap (the provision clause in
full at `P`), the lifts from the donor coatom, and the bountifulness of the admitted layer.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

/-! ### The admitted layer at `P` -/

namespace GatedExtensionCounterexample

variable (β : Ordinal.{u})

/-- The lower scheme over the seed of `P` with itself: the amalgam and the copy of full scope of
the dead cell of graded index `(univ, 1)`. -/
noncomputable abbrev lowerP : Scheme.{u} 3 := (seedP β).doubledLower rfl

/-- No cell of the lower scheme lies above `(univ, 2)`. -/
theorem not_univ_two_le_lowerP (d : Fin (lowerP β).card) :
    ¬ ((univ : Finset (Fin 3)), 2) ≤ (lowerP β).toCellScheme.gradedIndex d :=
  (seedP β).not_univ_two_le_doubledLower rfl d

/-- The private copy of a labelling of the lower scheme. -/
noncomputable def privP (e : Fin (lowerP β).card → Label.{u}) (z : Fin 5) : Label.{u} :=
  e (Fin.castAdd _ (StageType.faceCell (seedP β).restrictFace_left z))

/-- The donor copy of a labelling of the lower scheme. -/
noncomputable def donP (e : Fin (lowerP β).card → Label.{u}) (z : Fin 5) : Label.{u} :=
  e (Fin.castAdd _ (StageType.faceCell ((seedP β).restrictFace_right_left rfl) z))

/-- **The admission at `P`**: in the bottom class of the private copy, capped correctness for the
cap `3` with the marker at the cap (offset `0`). -/
def admissionP (e : Fin (lowerP β).card → Label.{u}) : Prop :=
  InBottomClassP (privP β e) → IsCapCorrectP 3 3 0 (privP β e) (donP β e)

/-- **The admitted layer at `P`**: the admitted field layer at the grade `2` over the lower
scheme. -/
noncomputable abbrev admittedLayerP : Scheme.{u} 3 :=
  (lowerP β).admittedFieldLayer 2 (admissionP β) (not_univ_two_le_lowerP β)

/-- The dead cells of `P` are labelled `⊥` by every `labelling`. -/
private theorem labelling_eq_bot_of_grade {a b : Label.{u}} {z : Fin 5}
    (hz : (P β).toCellScheme.grade z = 1) : labelling a b z = ⊥ := by
  change cellGrade z = 1 at hz
  fin_cases z <;> first | rfl | (exfalso; revert hz; decide)

/-- **Glued states on the lower scheme**: two lawful labellings `labelling a b`, `labelling a' b'`
of `P` glue to a labelling of the lower scheme lawful there, reading them on the private and donor
copies and `⊥` at the dead cell of full scope. -/
theorem exists_isLawful_lowerP {a b a' b' : Label.{u}} (hL : rows.{u}.IsLawful (labelling a b))
    (hR : rows.{u}.IsLawful (labelling a' b')) :
    ∃ g : Fin (lowerP β).card → Label.{u}, (lowerP β).rows.IsLawful g ∧
      privP β g = labelling a b ∧ donP β g = labelling a' b' ∧
        ∀ i, g (Fin.natAdd _ i) = ⊥ := by
  obtain ⟨w, hw, hwL, hwR⟩ := (seedP β).exists_isLawful_glue rfl hL hR (by
    change ∀ z : Fin 5, Fin.last 1 ∉ cellScope z → labelling a b z = labelling a' b' z
    intro z hz
    fin_cases z
    · rfl
    all_goals exact absurd (by decide) hz)
  -- the glued labelling is `⊥` at the cells of grade `1`
  have hw1 (d : Fin (seedP β).amalgam.card) (hd : (seedP β).amalgam.toCellScheme.grade d = 1) :
      w d = ⊥ := by
    rcases (seedP β).eq_faceCell_or rfl d with h | h
    · rw [← h, hwL]
      rw [← h, StageType.grade_faceCell] at hd
      exact labelling_eq_bot_of_grade β hd
    · rw [← h, hwR]
      rw [← h, StageType.grade_faceCell] at hd
      exact labelling_eq_bot_of_grade β hd
  have hc2 : (seedP β).left.toCellScheme.gradedIndex (2 : Fin 5) =
      ((univ : Finset (Fin 2)), 1) := by
    change cells.gradedIndex 2 = _
    rw [gradedIndex_cells]
    rfl
  obtain ⟨i₀, -⟩ := Scheme.exists_fullCell_eq (T := (seedP β).left.toScheme) (j := 1) hc2
  refine ⟨Fin.append w fun _ ↦ ⊥, Scheme.isLawful_appendFullCells (h := (seedP β).not_univ_le 1)
    ?_ (fun _ ↦ ?_) (fun i ↦ ?_)
    fun s hs ↦ ⟨i₀, ?_⟩, ?_, ?_, fun i ↦ Fin.append_right _ _ i⟩
  · convert hw using 1
    funext d
    exact Fin.append_left _ _ d
  · rw [Fin.append_right]
    exact isSelfVisible_bot _
  · convert TransformsTo.bot _ _ using 1
    funext t
    rw [Fin.append_right, min_bot_right]
  · rw [Fin.append_right]
    induction s using Fin.addCases with
    | left d =>
      rw [Fin.append_left, hw1 d (by
        rw [← Scheme.appendFullCellsScheme_grade_castAdd]; exact hs)]
    | right j => rw [Fin.append_right]
  · funext z
    exact (Fin.append_left _ _ _).trans (hwL z)
  · funext z
    exact (Fin.append_left _ _ _).trans (hwR z)

/-- The private and donor copies of the orbit code of a labelling of the lower scheme are the
orbit map applied to its private and donor copies. -/
theorem privP_orbitCode (g : Fin (lowerP β).card → Label.{u}) :
    privP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) =
      fun z ↦ orbitMap 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) g) (privP β g z) := by
  funext z
  simp only [privP, orbitCode_apply]
  rw [CellScheme.splice_of_le]
  exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans_le
    (Nat.lt_succ_iff.mp ((seedP β).grade_lt _))

/-- The donor copy of the orbit code is the orbit map applied to the donor copy. -/
theorem donP_orbitCode (g : Fin (lowerP β).card → Label.{u}) :
    donP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) =
      fun z ↦ orbitMap 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) g) (donP β g z) := by
  funext z
  simp only [donP, orbitCode_apply]
  rw [CellScheme.splice_of_le]
  exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans_le
    (Nat.lt_succ_iff.mp ((seedP β).grade_lt _))

/-- **The orbit code of a glued state reading the donor's high cells at least as the private cap
is admitted.** -/
theorem admissionP_orbitCode {g : Fin (lowerP β).card → Label.{u}}
    (hZ : donP β g 1 = ⊥ ∧ donP β g 2 = ⊥)
    (hT : privP β g 3 ≤ donP β g 3 ∧ privP β g 3 ≤ donP β g 4) :
    admissionP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) := by
  intro _
  rw [privP_orbitCode, donP_orbitCode]
  refine isCapCorrectP_of_le (fun z hz ↦ ?_) fun y hy ↦ ?_
  · simp only [selfZ, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp [hZ.1]
    · simp [hZ.2]
  · simp only [selfT, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact monotone_orbitMap 2 _ hT.1
    · exact monotone_orbitMap 2 _ hT.2

/-- `labelling 3 3` is lawful: the labelling `⊤ ⊤` capped at `3`. -/
theorem isLawful_labelling_three_three :
    rows.{u}.IsLawful (labelling ((3 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u})) := by
  have h := isLawful_labelling_top_top.{u}.min_const_of_isSelfVisible (K := 2)
    (c := ((3 : ℕ) : Label.{u})) (fun d ↦ by fin_cases d <;> decide) (by simp)
  convert h using 1
  funext d
  fin_cases d <;> simp [labelling]

/-- The **raised fill** at `P`: `(⊥, ⊥, ⊥, 3, 2)` on the private copy, `(⊥, ⊥, ⊥, 3, 3)` on the
donor copy, `⊥` at the dead cell of full scope; lawful on the lower scheme. -/
theorem exists_fillP : ∃ g : Fin (lowerP β).card → Label.{u}, (lowerP β).rows.IsLawful g ∧
    privP β g = labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u}) ∧
    donP β g = labelling ((3 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) ∧
      ∀ i, g (Fin.natAdd _ i) = ⊥ :=
  exists_isLawful_lowerP β isLawful_labelling_three_two isLawful_labelling_three_three

/-- The cells of the lower scheme have grade at most `2`. -/
theorem grade_lowerP_le (d : Fin (lowerP β).card) : (lowerP β).toCellScheme.grade d ≤ 2 := by
  induction d using Fin.addCases with
  | left a =>
    exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans_le
      (Nat.lt_succ_iff.mp ((seedP β).grade_lt _))
  | right i =>
    rw [Scheme.appendFullCellsScheme_grade_natAdd]
    omega

/-- **The private-coatom extension of `(3, 2)` at the cap `⊥` in the admitted layer at `P`**: some
labelling lawful below `(univ, 2)` in the admitted layer reads `P`'s lawful `(3, 2)` on the private
copy and `(3, 3)` on the donor copy.  The template is the orbit code of the raised fill, which is
admitted (`admissionP_orbitCode`). -/
theorem exists_lift_bot_admittedLayerP :
    ∃ v : Fin ((lowerP β).card + ((lowerP β).admittedCatalogue 2 (admissionP β)).card) →
        Label.{u},
      (admittedLayerP β).rows.IsLawfulBelow (univ, 2) (fun x ↦ v x) ∧
      (∀ z : Fin 5, v (Fin.castAdd _ (Fin.castAdd _
        (StageType.faceCell (seedP β).restrictFace_left z))) =
          labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u}) z) ∧
      ∀ z : Fin 5, v (Fin.castAdd _ (Fin.castAdd _
        (StageType.faceCell ((seedP β).restrictFace_right_left rfl) z))) =
          labelling ((3 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) z := by
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_fillP β
  obtain ⟨v, hv, hve⟩ := Scheme.exists_lift_bot_admittedFieldLayer
    (hS := not_univ_two_le_lowerP β) (A := admissionP β)
    (CellScheme.Rows.IsLawful.isLawfulBelow hg _)
    (admissionP_orbitCode β ⟨by rw [hgR]; rfl, by rw [hgR]; rfl⟩
      ⟨by rw [hgL, hgR]; exact le_rfl, by rw [hgL, hgR]; exact le_rfl⟩)
  refine ⟨v, hv, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hve _ (grade_lowerP_le β _)]
    exact congrFun hgL z
  · rw [hve _ (grade_lowerP_le β _)]
    exact congrFun hgR z

private theorem gridPoint_two_zero : gridPoint.{u} 2 0 = ((2 : ℕ) : Label.{u}) := by
  simp [gridPoint]

/-- At the least grid point `2`, the labellings with values `⊥`, `2`, `3` read alike when they are
`⊥` at the same cells. -/
private theorem min_labelling_gridPoint {a b a' b' : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : 2 ≤ a')
    (hb' : 2 ≤ b') (z : Fin 5) :
    min (labelling ((a : ℕ) : Label.{u}) ((b : ℕ) : Label.{u}) z) (gridPoint 2 0) =
      min (labelling ((a' : ℕ) : Label.{u}) ((b' : ℕ) : Label.{u}) z) (gridPoint 2 0) := by
  rw [gridPoint_two_zero]
  have hle {x : ℕ} (hx : 2 ≤ x) : ((2 : ℕ) : Label.{u}) ≤ (x : ℕ) := natCast_label_le.mpr hx
  fin_cases z
  · rfl
  · rfl
  · rfl
  · exact (min_eq_right (hle ha)).trans (min_eq_right (hle ha')).symm
  · exact (min_eq_right (hle hb)).trans (min_eq_right (hle hb')).symm

/-- **The capped extension at `P`: cap `2` against the copy `(2, 3 | 2, 3)`.**  The glued state
`(2, 3 | 2, 3)` (the old part of the doubled copy over `4`) is lawful on the lower scheme and its
orbit code is admitted; and some labelling lawful below `(univ, 2)` in the admitted layer reads the
raised fill `(3, 2 | 3, 3)` on the old cells and agrees, capped at the least grid point `2`, with
the field row of that orbit code (the row of its cell in the admitted layer). -/
theorem exists_lift_two_admittedLayerP :
    ∃ g₄ : Fin (lowerP β).card → Label.{u}, (lowerP β).rows.IsLawful g₄ ∧
      privP β g₄ = labelling ((2 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) ∧
      donP β g₄ = labelling ((2 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) ∧
      admissionP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) g₄)) ∧
      ∃ v : Fin ((lowerP β).card + ((lowerP β).admittedCatalogue 2 (admissionP β)).card) →
          Label.{u},
        (admittedLayerP β).rows.IsLawfulBelow (univ, 2) (fun x ↦ v x) ∧
        (∀ z : Fin 5, v (Fin.castAdd _ (Fin.castAdd _
          (StageType.faceCell (seedP β).restrictFace_left z))) =
            labelling ((3 : ℕ) : Label.{u}) ((2 : ℕ) : Label.{u}) z) ∧
        (∀ z : Fin 5, v (Fin.castAdd _ (Fin.castAdd _
          (StageType.faceCell ((seedP β).restrictFace_right_left rfl) z))) =
            labelling ((3 : ℕ) : Label.{u}) ((3 : ℕ) : Label.{u}) z) ∧
        ∀ x ∈ (admittedLayerP β).toCellScheme.below (univ, 2),
          min (v x) (gridPoint 2 0) = min ((lowerP β).fieldRowOn 2
            ((lowerP β).admittedCatalogue 2 (admissionP β))
            (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) g₄)) x) (gridPoint 2 0) := by
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_fillP β
  obtain ⟨g₄, hg₄, hg₄L, hg₄R, hg₄N⟩ :=
    exists_isLawful_lowerP β isLawful_labelling_two_three isLawful_labelling_two_three
  have h23 : ((2 : ℕ) : Label.{u}) ≤ (3 : ℕ) := natCast_label_le.mpr (by decide)
  have hA₄ := admissionP_orbitCode β (g := g₄) ⟨by rw [hg₄R]; rfl, by rw [hg₄R]; rfl⟩
    ⟨by rw [hg₄L, hg₄R], by rw [hg₄L, hg₄R]; exact h23⟩
  -- the raised fill agrees with the orbit code of `(2, 3 | 2, 3)` capped at `2`
  have hag (d : Fin (lowerP β).card) (_ : (lowerP β).toCellScheme.grade d ≤ 2) :
      min (g d) (gridPoint 2 0) = min (orbitCode 2 ((lowerP β).toCellScheme.splice 2
        (fun _ ↦ ⊥) g₄) d) (gridPoint 2 0) := by
    rw [min_orbitCode_gridPoint_zero, CellScheme.splice_of_le (grade_lowerP_le β d)]
    induction d using Fin.addCases with
    | right i => rw [hgN, hg₄N]
    | left a =>
      rcases (seedP β).eq_faceCell_or rfl a with h | h
      · rw [← h]
        have e1 := congrFun hgL ((seedP β).doublingCell rfl a)
        have e2 := congrFun hg₄L ((seedP β).doublingCell rfl a)
        simp only [privP] at e1 e2
        rw [e1, e2]
        exact min_labelling_gridPoint (by omega) (by omega) (by omega) (by omega) _
      · rw [← h]
        have e1 := congrFun hgR ((seedP β).doublingCell rfl a)
        have e2 := congrFun hg₄R ((seedP β).doublingCell rfl a)
        simp only [donP] at e1 e2
        rw [e1, e2]
        exact min_labelling_gridPoint (by omega) (by omega) (by omega) (by omega) _
  obtain ⟨v, hv, hve, hcap⟩ := Scheme.exists_lift_admittedFieldLayer
    (hS := not_univ_two_le_lowerP β) (A := admissionP β)
    (CellScheme.Rows.IsLawful.isLawfulBelow hg _)
    (admissionP_orbitCode β ⟨by rw [hgR]; rfl, by rw [hgR]; rfl⟩
      ⟨by rw [hgL, hgR]; exact le_rfl, by rw [hgL, hgR]; exact le_rfl⟩)
    (CellScheme.Rows.IsLawful.isLawfulBelow hg₄ _) hA₄ (isSelfVisible_gridPoint 2 0)
    (isShort_gridPoint 2 0) (bot_lt_iff_ne_bot.mpr (gridPoint_ne_bot 2 0)) hag
  refine ⟨g₄, hg₄, hg₄L, hg₄R, hA₄, v, hv, fun z ↦ ?_, fun z ↦ ?_, hcap⟩
  · rw [hve _ (grade_lowerP_le β _)]
    exact congrFun hgL z
  · rw [hve _ (grade_lowerP_le β _)]
    exact congrFun hgR z

end GatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryAdmittedBountiful
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryAdmittedLayerP
-- import VaughtConjecture.Continuation.SourceGapAdmittedEngine

/-!
# Bountifulness of the admitted field layer at `P`

Roadmap, Layer 3, 3.1, (R6) (the completion below the full grade with a restricted catalogue at the
reading grades); the admitted field layer at `P` of
`VaughtConjecture.Continuation.StableRecoveryAdmittedLayerP`.

**The coatom lift into an admitted field layer** (`Scheme.cappedLift_admittedFieldLayer`, in
`VaughtConjecture.Extension.AdmittedFieldLayerLift`).  Let `S`
be a scheme with consistent rows and no cell above `(univ, j + 1)`, `A` a predicate holding at the
constant `⊥`, and `U` a face other than the ground set with a cell at `(U, j + 1)` and a capped lift
from `(U, j)` to `(univ, j)`.  Under two **lift provisions** at `U`:

* at the cap `⊥`: every labelling lawful below `(U, j + 1)` agrees below `(U, j + 1)` with a
  labelling lawful below `(univ, j + 1)` whose orbit code satisfies `A`;
* at the short positive caps `h`: for every lawful `a` satisfying `A` and every labelling `f` lawful
  below `(U, j + 1)` agreeing with `a` capped at `h` below it, some labelling lawful below
  `(univ, j + 1)` agrees with `f` below `(U, j + 1)`, with `a` capped at `h` at every cell of grade
  at most `j + 1`, and has its orbit code satisfying `A`,

the admitted field layer lifts capped from `(U, j + 1)` to `(univ, j + 1)`.  The proof is the
one-grade lift `CellScheme.Rows.cappedLift_of_ownerCappedLift`: at the cap `⊥` the owner-capped
prescription is extended through the provision and `Scheme.exists_isLawfulBelow_fieldLayerOn`; at a
positive cap the owner-capped lifts come from the serving rows
(`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`) through the provision and
`Scheme.exists_extension_fieldLayerOn`.  It is the field-layer form of the lift of an admitted
profile layer of the admission engine.

**Assembly for a seed with equal coatom types** (`Seed.isBountiful_admittedDoubledLower`,
`Seed.isLegalBelowFullGrade_admittedDoubledLower`, in
`VaughtConjecture.Continuation.SourceGapAdmittedEngine`): the admitted layer at the grade `2` over
the doubled lower layer is bountiful from the lifts of the lower layer at the grade `1` and the two
coatom lifts at the grade `2`, and then legal below the full grade when `A` holds at `⊥`.

**At `P`, with the marker at the cap.**

* The cells of grade `1` of the lower scheme are dead, so its lifts at the grade `1` are trivial
  (`GatedExtensionCounterexample.cappedLift_lowerP_one`).
* **The provisions**, for every prescription and every cap
  (`GatedExtensionCounterexample.botProvision_left`, `capProvision_left`, `botProvision_right`,
  `capProvision_right`):
  * from the private coatom at `⊥`: the raise (the donor's full cells at the private cap value);
  * from the private coatom at a positive cap `h`: the donor copy of the entry, raised to the
    private cap value when the prescription is in the bottom class and the entry reads a full cell
    of the donor below it (then the entry's private cap, the raised values and the entry's donor
    values all lie at least at `h`, by capped correctness of the entry);
  * from the donor coatom at `⊥`: `⊥` on the private copy (outside the bottom class);
  * from the donor coatom at a positive cap: the private copy of the entry, lowered to the least
    donor value of the prescription when the entry is in the bottom class and reads its private cap
    above a donor value of the prescription (then that least value lies at least at `h`).
* `GatedExtensionCounterexample.cappedLift_admittedLayerP_left`,
  `GatedExtensionCounterexample.cappedLift_admittedLayerP_right`: the two coatom lifts at the grade
  `2`; `GatedExtensionCounterexample.isBountiful_admittedLayerP`: bountifulness;
  `GatedExtensionCounterexample.isLegalBelowFullGrade_admittedLayerP`: **the admitted layer at `P`
  is legal below the full grade.**

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

/-! ### Facts at `P` -/

namespace GatedExtensionCounterexample

variable (β : Ordinal.{u})

/-- The dead cells of `P` read themselves at `⊥`. -/
theorem row_self_eq_bot_P {z : Fin 5} (hz : cellGrade z = 1) :
    rows.{u}.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥ := by
  fin_cases z <;> first | rfl | (exfalso; revert hz; decide)

/-- **A lawful labelling of `P` is `⊥` at the dead cells.** -/
theorem eq_bot_of_isLawful_P {s : Fin 5 → Label.{u}} (hs : rows.{u}.IsLawful s) {z : Fin 5}
    (hz : cellGrade z = 1) : s z = ⊥ := by
  have h := (hs.locality z).eq_bot (d := ⟨z, CellScheme.mem_below_gradedIndex _ z⟩)
    (row_self_eq_bot_P hz)
  simpa using h

/-- A lawful labelling of `P` is self-visible at `2` at the full cells. -/
theorem isSelfVisible_of_isLawful_P {s : Fin 5 → Label.{u}} (hs : rows.{u}.IsLawful s) {z : Fin 5}
    (hz : cellGrade z = 2) : IsSelfVisible 2 (s z) := by
  have h := hs.orderly z
  change IsSelfVisible (cellGrade z) (s z) at h
  rwa [hz] at h

/-- **Gluing lawful labellings of `P` on the lower scheme**: two lawful labellings of `P` glue to a
lawful labelling of the lower scheme, reading them on the private and donor copies and `⊥` at the
dead cell of full scope. -/
theorem exists_glue_lowerP {sL sR : Fin 5 → Label.{u}} (hL : rows.{u}.IsLawful sL)
    (hR : rows.{u}.IsLawful sR) :
    ∃ g : Fin (lowerP β).card → Label.{u}, (lowerP β).rows.IsLawful g ∧
      privP β g = sL ∧ donP β g = sR ∧ ∀ i, g (Fin.natAdd _ i) = ⊥ := by
  obtain ⟨w, hw, hwL, hwR⟩ := (seedP β).exists_isLawful_glue rfl hL hR (by
    change ∀ z : Fin 5, Fin.last 1 ∉ cellScope z → sL z = sR z
    intro z hz
    have h0 : z = 0 := by revert hz; fin_cases z <;> decide
    subst h0
    rw [eq_bot_of_isLawful_P hL rfl, eq_bot_of_isLawful_P hR rfl])
  have hdead {s : Fin 5 → Label.{u}} (hs : rows.{u}.IsLawful s) (z : Fin (seedP β).left.card)
      (hz : (P β).toCellScheme.grade z = 1) : s z = ⊥ :=
    eq_bot_of_isLawful_P hs hz
  have hw1 (d : Fin (seedP β).amalgam.card) (hd : (seedP β).amalgam.toCellScheme.grade d = 1) :
      w d = ⊥ := by
    rcases (seedP β).eq_faceCell_or rfl d with h | h
    · rw [← h, hwL]
      rw [← h, StageType.grade_faceCell] at hd
      exact hdead hL _ hd
    · rw [← h, hwR]
      rw [← h, StageType.grade_faceCell] at hd
      exact hdead hR _ hd
  have hc2 : (seedP β).left.toCellScheme.gradedIndex (2 : Fin 5) =
      ((univ : Finset (Fin 2)), 1) := by
    change cells.gradedIndex 2 = _
    rw [gradedIndex_cells]
    rfl
  obtain ⟨i₀, -⟩ := Scheme.exists_fullCell_eq (T := (seedP β).left.toScheme) (j := 1) hc2
  refine ⟨Fin.append w fun _ ↦ ⊥, Scheme.isLawful_appendFullCells (h := (seedP β).not_univ_le 1)
    ?_ (fun _ ↦ ?_) (fun i ↦ ?_) fun s hs ↦ ⟨i₀, ?_⟩, ?_, ?_, fun i ↦ Fin.append_right _ _ i⟩
  · convert hw using 1
    funext d
    exact Fin.append_left _ _ d
  · rw [Fin.append_right]
    exact isSelfVisible_bot _
  · convert TransformsTo.bot _ _ using 1
    funext t
    rw [Fin.append_right, min_bot_right]
  · rw [Fin.append_right]
    induction s using Fin.addCases with
    | left d =>
      rw [Fin.append_left, hw1 d (by
        rw [← Scheme.appendFullCellsScheme_grade_castAdd]; exact hs)]
    | right j => rw [Fin.append_right]
  · funext z
    exact (Fin.append_left _ _ _).trans (hwL z)
  · funext z
    exact (Fin.append_left _ _ _).trans (hwR z)

/-! ### The coatom pairs and the cells below them -/

/-- The private coatom pair at the grade `2`. -/
abbrev pairL : Finset (Fin 3) × ℕ := (univ.erase (Fin.last 2), 2)

/-- The donor coatom pair at the grade `2`. -/
abbrev pairR : Finset (Fin 3) × ℕ := (univ.erase (Fin.castSucc (Fin.last 1)), 2)

private theorem not_univ_one_le_erase {x : Fin 3} {g : ℕ} :
    ¬ ((univ : Finset (Fin 3)), 1) ≤ (univ.erase x, g) :=
  fun h ↦ Finset.notMem_erase x univ (h.1 (mem_univ x))

/-- **The private copy of a labelling lawful below the private coatom is lawful on `P`.** -/
theorem isLawful_privP {f : Fin (lowerP β).card → Label.{u}}
    (hf : (lowerP β).rows.IsLawfulBelow (pairL) (fun d ↦ f d)) : rows.{u}.IsLawful (privP β f) := by
  have h1 := (Scheme.isLawfulBelow_appendFullCells_iff (S := (seedP β).amalgam.toScheme) (k := 1)
    (M := (seedP β).nFull 1) (r := (seedP β).lowerRow rfl) (h := (seedP β).not_univ_le 1)
    not_univ_one_le_erase).mp hf
  have hpair : (pairL : Finset (Fin 3) × ℕ) =
      Prod.map (Finset.map (Coatom.left 1)) id ((univ : Finset (Fin 2)), 2) := by
    simp only [Prod.map, id, Coatom.univ_map_left]
  have h2 := (Scheme.isLawfulBelow_faceCell_iff
    (StageType.comap_toScheme_of_restrictFace (seedP β).restrictFace_left) (univ, 2)
      (fun d ↦ f (Fin.castAdd _ d))).mpr (by rw [← hpair]; exact h1)
  exact h2.isLawful fun d ↦ ⟨subset_univ _, (P β).grade_le d⟩

/-- **The donor copy of a labelling lawful below the donor coatom is lawful on `P`.** -/
theorem isLawful_donP {f : Fin (lowerP β).card → Label.{u}}
    (hf : (lowerP β).rows.IsLawfulBelow (pairR) (fun d ↦ f d)) : rows.{u}.IsLawful (donP β f) := by
  have h1 := (Scheme.isLawfulBelow_appendFullCells_iff (S := (seedP β).amalgam.toScheme) (k := 1)
    (M := (seedP β).nFull 1) (r := (seedP β).lowerRow rfl) (h := (seedP β).not_univ_le 1)
    not_univ_one_le_erase).mp hf
  have hpair : (pairR : Finset (Fin 3) × ℕ) =
      Prod.map (Finset.map (Coatom.right 1)) id ((univ : Finset (Fin 2)), 2) := by
    simp only [Prod.map, id, Coatom.univ_map_right]
  have h2 := (Scheme.isLawfulBelow_faceCell_iff
    (StageType.comap_toScheme_of_restrictFace ((seedP β).restrictFace_right_left rfl)) (univ, 2)
      (fun d ↦ f (Fin.castAdd _ d))).mpr (by rw [← hpair]; exact h1)
  exact h2.isLawful fun d ↦ ⟨subset_univ _, (P β).grade_le d⟩

/-- A cell below the private coatom pair is a private copy. -/
theorem exists_left_of_mem_below {d : Fin (lowerP β).card}
    (hd : d ∈ (lowerP β).toCellScheme.below pairL) :
    ∃ z : Fin 5, d = Fin.castAdd _ (StageType.faceCell (seedP β).restrictFace_left z) := by
  induction d using Fin.addCases with
  | right i =>
    exfalso
    have h := hd.1
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at h
    exact Finset.notMem_erase _ univ (h (mem_univ (Fin.last 2)))
  | left e =>
    have h : (seedP β).amalgam.toCellScheme.scope e ⊆ univ.map (Coatom.left 1) := by
      have h' := hd.1
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at h'
      rw [Coatom.univ_map_left]
      exact h'
    exact ⟨(seedP β).doublingCell rfl e, by rw [(seedP β).faceCell_left_of_subset rfl h]⟩

/-- A cell below the donor coatom pair is a donor copy. -/
theorem exists_right_of_mem_below {d : Fin (lowerP β).card}
    (hd : d ∈ (lowerP β).toCellScheme.below pairR) :
    ∃ z : Fin 5, d = Fin.castAdd _
      (StageType.faceCell ((seedP β).restrictFace_right_left rfl) z) := by
  induction d using Fin.addCases with
  | right i =>
    exfalso
    have h := hd.1
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at h
    exact Finset.notMem_erase _ univ (h (mem_univ _))
  | left e =>
    have h : (seedP β).amalgam.toCellScheme.scope e ⊆ univ.map (Coatom.right 1) := by
      have h' := hd.1
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at h'
      rw [Coatom.univ_map_right]
      exact h'
    exact ⟨(seedP β).doublingCell rfl e, by rw [(seedP β).faceCell_right_of_subset rfl h]⟩

/-- The private copies lie below the private coatom pair. -/
theorem left_mem_below (z : Fin 5) :
    Fin.castAdd _ (StageType.faceCell (seedP β).restrictFace_left z) ∈
      (lowerP β).toCellScheme.below pairL := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  refine ⟨?_, ?_⟩
  · refine (StageType.scope_faceCell (seedP β).restrictFace_left
      (z : Fin (seedP β).left.card)).trans_subset ?_
    exact (map_subset_map.mpr (subset_univ _)).trans (Coatom.univ_map_left (m := 1)).subset
  · exact (StageType.grade_faceCell (seedP β).restrictFace_left
      (z : Fin (seedP β).left.card)).trans_le ((P β).grade_le z)

/-- The donor copies lie below the donor coatom pair. -/
theorem right_mem_below (z : Fin 5) :
    Fin.castAdd _ (StageType.faceCell ((seedP β).restrictFace_right_left rfl) z) ∈
      (lowerP β).toCellScheme.below pairR := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  refine ⟨?_, ?_⟩
  · refine (StageType.scope_faceCell ((seedP β).restrictFace_right_left rfl)
      (z : Fin (seedP β).left.card)).trans_subset ?_
    exact (map_subset_map.mpr (subset_univ _)).trans (Coatom.univ_map_right (m := 1)).subset
  · exact (StageType.grade_faceCell ((seedP β).restrictFace_right_left rfl)
      (z : Fin (seedP β).left.card)).trans_le ((P β).grade_le z)

/-! ### The cells of grade `1` of the lower scheme are dead -/

/-- The cells of the lower scheme of grade `1` read themselves at `⊥`. -/
theorem row_self_eq_bot_lowerP {s : Fin (lowerP β).card}
    (hs : (lowerP β).toCellScheme.grade s = 1) :
    (lowerP β).rows.row s ⟨s, CellScheme.mem_below_gradedIndex _ s⟩ = ⊥ := by
  have hD := (seedP β).isDoubling_doubledLower rfl
  rw [← Scheme.rowAt_of_mem, hD.rowAt_eq s s (CellScheme.mem_below_gradedIndex _ s)]
  have hz : (P β).toCellScheme.grade ((seedP β).lowerCell rfl s) = 1 := (hD.grade_eq s).trans hs
  generalize (seedP β).lowerCell rfl s = z at hz ⊢
  change cellGrade z = 1 at hz
  rw [Scheme.rowAt_of_mem (CellScheme.mem_below_gradedIndex _ z)]
  exact row_self_eq_bot_P hz

/-- **A labelling lawful below a pair is `⊥` at the cells of grade `1` below it.** -/
theorem eq_bot_lowerP {X : Finset (Fin 3) × ℕ} {w : Fin (lowerP β).card → Label.{u}}
    (hw : (lowerP β).rows.IsLawfulBelow X (fun d ↦ w d)) {s : Fin (lowerP β).card}
    (hsX : s ∈ (lowerP β).toCellScheme.below X) (hs : (lowerP β).toCellScheme.grade s = 1) :
    w s = ⊥ := by
  have h := ((CellScheme.Rows.isLawfulBelow_iff_forall.mp hw).2.1 s hsX).eq_bot
    (d := ⟨s, CellScheme.mem_below_gradedIndex _ s⟩) (row_self_eq_bot_lowerP β hs)
  simpa using h

/-- Every cell of the lower scheme has positive grade. -/
theorem grade_pos_lowerP (d : Fin (lowerP β).card) : 0 < (lowerP β).toCellScheme.grade d := by
  have hwf : (lowerP β).IsWellFormed :=
    Scheme.isWellFormed_appendFullCells (h := (seedP β).not_univ_le 1)
      (seedP β).amalgam.isWellFormed one_pos (by omega)
  exact (hwf.isWellFormed.gradedIndex_mem d).2.1

/-- **The lifts of the lower scheme at the grade `1`**: every labelling lawful below a pair of
grade `1` is `⊥`, so the constant `⊥` is the lift. -/
theorem cappedLift_lowerP_one (U : Finset (Fin 3)) :
    (lowerP β).rows.CappedLift (X := (U, 1)) (Y := ((univ : Finset (Fin 3)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
  rw [CellScheme.Rows.cappedLift_iff_forall_exists]
  intro c _ p q hp hq _
  have hbot {X : Finset (Fin 3) × ℕ} (hX : X.2 = 1) {r : (lowerP β).toCellScheme.below X →
      Label.{u}} (hr : (lowerP β).rows.IsLawfulBelow X r) (d) : r d = ⊥ := by
    have h := eq_bot_lowerP β (CellScheme.Rows.isLawfulBelow_extendBot.mpr hr) d.2
      (le_antisymm (d.2.2.trans hX.le) (grade_pos_lowerP β d.1))
    rwa [CellScheme.Rows.extendBot_of_mem r d.2] at h
  refine ⟨fun _ ↦ ⊥, CellScheme.Rows.isLawfulBelow_const_bot _, fun d ↦ ?_, fun d ↦ ?_⟩
  · rw [hbot rfl hq d]
  · exact (hbot rfl hp d).symm

/-! ### The lift provisions at `P` -/

/-- The constant `⊥` is admitted at `P`: it is not in the bottom class. -/
theorem admissionP_bot : admissionP β (fun _ ↦ ⊥) :=
  fun hcl ↦ absurd ((hcl 3).mp rfl) (by decide)

/-- A labelling whose private copy is not in the bottom class has its orbit code admitted
(vacuously). -/
theorem admissionP_orbitCode_of_not {g : Fin (lowerP β).card → Label.{u}}
    (hg : ¬ InBottomClassP (privP β g)) :
    admissionP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) := by
  intro hcl
  refine absurd (fun z ↦ ?_) hg
  rw [privP_orbitCode] at hcl
  have := hcl z
  simpa only [orbitMap_eq_bot_iff] using this

/-- The bottom class passes along an agreement capped at a positive cap. -/
theorem inBottomClassP_of_min_eq {s t : Fin 5 → Label.{u}} {h : Label.{u}} (hh : ⊥ < h)
    (hst : ∀ z, min (s z) h = min (t z) h) (hs : InBottomClassP s) : InBottomClassP t := by
  intro z
  rw [← hs z]
  have e := hst z
  constructor
  · intro ht
    rw [ht, min_bot_left] at e
    rcases min_eq_bot.mp e with h' | h'
    · exact h'
    · exact absurd h' hh.ne'
  · intro hs'
    rw [hs', min_bot_left] at e
    rcases min_eq_bot.mp e.symm with h' | h'
    · exact h'
    · exact absurd h' hh.ne'

/-- If `y < x` read alike capped at `h`, then `h ≤ y`. -/
theorem le_of_min_eq_of_lt {x y h : Label.{u}} (hyx : y < x) (hmin : min x h = min y h) :
    h ≤ y := by
  by_contra hyh
  push Not at hyh
  rw [min_eq_left hyh.le] at hmin
  exact lt_irrefl _ (hmin ▸ lt_min hyx hyh)

private theorem fin5_cases (z : Fin 5) :
    cellGrade z = 1 ∨ z = 3 ∨ z = 4 := by
  fin_cases z <;> simp [cellGrade]

private theorem top_top_capped_dead {v : Label.{u}} {z : Fin 5} (hz : cellGrade z = 1) :
    min (labelling (⊤ : Label.{u}) ⊤ z) v = ⊥ := by
  have : labelling (⊤ : Label.{u}) ⊤ z = ⊥ := by
    fin_cases z <;> first | rfl | (exfalso; revert hz; decide)
  rw [this, min_bot_left]

/-- The cells of grade at most `2` of the lower scheme: copies, and the dead cell of full scope. -/
private theorem min_eq_of_copies {W a : Fin (lowerP β).card → Label.{u}} {h : Label.{u}}
    (ha : (lowerP β).rows.IsLawful a) (hWN : ∀ i, W (Fin.natAdd _ i) = ⊥)
    (hL : ∀ z : Fin 5, min (privP β W z) h = min (privP β a z) h)
    (hR : ∀ z : Fin 5, min (donP β W z) h = min (donP β a z) h) (d : Fin (lowerP β).card) :
    min (W d) h = min (a d) h := by
  induction d using Fin.addCases with
  | right i =>
    rw [hWN, eq_bot_lowerP β (ha.isLawfulBelow ((univ : Finset (Fin 3)), 2))
      (s := Fin.natAdd _ i) ⟨subset_univ _, grade_lowerP_le β _⟩
      (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)]
  | left e =>
    rcases (seedP β).eq_faceCell_or rfl e with he | he
    · rw [← he]; exact hL _
    · rw [← he]; exact hR _

/-- **The lift provision at the cap `⊥` from the private coatom**: the private copy of the
prescription, and on the donor copy its own cap value at the two full cells (the raise). -/
theorem botProvision_left {f : Fin (lowerP β).card → Label.{u}}
    (hf : (lowerP β).rows.IsLawfulBelow pairL (fun d ↦ f d)) :
    ∃ W : Fin (lowerP β).card → Label.{u},
      (lowerP β).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (lowerP β).toCellScheme.below pairL, W d = f d) ∧
      admissionP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsL := isLawful_privP β hf
  have hvs : IsSelfVisible 2 (privP β f 3) := isSelfVisible_of_isLawful_P hsL rfl
  have hD : rows.{u}.IsLawful fun z ↦ min (labelling (⊤ : Label.{u}) ⊤ z) (privP β f 3) :=
    isLawful_labelling_top_top.min_const_of_isSelfVisible (K := 2)
      (fun d ↦ by fin_cases d <;> decide) hvs
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glue_lowerP β hsL hD
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, admissionP_orbitCode β ⟨?_, ?_⟩ ⟨?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := exists_left_of_mem_below β hd
    exact congrFun hgL z
  · rw [hgR]; exact top_top_capped_dead rfl
  · rw [hgR]; exact top_top_capped_dead rfl
  · rw [hgL, hgR]; exact le_min le_top le_rfl
  · rw [hgL, hgR]; exact le_min le_top le_rfl

/-- **The lift provision at a positive cap from the private coatom.**  The fill is the private copy
of the prescription and, on the donor copy, the donor copy of the entry, raised to the private cap
value at both full cells when the prescription is in the bottom class and the entry reads a full
cell below it (then everything involved lies at least at the cap `h`). -/
theorem capProvision_left {h : Label.{u}} (hb : ⊥ < h) {a : Fin (lowerP β).card → Label.{u}}
    (ha : (lowerP β).rows.IsLawful a) (hA : admissionP β a) {f : Fin (lowerP β).card → Label.{u}}
    (hf : (lowerP β).rows.IsLawfulBelow pairL (fun d ↦ f d))
    (hfa : ∀ d ∈ (lowerP β).toCellScheme.below pairL, min (f d) h = min (a d) h) :
    ∃ W : Fin (lowerP β).card → Label.{u},
      (lowerP β).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (lowerP β).toCellScheme.below pairL, W d = f d) ∧
      (∀ d, (lowerP β).toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      admissionP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsL := isLawful_privP β hf
  have heL := isLawful_privP β (ha.isLawfulBelow pairL)
  have heR := isLawful_donP β (ha.isLawfulBelow pairR)
  have hagL (z : Fin 5) : min (privP β f z) h = min (privP β a z) h :=
    hfa _ (left_mem_below β z)
  obtain ⟨D, hD, hDa, hDT⟩ : ∃ D : Fin 5 → Label.{u}, rows.{u}.IsLawful D ∧
      (∀ z, min (D z) h = min (donP β a z) h) ∧
      (InBottomClassP (privP β f) → privP β f 3 ≤ D 3 ∧ privP β f 3 ≤ D 4) := by
    by_cases hraise : InBottomClassP (privP β f) ∧
        ¬ (privP β f 3 ≤ donP β a 3 ∧ privP β f 3 ≤ donP β a 4)
    · obtain ⟨hcl, hnot⟩ := hraise
      have hclE := inBottomClassP_of_min_eq hb hagL hcl
      have hcorr := ((isCapCorrectP_self_iff (isSelfVisible_of_isLawful_P heL rfl)).mp
        (hA hclE)).2
      have h3 : privP β a 3 ≤ donP β a 3 := hcorr 3 (by simp [selfT])
      have h4 : privP β a 3 ≤ donP β a 4 := hcorr 4 (by simp [selfT])
      obtain ⟨y, hy, hlt⟩ : ∃ y, (y = 3 ∨ y = 4) ∧ donP β a y < privP β f 3 := by
        by_contra hc
        push Not at hc
        exact hnot ⟨hc 3 (.inl rfl), hc 4 (.inr rfl)⟩
      have hey : privP β a 3 ≤ donP β a y := by rcases hy with rfl | rfl <;> assumption
      have hhe : h ≤ privP β a 3 := le_of_min_eq_of_lt (hey.trans_lt hlt) (hagL 3)
      have hsh : h ≤ privP β f 3 := hhe.trans (hey.trans hlt.le)
      have hvs : IsSelfVisible 2 (privP β f 3) := isSelfVisible_of_isLawful_P hsL rfl
      refine ⟨fun z ↦ min (labelling (⊤ : Label.{u}) ⊤ z) (privP β f 3),
        isLawful_labelling_top_top.min_const_of_isSelfVisible (K := 2)
          (fun d ↦ by fin_cases d <;> decide) hvs, fun z ↦ ?_,
        fun _ ↦ ⟨le_min le_top le_rfl, le_min le_top le_rfl⟩⟩
      rcases fin5_cases z with hz | rfl | rfl
      · simp only
        rw [top_top_capped_dead hz, eq_bot_of_isLawful_P heR hz]
      · change min (min ⊤ (privP β f 3)) h = _
        rw [min_top_left, min_eq_right hsh, min_eq_right (hhe.trans h3)]
      · change min (min ⊤ (privP β f 3)) h = _
        rw [min_top_left, min_eq_right hsh, min_eq_right (hhe.trans h4)]
    · exact ⟨donP β a, heR, fun _ ↦ rfl, fun hcl ↦ not_not.mp fun hc ↦ hraise ⟨hcl, hc⟩⟩
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_glue_lowerP β hsL hD
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_,
    fun d _ ↦ min_eq_of_copies β ha hgN (fun z ↦ by rw [hgL]; exact hagL z)
      (fun z ↦ by rw [hgR]; exact hDa z) d, ?_⟩
  · obtain ⟨z, rfl⟩ := exists_left_of_mem_below β hd
    exact congrFun hgL z
  · by_cases hcl : InBottomClassP (privP β f)
    · obtain ⟨h3, h4⟩ := hDT hcl
      refine admissionP_orbitCode β ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rw [hgR]; exact eq_bot_of_isLawful_P hD rfl
      · rw [hgR]; exact eq_bot_of_isLawful_P hD rfl
      · rw [hgL, hgR]; exact h3
      · rw [hgL, hgR]; exact h4
    · exact admissionP_orbitCode_of_not β (by rw [hgL]; exact hcl)

/-- **The lift provision at the cap `⊥` from the donor coatom**: `⊥` on the private copy, so that
the fill is outside the bottom class. -/
theorem botProvision_right {f : Fin (lowerP β).card → Label.{u}}
    (hf : (lowerP β).rows.IsLawfulBelow pairR (fun d ↦ f d)) :
    ∃ W : Fin (lowerP β).card → Label.{u},
      (lowerP β).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (lowerP β).toCellScheme.below pairR, W d = f d) ∧
      admissionP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glue_lowerP β
    (CellScheme.Rows.isLawful_const_bot (R := rows.{u})) (isLawful_donP β hf)
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, admissionP_orbitCode_of_not β ?_⟩
  · obtain ⟨z, rfl⟩ := exists_right_of_mem_below β hd
    exact congrFun hgR z
  · rw [hgL]
    exact fun hcl ↦ absurd ((hcl 3).mp rfl) (by decide)

/-- **The lift provision at a positive cap from the donor coatom.**  The fill is the donor copy of
the prescription and, on the private copy, the private copy of the entry, lowered to the least
donor value at the full cells when the entry is in the bottom class and reads its private cap above
a donor value of the prescription (then that least value is at least the cap `h`). -/
theorem capProvision_right {h : Label.{u}} {a : Fin (lowerP β).card → Label.{u}}
    (ha : (lowerP β).rows.IsLawful a) (hA : admissionP β a) {f : Fin (lowerP β).card → Label.{u}}
    (hf : (lowerP β).rows.IsLawfulBelow pairR (fun d ↦ f d))
    (hfa : ∀ d ∈ (lowerP β).toCellScheme.below pairR, min (f d) h = min (a d) h) :
    ∃ W : Fin (lowerP β).card → Label.{u},
      (lowerP β).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (lowerP β).toCellScheme.below pairR, W d = f d) ∧
      (∀ d, (lowerP β).toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      admissionP β (orbitCode 2 ((lowerP β).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsR := isLawful_donP β hf
  have heL := isLawful_privP β (ha.isLawfulBelow pairL)
  have heR := isLawful_donP β (ha.isLawfulBelow pairR)
  have hagR (z : Fin 5) : min (donP β f z) h = min (donP β a z) h :=
    hfa _ (right_mem_below β z)
  obtain ⟨L, hL, hLa, hLT⟩ : ∃ L : Fin 5 → Label.{u}, rows.{u}.IsLawful L ∧
      (∀ z, min (L z) h = min (privP β a z) h) ∧
      (InBottomClassP L → L 3 ≤ donP β f 3 ∧ L 3 ≤ donP β f 4) := by
    by_cases hlow : InBottomClassP (privP β a) ∧
        ¬ (privP β a 3 ≤ donP β f 3 ∧ privP β a 3 ≤ donP β f 4)
    · obtain ⟨hcl, hnot⟩ := hlow
      have hcorr := ((isCapCorrectP_self_iff (isSelfVisible_of_isLawful_P heL rfl)).mp
        (hA hcl)).2
      have h3 : privP β a 3 ≤ donP β a 3 := hcorr 3 (by simp [selfT])
      have h4 : privP β a 3 ≤ donP β a 4 := hcorr 4 (by simp [selfT])
      obtain ⟨y, hy, hlt⟩ : ∃ y, (y = 3 ∨ y = 4) ∧ donP β f y < privP β a 3 := by
        by_contra hc
        push Not at hc
        exact hnot ⟨hc 3 (.inl rfl), hc 4 (.inr rfl)⟩
      have hey : privP β a 3 ≤ donP β a y := by rcases hy with rfl | rfl <;> assumption
      have hhy : h ≤ donP β f y := le_of_min_eq_of_lt (hlt.trans_le hey) (hagR y).symm
      have hhe : h ≤ privP β a 3 := hhy.trans hlt.le
      -- both donor values of the prescription lie at least at `h`
      have hge (y' : Fin 5) (hy' : privP β a 3 ≤ donP β a y') : h ≤ donP β f y' := by
        have e := hagR y'
        rw [min_eq_right ((hhe.trans hy'))] at e
        exact (min_eq_right_iff.mp e)
      have hm : h ≤ min (donP β f 3) (donP β f 4) := le_min (hge 3 h3) (hge 4 h4)
      have hmv : IsSelfVisible 2 (min (donP β f 3) (donP β f 4)) := by
        rcases min_choice (donP β f 3) (donP β f 4) with e | e <;> rw [e] <;>
          exact isSelfVisible_of_isLawful_P hsR rfl
      refine ⟨fun z ↦ min (privP β a z) (min (donP β f 3) (donP β f 4)),
        heL.min_const_of_isSelfVisible (K := 2) (fun d ↦ by fin_cases d <;> decide) hmv,
        fun z ↦ ?_, fun _ ↦ ⟨(min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans (min_le_right _ _)⟩⟩
      simp only
      rw [min_assoc, min_eq_right hm]
    · refine ⟨privP β a, heL, fun _ ↦ rfl, fun hcl ↦ not_not.mp fun hc ↦ hlow ⟨hcl, hc⟩⟩
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_glue_lowerP β hL hsR
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_,
    fun d _ ↦ min_eq_of_copies β ha hgN (fun z ↦ by rw [hgL]; exact hLa z)
      (fun z ↦ by rw [hgR]; exact hagR z) d, ?_⟩
  · obtain ⟨z, rfl⟩ := exists_right_of_mem_below β hd
    exact congrFun hgR z
  · by_cases hcl : InBottomClassP L
    · obtain ⟨h3, h4⟩ := hLT hcl
      refine admissionP_orbitCode β ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rw [hgR]; exact eq_bot_of_isLawful_P hsR rfl
      · rw [hgR]; exact eq_bot_of_isLawful_P hsR rfl
      · rw [hgL, hgR]; exact h3
      · rw [hgL, hgR]; exact h4
    · exact admissionP_orbitCode_of_not β (by rw [hgL]; exact hcl)

/-! ### Bountifulness and legality of the admitted layer at `P` -/

/-- The lower scheme is consistent. -/
theorem isConsistent_lowerP : (lowerP β).rows.IsConsistent :=
  Scheme.isConsistent_appendFullCells (seedP β).isConsistent fun i ↦
    ((seedP β).isDoubling_doubledLower rfl).isLawful_comp
      (Scheme.isLawful_rowAt (isLegal_P β).isConsistent (Scheme.gradedIndex_fullCell 1 i))

/-- The lower scheme is well formed. -/
theorem isWellFormed_lowerP : (lowerP β).IsWellFormed :=
  Scheme.isWellFormed_appendFullCells (h := (seedP β).not_univ_le 1)
    (seedP β).amalgam.isWellFormed one_pos (by omega)

/-- The lower scheme is coded. -/
theorem isCoded_lowerP : (lowerP β).IsCoded :=
  Scheme.isCoded_appendFullCells (h := (seedP β).not_univ_le 1) (seedP β).amalgam.isCoded fun _ _ ↦
    (P β).isCoded.rowAt_lt _ _

private theorem erase_ne_univ (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

/-- The private cap `3` of the private copy lies at the private coatom pair. -/
theorem gradedIndex_left_three :
    (lowerP β).toCellScheme.gradedIndex
      (Fin.castAdd _ (StageType.faceCell (seedP β).restrictFace_left
        ((3 : Fin 5) : Fin (seedP β).left.card))) = pairL := by
  refine (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (Prod.ext ?_ ?_)
  · exact (StageType.scope_faceCell (seedP β).restrictFace_left
      ((3 : Fin 5) : Fin (seedP β).left.card)).trans (Coatom.univ_map_left (m := 1))
  · exact StageType.grade_faceCell (seedP β).restrictFace_left
      ((3 : Fin 5) : Fin (seedP β).left.card)

/-- The cap `3` of the donor copy lies at the donor coatom pair. -/
theorem gradedIndex_right_three :
    (lowerP β).toCellScheme.gradedIndex
      (Fin.castAdd _ (StageType.faceCell ((seedP β).restrictFace_right_left rfl)
        ((3 : Fin 5) : Fin (seedP β).left.card))) = pairR := by
  refine (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (Prod.ext ?_ ?_)
  · exact (StageType.scope_faceCell ((seedP β).restrictFace_right_left rfl)
      ((3 : Fin 5) : Fin (seedP β).left.card)).trans (Coatom.univ_map_right (m := 1))
  · exact StageType.grade_faceCell ((seedP β).restrictFace_right_left rfl)
      ((3 : Fin 5) : Fin (seedP β).left.card)

/-- **The lift from the private coatom into the admitted layer at `P`.** -/
theorem cappedLift_admittedLayerP_left :
    (admittedLayerP β).rows.CappedLift (X := pairL) (Y := ((univ : Finset (Fin 3)), 2))
      ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := not_univ_two_le_lowerP β)
    (isConsistent_lowerP β) (admissionP_bot β) (erase_ne_univ _) ⟨_, gradedIndex_left_three β⟩
    (cappedLift_lowerP_one β _) (fun _ hf ↦ botProvision_left β hf)
    (fun _ _ _ hb _ ha hA _ hf hfa ↦ capProvision_left β hb ha hA hf hfa)

/-- **The lift from the donor coatom into the admitted layer at `P`.** -/
theorem cappedLift_admittedLayerP_right :
    (admittedLayerP β).rows.CappedLift (X := pairR) (Y := ((univ : Finset (Fin 3)), 2))
      ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := not_univ_two_le_lowerP β)
    (isConsistent_lowerP β) (admissionP_bot β) (erase_ne_univ _) ⟨_, gradedIndex_right_three β⟩
    (cappedLift_lowerP_one β _) (fun _ hf ↦ botProvision_right β hf)
    (fun _ _ _ _ _ ha hA _ hf hfa ↦ capProvision_right β ha hA hf hfa)

/-- **The admitted layer at `P` is bountiful.** -/
theorem isBountiful_admittedLayerP : (admittedLayerP β).rows.IsBountiful :=
  (seedP β).isBountiful_admittedDoubledLower rfl (cappedLift_lowerP_one β _)
    (cappedLift_lowerP_one β _)
    (cappedLift_admittedLayerP_left β) (cappedLift_admittedLayerP_right β)

/-- **The admitted layer at `P` is legal below the full grade.** -/
theorem isLegalBelowFullGrade_admittedLayerP : (admittedLayerP β).IsLegalBelowFullGrade :=
  (seedP β).isLegalBelowFullGrade_admittedDoubledLower rfl (isLegal_P β) (admissionP_bot β)
    (isBountiful_admittedLayerP β)

end GatedExtensionCounterexample




end VaughtConjecture

end

-- VaughtConjecture.Extension.CoupledGatedExtensionCounterexample
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fin.VecNotation
-- import Mathlib.Tactic.FinCases
-- import VaughtConjecture.Extension.GatedExtensionCounterexample
-- import VaughtConjecture.Realization.Families

/-!
# The coupled gated pinned extension property fails at every stage above `1`

Roadmap, Layer 3, 3.2 (the ordinary construction (R1): the display and its gate) and 3.4, row
(R1); the coupled gated extensions of `VaughtConjecture.Extension.GatedExtension`.

**The theorem** (`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`).  The
coupled gated pinned extension property `StageType.HasCoupledGatedPinnedExtensions α` is false at
every stage `α > 1`.  The input that defeats it has private arity `n = 2`, the empty root
(`m = 0`), a donor on one point with two cells, and a private type with a **proper anchor**: a cell
`z₁` of grade `1` labelled `1`, which is not self-visible at the grade `2` of the gate, so that the
donor label `vr_2(1, 1) = 1` below the cap is read through `z₁`.  Every hypothesis of the property
holds there (legality, the faces, `0 + 1 < 2`, the cap not `⊥`, anchoring).  The failure is in
the legality of the display, at the lift from the private face `({0, 1}, 2)` to `(univ, 2)` at the
cap `⊥`, jointly with the readings of the gate; nothing is used about cap lowering (CL) or about
the lifts from faces containing the new point.

**The bottom transport condition** (`StageType.CarriesBottoms`, forced by every coupled gated
extension: `StageType.CoupledGatedExtension.carriesBottoms`).  Let `E` be a coupled gated extension
of `P` over `f` with donor `d`, and `a` a lawful labelling of `P` not `⊥` at the cells of `P` of
graded index `(univ, n)` labelled as the cap.
* By bountifulness of the display from its private face at the cap `⊥`, `a` is the private face of
  a lawful labelling `r` of the display (`Scheme.IsLegal.exists_isLawful_extend`).
* `r` is not `⊥` at the cap, so not at the gate (`StageType.CoupledGatedExtension.cap_le_gate`,
  from the twin–gate coupling).
* The locality of `r` at the gate has one witness `(g, σ)`, which decodes every cell below the
  gate up to `r G`.  A donor cell `e` labelled `vr_n(w z, i)` (`w` the display's labelling, `z` its
  anchor) is read by the row of the gate as `vr_n` of its reading of `z`, so
  `min (r e) (r G) = min (vr_n(r z, i)) (r G)` (`Label.IsWitness.min_apply_visibilityReplace`).
  Hence `r e = ⊥` when `r` is `⊥` at every possible anchor of `e`
  (`CellScheme.Rows.IsLawful.eq_bot_of_gateReads`), and `r e ≠ ⊥` when `r` is not `⊥` at any
  private cell that can serve the reading of `e` (`CellScheme.Rows.IsLawful.ne_bot_of_gateReads`).
* The donor face of `r` is a lawful labelling of `d`.

So the readings of the gate carry the bottom pattern of every lawful private labelling, at the
anchors, to a lawful labelling of the donor.  So the condition holds at every input of the coupled
gated pinned extension property at which a coupled gated extension exists.

**Several caps** (`StageType.CarriesBottomsPerBlock`, forced by every per-block coupled gated
extension: `StageType.PerBlockCoupledGatedExtension.carriesBottomsPerBlock`; both in
`VaughtConjecture.Extension.GatedExtension`).  The same argument, gate by gate, with one lawful
labelling of the donor for all gates.  For one cap of full scope and full grade reading every
label it is the condition above (`StageType.carriesBottomsPerBlock_one_iff`), and
`StageType.CoupledGatedExtension.carriesBottoms` is that case, through the extension with one gate
(`StageType.CoupledGatedExtension.toPerBlock`).  At the refuting input, whose donor has its proper
labels in one block, it fails for every family of caps labelled above `1` in which some cap reads
the donor label `1` and some cap reads the donor label `⊤` (`not_carriesBottomsPerBlock`,
`not_carriesBottomsPerBlock_of_one_lt_grade`, `not_perBlockCoupledGatedExtension`), and with one
cap of graded index `(univ, 1)` the condition at the grade `1` fails for every cap label above `1`
(`not_carriesBottomsAt_one`).

**When the condition holds** (`StageType.carriesBottoms_of_row_mem_block`).  If the row of the cap
reads, for every donor label below the cap, an anchor of that label in the block of its reading of
the cap itself, then no lawful labelling of `P` that keeps the cap drops that anchor
(`CellScheme.Rows.IsLawful.ne_bot_of_row_mem_block`: a shifter sending the reading of the anchor to
`⊥` sends its whole block to `⊥`), and the donor's own labelling meets the condition.  The
condition is necessary for the property, not shown sufficient.  More generally, a lawful labelling
that keeps a cell `C` and drops a cell `x` that the row of `C` reads at an ordinal drops every
cell that the row of `C` reads below the end of the block of that reading
(`CellScheme.Rows.IsLawful.eq_bot_of_row_le_block`), so the row of `C` reads `C` above that block
(`CellScheme.Rows.IsLawful.lt_row_self_of_eq_bot`).  These concern cells read at ordinals: a cell
read as `⊥` has no block (the dead cells of the input below are read as `⊥`, and are `⊥` in every
lawful labelling that keeps the cap).

**The anchor readings at a positive cap**
(`CellScheme.Rows.IsLawful.min_eq_visibilityReplace_of_min_eq`).  Part 2 of the requirement named
in `VaughtConjecture.Extension.CapLowering` asks whether the readings of the donor cells or of the
anchors can force the gate below some `v < c` while the ambient gate is at least `c`.  For the
anchor readings they cannot: every labelling in the cap ball of the ambient at `c` satisfies
`min (q' e) c = min (vr_n(q' z, i)) c`, the reading at the gate value `c`.  The joint lawfulness of
such a lift (part 3) and the rows (part 4) are not decided in general; the property fails before
them, at the lift from the private face at the cap `⊥`.

**The input** (`P`, `donor`, `isLegal_P`, `isLegal_donor`).  The private type `P α` on two points
with the interval plan:

| cell       | scope | grade | label | code (the row of the full cell) |
|------------|-------|-------|-------|---------------------------------|
| 0, 1       | {0}, {1} | 1  | `⊥`   | `⊥` (dead)                      |
| 2 (`z₁`)   | univ  | 1     | `1`   | `1`                             |
| 3 (`z₂`)   | univ  | 1     | `⊤`   | `ω + 1`                         |
| 4 (`C`)    | univ  | 2     | `⊤`   | `ω + 2`                         |

The rows of `z₂` and `C` are the codes, the row of `z₁` reads `z₁` and `z₂` at `1`, and the dead
cells read `⊥`.  Its labelling `1, ⊤, ⊤` raises the codes at `3` and above to `⊤`
(`Label.raise`), and the labelling `⊥, ω + 1, ω + 2` sends the codes below `ω` to `⊥` (a witness
with the suppressor `⊤`, since visibility replacement keeps the block `[0, ω)`): it drops the
anchor `z₁` and keeps the cap (`isLawful_lab_bot_omegaAdd`).  Bountifulness holds because a lift
between two faces at the same grade starts below a dead cell.  The donor on one point has two cells
`e₁`, `e₂` labelled `1` and `⊤`; the row of `e₂` reads them at `1` and `2`, in one block, so a
shifter sending `1` to `⊥` sends `2 = vr_2(1, 2)` to `vr_2(⊥, 2) = ⊥`, the guard of the commutation
law holding at `⊥`: no lawful labelling of the donor is `⊥` at `e₁` and not at `e₂`
(`eq_bot_of_isLawful_donor`).  The donor's labelling `1, ⊤` is lawful (the row of `e₂` raised at
`2`).  The only possible anchor of `e₁` is `z₁` (label `1 = vr_2(1, 1)`; `z₁` is the only cell of
`P α` labelled in the block `[0, ω)`), and every private cell that can serve the reading of `e₂` is
labelled `⊤`.  So the bottom transport condition asks for a lawful labelling of the donor
`⊥` at `e₁` and not at `e₂` (`not_carriesBottoms`), and no coupled gated extension exists
(`isEmpty_coupledGatedExtension`).

**What this refutes and what it does not.**
* It refutes the universal hypothesis `StageType.HasCoupledGatedPinnedExtensions α` at every stage
  `α > 1`, whatever the display: only the clauses of `StageType.CoupledGatedExtension` are used
  (the legality of the display, its literal faces, the graded indices of the gate and the cap, the
  twin–gate coupling and the readings of the gate).  The identified obstruction survives the
  redesigns examined (the twins labelled `⊥`, and the twin–gate coupling); a redesign that weakens
  the legality of the display at the private coatom is not covered.  The theorems that were
  stated conditional on the property (finite-cut receiving for models, and its corollaries at the
  countable limit stages) were vacuous at those stages and are retired.
* It does not refute (R1), finite-cut receiving for all models: whether the private types that
  models acquire (`Realization.IsModel.exists_privateContext`) can carry such an anchor
  (a lawful labelling of the private type that is `⊥` at an anchor and not at the cap, with a donor
  whose rows read the transported pattern within one block) is not decided here.  The refuting
  input satisfies the finite stage-type and label conditions of the output of
  `Realization.IsModel.exists_privateContext` (with `N₀ ≤ 2`) and of its anchored form, at every
  floor (`exists_privateContext_not_carriesBottoms`), so those conditions alone do not give the
  bottom transport condition.  No occurrence of this input in an actual model is exhibited, and
  whether every model acquires a private context satisfying the condition
  (`Realization.AcquiresCarryingContexts`) is undecided.
* The refuting private type lies in every dominance family over its face on the first point, with
  its full cell labelled `⊤`, and does not carry there
  (`exists_mem_dominanceFamily_not_carriesBottoms`).  This refutes only the finite sufficient
  condition "every member of a dominance family carries the bottoms at its dominating cell"; no
  occurrence of it in a model is exhibited.
* The refuting private type has a unique cell of full scope and full grade, and cells of grade
  `1` not labelled `⊥`; so neither a unique cell of full scope and full grade, nor a marker of
  grade below `n` not labelled `⊥`, as conditions on private contexts, excludes it.
* The input has a proper anchor below the cap.  When every donor label below the cap is `⊥`, the
  condition is met by the donor's own labelling (`StageType.carriesBottoms_of_forall_label`);
  the instances of the property compiled at the private type `GatedExtensionCounterexample.P α`,
  whose labels are `⊥` and `⊤`
  (`CoupledGateExamples.exists_coupledGatedExtension_comap_g₁`,
  `CoupledGateInstance.coupledGatedPinnedExtension_donor`, and with every anchored legal one-point
  donor, `CoupledGateOnePointDonors.coupledGatedPinnedExtension_P`), have no proper anchor.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.CoupledGatedExtensionCounterexample

open Finset Label CellScheme Ordinal

/-! ### A witness sending the finite labels to `⊥` -/

/-- The labels below `ω` (the finite ones and `⊥`) go to `⊥`; the others are kept. -/
private noncomputable def dropFinite (x : Label.{u}) : Label.{u} :=
  if x < ((ω : Ordinal.{u}) : Label.{u}) then ⊥ else x

private theorem lt_omega_visibilityReplace {x : Label.{u}}
    (hx : x < ((ω : Ordinal.{u}) : Label.{u})) (k i : ℕ) :
    visibilityReplace k i x < ((ω : Ordinal.{u}) : Label.{u}) := by
  induction x using recBotCoeTop with
  | bot => simp
  | coe o =>
    have ho : o < ω := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hx)
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
    have h : visibilityReplace k i ((n : Ordinal.{u}) : Label.{u}) =
        visibilityReplace k i (n : Label.{u}) := rfl
    rw [h, Label.visibilityReplace_natCast]
    split_ifs
    · exact natCast_label_lt_omega i
    · exact natCast_label_lt_omega n
  | top => exact absurd hx (not_lt.mpr le_top)

/-- Sending the labels below `ω` to `⊥` is a witness, with the suppressor `⊤`: visibility
replacement keeps a label below `ω` below `ω`, and one at least `ω` at least `ω`. -/
private theorem isWitness_dropFinite : IsWitness (fun _ ↦ (⊤ : Label.{u})) dropFinite where
  antitone := fun _ _ _ ↦ le_rfl
  isSelfVisible := fun n ↦ isSelfVisible_top n
  map_bot := by simp [dropFinite, WithBot.bot_lt_coe]
  monotone := by
    intro x y hxy
    unfold dropFinite
    split_ifs with hx hy hy
    · exact le_rfl
    · exact bot_le
    · exact absurd (hxy.trans_lt hy) hx
    · exact hxy
  visibilityReplace_comm x k _ i _ := by
    unfold dropFinite
    by_cases hx : x < ((ω : Ordinal.{u}) : Label.{u})
    · rw [ite_eq_left (lt_omega_visibilityReplace hx k i), ite_eq_left hx, visibilityReplace_bot]
    · have hx0 : x ≠ ⊥ := fun h ↦ hx (h ▸ WithBot.bot_lt_coe _)
      rw [ite_eq_right (not_lt_omega_visibilityReplace hx0 hx k i), ite_eq_right hx]

/-! ### Label arithmetic -/

/-- The label `ω + j`. -/
noncomputable def omegaAdd (j : ℕ) : Label.{u} := ((ω + j : Ordinal.{u}) : Label.{u})

private theorem isSuccPrelimit_omega0 : Order.IsSuccPrelimit (ω : Ordinal.{u}) :=
  Ordinal.isSuccLimit_omega0.isSuccPrelimit

private theorem isSelfVisible_omegaAdd {k j : ℕ} (h : k ≤ j) :
    IsSelfVisible k (omegaAdd.{u} j) :=
  isSelfVisible_coe_add isSuccPrelimit_omega0 h

private theorem omegaAdd_ne_bot (j : ℕ) : omegaAdd.{u} j ≠ ⊥ := WithBot.coe_ne_bot

private theorem omega_le_omegaAdd (j : ℕ) :
    ¬ omegaAdd.{u} j < ((ω : Ordinal.{u}) : Label.{u}) := by
  intro h
  have h' : ω + (j : Ordinal.{u}) < ω := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h)
  exact absurd h' (not_lt.mpr le_self_add)

private theorem omegaAdd_le_omegaAdd {i j : ℕ} (h : i ≤ j) : omegaAdd.{u} i ≤ omegaAdd j :=
  WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (add_le_add_right (Nat.cast_le.mpr h) _))

private theorem natCast_le_omegaAdd (n j : ℕ) : ((n : ℕ) : Label.{u}) ≤ omegaAdd j :=
  (natCast_label_lt_omega n).le.trans (not_lt.mp (omega_le_omegaAdd j))

private theorem natCast_lt_omegaAdd (n j : ℕ) : ((n : ℕ) : Label.{u}) < omegaAdd j :=
  (natCast_label_lt_omega n).trans_le (not_lt.mp (omega_le_omegaAdd j))

private theorem omegaAdd_lt_omega0_sq (j : ℕ) :
    omegaAdd.{u} j < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) :=
  lt_omega0_sq_iff.mpr (.inr ⟨1, j, by simp [omegaAdd]⟩)

/-! ### The private type: two points, a proper anchor, and a full cell -/

/-- The scopes of the five cells: `{0}`, `{1}` (dead), `univ` (the cells `z₁ = 2`, `z₂ = 3` of
grade `1`) and `univ` (the full cell `4`). -/
def cellScope : Fin 5 → Finset (Fin 2) := ![{0}, {1}, univ, univ, univ]

/-- The grades of the five cells. -/
def cellGrade : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

/-- The cell scheme on two points with the interval plan. -/
def cells : CellScheme (Fin 5) (Fin 2) := ⟨univ, Geometry.intervalPlan univ, cellScope, cellGrade⟩

/-- The codes `1`, `ω + 1`, `ω + 2` at the cells `2`, `3`, `4`, and `⊥` at the dead cells. -/
noncomputable def code : Fin 5 → Label.{u} :=
  ![⊥, ⊥, ((1 : ℕ) : Label.{u}), omegaAdd 1, omegaAdd 2]

private noncomputable def rowValue (s t : Fin 5) : Label.{u} :=
  if s = 2 then (if t = 2 ∨ t = 3 then ((1 : ℕ) : Label.{u}) else ⊥)
  else if s = 3 ∨ s = 4 then code t else ⊥

/-- The rows: the row of `z₁ = 2` reads `z₁` and `z₂` at `1`; the rows of `z₂ = 3` and of the
full cell `4` read the codes `1`, `ω + 1`, `ω + 2`; the dead cells read `⊥`. -/
noncomputable def rows : cells.Rows.{u} := ⟨fun s t ↦ rowValue s t.1⟩

/-- The scheme on two points. -/
noncomputable def S : Scheme.{u} 2 := ⟨5, cells, rows⟩

/-- The labelling `⊥, ⊥, x, y, w`. -/
noncomputable def lab (x y w : Label.{u}) : Fin 5 → Label.{u} := ![⊥, ⊥, x, y, w]


/-! ### Lawful labellings of the private type -/

/-- The graded index of a cell is its scope and grade. -/
theorem gradedIndex_cells (d : Fin 5) : cells.gradedIndex d = (cellScope d, cellGrade d) := rfl

private theorem availability_cases : ∀ s t : Fin 5, cellScope s ⊆ cellScope t →
    cellGrade s = cellGrade t → (s = 0 ∨ s = 1) ∨ (cellScope t = cellScope s ∧
      cellGrade t = cellGrade s) := by
  decide

/-- The labellings `lab x y w` are lawful once the localities at the three live cells hold. -/
private theorem isLawful_lab_of {x y w : Label.{u}} (hx : IsSelfVisible 1 x)
    (hy : IsSelfVisible 1 y) (hw : IsSelfVisible 2 w)
    (h2 : TransformsTo (fun d : cells.below (cells.gradedIndex 2) ↦ cells.grade d) (rows.row 2)
      (fun d ↦ min (lab x y w d) x))
    (h3 : TransformsTo (fun d : cells.below (cells.gradedIndex 3) ↦ cells.grade d) (rows.row 3)
      (fun d ↦ min (lab x y w d) y))
    (h4 : TransformsTo (fun d : cells.below (cells.gradedIndex 4) ↦ cells.grade d) (rows.row 4)
      (fun d ↦ min (lab x y w d) w)) : rows.{u}.IsLawful (lab x y w) where
  orderly d := by
    fin_cases d
    exacts [isSelfVisible_bot _, isSelfVisible_bot _, hx, hy, hw]
  locality s := by
    fin_cases s
    · simpa [lab] using TransformsTo.bot _ (rows.row 0)
    · simpa [lab] using TransformsTo.bot _ (rows.row 1)
    · exact h2
    · exact h3
    · exact h4
  availability s t hst hg := by
    rcases availability_cases s t hst hg with hs | ⟨h1, h2⟩
    · refine ⟨t, rfl, ?_⟩
      rcases hs with rfl | rfl <;> exact bot_le
    · exact ⟨s, Prod.ext h1.symm h2.symm, le_rfl⟩

/-- A locality from a witness, checked cell by cell. -/
private theorem transformsTo_of (s : Fin 5) {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hw : IsWitness g σ) {F : Fin 5 → Label.{u}}
    (h : ∀ d : Fin 5, cells.gradedIndex d ≤ cells.gradedIndex s →
      F d = min (σ (rowValue s d)) (g (cellGrade d))) :
    TransformsTo (fun d : cells.below (cells.gradedIndex s) ↦ cells.grade d) (rows.row s)
      (fun d ↦ F d) :=
  ⟨g, σ, hw, fun d ↦ h d.1 d.2⟩

private theorem not_below_four_two : ¬ cells.gradedIndex (4 : Fin 5) ≤ cells.gradedIndex 2 := by
  decide

private theorem not_below_four_three :
    ¬ cells.gradedIndex (4 : Fin 5) ≤ cells.gradedIndex 3 := by
  decide

private theorem three_le_omegaAdd (j : ℕ) : ((3 : ℕ) : Label.{u}) ≤ omegaAdd j :=
  natCast_le_omegaAdd 3 j

private theorem not_three_le_one : ¬ ((3 : ℕ) : Label.{u}) ≤ ((1 : ℕ) : Label.{u}) :=
  not_le.mpr (natCast_label_lt.mpr (by decide))

private theorem one_lt_omegaAdd (j : ℕ) : ((1 : ℕ) : Label.{u}) < omegaAdd j :=
  natCast_lt_omegaAdd 1 j

private theorem dropFinite_bot : dropFinite (⊥ : Label.{u}) = ⊥ := isWitness_dropFinite.map_bot

private theorem dropFinite_one : dropFinite (1 : Label.{u}) = ⊥ := by
  have h : (1 : Label.{u}) < ((ω : Ordinal.{u}) : Label.{u}) := by simp
  simp only [dropFinite, ite_eq_left h]

private theorem dropFinite_omegaAdd (j : ℕ) : dropFinite (omegaAdd.{u} j) = omegaAdd j := by
  simp only [dropFinite, ite_eq_right (omega_le_omegaAdd j)]

private theorem raise_one : raise (3 : Label.{u}) 1 = 1 := by
  have h : ¬ (3 : Label.{u}) ≤ 1 := by simp
  simp only [raise, ite_eq_right h]

private theorem raise_omegaAdd (j : ℕ) : raise (3 : Label.{u}) (omegaAdd j) = ⊤ := by
  have h : (3 : Label.{u}) ≤ omegaAdd j := by simpa using three_le_omegaAdd.{u} j
  simp only [raise, ite_eq_left h]

private theorem raise_bot' : raise (3 : Label.{u}) ⊥ = ⊥ :=
  raise_bot (bot_lt_iff_ne_bot.mpr (by simp))

private theorem isWitness_raise_three {K : ℕ} (hK : K ≤ 2) :
    IsWitness (stepSuppressor.{u} K) (raise (3 : Label.{u})) :=
  isWitness_raise (by simp; omega) (bot_lt_iff_ne_bot.mpr (by simp))

/-- **The labelling of the private type**, `⊥, ⊥, 1, ⊤, ⊤`, is lawful: raising the codes at `3`
and above to `⊤`. -/
theorem isLawful_lab_one_top_top :
    rows.{u}.IsLawful (lab (1 : Label.{u}) ⊤ ⊤) := by
  refine isLawful_lab_of (by simp) (isSelfVisible_top 1) (isSelfVisible_top 2) ?_ ?_ ?_
  · refine transformsTo_of 2 (F := fun d ↦ min (lab _ _ _ d) _) IsWitness.id_top fun d hd ↦ ?_
    fin_cases d <;> first | exact absurd hd (by decide) | simp [lab, rowValue]
  · refine transformsTo_of 3 (F := fun d ↦ min (lab _ _ _ d) _)
      (isWitness_raise_three (K := 1) (by omega)) fun d hd ↦ ?_
    fin_cases d <;> first | exact absurd hd (by decide) |
      simp [lab, rowValue, code, cellGrade, raise_one, raise_omegaAdd, raise_bot']
  · refine transformsTo_of 4 (F := fun d ↦ min (lab _ _ _ d) _)
      (isWitness_raise_three (K := 2) le_rfl) fun d _ ↦ ?_
    fin_cases d <;> simp [lab, rowValue, code, cellGrade, raise_one, raise_omegaAdd, raise_bot']

/-- **A lawful labelling that drops the anchor `z₁`**: `⊥, ⊥, ⊥, ω + 1, ω + 2`, the codes with
the finite labels sent to `⊥`. -/
theorem isLawful_lab_bot_omegaAdd :
    rows.{u}.IsLawful (lab ⊥ (omegaAdd 1) (omegaAdd 2)) := by
  refine isLawful_lab_of (isSelfVisible_bot 1) (isSelfVisible_omegaAdd (by omega))
    (isSelfVisible_omegaAdd le_rfl) ?_ ?_ ?_
  · refine transformsTo_of 2 (F := fun d ↦ min (lab _ _ _ d) _) IsWitness.bot_top fun d _ ↦ ?_
    fin_cases d <;> simp [lab]
  · refine transformsTo_of 3 (F := fun d ↦ min (lab _ _ _ d) _) isWitness_dropFinite fun d hd ↦ ?_
    fin_cases d <;> first | exact absurd hd (by decide) |
      simp [lab, rowValue, code, dropFinite_bot, dropFinite_one, dropFinite_omegaAdd]
  · refine transformsTo_of 4 (F := fun d ↦ min (lab _ _ _ d) _) isWitness_dropFinite fun d _ ↦ ?_
    fin_cases d <;> simp [lab, rowValue, code, dropFinite_bot, dropFinite_one,
      dropFinite_omegaAdd, omegaAdd_le_omegaAdd]


private theorem topShifter_one :
    TransformsTo (fun d : cells.below (cells.gradedIndex 3) ↦ cells.grade d) (rows.{u}.row 3)
      (fun d ↦ min (lab 1 1 ⊥ d.1) (1 : Label.{u})) := by
  refine ⟨constStepSuppressor 1 1, topShifter,
    isWitness_topShifter (antitone_constStepSuppressor _ _)
      (isSelfVisible_constStepSuppressor (by simp)), fun d ↦ ?_⟩
  obtain ⟨d, hd⟩ := d
  fin_cases d <;>
    simp [lab, rows, rowValue, code, topShifter, constStepSuppressor, cells, cellGrade,
      omegaAdd_ne_bot]

/-- The row of `z₁ = 2` read as a labelling, `⊥, ⊥, 1, 1`, is lawful. -/
private theorem isLawful_lab_one_one_bot : rows.{u}.IsLawful (lab 1 1 ⊥) := by
  refine isLawful_lab_of (by simp) (by simp) (isSelfVisible_bot 2) ?_ topShifter_one ?_
  · refine transformsTo_of 2 (F := fun d ↦ min (lab _ _ _ d) _) IsWitness.id_top fun d hd ↦ ?_
    fin_cases d <;> first | exact absurd hd (by decide) | simp [lab, rowValue]
  · refine transformsTo_of 4 (F := fun d ↦ min (lab _ _ _ d) _) IsWitness.bot_top fun d _ ↦ ?_
    fin_cases d <;> simp [lab]

/-- The codes read as a labelling, `⊥, ⊥, 1, ω + 1, ω + 2`, are lawful. -/
private theorem isLawful_code_lab (w : Label.{u}) (hw : w = ⊥ ∨ w = omegaAdd 2) :
    rows.{u}.IsLawful (lab 1 (omegaAdd 1) w) := by
  have hsv : IsSelfVisible 2 w := by
    rcases hw with rfl | rfl
    exacts [isSelfVisible_bot 2, isSelfVisible_omegaAdd le_rfl]
  refine isLawful_lab_of (by simp) (isSelfVisible_omegaAdd (by omega)) hsv ?_ ?_ ?_
  · refine transformsTo_of 2 (F := fun d ↦ min (lab _ _ _ d) _) IsWitness.id_top fun d hd ↦ ?_
    fin_cases d <;> first | exact absurd hd (by decide) |
      simp [lab, rowValue]
    simpa using (one_lt_omegaAdd.{u} 1).le
  · refine transformsTo_of 3 (F := fun d ↦ min (lab _ _ _ d) _) IsWitness.id_top fun d hd ↦ ?_
    fin_cases d <;> first | exact absurd hd (by decide) |
      simp [lab, rowValue, code]
    simpa using (one_lt_omegaAdd.{u} 1).le
  · rcases hw with rfl | rfl
    · refine transformsTo_of 4 (F := fun d ↦ min (lab _ _ _ d) _) IsWitness.bot_top
        fun d _ ↦ ?_
      fin_cases d <;> simp [lab]
    · refine transformsTo_of 4 (F := fun d ↦ min (lab _ _ _ d) _) IsWitness.id_top
        fun d _ ↦ ?_
      fin_cases d <;> simp [lab, rowValue, code, omegaAdd_le_omegaAdd]
      simpa using (one_lt_omegaAdd.{u} 2).le


/-! ### Legality of the private type -/

/-- The scheme on two points is well formed. -/
theorem isWellFormed_S : S.{u}.IsWellFormed where
  ground_eq := rfl
  isWellFormed := ⟨inferInstance, Geometry.isPlan_intervalPlan univ, fun d ↦ by
    simp only [mem_gradedFaces]
    revert d; decide +kernel⟩

private theorem rowValue_lt (s t : Fin 5) :
    rowValue.{u} s t < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) := by
  have hbot : (⊥ : Label.{u}) < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) := WithBot.bot_lt_coe _
  have h1 := natCast_label_lt_omega0_sq.{u} 1
  have h2 := omegaAdd_lt_omega0_sq.{u} 1
  have h3 := omegaAdd_lt_omega0_sq.{u} 2
  fin_cases s <;> fin_cases t <;> first | exact hbot | exact h1 | exact h2 | exact h3

/-- The scheme on two points is coded. -/
theorem isCoded_S : S.{u}.IsCoded := fun s t ↦ rowValue_lt s t.1

/-- **The rows are consistent**: they are `⊥`, `lab 1 1 ⊥` and the codes. -/
theorem isConsistent_rows : rows.{u}.IsConsistent := by
  intro s
  -- Consistency at `s`: the row of `s` is lawful below its graded index (`IsConsistent`).
  change rows.IsLawfulBelow _ (fun t ↦ rows.row s t)
  rcases (by decide : ∀ s : Fin 5, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) s with
    rfl | rfl | rfl | rfl | rfl
  · exact Rows.isLawfulBelow_const_bot _
  · exact Rows.isLawfulBelow_const_bot _
  · convert isLawful_lab_one_one_bot.isLawfulBelow (cells.gradedIndex 2) using 1
    funext t
    obtain ⟨t, ht⟩ := t
    fin_cases t <;> first | exact absurd ((cells.mem_below).mp ht) (by decide) |
      simp [rows, rowValue, lab]
  · convert (isLawful_code_lab ⊥ (.inl rfl)).isLawfulBelow (cells.gradedIndex 3) using 1
    funext t
    obtain ⟨t, ht⟩ := t
    fin_cases t <;> first | exact absurd ((cells.mem_below).mp ht) (by decide) |
      simp [rows, rowValue, lab, code]
  · convert (isLawful_code_lab (omegaAdd 2) (.inr rfl)).isLawfulBelow (cells.gradedIndex 4)
      using 1
    funext t
    obtain ⟨t, -⟩ := t
    fin_cases t <;> simp [rows, rowValue, lab, code]

private theorem dead_of_ssubset : ∀ A B : Finset (Fin 2),
    A ∈ Geometry.intervalPlan (univ : Finset (Fin 2)) → A ⊆ B → A ≠ B → ∀ d : Fin 5,
      cellScope d ⊆ A → d = 0 ∨ d = 1 := by
  decide +kernel

/-- **The rows are bountiful**: a lift between two pairs of the same grade on different faces
starts from a pair below which every cell is dead, and keeps the ambient labelling. -/
theorem isBountiful_rows : rows.{u}.IsBountiful := by
  refine Rows.isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY h ↦ ?_
  by_cases hXY : X.1 = Y.1
  · exact Rows.cappedLift_of_fst_eq _ hXY
  refine Rows.cappedLift_of_forall_row_self_eq_bot (R := rows.{u})
    (X := X) (Y := (Y.1, X.2)) ⟨h.1, le_rfl⟩ ?_
  intro d hd
  have hdead := dead_of_ssubset X.1 Y.1 hX.1 h.1 hXY d hd.1
  -- The diagonal entry of the row of a dead cell is `⊥` (`rows`, by definition).
  change rowValue d d = ⊥
  rcases hdead with rfl | rfl <;> rfl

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

/-- **The private type** on two points: the dead cells `{0}`, `{1}`, the cells `z₁`, `z₂` of
graded index `(univ, 1)` labelled `1` and `⊤`, and the full cell labelled `⊤`.  The label `1` of
`z₁` is not self-visible at `2`: `z₁` is a proper anchor at the threshold `2`. -/
noncomputable def P (α : Ordinal.{u}) (hα : 1 < α) : StageType.{u} α 2 where
  toScheme := S
  label := lab 1 ⊤ ⊤
  isWellFormed := isWellFormed_S
  isCoded := isCoded_S
  isLawful := isLawful_lab_one_top_top
  atStage d := by
    fin_cases d
    exacts [atStage_bot, atStage_bot, (Label.atStage_one.mpr hα), atStage_top, atStage_top]

/-- **The private type is legal.** -/
theorem isLegal_P (α : Ordinal.{u}) (hα : 1 < α) : (P α hα).IsLegal :=
  StageType.isLegal_iff.mpr ⟨isConsistent_rows, isBountiful_rows, isComplete_cells⟩


/-! ### The donor: one point, two cells read within one block -/

/-- The cells of the donor: two cells of graded index `(univ, 1)` on one point. -/
def donorCells : CellScheme (Fin 2) (Fin 1) :=
  ⟨univ, Geometry.intervalPlan univ, fun _ ↦ univ, fun _ ↦ 1⟩

private noncomputable def donorRowValue (s t : Fin 2) : Label.{u} :=
  if s = 0 then 1 else if t = 0 then 1 else 2

/-- The rows of the donor: the row of `e₁ = 0` reads `(1, 1)`, the row of `e₂ = 1` reads
`(1, 2)`; both values of the row of `e₂` lie in the block `[0, ω)`. -/
noncomputable def donorRows : donorCells.Rows.{u} := ⟨fun s t ↦ donorRowValue s t.1⟩

/-- The scheme of the donor. -/
noncomputable def donorScheme : Scheme.{u} 1 := ⟨2, donorCells, donorRows⟩

/-- The labelling `x₀, x₁` of the donor. -/
noncomputable def donorLab (x₀ x₁ : Label.{u}) : Fin 2 → Label.{u} := ![x₀, x₁]

/-- The labellings `donorLab x₀ x₁` are lawful once the two localities hold. -/
private theorem isLawful_donorLab_of {x₀ x₁ : Label.{u}} (h₀ : IsSelfVisible 1 x₀)
    (h₁ : IsSelfVisible 1 x₁)
    (l₀ : TransformsTo (fun d : donorCells.below (donorCells.gradedIndex 0) ↦ donorCells.grade d)
      (donorRows.row 0) (fun d ↦ min (donorLab x₀ x₁ d) x₀))
    (l₁ : TransformsTo (fun d : donorCells.below (donorCells.gradedIndex 1) ↦ donorCells.grade d)
      (donorRows.row 1) (fun d ↦ min (donorLab x₀ x₁ d) x₁)) :
    donorRows.{u}.IsLawful (donorLab x₀ x₁) where
  orderly d := by fin_cases d; exacts [h₀, h₁]
  locality s := by fin_cases s; exacts [l₀, l₁]
  availability s _ _ _ := ⟨s, rfl, le_rfl⟩

/-- A locality of the donor from a witness, checked cell by cell. -/
private theorem donorTransformsTo_of (s : Fin 2) {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hw : IsWitness g σ) {F : Fin 2 → Label.{u}}
    (h : ∀ d : Fin 2, F d = min (σ (donorRowValue s d)) (g 1)) :
    TransformsTo (fun d : donorCells.below (donorCells.gradedIndex s) ↦ donorCells.grade d)
      (donorRows.row s) (fun d ↦ F d) :=
  ⟨g, σ, hw, fun d ↦ h d.1⟩

private theorem raise_two_one : raise (2 : Label.{u}) 1 = 1 := by
  have h : ¬ (2 : Label.{u}) ≤ 1 := by simp
  simp only [raise, ite_eq_right h]

private theorem raise_two_two : raise (2 : Label.{u}) 2 = ⊤ := by
  simp only [raise, ite_eq_left le_rfl]

/-- **The labelling of the donor**, `1, ⊤`, is lawful: the row of `e₂` is raised at `2`. -/
theorem isLawful_donorLab_one_top : donorRows.{u}.IsLawful (donorLab 1 ⊤) := by
  refine isLawful_donorLab_of (by simp) (isSelfVisible_top 1) ?_ ?_
  · refine donorTransformsTo_of 0 (F := fun d ↦ min (donorLab _ _ d) _) IsWitness.id_top
      fun d ↦ ?_
    fin_cases d <;> simp [donorLab, donorRowValue]
  · refine donorTransformsTo_of 1 (F := fun d ↦ min (donorLab _ _ d) _)
      (isWitness_raise (K := 1) (h := (2 : Label.{u})) (by simp) (bot_lt_iff_ne_bot.mpr (by simp)))
      fun d ↦ ?_
    fin_cases d <;> simp [donorLab, donorRowValue, raise_two_one, raise_two_two]

/-- The row of `e₁` read as a labelling, `1, 1`, is lawful. -/
private theorem isLawful_donorLab_one_one : donorRows.{u}.IsLawful (donorLab 1 1) := by
  refine isLawful_donorLab_of (by simp) (by simp) ?_ ?_
  · refine donorTransformsTo_of 0 (F := fun d ↦ min (donorLab _ _ d) _) IsWitness.id_top
      fun d ↦ ?_
    fin_cases d <;> simp [donorLab, donorRowValue]
  · refine donorTransformsTo_of 1 (F := fun d ↦ min (donorLab _ _ d) _)
      (isWitness_topShifter (antitone_constStepSuppressor 1 1)
        (isSelfVisible_constStepSuppressor (by simp))) fun d ↦ ?_
    fin_cases d <;> simp [donorLab, donorRowValue, topShifter, constStepSuppressor]

/-- The row of `e₂` read as a labelling, `1, 2`, is lawful. -/
private theorem isLawful_donorLab_one_two : donorRows.{u}.IsLawful (donorLab 1 2) := by
  refine isLawful_donorLab_of (by simp) (by simp) ?_ ?_
  · refine donorTransformsTo_of 0 (F := fun d ↦ min (donorLab _ _ d) _) IsWitness.id_top
      fun d ↦ ?_
    fin_cases d <;> simp [donorLab, donorRowValue]
  · refine donorTransformsTo_of 1 (F := fun d ↦ min (donorLab _ _ d) _) IsWitness.id_top
      fun d ↦ ?_
    fin_cases d <;> simp [donorLab, donorRowValue]

/-- **The donor's rows forbid `⊥` at `e₁` with a label other than `⊥` at `e₂`**: locality at `e₂`
reads `e₁` and `e₂` at `1` and `2 = vr_2(1, 2)`; a shifter sending `1` to `⊥` sends `2` to
`vr_2(⊥, 2) = ⊥`, since the guard of the commutation law holds at `⊥`. -/
theorem eq_bot_of_isLawful_donor {ρ : Fin 2 → Label.{u}} (hρ : donorRows.IsLawful ρ)
    (h₀ : ρ 0 = ⊥) : ρ 1 = ⊥ := by
  obtain ⟨g, σ, hw, heq⟩ := hρ.locality 1
  have h0 := heq ⟨0, (le_rfl : donorCells.gradedIndex 0 ≤ donorCells.gradedIndex 1)⟩
  have h1 := heq ⟨1, (le_rfl : donorCells.gradedIndex 1 ≤ donorCells.gradedIndex 1)⟩
  -- The row of `e₂` reads `1` at `e₁` and `2` at `e₂` (`donorRows`, by definition).
  change min (ρ 0) (ρ 1) = min (σ 1) (g 1) at h0
  change min (ρ 1) (ρ 1) = min (σ 2) (g 1) at h1
  rw [h₀, min_eq_left bot_le] at h0
  rw [min_self] at h1
  by_contra hne
  have hg : g 1 ≠ ⊥ := fun hg ↦ hne (by rw [h1, hg, min_eq_right bot_le])
  have hσ1 : σ 1 = ⊥ := (min_eq_bot.mp h0.symm).resolve_right hg
  have hσ2 : σ 2 = ⊥ := by
    have h := hw.visibilityReplace_comm 1 2 (by rw [hσ1]; exact bot_le) 2 le_rfl
    have hvr : visibilityReplace 2 2 (1 : Label.{u}) = 2 := by simp
    rw [hvr, hσ1, visibilityReplace_bot] at h
    exact h
  exact hne (by rw [h1, hσ2, min_eq_left bot_le])

/-- The donor's scheme is well formed. -/
theorem isWellFormed_donorScheme : donorScheme.{u}.IsWellFormed where
  ground_eq := rfl
  isWellFormed := ⟨inferInstance, Geometry.isPlan_intervalPlan univ, fun d ↦ by
    simp only [mem_gradedFaces]
    revert d; decide +kernel⟩

/-- The donor's scheme is coded. -/
theorem isCoded_donorScheme : donorScheme.{u}.IsCoded := fun s t ↦ by
  -- The row values are `1` and `2` (`donorRows`, by definition).
  change donorRowValue s t.1 < _
  have h1 := natCast_label_lt_omega0_sq.{u} 1
  have h2 := natCast_label_lt_omega0_sq.{u} 2
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2
  unfold donorRowValue; split_ifs <;> assumption

/-- The donor's rows are consistent. -/
theorem isConsistent_donorRows : donorRows.{u}.IsConsistent := by
  intro s
  -- Consistency at `s`: the row of `s` is lawful below its graded index (`IsConsistent`).
  change donorRows.IsLawfulBelow _ (fun t ↦ donorRows.row s t)
  rcases (by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) s with rfl | rfl
  · convert isLawful_donorLab_one_one.isLawfulBelow (donorCells.gradedIndex 0) using 1
    funext t
    obtain ⟨t, -⟩ := t
    fin_cases t <;> simp [donorRows, donorRowValue, donorLab]
  · convert isLawful_donorLab_one_two.isLawfulBelow (donorCells.gradedIndex 1) using 1
    funext t
    obtain ⟨t, -⟩ := t
    fin_cases t <;> simp [donorRows, donorRowValue, donorLab]

private theorem univ_of_mem_intervalPlan_one :
    ∀ B ∈ Geometry.intervalPlan (Finset.univ : Finset (Fin 1)), 0 < #B → B = Finset.univ := by
  decide +kernel

/-- The donor's rows are bountiful: its graded faces all lie on the whole point. -/
theorem isBountiful_donorRows : donorRows.{u}.IsBountiful := by
  refine Rows.isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY _ ↦ ?_
  refine Rows.cappedLift_of_fst_eq _ ?_
  rw [univ_of_mem_intervalPlan_one X.1 hX.1 (hX.2.1.trans_le hX.2.2),
    univ_of_mem_intervalPlan_one Y.1 hY.1 (hY.2.1.trans_le hY.2.2)]

/-- The donor's cell scheme is complete. -/
theorem isComplete_donorCells : donorCells.IsComplete := by
  intro X hX
  have hX1 := univ_of_mem_intervalPlan_one X.1 hX.1 (hX.2.1.trans_le hX.2.2)
  have hX2 : X.2 = 1 := by
    have := hX.2.2; rw [hX1] at this; simp at this; have := hX.2.1; omega
  exact ⟨0, Prod.ext hX1.symm hX2.symm⟩

/-- **The donor** on one point: the cells `e₁`, `e₂` labelled `1` and `⊤`.  The label `1` of `e₁`
is `vr_2(1, 1)`, anchored at the cell `z₁` of the private type. -/
noncomputable def donor (α : Ordinal.{u}) (hα : 1 < α) : StageType.{u} α 1 where
  toScheme := donorScheme
  label := donorLab 1 ⊤
  isWellFormed := isWellFormed_donorScheme
  isCoded := isCoded_donorScheme
  isLawful := isLawful_donorLab_one_top
  atStage d := by fin_cases d; exacts [(Label.atStage_one.mpr hα), atStage_top]

/-- **The donor is legal.** -/
theorem isLegal_donor (α : Ordinal.{u}) (hα : 1 < α) : (donor α hα).IsLegal :=
  StageType.isLegal_iff.mpr ⟨isConsistent_donorRows, isBountiful_donorRows, isComplete_donorCells⟩


/-! ### The refutation -/

open StageType GatedExtensionExample

private theorem one_ne_top : (1 : Label.{u}) ≠ ⊤ :=
  ne_of_lt (by simpa using (natCast_label_lt_omega.{u} 1).trans_le le_top)

/-- A label other than `⊥` that is self-visible at `2` is not at most `1`. -/
private theorem not_le_one_of_isSelfVisible {c : Label.{u}} (hc : IsSelfVisible 2 c)
    (hc0 : c ≠ ⊥) : ¬ c ≤ 1 := by
  induction c using recBotCoeTop with
  | bot => exact absurd rfl hc0
  | coe o =>
    intro h
    have ho : o ≤ 1 := by
      have h' : ((o : Ordinal.{u}) : Label.{u}) ≤ ((1 : Ordinal.{u}) : Label.{u}) := by
        simpa using h
      exact WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp h')
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (ho.trans_lt (by simp))
    have hk : k ≤ 1 := by exact_mod_cast ho
    have hsv : IsSelfVisible 2 (k : Label.{u}) := hc
    rw [isSelfVisible_natCast] at hsv
    omega
  | top => exact not_le.mpr (by simpa using (natCast_label_lt_omega.{u} 1).trans_le le_top)

/-- **The bottom transport condition fails** for the private type, the donor, and every cap
label `c ≠ ⊥` self-visible at `2`.  The lawful labelling `⊥, ⊥, ⊥, ω + 1, ω + 2` of the private
type drops the only possible anchor `z₁` of the donor cell `e₁` and keeps every cell labelled `⊤`,
so the condition asks for a lawful labelling of the donor that is `⊥` at `e₁` and not at `e₂`;
the donor's rows forbid it (`eq_bot_of_isLawful_donor`). -/
theorem not_carriesBottoms (α : Ordinal.{u}) (hα : 1 < α) {c : Label.{u}}
    (hc : IsSelfVisible 2 c) (hc0 : c ≠ ⊥) : ¬ CarriesBottoms (P α hα) (donor α hα) c := by
  intro H
  have hc1 := not_le_one_of_isSelfVisible hc hc0
  obtain ⟨ρ, hρ, hj⟩ := H (lab ⊥ (omegaAdd 1) (omegaAdd 2)) isLawful_lab_bot_omegaAdd
    fun i hi _ ↦ by
      have h4 : ∀ i : Fin 5, (cellScope i, cellGrade i) = ((univ : Finset (Fin 2)), 2) →
          i = 4 := by decide
      rw [h4 i hi]; exact omegaAdd_ne_bot 2
  have h0 : ρ (0 : Fin 2) = ⊥ := by
    refine (hj (0 : Fin 2) (Finset.mem_univ _) (by
      change (1 : Label.{u}) ≠ ⊥; simp)).1 hc1
      fun i k _ hik ↦ ?_
    -- The labels of the private type and of the donor are `lab 1 ⊤ ⊤` and `donorLab 1 ⊤`.
    change (1 : Label.{u}) = visibilityReplace 2 k (lab 1 ⊤ ⊤ i) at hik
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change (1 : Label.{u}) = Label.visibilityReplace 2 k ⊤ at hik
      exact absurd hik (by rw [visibilityReplace_top]; exact one_ne_top)
    · change (1 : Label.{u}) = Label.visibilityReplace 2 k ⊤ at hik
      exact absurd hik (by rw [visibilityReplace_top]; exact one_ne_top)
  have h1 : ρ (1 : Fin 2) ≠ ⊥ := by
    refine (hj (1 : Fin 2) (Finset.mem_univ _) (by change (⊤ : Label.{u}) ≠ ⊥; simp)).2
      fun i hi ↦ ?_
    -- The labels of the private type and of the donor are `lab 1 ⊤ ⊤` and `donorLab 1 ⊤`.
    change (∃ k ≤ 2, (⊤ : Label.{u}) = visibilityReplace 2 k (lab 1 ⊤ ⊤ i)) ∨
      (c ≤ lab 1 ⊤ ⊤ i ∧ c ≤ ⊤) at hi
    fin_cases i
    · rcases hi with ⟨k, -, hk⟩ | ⟨hle, -⟩
      · change (⊤ : Label.{u}) = Label.visibilityReplace 2 k ⊥ at hk; simp at hk
      · exact absurd (le_bot_iff.mp hle) hc0
    · rcases hi with ⟨k, -, hk⟩ | ⟨hle, -⟩
      · change (⊤ : Label.{u}) = Label.visibilityReplace 2 k ⊥ at hk; simp at hk
      · exact absurd (le_bot_iff.mp hle) hc0
    · rcases hi with ⟨k, -, hk⟩ | ⟨hle, -⟩
      · change (⊤ : Label.{u}) = Label.visibilityReplace 2 k 1 at hk
        exact absurd (visibilityReplace_eq_top_iff.mp hk.symm) one_ne_top
      · exact absurd hle hc1
    · exact omegaAdd_ne_bot 1
    · exact omegaAdd_ne_bot 2
  exact h1 (eq_bot_of_isLawful_donor hρ h0)

/-- **The private type has no coupled gated extension with the donor**, over the empty face: the
cap of a coupled gated extension is not labelled `⊥` and is self-visible at `2`, so the bottom
transport condition it forces (`StageType.CoupledGatedExtension.carriesBottoms`) fails
(`not_carriesBottoms`). -/
theorem isEmpty_coupledGatedExtension (α : Ordinal.{u}) (hα : 1 < α) (f : Fin 0 ↪ Fin 2) :
    IsEmpty (CoupledGatedExtension (P α hα) f (donor α hα)) := by
  refine ⟨fun E ↦ ?_⟩
  have hgr : E.display.toCellScheme.grade E.cap = 2 := congrArg Prod.snd E.gradedIndex_cap
  have hc : IsSelfVisible 2 (E.display.label E.cap) := by
    have := E.display.isLawful.orderly E.cap
    rwa [hgr] at this
  exact not_carriesBottoms α hα hc E.isGate.cap_ne_bot (E.carriesBottoms rfl)

/-- **The coupled gated pinned extension property fails at every stage above `1`.**  It is
applied to the private type `P α`, the empty root, the donor `donor α` (anchored below the full
cell `4`: its cell labelled `1` has the anchor `z₁`, and its other cell is labelled `⊤`), and the
cap `4`; no coupled gated extension exists (`isEmpty_coupledGatedExtension`). -/
theorem not_hasCoupledGatedPinnedExtensions (α : Ordinal.{u}) (hα : 1 < α) :
    ¬ HasCoupledGatedPinnedExtensions.{u} α := by
  intro h
  have hf : univ.map emptyRoot ∈ (P α hα).toCellScheme.faces := by
    -- The faces of `P α` are the interval plan of `univ` (`cells`, by definition).
    change _ ∈ Geometry.intervalPlan univ; decide +kernel
  have hfd : univ.map (Fin.castSuccEmb : Fin 0 ↪ Fin 1) ∈ (donor α hα).toCellScheme.faces := by
    -- The faces of the donor are the interval plan of `univ` (`donorCells`, by definition).
    change _ ∈ Geometry.intervalPlan univ; decide +kernel
  have hdp : restrictFace Fin.castSuccEmb (donor α hα) = some ((P α hα).comap emptyRoot hf) := by
    rw [restrictFace_of_mem _ _ hfd]; exact congrArg some (StageType.eq_of_zero _ _)
  have hanc : (P α hα).IsAnchored (4 : Fin 5) (donor α hα) := by
    intro j _ _ hlt
    fin_cases j
    · -- The cell `e₁` is labelled `1 = vr_2(1, 1)`, the label of `z₁` (`P`, `donor`).
      refine ⟨(2 : Fin 5), 1, by omega, ?_⟩
      change (1 : Label.{u}) = Label.visibilityReplace 2 1 (1 : Label.{u})
      simp
    · -- The cell `e₂` is labelled `⊤`, not below the label `⊤` of the cap.
      exact absurd hlt (by change ¬ (⊤ : Label.{u}) < ⊤; exact lt_irrefl _)
  obtain ⟨E, -⟩ := h (P α hα) emptyRoot ((P α hα).comap emptyRoot hf) (donor α hα) (4 : Fin 5)
    (isLegal_P α hα) (restrictFace_of_mem _ _ hf) (isLegal_donor α hα) hdp rfl
    (by change (⊤ : Label.{u}) ≠ ⊥; simp) (by omega) hanc
  exact (isEmpty_coupledGatedExtension α hα emptyRoot).false E

/-! ### The refuting input meets the finite conditions of an acquired private context -/

/-- **The finite conditions of an acquired private context do not give the bottom transport
condition.**  The refuting input satisfies, with private arity `2` over the empty root, the finite
stage-type and label conditions of the output of `Realization.IsModel.exists_privateContext` and
of its anchored form (`y.type := P α`, at every floor `γ < α`, with `N₀ ≤ 2`): a legal private
type with the root as a literal face, a legal donor with the same root face, arity above `0 + 1`,
a cell `C = 4` of graded index `(univ, 2)` labelled above every `γ < α`, for every ordinal donor
label a reference cell (`z₁`, labelled `1 = vr_2(1, 1)`, not self-visible at `2`, below the label
of `C`), and anchoring below `C`; and the bottom transport condition fails there
(`not_carriesBottoms`).  This is a statement about stage types at one input: no occurrence of it
in an actual model is exhibited.  The row of `C` reads `z₁` at `1` and `C` itself at `ω + 2`, a
block higher (`CellScheme.Rows.IsLawful.lt_row_self_of_eq_bot`).  The existing acquisition proof
(uniformity, high-arity dominance, exact consistency) does not establish control of this row
jointly with the label of `C` above the floor; whether models acquire a private context
satisfying the condition from the full model axioms is undecided. -/
theorem exists_privateContext_not_carriesBottoms (α : Ordinal.{u}) (hα : 1 < α) :
    ∃ (P : StageType.{u} α 2) (f : Fin 0 ↪ Fin 2) (p : StageType.{u} α 0)
      (d : StageType.{u} α (0 + 1)) (C : Fin P.card),
      P.IsLegal ∧ restrictFace f P = some p ∧ d.IsLegal ∧
        restrictFace Fin.castSuccEmb d = some p ∧ 0 + 1 < 2 ∧
        P.toCellScheme.gradedIndex C = (Finset.univ, 2) ∧
        (∀ γ : Ordinal.{u}, γ < α → (γ : Label.{u}) < P.label C) ∧
        (∀ (j : Fin d.card) (o : Ordinal.{u}), d.label j = o →
          ∃ z, ∃ i < 2, d.label j = visibilityReplace 2 i (P.label z) ∧
            ¬ IsSelfVisible 2 (P.label z) ∧ P.label z < P.label C) ∧
        IsAnchored P C d ∧ ¬ CarriesBottoms P d (P.label C) := by
  have hf : univ.map emptyRoot ∈ (P α hα).toCellScheme.faces := by
    -- The faces of `P α` are the interval plan of `univ` (`cells`, by definition).
    change _ ∈ Geometry.intervalPlan univ; decide +kernel
  have hfd : univ.map (Fin.castSuccEmb : Fin 0 ↪ Fin 1) ∈ (donor α hα).toCellScheme.faces := by
    -- The faces of the donor are the interval plan of `univ` (`donorCells`, by definition).
    change _ ∈ Geometry.intervalPlan univ; decide +kernel
  have hdp : restrictFace Fin.castSuccEmb (donor α hα) = some ((P α hα).comap emptyRoot hf) := by
    rw [restrictFace_of_mem _ _ hfd]; exact congrArg some (StageType.eq_of_zero _ _)
  have h1 : (1 : Label.{u}) = Label.visibilityReplace 2 1 (1 : Label.{u}) := by simp
  refine ⟨P α hα, emptyRoot, (P α hα).comap emptyRoot hf, donor α hα, (4 : Fin 5),
    isLegal_P α hα, restrictFace_of_mem _ _ hf, isLegal_donor α hα, hdp, by omega, rfl,
    fun γ _ ↦ ?_, fun j o hj ↦ ?_, fun j _ _ hlt ↦ ?_, not_carriesBottoms α hα ?_ ?_⟩
  · -- The cell `4` is labelled `⊤`.
    change (γ : Label.{u}) < ⊤
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top γ)
  · fin_cases j
    · -- The cell `e₁` is labelled `1 = vr_2(1, 1)`, the label of `z₁` (`P`, `donor`).
      refine ⟨(2 : Fin 5), 1, by omega, h1, ?_, ?_⟩
      · -- The label of `z₁` is `1` (`P`).
        change ¬ IsSelfVisible 2 (1 : Label.{u})
        rw [← Nat.cast_one, isSelfVisible_natCast]; omega
      · -- The labels of `z₁` and of the cap are `1` and `⊤` (`P`).
        change (1 : Label.{u}) < ⊤
        exact lt_of_le_of_ne le_top one_ne_top
    · -- The cell `e₂` is labelled `⊤`, not an ordinal.
      exact absurd hj (by
        change (⊤ : Label.{u}) ≠ _
        exact fun h ↦ WithTop.top_ne_coe (WithBot.coe_injective h))
  · fin_cases j
    · exact ⟨(2 : Fin 5), 1, by omega, h1⟩
    · -- The cell `e₂` is labelled `⊤`, not below the label `⊤` of the cap.
      exact absurd hlt (by change ¬ (⊤ : Label.{u}) < ⊤; exact lt_irrefl _)
  · -- The cap is labelled `⊤` (`P`).
    change IsSelfVisible 2 (⊤ : Label.{u})
    exact isSelfVisible_top 2
  · -- The cap is labelled `⊤` (`P`).
    change (⊤ : Label.{u}) ≠ ⊥
    simp

/-! ### A member of every dominance family that does not carry -/

/-- **A dominance step need not give a carrying cap**: the refuting private type `P α` is a coface
of its face on the first point that lies in every dominance family, with its full cell `4`
labelled `⊤` above every floor, and the bottom transport condition fails for it and the donor at
that label (`not_carriesBottoms`).  So the finite condition "every member of a dominance family
carries the bottoms at its dominating cell" is false; this refutes that sufficient condition, not
the acquisition of carrying contexts by models.  It is a statement about stage types: no occurrence
of `P α` in a model is exhibited. -/
theorem exists_mem_dominanceFamily_not_carriesBottoms (α : Ordinal.{u})
    (hα : 1 < α) :
    ∃ (p : StageType.{u} α 1) (q : StageType.{u} α 2) (C : Fin q.card),
      (∀ γ : Ordinal.{u}, q ∈ p.cofaces ∩ StageType.dominanceFamily γ) ∧
      q.toCellScheme.gradedIndex C = (Finset.univ, 2) ∧
      (∀ γ : Ordinal.{u}, (γ : Label.{u}) < q.label C) ∧
      ¬ StageType.CarriesBottoms q (donor α hα) (q.label C) := by
  have hf : univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (P α hα).toCellScheme.faces := by
    -- The faces of `P α` are the interval plan of `univ` (`cells`, by definition).
    change _ ∈ Geometry.intervalPlan univ; decide +kernel
  -- The cell `4` has grade `2` and is labelled `⊤` (`P`, by definition).
  have htop : ∀ γ : Ordinal.{u}, (γ : Label.{u}) < (P α hα).label (4 : Fin 5) := fun γ ↦ by
    change (γ : Label.{u}) < ⊤
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top γ)
  refine ⟨(P α hα).comap Fin.castSuccEmb hf, P α hα, (4 : Fin 5), fun γ ↦
    ⟨⟨isLegal_P α hα, StageType.restrictFace_of_mem _ _ hf⟩, (4 : Fin 5), rfl, htop γ⟩, rfl, htop,
    not_carriesBottoms α hα ?_ ?_⟩
  · -- The cell `4` is labelled `⊤` (`P`).
    change IsSelfVisible 2 (⊤ : Label.{u})
    exact isSelfVisible_top 2
  · -- The cell `4` is labelled `⊤` (`P`).
    change (⊤ : Label.{u}) ≠ ⊥
    simp

/-! ### Several caps at the refuting input -/

/-- **The refuting input of the coupled property fails the per-block condition** for every family
of caps in which one cap labelled above `1` reads the donor label `1` and one cap labelled above
`1` reads the donor label `⊤`.  The lawful labelling `⊥, ⊥, ⊥, ω + 1, ω + 2` keeps every cell
labelled above `1` and drops the only possible anchor `z₁` of `e₁`, so the condition asks for a
lawful labelling of the donor `⊥` at `e₁` and not at `e₂`, which the donor's rows forbid
(`eq_bot_of_isLawful_donor`).  The donor's proper labels lie in one block, so here one gate per
block is one gate. -/
theorem not_carriesBottomsPerBlock (α : Ordinal.{u}) (hα : 1 < α) {k : ℕ}
    {X : Fin k → Finset (Fin 2) × ℕ} {c : Fin k → Label.{u}} {L : Fin k → Set Label.{u}}
    {t₁ t₂ : Fin k} (h₁ : (1 : Label.{u}) ∈ L t₁) (hc₁ : (1 : Label.{u}) < c t₁)
    (h₂ : (⊤ : Label.{u}) ∈ L t₂) (hc₂ : (1 : Label.{u}) < c t₂) :
    ¬ CarriesBottomsPerBlock (P α hα) (donor α hα) X c L := by
  intro H
  obtain ⟨ρ, hρ, hj⟩ := H (lab ⊥ (omegaAdd 1) (omegaAdd 2)) isLawful_lab_bot_omegaAdd
  have h1top : (1 : Label.{u}) ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hc₁ le_top)
  -- A cap labelled above `1` is labelled `⊤`, at a cell that the labelling keeps.
  have hkeep : ∀ t, (1 : Label.{u}) < c t → ∀ i, (P α hα).toCellScheme.gradedIndex i = X t →
      (P α hα).label i = c t → lab ⊥ (omegaAdd 1) (omegaAdd 2) i ≠ ⊥ := by
    intro t ht i _ hi
    -- The labels of the private type are `lab 1 ⊤ ⊤` (`P`, by definition).
    change lab 1 ⊤ ⊤ i = c t at hi
    fin_cases i
    · exact absurd (hi ▸ ht) not_lt_bot
    · exact absurd (hi ▸ ht) not_lt_bot
    · exact absurd (hi ▸ ht) (lt_irrefl _)
    · exact WithBot.coe_ne_bot
    · exact WithBot.coe_ne_bot
  have h0 : ρ (0 : Fin 2) = ⊥ := by
    refine (hj t₁ (hkeep t₁ hc₁) (0 : Fin 2) (Finset.mem_univ _)
      (by change (1 : Label.{u}) ≠ ⊥; simp) h₁).1 (not_le_of_gt hc₁) fun i k' _ hik ↦ ?_
    -- The labels of the private type and of the donor are `lab 1 ⊤ ⊤` and `donorLab 1 ⊤`.
    change (1 : Label.{u}) = visibilityReplace _ k' (lab 1 ⊤ ⊤ i) at hik
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact absurd (hik.trans (visibilityReplace_top _ _)) h1top
    · exact absurd (hik.trans (visibilityReplace_top _ _)) h1top
  have h1 : ρ (1 : Fin 2) ≠ ⊥ := by
    refine (hj t₂ (hkeep t₂ hc₂) (1 : Fin 2) (Finset.mem_univ _)
      (by change (⊤ : Label.{u}) ≠ ⊥; simp) h₂).2 fun i hi ↦ ?_
    -- The labels of the private type and of the donor are `lab 1 ⊤ ⊤` and `donorLab 1 ⊤`.
    change (∃ k' ≤ (X t₂).2, (⊤ : Label.{u}) = visibilityReplace _ k' (lab 1 ⊤ ⊤ i)) ∨
      (c t₂ ≤ lab 1 ⊤ ⊤ i ∧ c t₂ ≤ ⊤) at hi
    fin_cases i
    · rcases hi with ⟨k', -, hk⟩ | ⟨hle, -⟩
      · change (⊤ : Label.{u}) = Label.visibilityReplace _ k' ⊥ at hk; simp at hk
      · exact absurd (lt_of_lt_of_le hc₂ hle) not_lt_bot
    · rcases hi with ⟨k', -, hk⟩ | ⟨hle, -⟩
      · change (⊤ : Label.{u}) = Label.visibilityReplace _ k' ⊥ at hk; simp at hk
      · exact absurd (lt_of_lt_of_le hc₂ hle) not_lt_bot
    · rcases hi with ⟨k', -, hk⟩ | ⟨hle, -⟩
      · change (⊤ : Label.{u}) = Label.visibilityReplace _ k' 1 at hk
        exact absurd (visibilityReplace_eq_top_iff.mp hk.symm) h1top
      · exact absurd (lt_of_lt_of_le hc₂ hle) (lt_irrefl _)
    · exact WithBot.coe_ne_bot
    · exact WithBot.coe_ne_bot
  exact h1 (eq_bot_of_isLawful_donor hρ h0)

/-- **The refuting private type has no per-block caps above the root's arity plus one**: every
family of cells of `P α` of grade above `0 + 1`, in which some cell reads the donor label `1` and
some cell reads the donor label `⊤`, fails the per-block condition.  The only cell of grade `2` is
the full cell, labelled `⊤` (`not_carriesBottomsPerBlock`).  So the refuting input is not a
per-block carrying private type at any floor. -/
theorem not_carriesBottomsPerBlock_of_one_lt_grade (α : Ordinal.{u}) (hα : 1 < α) {k : ℕ}
    {C : Fin k → Fin (P α hα).card} {L : Fin k → Set Label.{u}}
    (hC : ∀ t, 0 + 1 < (P α hα).toCellScheme.grade (C t)) {t₁ t₂ : Fin k}
    (h₁ : (1 : Label.{u}) ∈ L t₁) (h₂ : (⊤ : Label.{u}) ∈ L t₂) :
    ¬ CarriesBottomsPerBlock (P α hα) (donor α hα)
      (fun t ↦ (P α hα).toCellScheme.gradedIndex (C t)) (fun t ↦ (P α hα).label (C t)) L := by
  -- A cell of grade above `1` is the full cell `4`, labelled `⊤` (`P`, by definition).
  have key : ∀ i : Fin 5, 0 + 1 < cellGrade i → (1 : Label.{u}) < lab 1 ⊤ ⊤ i := by
    intro i h
    fin_cases i <;> simp [cellGrade] at h
    change (1 : Label.{u}) < ⊤
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  have htop : ∀ t, (1 : Label.{u}) < (P α hα).label (C t) := fun t ↦ key (C t) (hC t)
  exact not_carriesBottomsPerBlock α hα h₁ (htop t₁) h₂ (htop t₂)

/-- **The refuting input has no per-block coupled gated extension reading the donor above `1`**:
over the empty root, no per-block coupled gated extension of `P α` with the donor has a gate that
reads the donor label `1` and a gate that reads the donor label `⊤`, both against caps labelled
above `1` (`PerBlockCoupledGatedExtension.carriesBottomsPerBlock`, `not_carriesBottomsPerBlock`).
So one gate per block does not remove the obstruction of the coupled property at this input, whose
donor has its proper labels in one block. -/
theorem not_perBlockCoupledGatedExtension (α : Ordinal.{u}) (hα : 1 < α) {f : Fin 0 ↪ Fin 2}
    {k : ℕ} (E : PerBlockCoupledGatedExtension (P α hα) f (donor α hα) k) {t₁ t₂ : Fin k}
    (h₁ : (1 : Label.{u}) ∈ E.readLabels t₁) (hc₁ : (1 : Label.{u}) < E.display.label (E.cap t₁))
    (h₂ : (⊤ : Label.{u}) ∈ E.readLabels t₂)
    (hc₂ : (1 : Label.{u}) < E.display.label (E.cap t₂)) : False :=
  not_carriesBottomsPerBlock α hα h₁ hc₁ h₂ hc₂ E.carriesBottomsPerBlock

/-- **The refuting input fails the bottom transport condition at the grade `1`**: no cap label
above `1` at the cells of graded index `(univ, 1)` carries the bottoms there (the subfull cap of
`Realization/TightCap`, one grade below the full grade `2`).  This is at `N = 1` over the empty
root, where `Realization.HasCarryingSubfullContext` requires `x.arity + 1 < N`, which is false; so
it refutes the bottom transport condition `StageType.CarriesBottomsAt` at the subfull grade, not a
subfull carrying context.  It is `not_carriesBottomsPerBlock`
with one cap of graded index `(univ, 1)` reading every label
(`carriesBottomsPerBlock_one_iff_at`). -/
theorem not_carriesBottomsAt_one (α : Ordinal.{u}) (hα : 1 < α) {c : Label.{u}}
    (hc : (1 : Label.{u}) < c) : ¬ (P α hα).CarriesBottomsAt (donor α hα) c 1 := fun h ↦
  not_carriesBottomsPerBlock α hα (t₁ := 0) (t₂ := 0) (Set.mem_univ _) hc (Set.mem_univ _) hc
    (StageType.carriesBottomsPerBlock_one_iff_at.mpr h)

end VaughtConjecture.CoupledGatedExtensionCounterexample

end
