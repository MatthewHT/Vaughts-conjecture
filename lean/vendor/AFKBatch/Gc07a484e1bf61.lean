-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import VaughtConjecture.Scheme.Bountiful
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import VaughtConjecture.Scheme.Row
import Mathlib.Order.Filter.AtTopBot.Basic


-- VaughtConjecture.Extension.Basic
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fin.Tuple.Embedding
-- import Mathlib.Data.Fintype.Basic
-- import Mathlib.Data.Fintype.EquivFin

/-!
# Extending a face by one point

Roadmap, Layer 3 (the coatom extension construction and the exact pinned extension, row 6 of the
table of 3.4: the embeddings of charts along which their faces are taken).

A face of a chart on `n` points is an embedding `f : Fin m ↪ Fin n`.  Adding a point `x` outside
its range is Mathlib's `Fin.Embedding.snoc f hx`, whose range is that of `f` with `x` added
(`Fin.Embedding.univ_map_snoc`).  Adding a new point to the chart as well gives
**`extendByLast f : Fin (m + 1) ↪ Fin (n + 1)`**, the face `f` followed by the new point: it is
`f` on the old points (`castSuccEmb_trans_extendByLast`), sends the last point to the last point,
commutes with composition (`extendByLast_trans`), and extends the identity to the identity
(`extendByLast_refl`).

A proper face, an embedding whose image is not the whole ground set, has a nonempty target
(`pos_of_univ_map_ne`); `Fin.castLEEmb` into a strictly larger `Fin` is a proper face
(`univ_map_castLEEmb_ne`).

## Placement

`Fin.Embedding.univ_map_snoc` belongs in `Mathlib.Data.Fin.Tuple.Embedding`, beside
`Fin.Embedding.snoc`.
-/

open Finset

/-- The range of `Fin.Embedding.snoc f ha` is the range of `f` with `a` added. -/
theorem Fin.Embedding.univ_map_snoc {α : Type*} [DecidableEq α] {m : ℕ} (f : Fin m ↪ α) {a : α}
    (ha : a ∉ Set.range f) : univ.map (Fin.Embedding.snoc f ha) = insert a (univ.map f) := by
  ext y
  simp only [mem_map, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl Fin.Embedding.snoc_last
    | cast i => exact Or.inr ⟨i, Fin.Embedding.snoc_castSucc.symm⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last m, Fin.Embedding.snoc_last⟩
    · exact ⟨i.castSucc, Fin.Embedding.snoc_castSucc⟩

namespace VaughtConjecture

variable {m n k : ℕ}

/-- The face `f` followed by the new point: the embedding of `Fin (m + 1)` into `Fin (n + 1)`
that is `f` on `Fin m` and sends the last point to the last point. -/
def extendByLast (f : Fin m ↪ Fin n) : Fin (m + 1) ↪ Fin (n + 1) :=
  Fin.Embedding.snoc (f.trans Fin.castSuccEmb) (a := Fin.last n) fun ⟨i, hi⟩ ↦
    (Fin.castSucc_lt_last (f i)).ne hi

/-- `extendByLast f` sends an old point `i` to `f i`, as an old point. -/
@[simp] theorem extendByLast_castSucc (f : Fin m ↪ Fin n) (i : Fin m) :
    extendByLast f i.castSucc = (f i).castSucc :=
  Fin.Embedding.snoc_castSucc

/-- `extendByLast f` sends the last point to the last point. -/
@[simp] theorem extendByLast_last (f : Fin m ↪ Fin n) :
    extendByLast f (Fin.last m) = Fin.last n :=
  Fin.Embedding.snoc_last

/-- The face `f` followed by the new point restricts to `f` on the old points. -/
theorem castSuccEmb_trans_extendByLast (f : Fin m ↪ Fin n) :
    Fin.castSuccEmb.trans (extendByLast f) = f.trans Fin.castSuccEmb :=
  Fin.Embedding.init_snoc _ _

/-- Extending the identity by the new point is the identity. -/
@[simp] theorem extendByLast_refl :
    extendByLast (Function.Embedding.refl (Fin m)) = Function.Embedding.refl (Fin (m + 1)) :=
  Function.Embedding.ext fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp

/-- Extending a composite by the new point is composing the extensions. -/
theorem extendByLast_trans (g : Fin k ↪ Fin m) (f : Fin m ↪ Fin n) :
    (extendByLast g).trans (extendByLast f) = extendByLast (g.trans f) :=
  Function.Embedding.ext fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp

/-- The range of `extendByLast f` is the range of `f`, moved to the old points, with the new
point added. -/
theorem univ_map_extendByLast (f : Fin m ↪ Fin n) :
    univ.map (extendByLast f) = insert (Fin.last n) ((univ.map f).map Fin.castSuccEmb) := by
  rw [extendByLast, Fin.Embedding.univ_map_snoc, ← map_map]

variable {N : ℕ}

/-- An embedding into `Fin N` whose image is not the whole ground set has `0 < N`: a proper face
rules out the chart on no points. -/
theorem pos_of_univ_map_ne {g : Fin k ↪ Fin N} (hg : univ.map g ≠ univ) : 0 < N :=
  Nat.pos_of_ne_zero fun h ↦ hg (by subst h; exact Subsingleton.elim _ _)

/-- The image of `Fin.castLEEmb` is a proper subset when the target is larger. -/
theorem univ_map_castLEEmb_ne {hkN : k ≤ N} (hlt : k < N) :
    univ.map (Fin.castLEEmb hkN) ≠ univ := fun h ↦ by
  have hmem := mem_univ (⟨k, hlt⟩ : Fin N)
  rw [← h, mem_map] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  have h1 : ((Fin.castLEEmb hkN y : Fin N) : ℕ) = k := Fin.ext_iff.mp hy
  have h2 : ((Fin.castLEEmb hkN y : Fin N) : ℕ) = y := rfl
  omega

/-! ### Extending a permutation by the new point -/

namespace StageType

variable {n k : ℕ}

/-- The **extension of a permutation fixing the new point**. -/
noncomputable def extendPerm (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (extendByLast σ.toEmbedding)
    (Finite.injective_iff_bijective.mp (extendByLast σ.toEmbedding).injective)

@[simp] theorem extendPerm_castSucc (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    extendPerm σ i.castSucc = (σ i).castSucc := by
  simp [extendPerm]

@[simp] theorem extendPerm_last (σ : Equiv.Perm (Fin k)) : extendPerm σ (Fin.last k) = Fin.last k :=
  by simp [extendPerm]

theorem extendPerm_symm_castSucc (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (extendPerm σ).symm i.castSucc = (σ.symm i).castSucc := by
  rw [Equiv.symm_apply_eq, extendPerm_castSucc, Equiv.apply_symm_apply]

/-- The first points followed by the extension are the permutation followed by the first points. -/
theorem castSuccEmb_trans_extendPerm (σ : Equiv.Perm (Fin k)) :
    Fin.castSuccEmb.trans (extendPerm σ).toEmbedding = σ.toEmbedding.trans Fin.castSuccEmb :=
  Function.Embedding.ext fun i ↦ by simp

/-- The first points followed by the inverse extension. -/
theorem castSuccEmb_trans_extendPerm_symm (σ : Equiv.Perm (Fin k)) :
    Fin.castSuccEmb.trans (extendPerm σ).symm.toEmbedding =
      σ.symm.toEmbedding.trans Fin.castSuccEmb :=
  Function.Embedding.ext fun i ↦ by simp [extendPerm_symm_castSucc]

/-- A root followed by the new point, then the extension, is the relabelled root followed by the
new point. -/
theorem extendByLast_trans_extendPerm (σ : Equiv.Perm (Fin k)) (h : Fin n ↪ Fin k) :
    (extendByLast h).trans (extendPerm σ).toEmbedding = extendByLast (h.trans σ.toEmbedding) := by
  refine Function.Embedding.ext fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Extension.Gluing
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Scheme.Bountiful

/-!
# Gluing lawful labellings, and capped lifting across two faces

Roadmap, Layer 3 (the coatom extension construction: the bountifulness of the rows it builds,
[Kni26, Lemma 4.3.2], and the boundary extension shared with row 1 of the table of 3.4) and
Layer 1 (bountifulness); semantic contract, item 3 (bountifulness is a statement about cap balls,
cap by cap, not simultaneous preservation).

Everything here holds for arbitrary semantic rows `R` of an arbitrary cell scheme `D`; no
consistency, bountifulness, or completeness of `R` is assumed unless it is a hypothesis.

* **Lawfulness below a pair, pointwise** (`Rows.isLawfulBelow_iff_forall`, in
  `VaughtConjecture.Scheme.Row`): a labelling `w` of all cells is lawful below `X` exactly when
  the order, locality, and availability laws hold at the cells below `X`, with the rows of `D`
  itself.  In particular lawfulness is local, and labellings
  lawful below `U` and below `V` glue to one lawful below any `Y` whose cells are covered by those
  below `U` and `V` (`Rows.IsLawfulBelow.glue`), and likewise along three pairs
  (`Rows.IsLawfulBelow.glue₃`).
* **Lifting within a face** (`Rows.cappedLift_of_fst_eq`): for pairs `X ≤ Y` on the same face,
  any rows lift capped from `X` to `Y`: keep the prescription below `X` and cap the ambient labels
  above it.  This is the case `B = C = A` of the proof of [Kni26, Lemma 4.3.2].
* **Lifting from bottom cells** (`Rows.cappedLift_of_forall_row_self_eq_bot`): if the row of
  every cell below `X` is bottom at the cell itself, such cells are `⊥` in every labelling lawful
  below a pair above them (`Rows.IsLawfulBelow.eq_bot_of_row_self_eq_bot`), and the rows lift
  capped from `X` to every `Y ≥ X` by keeping the ambient labelling.
* **Bountifulness at a fixed grade** (`Rows.isBountiful_iff_forall_cappedLift_fst`): rows are
  bountiful exactly when they lift capped from every graded face `X` to `(C, grade of X)`, for every
  graded face `(C, j)` above `X`.
* **The boundary lift** (`Rows.cappedLift_of_union`): if the cells below `Y` are those below `U`
  or below `V`, and those below both lie below `O`, then capped lifts from `I` to `U` and from `O`
  to `V` compose to a capped lift from `I` to `Y`: lift in `U`, then lift its trace on `O` in `V`,
  and glue.  No lift at `Y` itself is assumed.
* **Coatoms and the full face** (`Rows.isBountiful_of_coatoms`): on a ground set `A` whose faces
  other than `A` lie in one of the two coatoms `A \ {a}`, `A \ {b}`, rows that lift capped below
  the proper faces and from each coatom to the full face at every grade are bountiful.  When no
  cell has scope `A`, the lifts to the full face are boundary lifts
  (`Rows.cappedLift_coatom_full`), which is [Kni26, Lemma 4.3.2]: the union of the semantics of two
  bountiful coatom domains is bountiful (`Rows.isBountiful_of_coatoms_of_scope_ne`).

## Placement

`Rows.isLawfulBelow_iff_forall` is stated in `VaughtConjecture.Scheme.Row`, after the lawful
sections.  `Rows.IsLawfulBelow.glue` and `Rows.IsLawfulBelow.glue₃` belong there too, and the
lifting statements in `VaughtConjecture.Scheme.Bountiful`, after
`CellScheme.Rows.CappedLift.trans`.  They are stated here so that those files are unchanged.

## References

Bountifulness is [Kni26, Definition 2.5.14]; the union of the semantics of two domains on the
coatoms `A \ {a}` and `A \ {b}` is consistent and bountiful by [Kni26, Lemma 4.3.2], and lifting
within a face is the case `B = C = A` of its proof.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace CellScheme.Rows

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}}

/-- **Gluing lawful labellings.**  If a labelling of all cells is lawful below `U` and below `V`,
it is lawful below every pair `Y` whose cells lie below `U` or below `V`. -/
theorem IsLawfulBelow.glue {U V Y : Finset α × ℕ} {w : ι → Label.{u}}
    (hU : R.IsLawfulBelow U (fun d ↦ w d)) (hV : R.IsLawfulBelow V (fun d ↦ w d))
    (hY : ∀ d ∈ D.below Y, d ∈ D.below U ∨ d ∈ D.below V) :
    R.IsLawfulBelow Y (fun d ↦ w d) := by
  obtain ⟨hoU, hlU, haU⟩ := isLawfulBelow_iff_forall.mp hU
  obtain ⟨hoV, hlV, haV⟩ := isLawfulBelow_iff_forall.mp hV
  refine isLawfulBelow_iff_forall.mpr ⟨fun d hd ↦ ?_, fun s hs ↦ ?_, fun s t ht ↦ ?_⟩
  · exact (hY d hd).elim (hoU d) (hoV d)
  · exact (hY s hs).elim (hlU s) (hlV s)
  · exact (hY t ht).elim (haU s t) (haV s t)

/-- **Gluing along three pairs.**  If a labelling of all cells is lawful below `U`, `V` and `W`, it
is lawful below every pair `Y` whose cells lie below one of them. -/
theorem IsLawfulBelow.glue₃ {U V W Y : Finset α × ℕ} {w : ι → Label.{u}}
    (hU : R.IsLawfulBelow U (fun d ↦ w d)) (hV : R.IsLawfulBelow V (fun d ↦ w d))
    (hW : R.IsLawfulBelow W (fun d ↦ w d))
    (hY : ∀ d ∈ D.below Y, d ∈ D.below U ∨ d ∈ D.below V ∨ d ∈ D.below W) :
    R.IsLawfulBelow Y (fun d ↦ w d) := by
  obtain ⟨hoU, hlU, haU⟩ := isLawfulBelow_iff_forall.mp hU
  obtain ⟨hoV, hlV, haV⟩ := isLawfulBelow_iff_forall.mp hV
  obtain ⟨hoW, hlW, haW⟩ := isLawfulBelow_iff_forall.mp hW
  refine isLawfulBelow_iff_forall.mpr ⟨fun d hd ↦ ?_, fun s hs ↦ ?_, fun s t ht ↦ ?_⟩
  · exact (hY d hd).elim (hoU d) fun h ↦ h.elim (hoV d) (hoW d)
  · exact (hY s hs).elim (hlU s) fun h ↦ h.elim (hlV s) (hlW s)
  · exact (hY t ht).elim (haU s t) fun h ↦ h.elim (haV s t) (haW s t)

/-- A cell below `X` whose row is bottom at the cell itself has bottom label in every labelling
lawful below `X`. -/
theorem IsLawfulBelow.eq_bot_of_row_self_eq_bot {X : Finset α × ℕ} {w : ι → Label.{u}}
    (hw : R.IsLawfulBelow X (fun d ↦ w d)) {d : ι} (hd : d ∈ D.below X)
    (h : R.row d ⟨d, D.mem_below_gradedIndex d⟩ = ⊥) : w d = ⊥ := by
  simpa using ((isLawfulBelow_iff_forall.mp hw).2.1 d hd).eq_bot
    (d := ⟨d, D.mem_below_gradedIndex d⟩) h

/-! ### Extension by bottom -/

open Classical in
/-- The extension by bottom of a labelling of the cells below `X` to all cells. -/
noncomputable def extendBot (X : Finset α × ℕ) (q : D.below X → Label.{u}) (d : ι) :
    Label.{u} :=
  if h : d ∈ D.below X then q ⟨d, h⟩ else ⊥

/-- The extension by bottom agrees with the labelling below `X`. -/
theorem extendBot_of_mem {X : Finset α × ℕ} (q : D.below X → Label.{u}) {d : ι}
    (h : d ∈ D.below X) : extendBot X q d = q ⟨d, h⟩ := dite_eq_left h

/-- Restricting the extension by bottom back to the cells below `X` recovers the labelling. -/
theorem restrict_extendBot {X : Finset α × ℕ} (q : D.below X → Label.{u}) :
    (fun d : D.below X ↦ extendBot X q d) = q :=
  funext fun d ↦ extendBot_of_mem q d.2

/-- The extension by bottom of a labelling is lawful below `X` exactly when the labelling is. -/
theorem isLawfulBelow_extendBot {X : Finset α × ℕ} {q : D.below X → Label.{u}} :
    R.IsLawfulBelow X (fun d ↦ extendBot X q d) ↔ R.IsLawfulBelow X q := by
  rw [restrict_extendBot]

/-! ### Lifting within a face -/

variable {X Y I U V O : Finset α × ℕ}

/-- **Lifting within a face.**  For pairs `X ≤ Y` on the same face, any rows lift capped from `X`
to `Y`: keep the prescription below `X` and cap the ambient labels at every other cell. -/
theorem cappedLift_of_fst_eq (h : X ≤ Y) (hXY : X.1 = Y.1) : R.CappedLift h := by
  classical
  refine (cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  -- Below `X` keep `p`; above it, cap `q` at `c`.
  let w : ι → Label.{u} := fun d ↦
    if hd : d ∈ D.below X then p ⟨d, hd⟩ else min (extendBot Y q d) c
  have hwX (d : ι) (hd : d ∈ D.below X) : w d = p ⟨d, hd⟩ := dite_eq_left hd
  have hwY (d : ι) (hd : d ∈ D.below Y) (hdX : d ∉ D.below X) : w d = min (q ⟨d, hd⟩) c := by
    simp only [w, dite_eq_right hdX, extendBot_of_mem q hd]
  -- A cell below `Y` and not below `X` has grade above that of `X`.
  have hgrade (d : ι) (hd : d ∈ D.below Y) (hdX : d ∉ D.below X) : X.2 < D.grade d := by
    by_contra hle
    exact hdX ⟨hXY ▸ hd.1, not_lt.mp hle⟩
  -- Capped observations agree with those of `q` at every cell below `Y`.
  have hcap (d : ι) (hd : d ∈ D.below Y) : min (w d) c = min (q ⟨d, hd⟩) c := by
    by_cases hdX : d ∈ D.below X
    · rw [hwX d hdX, ← hpq ⟨d, hdX⟩]
    · rw [hwY d hd hdX, min_assoc, min_self]
  obtain ⟨hoq, hlq, haq⟩ := isLawfulBelow_iff_forall.mp (isLawfulBelow_extendBot.mpr hq)
  obtain ⟨hop, hlp, hap⟩ := isLawfulBelow_iff_forall.mp (isLawfulBelow_extendBot.mpr hp)
  have hl : R.IsLawfulBelow Y (fun d ↦ w d) := by
    refine isLawfulBelow_iff_forall.mpr ⟨fun d hd ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
    · by_cases hdX : d ∈ D.below X
      · rw [hwX d hdX, ← extendBot_of_mem p hdX]
        exact hop d hdX
      · rw [hwY d hd hdX, ← extendBot_of_mem q hd]
        exact (hoq d hd).min (hc.mono hd.2)
    · by_cases hsX : s ∈ D.below X
      · -- Every cell below `s` lies below `X`, where `w` is `p`.
        have he : (fun d : D.below (D.gradedIndex s) ↦ min (w d) (w s)) =
            fun d : D.below (D.gradedIndex s) ↦ min (extendBot X p d.1) (extendBot X p s) := by
          funext d
          have hdX : d.1 ∈ D.below X := mem_below_of_le d.2 hsX
          rw [hwX _ hdX, hwX _ hsX, extendBot_of_mem p hdX, extendBot_of_mem p hsX]
        rw [he]
        exact hlp s hsX
      · -- Above `X`, the target is the ambient target capped at `c`.
        have he : (fun d : D.below (D.gradedIndex s) ↦ min (w d) (w s)) =
            fun d : D.below (D.gradedIndex s) ↦
              min (min (extendBot Y q d.1) (extendBot Y q s)) c := by
          funext d
          have hdY : d.1 ∈ D.below Y := mem_below_of_le d.2 hs
          -- Move the cap next to `w d`, where `hcap` reads it as the ambient label capped.
          rw [hwY s hs hsX, extendBot_of_mem q hdY, extendBot_of_mem q hs,
            show min (w d) (min (q ⟨s, hs⟩) c) = min (min (w d) c) (q ⟨s, hs⟩) by ac_rfl,
            hcap d.1 hdY]
          ac_rfl
        rw [he]
        exact (hlq s hs).min_const (fun d ↦ d.2.2) (hc.mono hs.2)
    · by_cases htX : t ∈ D.below X
      · obtain ⟨u, hu, hle⟩ := hap s t htX hst hg
        have hsX : s ∈ D.below X := mem_below_of_scope_subset hst hg htX
        have huX : u ∈ D.below X := mem_below_of_le hu.le htX
        refine ⟨u, hu, ?_⟩
        rwa [hwX s hsX, hwX u huX, ← extendBot_of_mem p hsX, ← extendBot_of_mem p huX]
      · have hsY : s ∈ D.below Y := mem_below_of_scope_subset hst hg ht
        have hsX : s ∉ D.below X := fun hsX ↦ (hgrade t ht htX).not_ge (hg ▸ hsX.2)
        obtain ⟨u, hu, hle⟩ := haq s t ht hst hg
        have huY : u ∈ D.below Y := mem_below_of_le hu.le ht
        have huX : u ∉ D.below X := fun huX ↦ htX (mem_below_of_le hu.ge huX)
        refine ⟨u, hu, ?_⟩
        rw [hwY s hsY hsX, hwY u huY huX]
        rw [extendBot_of_mem q hsY, extendBot_of_mem q huY] at hle
        exact min_le_min_right c hle
  refine ⟨fun d ↦ w d, hl, fun d ↦ hcap d d.2, fun d ↦ ?_⟩
  exact hwX _ d.2

/-- **Lifting from bottom cells.**  If the row of every cell below `X` is bottom at the cell
itself, the rows lift capped from `X` to every `Y ≥ X`: keep the ambient labelling, which is `⊥`,
as the prescription is, at every cell below `X`. -/
theorem cappedLift_of_forall_row_self_eq_bot (h : X ≤ Y)
    (hX : ∀ d ∈ D.below X, R.row d ⟨d, D.mem_below_gradedIndex d⟩ = ⊥) : R.CappedLift h := by
  refine (cappedLift_iff_forall_exists h).mpr fun c _ p q hp hq _ ↦
    ⟨q, hq, fun _ ↦ rfl, fun d ↦ ?_⟩
  have hdY : d.1 ∈ D.below Y := D.below_mono h d.2
  have e1 := (isLawfulBelow_extendBot.mpr hq).eq_bot_of_row_self_eq_bot hdY (hX d d.2)
  have e2 := (isLawfulBelow_extendBot.mpr hp).eq_bot_of_row_self_eq_bot d.2 (hX d d.2)
  rw [extendBot_of_mem _ hdY] at e1
  rw [extendBot_of_mem _ d.2] at e2
  exact e1.trans e2.symm

/-! ### Bountifulness at a fixed grade -/

/-- **Bountifulness at a fixed grade.**  Rows are bountiful exactly when, for all graded faces
`X ≤ Y`, they lift capped from `X` to the pair `(Y.1, X.2)` on the face of `Y` at the grade of
`X`.  The remaining lift, from `(Y.1, X.2)` to `Y`, is within a face. -/
theorem isBountiful_iff_forall_cappedLift_fst :
    R.IsBountiful ↔ ∀ ⦃X Y : Finset α × ℕ⦄, X ∈ D.gradedFaces → Y ∈ D.gradedFaces →
      ∀ h : X ≤ Y, R.CappedLift (X := X) (Y := (Y.1, X.2)) ⟨h.1, le_rfl⟩ := by
  refine ⟨fun hR X Y hX hY h ↦
    hR (Y := (Y.1, X.2)) hX ⟨hY.1, hX.2.1, h.2.trans hY.2.2⟩ ⟨h.1, le_rfl⟩, fun hR ↦ ?_⟩
  intro X Y hX hY h
  exact (hR hX hY h).trans (cappedLift_of_fst_eq (X := (Y.1, X.2)) (Y := Y) ⟨Subset.rfl, h.2⟩ rfl)

/-! ### The boundary lift -/

/-- **The boundary lift.**  Let the cells below `Y` be those below `U` or below `V`, and let the
cells below both `U` and `V` lie below `O ≤ U, V`.  Capped lifts from `I` to `U` and from `O` to
`V` give a capped lift from `I` to `Y`: lift the prescription in `U`, lift its trace on `O` in
`V`, and glue the two.  Every ambient observation at the cap is preserved. -/
theorem cappedLift_of_union (hIU : I ≤ U) (hOU : O ≤ U) (hOV : O ≤ V) (hUY : U ≤ Y)
    (hVY : V ≤ Y) (hcover : ∀ d ∈ D.below Y, d ∈ D.below U ∨ d ∈ D.below V)
    (hinter : ∀ d ∈ D.below U, d ∈ D.below V → d ∈ D.below O)
    (hleft : R.CappedLift hIU) (hright : R.CappedLift hOV) : R.CappedLift (hIU.trans hUY) := by
  classical
  refine (cappedLift_iff_forall_exists _).mpr fun c hc p q hp hq hpq ↦ ?_
  -- Lift the prescription within `U`.
  obtain ⟨u, hu, hucap, hup⟩ := (cappedLift_iff_forall_exists hIU).mp hleft c (hc.mono hUY.2) p
    (q ∘ Set.inclusion (D.below_mono hUY)) hp (hq.mono hUY) hpq
  -- Lift the trace of that lift on `O` within `V`.
  obtain ⟨v, hv, hvcap, hvo⟩ := (cappedLift_iff_forall_exists hOV).mp hright c (hc.mono hVY.2)
    (u ∘ Set.inclusion (D.below_mono hOU)) (q ∘ Set.inclusion (D.below_mono hVY))
    (hu.mono hOU) (hq.mono hVY) fun d ↦ (hucap (Set.inclusion (D.below_mono hOU) d)).symm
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
  refine ⟨fun d ↦ w d, IsLawfulBelow.glue hlU hlV hcover, fun d ↦ ?_,
    fun d ↦ (hwU d.1 (D.below_mono hIU d.2)).trans (hup d)⟩
  rcases hcover d d.2 with hd | hd
  · exact (congrArg (min · c) (hwU d hd)).trans (hucap ⟨d, hd⟩)
  · exact (congrArg (min · c) (hwV d hd)).trans (hvcap ⟨d, hd⟩)

/-! ### Coatoms and the full face -/

section Coatoms

variable [DecidableEq α] {A : Finset α} {a b : α}

/-- **Lifting from a coatom to the full face**, when no cell has the full scope.  On a
well-formed scheme whose faces other than `A` lie in `A \ {a}` or `A \ {b}`, rows lifting capped
below the proper faces lift capped from `(A \ {a}, j)` to `(A, j)` for every grade `j` at most the
size of `A \ {a}`.  This is the boundary lift through the coatom `A \ {b}`. -/
theorem cappedLift_coatom_full (hD : D.IsWellFormed) (ha : a ∈ A) (hb : b ∈ A)
    (hfaces : ∀ B ∈ D.faces, B ≠ A → B ⊆ A.erase a ∨ B ⊆ A.erase b)
    (hbF : A.erase b ∈ D.faces) (habF : (A.erase a).erase b ∈ D.faces)
    (hproper : ∀ ⦃X Y : Finset α × ℕ⦄, X ∈ D.gradedFaces → Y ∈ D.gradedFaces →
      ∀ h : X ≤ Y, Y.1 ≠ A → R.CappedLift h)
    (hscope : ∀ d, D.scope d ≠ A) {j : ℕ} (hj : j ≤ #(A.erase a)) :
    R.CappedLift (X := (A.erase a, j)) (Y := (A, j)) ⟨erase_subset a A, le_rfl⟩ := by
  set C := (A.erase a).erase b
  have hCa : C ⊆ A.erase a := erase_subset _ _
  have hCb : C ⊆ A.erase b := erase_subset_erase b (erase_subset a A)
  have hOU : (C, min j #C) ≤ (A.erase a, j) := ⟨hCa, min_le_left _ _⟩
  have hOV : (C, min j #C) ≤ (A.erase b, j) := ⟨hCb, min_le_left _ _⟩
  have hjb : j ≤ #(A.erase b) := by
    rwa [card_erase_of_mem hb, ← card_erase_of_mem ha]
  refine cappedLift_of_union (I := (A.erase a, j)) (U := (A.erase a, j)) (V := (A.erase b, j))
    (O := (C, min j #C)) (Y := (A, j)) le_rfl hOU hOV ⟨erase_subset a A, le_rfl⟩
    ⟨erase_subset b A, le_rfl⟩ ?_ ?_ (cappedLift_refl _) ?_
  · intro d hd
    have hs : D.scope d ⊆ A.erase a ∨ D.scope d ⊆ A.erase b :=
      hfaces _ (hD.scope_mem d) (hscope d)
    exact hs.imp (fun h ↦ ⟨h, hd.2⟩) (fun h ↦ ⟨h, hd.2⟩)
  · intro d hdU hdV
    have hsC : D.scope d ⊆ C := fun x hx ↦ mem_erase.mpr
      ⟨(mem_erase.mp (hdV.1 hx)).1, hdU.1 hx⟩
    exact ⟨hsC, le_min hdU.2 ((hD.grade_le_card d).trans (card_le_card hsC))⟩
  · by_cases h0 : min j #C = 0
    · exact hD.cappedLift R (Or.inl h0) hOV
    · refine hproper ⟨habF, Nat.pos_of_ne_zero h0, min_le_right _ _⟩
        ⟨hbF, (Nat.pos_of_ne_zero h0).trans_le (min_le_left _ _), hjb⟩ hOV fun he ↦ ?_
      exact erase_eq_self.mp he hb

/-- **Bountifulness from the coatoms.**  On a scheme whose faces other than `A` lie in
`A \ {a}` or `A \ {b}`, rows are bountiful if they lift capped between graded faces with a proper
face on top, and from each coatom to the full face at every grade at most the size of the
coatom. -/
theorem isBountiful_of_coatoms (ha : a ∈ A) (hb : b ∈ A)
    (hfaces : ∀ B ∈ D.faces, B ≠ A → B ⊆ A.erase a ∨ B ⊆ A.erase b)
    (haF : A.erase a ∈ D.faces) (hbF : A.erase b ∈ D.faces)
    (hproper : ∀ ⦃X Y : Finset α × ℕ⦄, X ∈ D.gradedFaces → Y ∈ D.gradedFaces →
      ∀ h : X ≤ Y, Y.1 ≠ A → R.CappedLift h)
    (hfulla : ∀ j ≤ #(A.erase a), R.CappedLift (X := (A.erase a, j)) (Y := (A, j))
      ⟨erase_subset a A, le_rfl⟩)
    (hfullb : ∀ j ≤ #(A.erase b), R.CappedLift (X := (A.erase b, j)) (Y := (A, j))
      ⟨erase_subset b A, le_rfl⟩) :
    R.IsBountiful := by
  refine isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY h ↦ ?_
  obtain ⟨B, k⟩ := Y
  by_cases hYA : B = A
  · subst hYA
    by_cases hXA : X.1 = B
    · exact cappedLift_of_fst_eq _ hXA
    -- Pass through the coatom containing the face of `X`.
    rcases hfaces _ hX.1 hXA with hXa | hXb
    · have hj : X.2 ≤ #(B.erase a) := hX.2.2.trans (card_le_card hXa)
      refine (hproper (Y := (B.erase a, X.2)) hX ⟨haF, hX.2.1, hj⟩ ⟨hXa, le_rfl⟩
        fun he ↦ erase_eq_self.mp he ha).trans (hfulla X.2 hj)
    · have hj : X.2 ≤ #(B.erase b) := hX.2.2.trans (card_le_card hXb)
      refine (hproper (Y := (B.erase b, X.2)) hX ⟨hbF, hX.2.1, hj⟩ ⟨hXb, le_rfl⟩
        fun he ↦ erase_eq_self.mp he hb).trans (hfullb X.2 hj)
  · exact hproper (Y := (B, X.2)) hX ⟨hY.1, hX.2.1, h.2.trans hY.2.2⟩ _ hYA

/-- **The union of two bountiful coatom semantics is bountiful** [Kni26, Lemma 4.3.2].  On a
well-formed scheme on `A` whose faces other than `A` lie in `A \ {a}` or `A \ {b}`, and in which no
cell has the full scope, rows that lift capped between graded faces with a proper face on top are
bountiful: the lifts to the full face are boundary lifts. -/
theorem isBountiful_of_coatoms_of_scope_ne (hD : D.IsWellFormed) (ha : a ∈ A) (hb : b ∈ A)
    (hfaces : ∀ B ∈ D.faces, B ≠ A → B ⊆ A.erase a ∨ B ⊆ A.erase b)
    (haF : A.erase a ∈ D.faces) (hbF : A.erase b ∈ D.faces) (habF : (A.erase a).erase b ∈ D.faces)
    (hproper : ∀ ⦃X Y : Finset α × ℕ⦄, X ∈ D.gradedFaces → Y ∈ D.gradedFaces →
      ∀ h : X ≤ Y, Y.1 ≠ A → R.CappedLift h)
    (hscope : ∀ d, D.scope d ≠ A) : R.IsBountiful := by
  have hfaces' : ∀ B ∈ D.faces, B ≠ A → B ⊆ A.erase b ∨ B ⊆ A.erase a :=
    fun B hB hBA ↦ (hfaces B hB hBA).symm
  have hbaF : (A.erase b).erase a ∈ D.faces := by rwa [erase_right_comm]
  exact isBountiful_of_coatoms ha hb hfaces haF hbF hproper
    (fun _ hj ↦ cappedLift_coatom_full hD ha hb hfaces hbF habF hproper hscope hj)
    (fun _ hj ↦ cappedLift_coatom_full hD hb ha hfaces' haF hbaF hproper hscope hj)

end Coatoms

end CellScheme.Rows

end VaughtConjecture

end

-- VaughtConjecture.Extension.Merge
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fintype.Sum
-- import Mathlib.Order.Prod.Lex.Basic
-- import Mathlib.Order.Interval.Finset.Fin

/-!
# Merging two finite chains along a common subchain

Roadmap, Layer 3 (the coatom extension construction: the literal ordered face-map restrictions of
the amalgam) and Library conventions (the cells of a scheme on `n` points are `Fin card`, in their
order, and a face restriction enumerates the visible cells in increasing order).

The cells of a scheme are a finite chain, and its face restriction along an embedding enumerates
the visible cells in increasing order.  For the restrictions of an amalgam to its two coatoms to
be literally the two given schemes, the cells of the amalgam must be ordered so that both given
orders are retained.  This file constructs such an order: the **merge** of two chains `Fin ca` and
`Fin cb` along common subchains `ea : Fin r ↪o Fin ca` and `eb : Fin r ↪o Fin cb` (the cells of the
common face, in the order of each chain).

* `Merge ea eb` has the points `Merge.inl i` of the first chain and the points `Merge.inr j` of
  the second chain outside its common subchain.  It is linearly ordered by the key `Merge.key`: a
  point is placed after the points of the common subchain below it, points of the first chain
  before points of the second, and otherwise in the given order.
* `Merge.left : Fin ca ↪o Merge ea eb` and `Merge.right : Fin cb ↪o Merge ea eb` are order
  embeddings; `Merge.right` sends `eb t` to `Merge.left (ea t)` (`Merge.right_apply_eb`), so the
  two chains are identified along the common subchain and both orders are retained.
* `Merge.card`: the merge has `ca + (cb - r)` points.

## Placement

Nothing here is about schemes: `Merge` is general order theory on finite chains, and belongs in an
`Order/` folder of the library (and is a candidate for Mathlib).  It is stated here beside its
only application, the amalgam of `VaughtConjecture.Extension.CoatomAmalgam`.
-/

namespace VaughtConjecture

open Finset

variable {ca cb r : ℕ}

/-- The **merge** of two finite chains `Fin ca` and `Fin cb` along common subchains `ea` and `eb`:
the points of the first chain and the points of the second chain outside its common subchain. -/
inductive Merge (ea : Fin r ↪o Fin ca) (eb : Fin r ↪o Fin cb) : Type
  /-- A point of the first chain. -/
  | inl (i : Fin ca)
  /-- A point of the second chain outside its common subchain. -/
  | inr (j : Fin cb) (hj : j ∉ Set.range eb)
  deriving DecidableEq

namespace Merge

variable (ea : Fin r ↪o Fin ca) (eb : Fin r ↪o Fin cb)

/-- The merge as a sum type. -/
def equivSum : Merge ea eb ≃ Fin ca ⊕ {j : Fin cb // j ∉ Set.range eb} where
  toFun
    | inl i => .inl i
    | inr j hj => .inr ⟨j, hj⟩
  invFun
    | .inl i => inl i
    | .inr j => inr j.1 j.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨j, hj⟩ <;> rfl

/-- The merge is finite: it is a sum of two finite types. -/
noncomputable instance : Fintype (Merge ea eb) := by
  classical
  exact Fintype.ofEquiv _ (equivSum ea eb).symm

/-- The number of points of the common subchain at most a point of the first chain. -/
def countLeft (i : Fin ca) : ℕ := #{t | ea t ≤ i}

/-- The number of points of the common subchain below a point of the second chain. -/
def countRight (j : Fin cb) : ℕ := #{t | eb t < j}

/-- The key of a point of the merge: the number of common points before it, then the chain it
comes from, then its position in that chain. -/
def key : Merge ea eb → ℕ ×ₗ ℕ ×ₗ ℕ
  | inl i => toLex (countLeft ea i, toLex (0, (i : ℕ)))
  | inr j _ => toLex (countRight eb j, toLex (1, (j : ℕ)))

/-- Distinct points of the merge have distinct keys. -/
theorem key_injective : Function.Injective (key ea eb) := by
  rintro (i | ⟨j, hj⟩) (i' | ⟨j', hj'⟩) h
  · exact congrArg inl (Fin.ext (congrArg (fun x ↦ (ofLex (ofLex x).2).2) h))
  · exact absurd (congrArg (fun x ↦ (ofLex (ofLex x).2).1) h) zero_ne_one
  · exact absurd (congrArg (fun x ↦ (ofLex (ofLex x).2).1) h) one_ne_zero
  · obtain rfl : j = j' := Fin.ext (congrArg (fun x ↦ (ofLex (ofLex x).2).2) h)
    rfl

/-- The merge is ordered by the key. -/
instance : LinearOrder (Merge ea eb) := LinearOrder.lift' (key ea eb) (key_injective ea eb)

variable {ea eb}

/-- The order of the merge is the order of the keys. -/
theorem lt_iff_key {x y : Merge ea eb} : x < y ↔ key ea eb x < key ea eb y := Iff.rfl

/-- Comparison of keys. -/
private theorem key_lt_iff {a b c a' b' c' : ℕ} :
    toLex (a, toLex (b, c)) < toLex (a', toLex (b', c')) ↔
      a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := by
  simp only [Prod.Lex.toLex_lt_toLex]

variable (ea eb)

/-- The number of common points at most a point of the common subchain of the first chain. -/
theorem countLeft_ea (t : Fin r) : countLeft ea (ea t) = t + 1 := by
  have : ({t' | ea t' ≤ ea t} : Finset (Fin r)) = Iic t := by
    ext t'
    simp
  rw [countLeft, this, Fin.card_Iic]

/-- The number of common points below a point of the common subchain of the second chain. -/
theorem countRight_eb (t : Fin r) : countRight eb (eb t) = t := by
  have : ({t' | eb t' < eb t} : Finset (Fin r)) = Iio t := by
    ext t'
    simp
  rw [countRight, this, Fin.card_Iio]

/-- The number of common points up to a point of the first chain increases with the point. -/
theorem countLeft_mono : Monotone (countLeft ea) := fun _ _ h ↦
  card_le_card (monotone_filter_right _ fun _ _ h' ↦ h'.trans h)

/-- The number of common points below a point of the second chain increases with the point. -/
theorem countRight_mono : Monotone (countRight eb) := fun _ _ h ↦
  card_le_card (monotone_filter_right _ fun _ _ h' ↦ h'.trans_le h)

/-- The first chain in the merge. -/
def left : Fin ca ↪o Merge ea eb :=
  OrderEmbedding.ofStrictMono inl fun i i' h ↦ by
    rw [lt_iff_key, key, key, key_lt_iff]
    rcases (countLeft_mono ea h.le).lt_or_eq with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc, Or.inr ⟨rfl, h⟩⟩

/-- The first chain sends a point `i` to `inl i`. -/
@[simp] theorem left_apply (i : Fin ca) : left ea eb i = inl i := rfl

open Classical in
/-- The second chain in the merge: a point of the common subchain is sent to the corresponding
point of the first chain. -/
noncomputable def rightFun (j : Fin cb) : Merge ea eb :=
  if h : j ∈ Set.range eb then inl (ea (Classical.choose (Set.mem_range.mp h))) else inr j h

/-- A point of the common subchain of the second chain is sent to the corresponding point of
the first chain. -/
theorem rightFun_eb (t : Fin r) : rightFun ea eb (eb t) = inl (ea t) := by
  have h : eb t ∈ Set.range eb := ⟨t, rfl⟩
  rw [rightFun, dite_eq_left h, eb.injective (Classical.choose_spec (Set.mem_range.mp h))]

/-- A point of the second chain outside its common subchain is sent to `inr`. -/
theorem rightFun_of_notMem {j : Fin cb} (h : j ∉ Set.range eb) : rightFun ea eb j = inr j h := by
  rw [rightFun, dite_eq_right h]

/-- The second chain is sent into the merge in increasing order. -/
theorem strictMono_rightFun : StrictMono (rightFun ea eb) := by
  intro j j' hjj'
  by_cases hj : j ∈ Set.range eb <;> by_cases hj' : j' ∈ Set.range eb
  · obtain ⟨t, rfl⟩ := hj
    obtain ⟨t', rfl⟩ := hj'
    rw [rightFun_eb, rightFun_eb, lt_iff_key, key, key, key_lt_iff, countLeft_ea, countLeft_ea]
    exact Or.inl (by simpa using eb.lt_iff_lt.mp hjj')
  · obtain ⟨t, rfl⟩ := hj
    rw [rightFun_eb, rightFun_of_notMem ea eb hj', lt_iff_key, key, key, key_lt_iff,
      countLeft_ea]
    -- Every common point up to `t` lies below `j'`.
    have hle : t.1 + 1 ≤ countRight eb j' := by
      rw [← Fin.card_Iic, countRight]
      exact card_le_card fun t'' h ↦
        mem_filter.mpr ⟨mem_univ _, (eb.monotone (mem_Iic.mp h)).trans_lt hjj'⟩
    rcases hle.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl zero_lt_one⟩
  · obtain ⟨t', rfl⟩ := hj'
    rw [rightFun_of_notMem ea eb hj, rightFun_eb, lt_iff_key, key, key, key_lt_iff,
      countLeft_ea]
    -- Every common point below `j` lies below `eb t'`.
    have hle : countRight eb j ≤ countRight eb (eb t') := countRight_mono eb hjj'.le
    rw [countRight_eb] at hle
    exact Or.inl (Nat.lt_succ_of_le hle)
  · rw [rightFun_of_notMem ea eb hj, rightFun_of_notMem ea eb hj', lt_iff_key, key, key,
      key_lt_iff]
    rcases (countRight_mono eb hjj'.le).lt_or_eq with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc, Or.inr ⟨rfl, hjj'⟩⟩

/-- The second chain in the merge, as an order embedding. -/
noncomputable def right : Fin cb ↪o Merge ea eb :=
  OrderEmbedding.ofStrictMono (rightFun ea eb) (strictMono_rightFun ea eb)

/-- `Merge.right` sends a point of the common subchain of the second chain to the
corresponding point of the first chain. -/
theorem right_apply_eb (t : Fin r) : right ea eb (eb t) = inl (ea t) :=
  rightFun_eb ea eb t

/-- `Merge.right` sends a point of the second chain outside its common subchain to `inr`. -/
theorem right_apply_of_notMem {j : Fin cb} (h : j ∉ Set.range eb) : right ea eb j = inr j h :=
  rightFun_of_notMem ea eb h

/-- The points of the merge from the second chain are the images of the common subchain of the
first chain and the points outside it of the second chain. -/
theorem mem_range_right {x : Merge ea eb} :
    x ∈ Set.range (right ea eb) ↔ (∃ t, x = inl (ea t)) ∨ ∃ j hj, x = inr j hj := by
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range eb
    · obtain ⟨t, rfl⟩ := hj
      exact Or.inl ⟨t, right_apply_eb ea eb t⟩
    · exact Or.inr ⟨j, hj, right_apply_of_notMem ea eb hj⟩
  · rintro (⟨t, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨eb t, right_apply_eb ea eb t⟩
    · exact ⟨j, right_apply_of_notMem ea eb hj⟩

/-- The points of the merge from the first chain. -/
theorem mem_range_left {x : Merge ea eb} : x ∈ Set.range (left ea eb) ↔ ∃ i, x = inl i := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- The merge has `ca + (cb - r)` points. -/
theorem card : Fintype.card (Merge ea eb) = ca + (cb - r) := by
  classical
  have hr : Fintype.card (Set.range eb) = r := by
    rw [Set.card_range_of_injective eb.injective, Fintype.card_fin]
  rw [Fintype.card_congr (equivSum ea eb), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_fin, hr]

end Merge

end VaughtConjecture

end

-- VaughtConjecture.Scheme.Transport
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Scheme.Bountiful

/-!
# Transport of capped lifts and of bountifulness

Roadmap, Layer 1 (bountifulness; restriction, transport, and pullback); semantic contract, item 3
(capping is not stage reduction, and capped vectors need not be lawful: bountifulness is
transported cap by cap, through lawful labellings, never by transporting a capped observation as
a lawful labelling); the expositions, §2.

**Capped lifts.**  A capped lift (`CellScheme.Rows.CappedLift`) transports along equivalences of
the lower sets that commute with restriction, preserve lawfulness, and do not raise the target
grade (`CappedLift.of_equiv`).  In particular, if a lower embedding `φ` of `E` into `D` maps the
cells below `X'` and `Y'` onto the cells below `X` and `Y`, the cells below them are identified by
the equivalences `IsLowerEmbedding.belowEquiv` (in `VaughtConjecture.Scheme.Cell`), which commute
with restriction and under which lawfulness below `X'` is lawfulness below `X`
(`Rows.isLawfulBelow_comap_iff`, in `VaughtConjecture.Scheme.Row`), so lifts transport in both
directions (`CappedLift.comap`, `CappedLift.of_comap`, `cappedLift_comap_iff`).  No bountifulness
is assumed: a lift at one pair is a property of that pair alone.

**Bountifulness.**  Bountifulness (`CellScheme.Rows.IsBountiful`) is capped lifting at every pair
of graded faces, so it passes to the rows pulled back along a lower embedding `φ` of `E` into `D`,
provided the graded faces of `E` are sent to graded faces of `D` by a map of faces `g`, monotone
on the faces of `E` (grades unchanged), under which `φ` maps the cells below each graded face `X`
of `E` onto the cells below its image (`IsBountiful.comap_of_image_eq`, from `CappedLift.comap` at
every pair).  Instances:

* the pullback along an embedding `f : β ↪ α` of ground sets (`IsBountiful.comap`), with the
  faces `(C, j) ↦ (f '' C, j)` (`Prod.map (Finset.map f) id`): the graded faces of `D.comap f` are
  those whose image is a graded face of `D` (`mem_gradedFaces_comap`), and the cells below a pair
  in the pullback are the cells below its image (`image_val_below_comap`).  No well-formedness of
  the pullback is needed;
* reindexing along an equivalence of cells (`IsBountiful.reindex`);
* the restriction to a face `B` (`IsBountiful.restrict`), with the identity map of faces: the
  cells below a pair inside `B` are the same in the restriction and in the scheme
  (`image_val_below_restrict`).

## References

Bountifulness is [Kni26, Definition 2.5.14]; the restriction of a semantics to a face of the plan
is [Kni26, Lemma 2.5.5], and its transport along a one-to-one map is clause 5 of
[Kni26, Proposition 2.6.3].
-/

universe u

namespace VaughtConjecture.CellScheme

open Finset

variable {ι κ α β : Type*} {D : CellScheme ι α} {E : CellScheme κ β}

namespace Rows

variable {R : D.Rows.{u}} {X Y : Finset α × ℕ}

/-! ### Transport of capped lifts -/

/-- **Transport of lifts along equivalences of lower sets.**  Let `R'` be rows of a scheme `E`
and `X' ≤ Y'` pairs of `E`, with equivalences from the cells below `X'` and `Y'` to the cells
below `X` and `Y` that commute with restriction, carry labellings lawful below `X` to labellings
lawful below `X'`, and identify the labellings lawful below `Y` and `Y'`.  If the grade of `Y'` is
at most that of `Y`, a capped lift from `X'` to `Y'` gives one from `X` to `Y`. -/
theorem CappedLift.of_equiv {R' : E.Rows.{u}} {X' Y' : Finset β × ℕ} {h' : X' ≤ Y'} {h : X ≤ Y}
    (eX : E.below X' ≃ D.below X) (eY : E.below Y' ≃ D.below Y)
    (hsq : ∀ d, eY (Set.inclusion (E.below_mono h') d) = Set.inclusion (D.below_mono h) (eX d))
    (hgrade : Y'.2 ≤ Y.2) (hX : ∀ p, R.IsLawfulBelow X p → R'.IsLawfulBelow X' (p ∘ eX))
    (hY : ∀ q, R.IsLawfulBelow Y q ↔ R'.IsLawfulBelow Y' (q ∘ eY)) (hl : R'.CappedLift h') :
    R.CappedLift h := by
  intro c hc q hq p ⟨hp, hpq⟩
  obtain ⟨r, ⟨hr, hrc⟩, hrp⟩ := hl c (hc.mono hgrade) (q ∘ eY) ((hY q).mp hq)
    ⟨hX p hp, fun d ↦ by simpa [hsq] using hpq (eX d)⟩
  refine ⟨r ∘ eY.symm, ⟨(hY _).mpr (by simpa [Function.comp_assoc] using hr),
    fun d ↦ by simpa using hrc (eY.symm d)⟩, funext fun d ↦ ?_⟩
  have he : eY.symm (Set.inclusion (D.below_mono h) d) =
      Set.inclusion (E.below_mono h') (eX.symm d) :=
    eY.symm_apply_eq.mpr (by rw [hsq, eX.apply_symm_apply])
  simpa [he] using congrFun hrp (eX.symm d)

section LowerEmbedding

variable {φ : κ → ι} (hφ : E.IsLowerEmbedding D φ) {X' Y' : Finset β × ℕ} {h' : X' ≤ Y'}
  {h : X ≤ Y} (hX : φ '' E.below X' = D.below X) (hY : φ '' E.below Y' = D.below Y)
include hX hY

/-- **Pullback of lifts along a lower embedding.**  If `φ` maps the cells below `X'` and `Y'`
onto the cells below `X` and `Y`, and the grade of `Y` is at most that of `Y'`, a capped lift of
`R` from `X` to `Y` pulls back to a capped lift of the pulled-back rows from `X'` to `Y'`. -/
theorem CappedLift.comap (hgrade : Y.2 ≤ Y'.2) (hl : R.CappedLift h) :
    (R.comap hφ).CappedLift h' := by
  refine hl.of_equiv (hφ.belowEquiv hX).symm (hφ.belowEquiv hY).symm (fun d ↦ ?_) hgrade
    (fun p hp ↦ (isLawfulBelow_comap_iff hφ hX).mp (by simpa [Function.comp_assoc] using hp))
    fun q ↦ ?_
  · rw [Equiv.symm_apply_eq, hφ.belowEquiv_inclusion h' h hX hY, Equiv.apply_symm_apply]
  · rw [← isLawfulBelow_comap_iff hφ hY]
    simp [Function.comp_assoc]

/-- **Pushforward of lifts along a lower embedding.**  If `φ` maps the cells below `X'` and `Y'`
onto the cells below `X` and `Y`, and the grade of `Y'` is at most that of `Y`, a capped lift of
the pulled-back rows from `X'` to `Y'` gives a capped lift of `R` from `X` to `Y`. -/
theorem CappedLift.of_comap (hgrade : Y'.2 ≤ Y.2) (hl : (R.comap hφ).CappedLift h') :
    R.CappedLift h :=
  hl.of_equiv (hφ.belowEquiv hX) (hφ.belowEquiv hY) (hφ.belowEquiv_inclusion h' h hX hY) hgrade
    (fun _ hp ↦ (isLawfulBelow_comap_iff hφ hX).mpr hp)
    fun _ ↦ (isLawfulBelow_comap_iff hφ hY).symm

/-- Along a lower embedding mapping the cells below `X'` and `Y'` onto the cells below `X` and
`Y`, with `Y` and `Y'` of the same grade, the pulled-back rows lift capped from `X'` to `Y'`
exactly when the rows lift capped from `X` to `Y`. -/
theorem cappedLift_comap_iff (hgrade : Y'.2 = Y.2) :
    (R.comap hφ).CappedLift h' ↔ R.CappedLift h :=
  ⟨CappedLift.of_comap hφ hX hY hgrade.le, CappedLift.comap hφ hX hY hgrade.ge⟩

end LowerEmbedding

/-! ### Transport of bountifulness -/

/-- **Transport of bountifulness.**  Let `φ` be a lower embedding of `E` into `D` and `g` a
map of faces, monotone on the faces of `E`, such that, for every graded face `X = (C, j)` of
`E`, the pair `(g C, j)` is a graded face of `D` and `φ` maps the cells below `X` onto the cells
below `(g C, j)`.  Then the pullback of bountiful rows along `φ` is bountiful: the capped lift
between the images of two graded faces pulls back (`CappedLift.comap`). -/
theorem IsBountiful.comap_of_image_eq {φ : κ → ι} {R : D.Rows.{u}} (hR : R.IsBountiful)
    (hφ : E.IsLowerEmbedding D φ) {g : Finset β → Finset α} (hg : MonotoneOn g E.faces)
    (hfaces : ∀ X ∈ E.gradedFaces, Prod.map g id X ∈ D.gradedFaces)
    (himage : ∀ X ∈ E.gradedFaces, φ '' E.below X = D.below (Prod.map g id X)) :
    (R.comap hφ).IsBountiful := fun X Y hX hY h ↦
  (hR (hfaces X hX) (hfaces Y hY) ⟨hg hX.1 hY.1 h.1, h.2⟩).comap hφ (himage X hX) (himage Y hY)
    le_rfl

/-- **Pullback along an embedding of ground sets.**  The pullback of bountiful rows along the
inclusion of the cells visible through an embedding `f : β ↪ α` is bountiful. -/
theorem IsBountiful.comap (hR : R.IsBountiful) (f : β ↪ α) :
    (R.comap (IsLowerEmbedding.comap D f)).IsBountiful :=
  hR.comap_of_image_eq _ (fun _ _ _ _ h ↦ map_subset_map.mpr h)
    (fun _ hX ↦ (mem_gradedFaces_comap D f).mp hX) fun X _ ↦ image_val_below_comap D f X

/-- **Reindexing along an equivalence of cells.**  Bountifulness is preserved by reindexing the
cells along an equivalence. -/
theorem IsBountiful.reindex (hR : R.IsBountiful) (e : κ ≃ ι) :
    (R.comap (IsLowerEmbedding.reindex D e)).IsBountiful :=
  hR.comap_of_image_eq _ (monotone_id.monotoneOn _) (fun _ hX ↦ hX) fun X _ ↦
    e.image_preimage (D.below X)

variable (R) in
/-- **Restriction to a face.**  The restriction of bountiful rows to a face is bountiful. -/
theorem IsBountiful.restrict [DecidableEq α] (hR : R.IsBountiful) (B : Finset α) :
    (R.restrict B).IsBountiful :=
  hR.comap_of_image_eq (g := id) _ (monotone_id.monotoneOn _)
    (fun _ hX ↦ ⟨(Geometry.mem_restrict.mp hX.1).1, hX.2⟩)
    fun _ hX ↦ D.image_val_below_restrict (Geometry.mem_restrict.mp hX.1).2

end Rows

end VaughtConjecture.CellScheme

end

-- VaughtConjecture.Stage.Scheme
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Finset.Sort
-- import VaughtConjecture.Scheme.Row

/-!
# Schemes on `n` points and their face restrictions

Roadmap, Library conventions (a scheme owns its cells, scopes, grades, rows, and face geometry;
raw data separate from their laws) and Layer 1 (countable stage types and exact partial face
maps); semantic contract, items 3–4; the expositions, §1.

A **scheme on `n` points** (`Scheme n`) bundles a cell scheme on the ground type `Fin n` whose
cells are `Fin card`, in their order, with its semantic rows (`CellScheme.Rows`).  It is raw
data.  Its laws are separate: `Scheme.IsWellFormed` (the ground set is all of `Fin n` and the cell
scheme is well formed) and `Scheme.IsCoded` (every row value is bottom or an ordinal
`ω · i + j`, that is, lies below `ω ^ 2`).  Consistency of the rows is the base predicate
`CellScheme.Rows.IsConsistent`, and completeness is the base predicate `CellScheme.IsComplete`
(every graded face is the graded index of a cell).

**Face restriction.**  For an embedding `f : Fin m ↪ Fin n`, `S.comap f : Scheme m` is the
pullback of the cell scheme along `f` (`CellScheme.comap`), whose cells are the cells of `S`
visible through `f` (`S.visibleCells f`), enumerated in increasing order (`S.cellMap f`, an order
embedding into the cells of `S`), with the rows pulled back along the resulting lower embedding
(`S.isLowerEmbedding_comap f`).  The restriction is data and is defined for every embedding; it is
well formed when the range of `f` is a closed face (`IsWellFormed.comap`), and the partial
face maps of stage types (`VaughtConjecture.Stage.Basic`) are defined by that condition.

Because the enumeration is canonical, the restriction is strictly functorial, with no guard:
`S.comap (Function.Embedding.refl _) = S` (`comap_refl`) and
`(S.comap f).comap g = S.comap (g.trans f)` (`comap_comap`).  Both follow from one fact: any
strictly monotone enumeration of the visible cells is the cell map (`cellMap_eq_of_strictMono`).
Graded indices are transported along `f` by `Prod.map (Finset.map f) id`, `(C, j) ↦ (f '' C, j)`,
which identifies the graded faces of the restriction with the graded faces of `S` inside the range
of `f` (`mem_gradedFaces_comap`), and the cell map sends the cells below a pair onto the cells below
its image (`image_cellMap_below`); completeness, codedness, and consistency pass to the restriction.
The restriction reads the rows of the visible cells only (`comap_mk_congr`).
Along a bijection of the points the cell map is surjective (`surjective_cellMap_equiv`), and the
faces of a well-formed scheme form a plan on all of its points (`IsWellFormed.isPlan`).  So in a
well-formed scheme on `m + 1` points, `0 < m`, whose first `m` points span a face, some face other
than the ground set contains the last point and every set of the first `m` points that contains no
extreme point of them (`exists_face_ne_univ_of_not_mem`).

## References

Schemes with their rows are the domains with their semantics of [Kni26, §2.6], called schemes
here; face restriction is the horizontal restriction of [Kni26, Definition 3.1.2], whose
restriction of a semantics is [Kni26, Lemma 2.5.5]; completeness is [Kni26, Definition 2.5.15]
and the coding of row values follows [Kni26, Lemma 2.5.13].
-/

universe u

namespace VaughtConjecture

open Finset

/-! ### Schemes on `n` points -/

/-- A **scheme on `n` points**: a cell scheme on the ground type `Fin n` with the cells
`Fin card`, in their order, together with its semantic rows.  This is raw data; the laws are
`Scheme.IsWellFormed` and `Scheme.IsCoded`. -/
structure Scheme (n : ℕ) : Type (u + 1) where
  /-- The number of cells. -/
  card : ℕ
  /-- The cell scheme: ground set, faces, and the scope and grade of each cell. -/
  toCellScheme : CellScheme (Fin card) (Fin n)
  /-- The semantic rows. -/
  rows : toCellScheme.Rows.{u}

namespace Scheme

variable {n m k : ℕ} (S : Scheme.{u} n)

/-- **Extensionality** for schemes: equal numbers of cells, equal ground sets and faces, and equal
scopes, grades, and rows at cells with equal positions. -/
@[ext (iff := false)] theorem ext {S T : Scheme.{u} n} (hcard : S.card = T.card)
    (hground : S.toCellScheme.ground = T.toCellScheme.ground)
    (hfaces : S.toCellScheme.faces = T.toCellScheme.faces)
    (hscope : ∀ (i : Fin S.card) (j : Fin T.card), (i : ℕ) = j →
      S.toCellScheme.scope i = T.toCellScheme.scope j)
    (hgrade : ∀ (i : Fin S.card) (j : Fin T.card), (i : ℕ) = j →
      S.toCellScheme.grade i = T.toCellScheme.grade j)
    (hrow : ∀ (s : Fin S.card) (s' : Fin T.card)
      (t : S.toCellScheme.below (S.toCellScheme.gradedIndex s))
      (t' : T.toCellScheme.below (T.toCellScheme.gradedIndex s')),
      (s : ℕ) = s' → (t.1 : ℕ) = t'.1 → S.rows.row s t = T.rows.row s' t') :
    S = T := by
  obtain ⟨k, D, R⟩ := S
  obtain ⟨k', D', R'⟩ := T
  obtain rfl : k = k' := hcard
  obtain rfl : D = D' := CellScheme.ext hground hfaces (funext fun i ↦ hscope i i rfl)
    (funext fun i ↦ hgrade i i rfl)
  obtain rfl : R = R' := CellScheme.Rows.ext (funext fun s ↦ funext fun t ↦ hrow s s t t rfl rfl)
  rfl

/-- Equal schemes have equal grades at cells with equal positions. -/
theorem grade_congr {S S' : Scheme.{u} n} (h : S = S') {i : Fin S.card} {j : Fin S'.card}
    (hij : (i : ℕ) = j) : S.toCellScheme.grade i = S'.toCellScheme.grade j := by
  subst h
  rw [Fin.ext hij]

/-! ### Visible cells and the cell map -/

variable (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin m)

/-- The cells of `S` **visible through** `f`: those whose scope lies in the range of `f`. -/
def visibleCells : Finset (Fin S.card) := {d | S.toCellScheme.scope d ⊆ univ.map f}

variable {S f} in
/-- A cell is visible through `f` exactly when its scope lies in the range of `f`. -/
@[simp] theorem mem_visibleCells {d : Fin S.card} :
    d ∈ S.visibleCells f ↔ (S.toCellScheme.scope d : Set (Fin n)) ⊆ Set.range f := by
  simp [visibleCells, ← coe_subset]

/-- The enumeration in increasing order of the cells visible through `f`, as an equivalence onto
the visible cells. -/
noncomputable def cellEquiv : Fin #(S.visibleCells f) ≃ S.toCellScheme.visible (Set.range f) :=
  ((S.visibleCells f).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_visibleCells)

/-! ### Face restriction -/

/-- The **restriction** of a scheme along `f : Fin m ↪ Fin n`: the pullback of the cell scheme
along `f` on the visible cells, enumerated in increasing order, with the rows of those cells. -/
noncomputable def comap : Scheme.{u} m where
  card := #(S.visibleCells f)
  toCellScheme := (S.toCellScheme.comap f).reindex (S.cellEquiv f)
  rows := S.rows.comap ((CellScheme.IsLowerEmbedding.comap _ f).comp
    (CellScheme.IsLowerEmbedding.reindex _ (S.cellEquiv f)))

/-- The number of cells of the restriction is the number of visible cells. -/
theorem comap_card : (S.comap f).card = #(S.visibleCells f) := rfl

/-- The **cell map** of the restriction along `f`: the visible cells of `S` in increasing
order. -/
noncomputable def cellMap : Fin (S.comap f).card ↪o Fin S.card :=
  (S.visibleCells f).orderEmbOfFin rfl

/-- The cell underlying `S.cellEquiv f i` is `S.cellMap f i`. -/
@[simp] theorem coe_cellEquiv (i : Fin #(S.visibleCells f)) :
    (S.cellEquiv f i : Fin S.card) = S.cellMap f i := rfl

/-- The cell map lands in the visible cells. -/
theorem cellMap_mem (i : Fin (S.comap f).card) : S.cellMap f i ∈ S.visibleCells f :=
  orderEmbOfFin_mem _ _ i

/-- The range of the cell map is the set of visible cells. -/
@[simp] theorem range_cellMap : Set.range (S.cellMap f) = S.visibleCells f :=
  range_orderEmbOfFin _ _

/-- Reindexing along a bijection of the points keeps every cell: the cell map is surjective. -/
theorem surjective_cellMap_equiv (e : Fin n ≃ Fin n) :
    Function.Surjective (S.cellMap e.toEmbedding) := fun d ↦ by
  have hd : d ∈ Set.range (S.cellMap e.toEmbedding) := by
    rw [range_cellMap, mem_coe, mem_visibleCells]
    exact fun x _ ↦ ⟨e.symm x, by simp⟩
  exact hd

/-- The number of cells visible through `f` is the size of any strictly monotone enumeration of
them. -/
theorem card_visibleCells_eq_of_strictMono {e : Fin k → Fin S.card} (he : StrictMono e)
    (hr : ∀ d, d ∈ Set.range e ↔ d ∈ S.visibleCells f) : #(S.visibleCells f) = k := by
  have hV : S.visibleCells f = univ.image e := by
    ext d
    simp [← hr d, Set.mem_range]
  rw [hV, card_image_of_injective _ he.injective, card_univ, Fintype.card_fin]

/-- **Uniqueness of the enumeration**: a strictly monotone map onto the visible cells agrees with
the cell map at equal positions. -/
theorem cellMap_eq_of_strictMono {e : Fin k → Fin S.card} (he : StrictMono e)
    (hr : ∀ d, d ∈ Set.range e ↔ d ∈ S.visibleCells f) {i : Fin k}
    {j : Fin (S.comap f).card} (hij : (i : ℕ) = j) : e i = S.cellMap f j := by
  obtain rfl := S.card_visibleCells_eq_of_strictMono f he hr
  rw [Fin.ext hij, orderEmbOfFin_unique rfl (fun x ↦ (hr _).mp ⟨x, rfl⟩) he]
  rfl

/-- The cell map is a lower embedding of the restriction into the scheme. -/
theorem isLowerEmbedding_comap :
    (S.comap f).toCellScheme.IsLowerEmbedding S.toCellScheme (S.cellMap f) :=
  (CellScheme.IsLowerEmbedding.comap _ f).comp (CellScheme.IsLowerEmbedding.reindex _ _)

/-- The ground set of the restriction is the preimage of the ground set. -/
@[simp] theorem comap_ground :
    (S.comap f).toCellScheme.ground = S.toCellScheme.ground.preimage f f.injective.injOn := rfl

/-- A set is a face of the restriction exactly when its image is a face. -/
@[simp] theorem mem_comap_faces {C : Finset (Fin m)} :
    C ∈ (S.comap f).toCellScheme.faces ↔ C.map f ∈ S.toCellScheme.faces :=
  CellScheme.mem_comap_faces _ f

/-- The scope of a cell of the restriction is the preimage of the scope of its cell. -/
@[simp] theorem comap_scope (i : Fin (S.comap f).card) :
    (S.comap f).toCellScheme.scope i =
      (S.toCellScheme.scope (S.cellMap f i)).preimage f f.injective.injOn := rfl

/-- The grade of a cell of the restriction is the grade of its cell. -/
@[simp] theorem comap_grade (i : Fin (S.comap f).card) :
    (S.comap f).toCellScheme.grade i = S.toCellScheme.grade (S.cellMap f i) := rfl

/-- The row of a cell of the restriction is the row of its cell. -/
@[simp] theorem comap_row (s : Fin (S.comap f).card)
    (t : (S.comap f).toCellScheme.below ((S.comap f).toCellScheme.gradedIndex s)) :
    (S.comap f).rows.row s t = S.rows.row (S.cellMap f s)
      ⟨S.cellMap f t.1, ((S.isLowerEmbedding_comap f).le_iff t s).mpr t.2⟩ := rfl

/-- The scope of a cell of the restriction maps onto the scope of its cell. -/
theorem map_comap_scope (i : Fin (S.comap f).card) :
    ((S.comap f).toCellScheme.scope i).map f = S.toCellScheme.scope (S.cellMap f i) := by
  rw [comap_scope]
  exact map_preimage_eq_of_subset_range (mem_visibleCells.mp (S.cellMap_mem f i))

/-- The graded index of a cell of the restriction maps onto that of its cell. -/
theorem map_comap_gradedIndex (i : Fin (S.comap f).card) :
    Prod.map (Finset.map f) id ((S.comap f).toCellScheme.gradedIndex i) =
      S.toCellScheme.gradedIndex (S.cellMap f i) :=
  Prod.ext (S.map_comap_scope f i) rfl

/-- **The restriction reads only the rows of the visible cells**: two schemes with the same cells
whose rows agree at the cells visible through `f` have the same restriction along `f`. -/
theorem comap_mk_congr {c : ℕ} {D : CellScheme (Fin c) (Fin n)} {R R' : D.Rows.{u}}
    (h : ∀ s ∈ (Scheme.mk c D R).visibleCells f, R.row s = R'.row s) :
    (Scheme.mk c D R).comap f = (Scheme.mk c D R').comap f := by
  refine Scheme.ext rfl rfl rfl (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (fun s s' t t' hs ht ↦ ?_)
  · obtain rfl : i = j := Fin.ext hij
    rfl
  · obtain rfl : i = j := Fin.ext hij
    rfl
  · rw [comap_row, comap_row, h _ (cellMap_mem _ _ _)]
    exact R'.row_congr (congrArg _ (Fin.ext hs))
      (congrArg (fun i ↦ ((Scheme.mk c D R).cellMap f i : Fin c)) (Fin.ext ht))

/-- The cell map of the restriction along `f` maps the cells below a pair onto the cells below its
image. -/
theorem image_cellMap_below (X : Finset (Fin m) × ℕ) :
    S.cellMap f '' (S.comap f).toCellScheme.below X =
      S.toCellScheme.below (Prod.map (Finset.map f) id X) := by
  have h : S.cellMap f '' (S.comap f).toCellScheme.below X =
      Subtype.val '' (S.cellEquiv f '' (S.cellEquiv f ⁻¹' (S.toCellScheme.comap f).below X)) := by
    rw [Set.image_image]
    rfl
  rw [h, Equiv.image_preimage]
  exact CellScheme.image_val_below_comap _ f X

/-- **Lawfulness along the restriction to a face**: a labelling of the cells of `S`, read along the
cell map of `f`, is lawful below `X` for the restriction exactly when it is lawful below the image
of `X` for `S`. -/
theorem isLawfulBelow_comap_cellMap_iff (X : Finset (Fin m) × ℕ) (x : Fin S.card → Label.{u}) :
    (S.comap f).rows.IsLawfulBelow X (fun i ↦ x (S.cellMap f i)) ↔
      S.rows.IsLawfulBelow (Prod.map (Finset.map f) id X) (fun d ↦ x d) :=
  CellScheme.Rows.isLawfulBelow_comap_iff (R := S.rows) (S.isLowerEmbedding_comap f)
    (S.image_cellMap_below f X) (r := fun d ↦ x d)

/-- The graded faces of the restriction are those whose image is a graded face. -/
theorem mem_gradedFaces_comap {X : Finset (Fin m) × ℕ} :
    X ∈ (S.comap f).toCellScheme.gradedFaces ↔
      Prod.map (Finset.map f) id X ∈ S.toCellScheme.gradedFaces :=
  CellScheme.mem_gradedFaces_comap _ f

/-! ### Functoriality of restriction -/

/-- Restriction along the identity is the identity. -/
@[simp] theorem comap_refl : S.comap (Function.Embedding.refl (Fin n)) = S := by
  have hr : ∀ d, d ∈ Set.range (id : Fin S.card → Fin S.card) ↔
      d ∈ S.visibleCells (Function.Embedding.refl (Fin n)) := fun d ↦ by
    simp [Function.Embedding.coe_refl]
  have key {i : Fin (S.comap _).card} {j : Fin S.card} (h : (i : ℕ) = j) :
      S.cellMap (Function.Embedding.refl (Fin n)) i = j :=
    (S.cellMap_eq_of_strictMono _ strictMono_id hr h.symm).symm
  refine ext ((S.comap_card _).trans (S.card_visibleCells_eq_of_strictMono _ strictMono_id hr))
    ?_ ?_ ?_ ?_ ?_
  · ext; simp
  · ext; simp
  · intro i j h; ext; simp [key h]
  · intro i j h; simp [key h]
  · intro s s' t t' hs ht
    exact S.rows.row_congr (key hs) (key ht)

/-- The composite of the cell maps of two restrictions enumerates the cells visible through the
composite embedding. -/
theorem mem_range_cellMap_comp_iff (d : Fin S.card) :
    d ∈ Set.range (fun i ↦ S.cellMap f ((S.comap f).cellMap g i)) ↔
      d ∈ S.visibleCells (g.trans f) := by
  rw [Set.mem_range, mem_visibleCells, Function.Embedding.coe_trans, Set.range_comp]
  constructor
  · rintro ⟨i, rfl⟩
    have h := mem_visibleCells.mp ((S.comap f).cellMap_mem g i)
    rw [← map_comap_scope, coe_map]
    exact Set.image_mono h
  · intro hd
    have hdf : d ∈ Set.range (S.cellMap f) := by
      rw [range_cellMap]
      exact mem_visibleCells.mpr (hd.trans (Set.image_subset_range _ _))
    obtain ⟨j, rfl⟩ := hdf
    have hj : j ∈ Set.range ((S.comap f).cellMap g) := by
      rw [range_cellMap, mem_coe, mem_visibleCells, comap_scope, coe_preimage]
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hd hx
      exact f.injective hyx ▸ hy
    obtain ⟨i, rfl⟩ := hj
    exact ⟨i, rfl⟩

/-- **Composition of restrictions**: restricting along `f` and then along `g` is restricting
along the composite `g.trans f`.  No guard is needed at the level of data. -/
@[simp] theorem comap_comap : (S.comap f).comap g = S.comap (g.trans f) := by
  have he : StrictMono fun i ↦ S.cellMap f ((S.comap f).cellMap g i) :=
    (S.cellMap f).strictMono.comp ((S.comap f).cellMap g).strictMono
  have hr := S.mem_range_cellMap_comp_iff f g
  have key {i : Fin ((S.comap f).comap g).card} {j : Fin (S.comap (g.trans f)).card}
      (h : (i : ℕ) = j) : S.cellMap f ((S.comap f).cellMap g i) = S.cellMap (g.trans f) j :=
    S.cellMap_eq_of_strictMono _ he hr h
  refine ext ((S.card_visibleCells_eq_of_strictMono _ he hr).symm.trans (S.comap_card _).symm)
    ?_ ?_ ?_ ?_ ?_
  · ext; simp
  · ext; simp [map_map]
  · intro i j h; ext; simp [← key h]
  · intro i j h; simp [← key h]
  · intro s s' t t' hs ht
    exact S.rows.row_congr (key hs) (key ht)

/-! ### Laws -/

/-- The laws of a scheme on `n` points: the ground set is all of `Fin n`, and the cell scheme is
well formed (its faces form a plan and every cell has a graded face as graded index). -/
structure IsWellFormed : Prop where
  /-- The ground set is all of `Fin n`. -/
  ground_eq : S.toCellScheme.ground = univ
  /-- The cell scheme is well formed. -/
  isWellFormed : S.toCellScheme.IsWellFormed

/-- The rows of a scheme are **coded**: every row value is bottom or an ordinal `ω · i + j`
(`i j : ℕ`), that is, lies below `ω ^ 2` [Kni26, §2.5].  The bound `j ≤ k + 1` at a row
of grade `k` is not part of this law. -/
def IsCoded : Prop :=
  ∀ s t, S.rows.row s t < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})

namespace IsWellFormed

variable {S} (hS : S.IsWellFormed)
include hS

/-- The faces of a well-formed scheme form a plan on all of its points. -/
theorem isPlan : Geometry.IsPlan univ S.toCellScheme.faces :=
  hS.ground_eq ▸ hS.isWellFormed.isPlan

/-- The whole ground set is a face. -/
theorem univ_mem_faces : (univ : Finset (Fin n)) ∈ S.toCellScheme.faces :=
  hS.isPlan.ground_mem

/-- **Restriction to a closed face** of a well-formed scheme is well formed. -/
theorem comap (hf : univ.map f ∈ S.toCellScheme.faces) : (S.comap f).IsWellFormed where
  ground_eq := by ext; simp [hS.ground_eq]
  isWellFormed := (hS.isWellFormed.comap f (by rwa [hS.ground_eq, preimage_univ])).reindex
    (S.cellEquiv f)

end IsWellFormed

/-- The restriction of a scheme with coded rows has coded rows. -/
theorem IsCoded.comap {S : Scheme.{u} n} (hS : S.IsCoded) : (S.comap f).IsCoded :=
  fun _ _ ↦ hS _ _

/-- The restriction of a scheme with consistent rows has consistent rows. -/
theorem isConsistent_comap {S : Scheme.{u} n} (hS : S.rows.IsConsistent) :
    (S.comap f).rows.IsConsistent :=
  hS.comap (S.isLowerEmbedding_comap f)

/-- The restriction of a complete scheme is complete. -/
theorem isComplete_comap {S : Scheme.{u} n} (hS : S.toCellScheme.IsComplete) :
    (S.comap f).toCellScheme.IsComplete :=
  (hS.comap f).reindex (S.cellEquiv f).surjective

/-! ### The first `m` points and the new point -/

/-- **A set containing the first `m` points and the new point is the ground set**: a set of points
of `Fin (m + 1)` containing the range of `Fin.castSuccEmb` and `Fin.last m` is `univ`. -/
theorem eq_univ_of_map_castSuccEmb_subset {F : Finset (Fin (m + 1))}
    (h : univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) ⊆ F) (hl : Fin.last m ∈ F) :
    F = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  induction x using Fin.lastCases with
  | last => exact hl
  | cast x => exact h (mem_map_of_mem _ (mem_univ x))

/-! ### A face avoiding an extreme point -/

/-- **A face avoiding an extreme point of the first `m` points**: in a well formed scheme on
`m + 1` points (`0 < m`) in which the first `m` points span a face, the new point `m` is an extreme
point of the ground set, and so is some other point `y`, which is then an extreme point of the
first `m` points.  So for a set `S` of the first `m` points containing no extreme point of them,
the face `univ \ {y}` is a face other than the ground set containing `S` and the new point.  The
proof uses that a closed set with at least two points has exactly two extreme points
(`Geometry.IsPlan.card_extremes`) and that faces are closed under intersection. -/
theorem exists_face_ne_univ_of_not_mem {E : Scheme.{u} (m + 1)} (hE : E.IsWellFormed)
    (hold : univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) ∈ E.toCellScheme.faces)
    (hm : 0 < m) {S : Finset (Fin m)}
    (hS : ∀ y : Fin m, (univ.erase y).map Fin.castSuccEmb ∈ E.toCellScheme.faces → y ∉ S) :
    ∃ F ∈ E.toCellScheme.faces, F ≠ univ ∧ S.map Fin.castSuccEmb ⊆ F ∧ Fin.last m ∈ F := by
  have hP : Geometry.IsPlan univ E.toCellScheme.faces := hE.isPlan
  have h2 := hP.card_extremes hP.ground_mem (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hold' : univ.erase (Fin.last m) = univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) := by
    ext x
    induction x using Fin.lastCases with
    | last => simp
    | cast x => simp [Fin.castSucc_ne_last]
  -- the new point is one extreme point of the ground set; `y` is the other
  obtain ⟨y, hy, hyl⟩ : ∃ y ∈ Geometry.extremes E.toCellScheme.faces univ, y ≠ Fin.last m := by
    by_contra! h
    have : Geometry.extremes E.toCellScheme.faces univ ⊆ {Fin.last m} := fun y hy ↦
      mem_singleton.mpr (h y hy)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  obtain ⟨y', rfl⟩ := Fin.exists_castSucc_eq.mpr hyl
  have hyF : univ.erase (Fin.castSucc y') ∈ E.toCellScheme.faces := (mem_filter.mp hy).2
  -- `y` is an extreme point of the first `m` points
  have hcap := hP.infClosed hyF hold
  have heq : univ.erase (Fin.castSucc y') ⊓ univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) =
      (univ.erase y').map Fin.castSuccEmb := by
    ext x
    induction x using Fin.lastCases with
    | last => simp
    | cast x => simp
  rw [mem_coe, heq] at hcap
  have hyS := hS y' hcap
  refine ⟨_, hyF, fun h ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have := h ▸ mem_univ (Fin.castSucc y')
    simp at this
  · obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
    refine mem_erase.mpr ⟨fun h ↦ hyS ?_, mem_univ _⟩
    rwa [← Fin.castSucc_inj.mp h]
  · exact mem_erase.mpr ⟨(Fin.castSucc_ne_last y').symm, mem_univ _⟩

end Scheme

/-! ### Rows read at a cell, and the cells of a face -/

namespace Scheme

variable {n m k : ℕ} (S : Scheme.{u} n)

open Classical in
/-- The row of the cell `u` read at the cell `x`: its value there when `x` lies below the graded
index of `u`, and `⊥` otherwise. -/
noncomputable def rowAt (u x : Fin S.card) : Label.{u} :=
  if hx : x ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u) then S.rows.row u ⟨x, hx⟩
  else ⊥

variable {S}

/-- At a cell below `u`, `rowAt` is the row of `u`. -/
theorem rowAt_of_mem {u x : Fin S.card}
    (hx : x ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u)) :
    S.rowAt u x = S.rows.row u ⟨x, hx⟩ := by
  simp only [rowAt, hx, ↓reduceDIte]

/-- At a cell not below `u`, `rowAt` is `⊥`. -/
theorem rowAt_of_notMem {u x : Fin S.card}
    (hx : x ∉ S.toCellScheme.below (S.toCellScheme.gradedIndex u)) : S.rowAt u x = ⊥ := by
  simp only [rowAt, hx, ↓reduceDIte]

/-- A cell read by `u` at a value other than `⊥` lies below `u`. -/
theorem mem_below_of_rowAt_ne_bot {u x : Fin S.card} (h : S.rowAt u x ≠ ⊥) :
    x ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u) := by
  by_contra hx
  exact h (rowAt_of_notMem hx)

/-- A coded scheme reads every cell below `ω ^ 2`. -/
theorem IsCoded.rowAt_lt (hS : S.IsCoded) (u x : Fin S.card) :
    S.rowAt u x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) := by
  by_cases hx : x ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u)
  · rw [rowAt_of_mem hx]; exact hS u _
  · rw [rowAt_of_notMem hx]; exact WithBot.bot_lt_coe _

/-- **The cells of the composite face**: the cell map along `f` of the cell map along `g` of the
restriction is the cell map along the composite, at equal positions. -/
theorem cellMap_cellMap (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin m)
    {i : Fin ((S.comap f).comap g).card} {j : Fin (S.comap (g.trans f)).card} (h : (i : ℕ) = j) :
    S.cellMap f ((S.comap f).cellMap g i) = S.cellMap (g.trans f) j :=
  S.cellMap_eq_of_strictMono _ ((S.cellMap f).strictMono.comp ((S.comap f).cellMap g).strictMono)
    (S.mem_range_cellMap_comp_iff f g) h

/-- The cell maps along equal embeddings agree at equal positions. -/
theorem cellMap_congr {f f' : Fin m ↪ Fin n} (hf : f = f') {i : Fin (S.comap f).card}
    {j : Fin (S.comap f').card} (h : (i : ℕ) = j) : S.cellMap f i = S.cellMap f' j := by
  subst hf
  rw [Fin.ext h]

/-- The cell of `S` at position `i` of a face along `f` whose restriction is the scheme `T`. -/
noncomputable def faceCell (f : Fin m ↪ Fin n) {T : Scheme.{u} m} (he : S.comap f = T)
    (i : Fin T.card) : Fin S.card :=
  S.cellMap f (Fin.cast (congrArg Scheme.card he).symm i)

variable {f : Fin m ↪ Fin n} {T : Scheme.{u} m}

/-- The grade of a cell of a face is its grade in the face. -/
theorem grade_faceCell (he : S.comap f = T) (i : Fin T.card) :
    S.toCellScheme.grade (S.faceCell f he i) = T.toCellScheme.grade i := by
  subst he; rfl

/-- The scope of a cell of a face is the image of its scope in the face. -/
theorem scope_faceCell (he : S.comap f = T) (i : Fin T.card) :
    S.toCellScheme.scope (S.faceCell f he i) = (T.toCellScheme.scope i).map f := by
  subst he
  exact (S.map_comap_scope f i).symm

/-- The cells of a face are visible through it. -/
theorem faceCell_mem_visibleCells (he : S.comap f = T) (i : Fin T.card) :
    S.faceCell f he i ∈ S.visibleCells f :=
  S.cellMap_mem f _

/-- Every visible cell is a cell of the face. -/
theorem exists_faceCell_eq (he : S.comap f = T) {d : Fin S.card} (hd : d ∈ S.visibleCells f) :
    ∃ i, S.faceCell f he i = d := by
  subst he
  have : d ∈ Set.range (S.cellMap f) := by rw [range_cellMap]; exact hd
  obtain ⟨i, rfl⟩ := this
  exact ⟨i, rfl⟩

/-- The cell map of a face is injective. -/
theorem faceCell_injective (he : S.comap f = T) : Function.Injective (S.faceCell f he) := by
  subst he
  exact (S.cellMap f).injective

/-- **A row read through `rowAt` is lawful below the graded index of its cell**, for consistent
rows. -/
theorem isLawfulBelow_rowAt (hS : S.rows.IsConsistent) {u : Fin S.card}
    {X : Finset (Fin n) × ℕ} (hu : S.toCellScheme.gradedIndex u = X) :
    S.rows.IsLawfulBelow X fun e ↦ S.rowAt u e.1 := by
  subst hu
  have : (fun e : S.toCellScheme.below (S.toCellScheme.gradedIndex u) ↦ S.rowAt u e.1) =
      S.rows.row u := funext fun e ↦ rowAt_of_mem e.2
  rw [this]
  exact hS u

/-- **The row of a cell of graded index `(univ, g)`, read on a face, is lawful there**: with
consistent rows, the readings of the cells of the face along `f` by a cell of graded index
`(univ, g)` are lawful below `(univ, g)` in the rows of the face. -/
theorem isLawfulBelow_rowAt_faceCell (hS : S.rows.IsConsistent) {u : Fin S.card} {g : ℕ}
    (hu : S.toCellScheme.gradedIndex u = (univ, g)) (he : S.comap f = T) :
    T.rows.IsLawfulBelow ((univ : Finset (Fin m)), g) fun z ↦ S.rowAt u (S.faceCell f he z.1) := by
  subst he
  exact (S.isLawfulBelow_comap_cellMap_iff f (univ, g) (S.rowAt u)).mpr
    ((isLawfulBelow_rowAt hS hu).mono (X := Prod.map (Finset.map f) id ((univ : Finset (Fin m)), g))
      ⟨subset_univ _, le_rfl⟩)

/-- **Lawfulness through a face**: a labelling of `S` read on the cells of a face `T` along `f` is
lawful below `X` in `T` exactly when it is lawful below the image of `X` in `S`. -/
theorem isLawfulBelow_faceCell_iff (he : S.comap f = T) (X : Finset (Fin m) × ℕ)
    (x : Fin S.card → Label.{u}) :
    T.rows.IsLawfulBelow X (fun i ↦ x (S.faceCell f he i)) ↔
      S.rows.IsLawfulBelow (Prod.map (Finset.map f) id X) (fun d ↦ x d) := by
  subst he
  exact S.isLawfulBelow_comap_cellMap_iff f X x

end Scheme

namespace Scheme

variable {N m : ℕ} (S : Scheme.{u} N)

/-- **Rows along a restriction**: the row of a cell of the restriction at a cell is the row of
the corresponding cells. -/
theorem rowAt_comap (f : Fin m ↪ Fin N) (i j : Fin (S.comap f).card) :
    (S.comap f).rowAt i j = S.rowAt (S.cellMap f i) (S.cellMap f j) := by
  have hle := S.isLowerEmbedding_comap f
  unfold Scheme.rowAt
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((hle.le_iff j i).mpr h1) h2
  · exact absurd ((hle.le_iff j i).mp h2) h1
  · rfl

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Extension.CoatomScheme
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Basic
-- import VaughtConjecture.Extension.Gluing
-- import VaughtConjecture.Extension.Merge
-- import VaughtConjecture.Scheme.Transport
-- import VaughtConjecture.Stage.Scheme

/-!
# The amalgamated scheme of two coatom schemes

Roadmap, Layer 3 (the coatom extension construction: its constructed finite object, with the
literal face-map restrictions to the two coatoms, and the bountifulness of the rows it builds);
semantic contract, items 2–4.

Fix `m` and two schemes `Sa` and `Sb` on `m + 1` points, placed on the two coatoms of `Fin (m + 2)`:
`Sa` along `Fin.castSuccEmb`, omitting the last point `a`, and `Sb` along
`extendByLast Fin.castSuccEmb`, omitting the point `b = m`.  Their common face is `Fin m`, embedded
in both by `Fin.castSuccEmb`, and the two schemes are assumed to have literally the same
restriction there (`h : Sa.comap c = Sb.comap c`, where `c = Fin.castSuccEmb`).  This is the
situation of [Kni26, §4.3], with `A = Fin (m + 2)`.

The **amalgamated cell scheme** (`amalgamCellScheme h`, [Kni26, Definition 4.3.1]) has

* the cells of `Sa` and the cells of `Sb` outside the common face, merged in an order retaining
  both orders (`Merge`), a cell of the common face occurring once;
* the scopes and grades of the given cells, the scopes moved to `Fin (m + 2)`;
* the faces `univ` and the images of the faces of `Sa` and of `Sb` (the glued plan of the
  recursive step at `a` and `b`);
* the rows of the given cells (`amalgamRows h`).

The inclusions of `Sa` and `Sb` are lower embeddings (`isLowerEmbedding_left`,
`isLowerEmbedding_right`) along which the rows pull back to the given rows
(`comap_amalgamRows_left`, `comap_amalgamRows_right`).  The amalgam has no cell of full scope, so
it is not complete; this file proves its other laws:

* it is well formed when `Sa` and `Sb` are, and the common face is closed in `Sa`
  (`isWellFormed_amalgamCellScheme`): its faces are the glued plan of the recursive step
  (`isPlan_amalgamFaces`), which restricts to the plans of `Sa` and `Sb` on the two coatoms
  (`map_left_mem_amalgamFaces_iff`, `map_right_mem_amalgamFaces_iff`, by
  `Geometry.IsPlan.mem_step_left` and `Geometry.IsPlan.mem_step_right`);
* its rows are coded, and consistent, when those of `Sa` and `Sb` are (`isCoded_amalgamRows`,
  `isConsistent_amalgamRows`);
* every graded face other than those of full scope is the graded index of a cell, when `Sa` and
  `Sb` are complete (`exists_gradedIndex_eq_amalgamCellScheme`);
* its rows are **bountiful** when those of `Sa` and `Sb` are (`isBountiful_amalgamRows`): this is
  [Kni26, Lemma 4.3.2], by the boundary lift of `VaughtConjecture.Extension.Gluing`.

The completion of the amalgam by cells of full scope, [Kni26, Definition 4.3.14], is not
constructed here.

## Placement

`Geometry.IsPlan.map` belongs in `VaughtConjecture.Geometry.Plan`, beside `IsPlan.preimage`;
`Scheme.scope_eq_of_eq`, `Scheme.grade_eq_of_eq`, `Scheme.row_eq_of_eq`, and
`Scheme.mem_faces_iff_of_eq` in `VaughtConjecture.Stage.Scheme`; and
`CellScheme.IsLowerEmbedding.image_below_gradedIndex` in `VaughtConjecture.Scheme.Cell`.  They
are stated here so that those files are unchanged.

## References

The amalgam is [Kni26, Definition 4.3.1] and its bountifulness [Kni26, Lemma 4.3.2]; the plan
is the amalgamation plan of [Kni26, Definition 2.1.1].
-/

universe u

namespace VaughtConjecture

open Finset

/-! ### Plans pushed forward along an embedding -/

/-- A plan pushed forward along an embedding of ground types is a plan on the image. -/
theorem Geometry.IsPlan.map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    {A : Finset α} {P : Finset (Finset α)} (hP : IsPlan A P) :
    IsPlan (A.map f) (P.map (mapEmbedding f).toEmbedding) := by
  induction hP with
  | empty =>
    simpa using IsPlan.empty
  | singleton a =>
    have : ({∅, {a}} : Finset (Finset α)).map (mapEmbedding f).toEmbedding = {∅, {f a}} := by
      simp
    rw [this, map_singleton]
    exact .singleton (f a)
  | @step A a b Q R ha hb hab hQ hR hface hagree ihQ ihR =>
    have hmap : (insert A (Q ∪ R)).map (mapEmbedding f).toEmbedding =
        insert (A.map f) (Q.map (mapEmbedding f).toEmbedding ∪
          R.map (mapEmbedding f).toEmbedding) := by
      simp [map_insert, map_union]
    rw [hmap]
    have hea : (A.map f).erase (f a) = (A.erase a).map f := (map_erase f A a).symm
    have heb : (A.map f).erase (f b) = (A.erase b).map f := (map_erase f A b).symm
    have heab : ((A.map f).erase (f a)).erase (f b) = ((A.erase a).erase b).map f := by
      rw [hea, ← map_erase]
    refine .step (mem_map_of_mem f ha) (mem_map_of_mem f hb) (f.injective.ne hab)
      (hea ▸ ihQ) (heb ▸ ihR) ?_ fun C hC ↦ ?_
    · rw [heab]
      exact mem_map_of_mem _ hface
    · rw [heab, subset_map_iff] at hC
      obtain ⟨C', hC', rfl⟩ := hC
      simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
        map_inj, exists_eq_right]
      exact hagree C' hC'

/-! ### Equal schemes -/

namespace Scheme

variable {n : ℕ} {S T : Scheme.{u} n}

/-- Equal schemes have equal scopes at corresponding cells. -/
theorem scope_eq_of_eq (h : S = T) (i : Fin S.card) :
    S.toCellScheme.scope i = T.toCellScheme.scope (Fin.cast (congrArg Scheme.card h) i) := by
  subst h
  rfl

/-- Equal schemes have equal grades at corresponding cells. -/
theorem grade_eq_of_eq (h : S = T) (i : Fin S.card) :
    S.toCellScheme.grade i = T.toCellScheme.grade (Fin.cast (congrArg Scheme.card h) i) := by
  subst h
  rfl

/-- Equal schemes have equal rows at corresponding cells. -/
theorem row_eq_of_eq (h : S = T) (s : Fin S.card)
    (t : S.toCellScheme.below (S.toCellScheme.gradedIndex s))
    (ht : T.toCellScheme.gradedIndex (Fin.cast (congrArg Scheme.card h) t.1) ≤
      T.toCellScheme.gradedIndex (Fin.cast (congrArg Scheme.card h) s)) :
    S.rows.row s t = T.rows.row (Fin.cast (congrArg Scheme.card h) s)
      ⟨Fin.cast (congrArg Scheme.card h) t.1, ht⟩ := by
  subst h
  rfl

/-- Equal schemes have the same faces. -/
theorem mem_faces_iff_of_eq (h : S = T) {C : Finset (Fin n)} :
    C ∈ S.toCellScheme.faces ↔ C ∈ T.toCellScheme.faces := by
  subst h
  rfl

end Scheme

/-- The image under a lower embedding of the cells below a cell is the set of cells below its
image. -/
theorem CellScheme.IsLowerEmbedding.image_below_gradedIndex {ι κ α β : Type*}
    {E : CellScheme κ β} {D : CellScheme ι α} {φ : κ → ι} (hφ : E.IsLowerEmbedding D φ)
    (s : κ) : φ '' E.below (E.gradedIndex s) = D.below (D.gradedIndex (φ s)) := by
  ext d
  refine ⟨?_, fun hd ↦ ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact (hφ.le_iff t s).mpr ht
  · obtain ⟨t, rfl⟩ := hφ.mem_range s d hd
    exact ⟨t, (hφ.le_iff t s).mp hd, rfl⟩

namespace Coatom

/-! ### The two coatoms of `Fin (m + 2)` -/

variable {m : ℕ}

/-- The common face of the two coatoms: `Fin m` in `Fin (m + 1)`. -/
abbrev face (m : ℕ) : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb

/-- The coatom of `Fin (m + 2)` omitting the last point. -/
abbrev left (m : ℕ) : Fin (m + 1) ↪ Fin (m + 2) := Fin.castSuccEmb

/-- The coatom of `Fin (m + 2)` omitting the point `m`. -/
abbrev right (m : ℕ) : Fin (m + 1) ↪ Fin (m + 2) := extendByLast (face m)

/-- The two coatoms agree on the common face. -/
theorem trans_left_eq_trans_right : (face m).trans (left m) = (face m).trans (right m) :=
  (castSuccEmb_trans_extendByLast _).symm

/-- A set of points of `Fin (m + 1)` lies in the common face exactly when it omits the last
point. -/
theorem subset_univ_map_iff {S : Finset (Fin (m + 1))} :
    S ⊆ univ.map (face m) ↔ Fin.last m ∉ S := by
  constructor
  · intro hS hl
    obtain ⟨i, -, hi⟩ := mem_map.mp (hS hl)
    exact (Fin.castSucc_lt_last i).ne hi
  · intro hS x hx
    induction x using Fin.lastCases with
    | last => exact absurd hx hS
    | cast i => exact mem_map_of_mem _ (mem_univ i)

/-- The images of a set under the two coatoms agree when the set lies in the common face. -/
theorem map_left_eq_map_right {S : Finset (Fin (m + 1))} (hS : S ⊆ univ.map (face m)) :
    S.map (left m) = S.map (right m) := by
  obtain ⟨T, -, rfl⟩ := subset_map_iff.mp hS
  rw [map_map, map_map, trans_left_eq_trans_right]

/-- The last point of `Fin (m + 2)` is omitted by the first coatom. -/
theorem last_notMem_univ_map_left : Fin.last (m + 1) ∉ univ.map (left m) := by
  simp only [mem_map, mem_univ, true_and, not_exists]
  exact fun i hi ↦ (Fin.castSucc_lt_last i).ne hi

/-- The first coatom is not the whole ground set. -/
theorem univ_map_left_ne : univ.map (left m) ≠ univ :=
  fun he ↦ last_notMem_univ_map_left (he ▸ mem_univ (Fin.last (m + 1)))

/-- The image under the first coatom of a set lies in the second coatom exactly when the set lies
in the common face. -/
theorem map_left_subset_univ_map_right_iff {S : Finset (Fin (m + 1))} :
    S.map (left m) ⊆ univ.map (right m) ↔ S ⊆ univ.map (face m) := by
  constructor
  · intro hS
    rw [subset_univ_map_iff]
    intro hl
    have := hS (mem_map_of_mem _ hl)
    rw [univ_map_extendByLast, mem_insert, mem_map] at this
    rcases this with h | ⟨y, hy, hyl⟩
    · exact (Fin.castSucc_lt_last _).ne h
    · obtain ⟨i, -, rfl⟩ := mem_map.mp hy
      simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj] at hyl
      exact (Fin.castSucc_lt_last i).ne hyl
  · intro hS
    rw [map_left_eq_map_right hS]
    exact map_subset_map.mpr (subset_univ _)

/-- The image under the second coatom of a set lies in the first coatom exactly when the set lies
in the common face. -/
theorem map_right_subset_univ_map_left_iff {S : Finset (Fin (m + 1))} :
    S.map (right m) ⊆ univ.map (left m) ↔ S ⊆ univ.map (face m) := by
  constructor
  · intro hS
    rw [subset_univ_map_iff]
    intro hl
    have := hS (mem_map_of_mem _ hl)
    rw [extendByLast_last] at this
    exact last_notMem_univ_map_left this
  · intro hS
    rw [← map_left_eq_map_right hS]
    exact map_subset_map.mpr (subset_univ _)

/-- A set of points of `Fin (m + 2)` in both coatoms lies in the image of the common face. -/
theorem subset_map_of_subset_left_right {S : Finset (Fin (m + 2))} (ha : S ⊆ univ.map (left m))
    (hb : S ⊆ univ.map (right m)) : ∃ T : Finset (Fin m), S = (T.map (face m)).map (left m) := by
  obtain ⟨T', -, rfl⟩ := subset_map_iff.mp ha
  have hT' := map_left_subset_univ_map_right_iff.mp hb
  obtain ⟨T, -, rfl⟩ := subset_map_iff.mp hT'
  exact ⟨T, rfl⟩

/-- The images of the two coatoms are the ground set with one point removed. -/
theorem univ_map_left : univ.map (left m) = univ.erase (Fin.last (m + 1)) := by
  ext x
  induction x using Fin.lastCases with
  | last => simp
  | cast i => simp [(Fin.castSucc_lt_last i).ne]

/-- The second coatom omits exactly the point `m`. -/
theorem univ_map_right : univ.map (right m) = univ.erase (Fin.castSucc (Fin.last m)) := by
  ext x
  rw [univ_map_extendByLast, mem_insert, mem_erase, mem_map]
  induction x using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last (Fin.last m)).ne']
  | cast i =>
    simp only [Fin.castSucc_inj, (Fin.castSucc_lt_last i).ne, false_or, mem_univ, and_true,
      mem_map, true_and, Fin.coe_castSuccEmb]
    constructor
    · rintro ⟨y, ⟨k, rfl⟩, hy⟩
      rw [← hy]
      exact (Fin.castSucc_injective _).ne (Fin.castSucc_lt_last k).ne
    · intro hi
      induction i using Fin.lastCases with
      | last => exact absurd rfl hi
      | cast k => exact ⟨k.castSucc, ⟨k, rfl⟩, rfl⟩

/-- The second coatom is not the whole ground set. -/
theorem univ_map_right_ne : univ.map (right m) ≠ univ := fun he ↦ by
  have h := mem_univ (Fin.castSucc (Fin.last m))
  rw [← he, univ_map_right] at h
  exact notMem_erase _ _ h

/-- The common face is the ground set with the two points removed. -/
theorem map_univ_map_face : (univ.map (face m)).map (left m) =
    (univ.erase (Fin.last (m + 1))).erase (Fin.castSucc (Fin.last m)) := by
  ext x
  rw [map_map, mem_map, mem_erase, mem_erase]
  simp only [mem_univ, true_and, and_true, Function.Embedding.trans_apply, Fin.coe_castSuccEmb]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(Fin.castSucc_injective _).ne (Fin.castSucc_lt_last k).ne,
      (Fin.castSucc_lt_last _).ne⟩
  · rintro ⟨h1, h2⟩
    induction x using Fin.lastCases with
    | last => exact absurd rfl h2
    | cast i =>
      induction i using Fin.lastCases with
      | last => exact absurd rfl h1
      | cast k => exact ⟨k, rfl⟩

/-! ### The common face of two coatom schemes -/

section Overlap

variable {Sa Sb : Scheme.{u} (m + 1)} (h : Sa.comap (face m) = Sb.comap (face m))

/-- The cells of `Sb` on the common face, in the order of the corresponding cells of `Sa`. -/
noncomputable def overlap : Fin (Sa.comap (face m)).card ↪o Fin Sb.card :=
  (Fin.castOrderIso (congrArg Scheme.card h)).toOrderEmbedding.trans (Sb.cellMap (face m))

/-- A cell of the common face in `Sb` is the enumerated cell of the common face of `Sb`. -/
theorem overlap_apply (t : Fin (Sa.comap (face m)).card) :
    overlap h t = Sb.cellMap (face m) (Fin.cast (congrArg Scheme.card h) t) := rfl

/-- A cell of a scheme on `m + 1` points is a cell of the common face exactly when its scope omits
the last point. -/
theorem mem_range_cellMap_face {S : Scheme.{u} (m + 1)} {i : Fin S.card} :
    i ∈ Set.range (S.cellMap (face m)) ↔ Fin.last m ∉ S.toCellScheme.scope i := by
  rw [Scheme.range_cellMap, mem_coe, Scheme.visibleCells, mem_filter, ← subset_univ_map_iff]
  simp

/-- A cell of `Sb` is a cell of the common face exactly when its scope omits the last point. -/
theorem mem_range_overlap {j : Fin Sb.card} :
    j ∈ Set.range (overlap h) ↔ Fin.last m ∉ Sb.toCellScheme.scope j := by
  rw [← mem_range_cellMap_face]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Fin.cast (congrArg Scheme.card h).symm t, by simp [overlap_apply]⟩

/-- Corresponding cells of the common face have the same scope. -/
theorem scope_overlap (t : Fin (Sa.comap (face m)).card) :
    Sa.toCellScheme.scope (Sa.cellMap (face m) t) = Sb.toCellScheme.scope (overlap h t) := by
  rw [← Scheme.map_comap_scope, Scheme.scope_eq_of_eq h t, Scheme.map_comap_scope]
  rfl

/-- Corresponding cells of the common face have the same grade. -/
theorem grade_overlap (t : Fin (Sa.comap (face m)).card) :
    Sa.toCellScheme.grade (Sa.cellMap (face m) t) = Sb.toCellScheme.grade (overlap h t) :=
  Scheme.grade_eq_of_eq h t

/-- Corresponding cells of the common face have the same rows. -/
theorem row_overlap (t t' : Fin (Sa.comap (face m)).card)
    (ha : Sa.toCellScheme.gradedIndex (Sa.cellMap (face m) t') ≤
      Sa.toCellScheme.gradedIndex (Sa.cellMap (face m) t))
    (hb : Sb.toCellScheme.gradedIndex (overlap h t') ≤ Sb.toCellScheme.gradedIndex (overlap h t)) :
    Sa.rows.row (Sa.cellMap (face m) t) ⟨Sa.cellMap (face m) t', ha⟩ =
      Sb.rows.row (overlap h t) ⟨overlap h t', hb⟩ := by
  have ha' : (Sa.comap (face m)).toCellScheme.gradedIndex t' ≤
      (Sa.comap (face m)).toCellScheme.gradedIndex t :=
    ((Sa.isLowerEmbedding_comap (face m)).le_iff t' t).mp ha
  have hb' : (Sb.comap (face m)).toCellScheme.gradedIndex (Fin.cast (congrArg Scheme.card h) t') ≤
      (Sb.comap (face m)).toCellScheme.gradedIndex (Fin.cast (congrArg Scheme.card h) t) :=
    ((Sb.isLowerEmbedding_comap (face m)).le_iff _ _).mp hb
  have := Scheme.row_eq_of_eq h t ⟨t', ha'⟩ hb'
  rwa [Scheme.comap_row, Scheme.comap_row] at this

include h in
/-- Below the common face, the two schemes have the same faces. -/
theorem mem_faces_iff_of_subset {C : Finset (Fin (m + 1))} (hC : C ⊆ univ.map (face m)) :
    C ∈ Sa.toCellScheme.faces ↔ C ∈ Sb.toCellScheme.faces := by
  obtain ⟨T, -, rfl⟩ := subset_map_iff.mp hC
  rw [← Scheme.mem_comap_faces, ← Scheme.mem_comap_faces]
  exact Scheme.mem_faces_iff_of_eq h

end Overlap

/-! ### The amalgamated cell scheme -/

section Amalgam

variable {Sa Sb : Scheme.{u} (m + 1)} (h : Sa.comap (face m) = Sb.comap (face m))

/-- The cells of the amalgam: the cells of `Sa`, and the cells of `Sb` outside the common face,
merged so that both orders are retained. -/
abbrev AmalgamCell := Merge (Sa.cellMap (face m)) (overlap h)

/-- The scope of a cell of the amalgam: the scope of the given cell, moved to `Fin (m + 2)`. -/
def amalgamScope : AmalgamCell h → Finset (Fin (m + 2))
  | .inl i => (Sa.toCellScheme.scope i).map (left m)
  | .inr j _ => (Sb.toCellScheme.scope j).map (right m)

/-- The grade of a cell of the amalgam: the grade of the given cell. -/
def amalgamGrade : AmalgamCell h → ℕ
  | .inl i => Sa.toCellScheme.grade i
  | .inr j _ => Sb.toCellScheme.grade j

variable (Sa Sb) in
/-- The faces of the amalgam: the ground set, and the faces of `Sa` and of `Sb` moved to
`Fin (m + 2)`. -/
def amalgamFaces : Finset (Finset (Fin (m + 2))) :=
  insert univ (Sa.toCellScheme.faces.map (mapEmbedding (left m)).toEmbedding ∪
    Sb.toCellScheme.faces.map (mapEmbedding (right m)).toEmbedding)

/-- The **amalgamated cell scheme** of two coatom schemes [Kni26, Definition 4.3.1]. -/
def amalgamCellScheme : CellScheme (AmalgamCell h) (Fin (m + 2)) where
  ground := univ
  faces := amalgamFaces Sa Sb
  scope := amalgamScope h
  grade := amalgamGrade h

/-- The faces of the amalgam: the ground set, and the faces of `Sa` and of `Sb`, moved. -/
theorem mem_amalgamFaces {C : Finset (Fin (m + 2))} :
    C ∈ amalgamFaces Sa Sb ↔ C = univ ∨ (∃ C' ∈ Sa.toCellScheme.faces, C'.map (left m) = C) ∨
      ∃ C' ∈ Sb.toCellScheme.faces, C'.map (right m) = C := by
  simp [amalgamFaces]

/-- The scope of a cell of `Sa` in the amalgam is its scope, moved to the first coatom. -/
@[simp] theorem amalgamScope_inl (i : Fin Sa.card) :
    (amalgamCellScheme h).scope (.inl i) = (Sa.toCellScheme.scope i).map (left m) := rfl

/-- The scope of a cell of `Sb` outside the common face is its scope, moved to the second
coatom. -/
@[simp] theorem amalgamScope_inr (j : Fin Sb.card) (hj : j ∉ Set.range (overlap h)) :
    (amalgamCellScheme h).scope (.inr j hj) = (Sb.toCellScheme.scope j).map (right m) := rfl

/-- The grade of a cell of `Sa` in the amalgam is its grade. -/
@[simp] theorem amalgamGrade_inl (i : Fin Sa.card) :
    (amalgamCellScheme h).grade (.inl i) = Sa.toCellScheme.grade i := rfl

/-- The grade of a cell of `Sb` outside the common face is its grade. -/
@[simp] theorem amalgamGrade_inr (j : Fin Sb.card) (hj : j ∉ Set.range (overlap h)) :
    (amalgamCellScheme h).grade (.inr j hj) = Sb.toCellScheme.grade j := rfl

/-- The scope of a cell of `Sb` in the amalgam. -/
theorem amalgamScope_right (j : Fin Sb.card) :
    (amalgamCellScheme h).scope (Merge.rightFun _ _ j) =
      (Sb.toCellScheme.scope j).map (right m) := by
  by_cases hj : j ∈ Set.range (overlap h)
  · obtain ⟨t, rfl⟩ := hj
    rw [Merge.rightFun_eb, amalgamScope_inl, scope_overlap h t,
      map_left_eq_map_right]
    rw [subset_univ_map_iff, ← scope_overlap h t, ← mem_range_cellMap_face]
    exact ⟨t, rfl⟩
  · rw [Merge.rightFun_of_notMem _ _ hj, amalgamScope_inr]

/-- The grade of a cell of `Sb` in the amalgam. -/
theorem amalgamGrade_right (j : Fin Sb.card) :
    (amalgamCellScheme h).grade (Merge.rightFun _ _ j) = Sb.toCellScheme.grade j := by
  by_cases hj : j ∈ Set.range (overlap h)
  · obtain ⟨t, rfl⟩ := hj
    rw [Merge.rightFun_eb, amalgamGrade_inl, grade_overlap h t]
  · rw [Merge.rightFun_of_notMem _ _ hj, amalgamGrade_inr]

/-- A cell of `Sb` outside the common face contains the last point of `Fin (m + 2)`. -/
theorem last_mem_amalgamScope_inr (j : Fin Sb.card) (hj : j ∉ Set.range (overlap h)) :
    Fin.last (m + 1) ∈ (amalgamCellScheme h).scope (.inr j hj) := by
  rw [amalgamScope_inr, ← extendByLast_last (face m)]
  exact mem_map_of_mem _ (not_not.mp ((mem_range_overlap h).not.mp hj))

/-- A cell whose scope lies in the first coatom is a cell of `Sa`. -/
theorem exists_eq_inl_of_scope_subset {x : AmalgamCell h}
    (hx : (amalgamCellScheme h).scope x ⊆ univ.map (left m)) : ∃ i, x = .inl i := by
  rcases x with i | ⟨j, hj⟩
  · exact ⟨i, rfl⟩
  · exact absurd (hx (last_mem_amalgamScope_inr h j hj)) last_notMem_univ_map_left

/-- A cell whose scope lies in the second coatom is a cell of `Sb`. -/
theorem mem_range_right_of_scope_subset {x : AmalgamCell h}
    (hx : (amalgamCellScheme h).scope x ⊆ univ.map (right m)) :
    x ∈ Set.range (Merge.rightFun _ (overlap h)) := by
  rcases x with i | ⟨j, hj⟩
  · have hi := map_left_subset_univ_map_right_iff.mp hx
    obtain ⟨t, rfl⟩ := mem_range_cellMap_face.mpr (subset_univ_map_iff.mp hi)
    exact ⟨overlap h t, Merge.rightFun_eb _ _ t⟩
  · exact ⟨j, Merge.rightFun_of_notMem _ _ hj⟩

/-- **The cells of `Sa` in the amalgam** form a lower embedding. -/
theorem isLowerEmbedding_left :
    Sa.toCellScheme.IsLowerEmbedding (amalgamCellScheme h) Merge.inl where
  injective := (Merge.left _ (overlap h)).injective
  grade_eq _ := rfl
  le_iff s t := by
    simp only [CellScheme.gradedIndex_le_iff, CellScheme.gradedIndex_fst,
      CellScheme.gradedIndex_snd, amalgamScope_inl, amalgamGrade_inl, map_subset_map]
  mem_range t d hd := by
    obtain ⟨i, rfl⟩ := exists_eq_inl_of_scope_subset h
      (hd.1.trans (map_subset_map.mpr (subset_univ _)))
    exact ⟨i, rfl⟩

/-- **The cells of `Sb` in the amalgam** form a lower embedding. -/
theorem isLowerEmbedding_right :
    Sb.toCellScheme.IsLowerEmbedding (amalgamCellScheme h) (Merge.rightFun _ (overlap h)) where
  injective := (Merge.right _ (overlap h)).injective
  grade_eq j := amalgamGrade_right h j
  le_iff s t := by
    simp only [CellScheme.gradedIndex_le_iff, CellScheme.gradedIndex_fst,
      CellScheme.gradedIndex_snd, amalgamScope_right, amalgamGrade_right, map_subset_map]
  mem_range t d hd := by
    refine mem_range_right_of_scope_subset h (hd.1.trans ?_)
    rw [CellScheme.gradedIndex_fst, amalgamScope_right]
    exact map_subset_map.mpr (subset_univ _)

/-- The cells of the amalgam below a pair on the first coatom are the cells of `Sa` below its
preimage. -/
theorem image_left_below (X : Finset (Fin (m + 1)) × ℕ) :
    Merge.inl '' Sa.toCellScheme.below X =
      (amalgamCellScheme h).below (Prod.map (Finset.map (left m)) id X) := by
  ext d
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨map_subset_map.mpr hi.1, hi.2⟩
  · intro hd
    obtain ⟨i, rfl⟩ := exists_eq_inl_of_scope_subset h
      (hd.1.trans (map_subset_map.mpr (subset_univ _)))
    exact ⟨i, ⟨map_subset_map.mp hd.1, hd.2⟩, rfl⟩

/-- The cells of the amalgam below a pair on the second coatom are the cells of `Sb` below its
preimage. -/
theorem image_right_below (X : Finset (Fin (m + 1)) × ℕ) :
    Merge.rightFun _ (overlap h) '' Sb.toCellScheme.below X =
      (amalgamCellScheme h).below (Prod.map (Finset.map (right m)) id X) := by
  ext d
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff, amalgamScope_right,
      amalgamGrade_right]
    exact ⟨map_subset_map.mpr hj.1, hj.2⟩
  · intro hd
    obtain ⟨j, rfl⟩ := mem_range_right_of_scope_subset h
      (hd.1.trans (map_subset_map.mpr (subset_univ _)))
    rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff, amalgamScope_right,
      amalgamGrade_right] at hd
    exact ⟨j, ⟨map_subset_map.mp hd.1, hd.2⟩, rfl⟩

/-- The cells below a cell of `Sb` outside the common face. -/
theorem image_right_below_inr (j : Fin Sb.card) (hj : j ∉ Set.range (overlap h)) :
    Merge.rightFun _ (overlap h) '' Sb.toCellScheme.below (Sb.toCellScheme.gradedIndex j) =
      (amalgamCellScheme h).below ((amalgamCellScheme h).gradedIndex (.inr j hj)) :=
  image_right_below h _

/-- The **rows of the amalgam**: the rows of the given cells. -/
noncomputable def amalgamRows : (amalgamCellScheme h).Rows.{u} where
  row
    | .inl i => Sa.rows.row i ∘ ((isLowerEmbedding_left h).belowEquiv
        ((isLowerEmbedding_left h).image_below_gradedIndex i)).symm
    | .inr j hj => Sb.rows.row j ∘ ((isLowerEmbedding_right h).belowEquiv
        (image_right_below_inr h j hj)).symm

/-- The row of a cell of `Sa` in the amalgam is its row in `Sa`, read through the cells of `Sa`
below it. -/
theorem amalgamRows_row_inl (i : Fin Sa.card) :
    (amalgamRows h).row (.inl i) = Sa.rows.row i ∘ ((isLowerEmbedding_left h).belowEquiv
      ((isLowerEmbedding_left h).image_below_gradedIndex i)).symm :=
  rfl

/-- The row of a cell of `Sb` outside the common face in the amalgam is its row in `Sb`, read
through the cells of `Sb` below it. -/
theorem amalgamRows_row_inr (j : Fin Sb.card) (hj : j ∉ Set.range (overlap h)) :
    (amalgamRows h).row (.inr j hj) = Sb.rows.row j ∘ ((isLowerEmbedding_right h).belowEquiv
      (image_right_below_inr h j hj)).symm :=
  rfl

/-- The row of a cell of `Sa` at a cell of `Sa` is its row in `Sa`. -/
theorem amalgamRows_inl_inl (i i' : Fin Sa.card)
    (q : (Merge.inl i' : AmalgamCell h) ∈
      (amalgamCellScheme h).below ((amalgamCellScheme h).gradedIndex (.inl i))) :
    (amalgamRows h).row (.inl i) ⟨.inl i', q⟩ =
      Sa.rows.row i ⟨i', ((isLowerEmbedding_left h).le_iff i' i).mp q⟩ := by
  rw [amalgamRows_row_inl, Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext rfl

/-- The row of a cell of `Sb` outside the common face at a cell of `Sb` is its row in `Sb`. -/
theorem amalgamRows_inr_right (j : Fin Sb.card) (hj : j ∉ Set.range (overlap h))
    (t : Sb.toCellScheme.below (Sb.toCellScheme.gradedIndex j))
    (q : Merge.rightFun _ (overlap h) t.1 ∈
      (amalgamCellScheme h).below ((amalgamCellScheme h).gradedIndex (.inr j hj))) :
    (amalgamRows h).row (.inr j hj) ⟨Merge.rightFun _ (overlap h) t.1, q⟩ = Sb.rows.row j t := by
  rw [amalgamRows_row_inr, Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext rfl

/-- Corresponding cells of the common face have the same graded index. -/
theorem gradedIndex_overlap (t : Fin (Sa.comap (face m)).card) :
    Sa.toCellScheme.gradedIndex (Sa.cellMap (face m) t) =
      Sb.toCellScheme.gradedIndex (overlap h t) :=
  congrArg₂ Prod.mk (scope_overlap h t) (grade_overlap h t)

/-- The rows of the amalgam pull back to the rows of `Sa`. -/
theorem comap_amalgamRows_left :
    (amalgamRows h).comap (isLowerEmbedding_left h) = Sa.rows := by
  ext s t
  exact amalgamRows_inl_inl h s t.1 _

/-- The rows of the amalgam pull back to the rows of `Sb`. -/
theorem comap_amalgamRows_right :
    (amalgamRows h).comap (isLowerEmbedding_right h) = Sb.rows := by
  ext s t
  rw [CellScheme.Rows.comap_row]
  by_cases hs : s ∈ Set.range (overlap h)
  · obtain ⟨τ, rfl⟩ := hs
    -- The cell `t` lies on the common face as well.
    obtain ⟨τ', hτ'⟩ : t.1 ∈ Set.range (overlap h) :=
      (mem_range_overlap h).mpr fun hl ↦ (mem_range_overlap h).mp ⟨τ, rfl⟩ (t.2.1 hl)
    have hle : Sa.toCellScheme.gradedIndex (Sa.cellMap (face m) τ') ≤
        Sa.toCellScheme.gradedIndex (Sa.cellMap (face m) τ) := by
      rw [gradedIndex_overlap h, gradedIndex_overlap h, hτ']
      exact t.2
    have hl : Merge.rightFun _ (overlap h) t.1 =
        (.inl (Sa.cellMap (face m) τ') : AmalgamCell h) := by
      rw [← hτ', Merge.rightFun_eb]
    rw [CellScheme.Rows.row_congr (amalgamRows h) (Merge.rightFun_eb _ _ τ)
      (t' := ⟨(.inl (Sa.cellMap (face m) τ') : AmalgamCell h),
        (CellScheme.mem_below _).mpr (((isLowerEmbedding_left h).le_iff _ _).mpr hle)⟩) hl,
      amalgamRows_inl_inl, row_overlap h τ τ' _ (by rw [hτ']; exact t.2)]
    exact CellScheme.Rows.row_congr _ rfl hτ'
  · rw [CellScheme.Rows.row_congr (amalgamRows h) (Merge.rightFun_of_notMem _ _ hs)
      (t' := ⟨Merge.rightFun _ _ t.1, by
        rw [← Merge.rightFun_of_notMem _ _ hs]
        exact ((isLowerEmbedding_right h).le_iff _ _).mpr t.2⟩) rfl]
    exact amalgamRows_inr_right h s hs t _

/-! ### The laws of the amalgam -/

include h in
/-- A face of the amalgam inside the first coatom is a face of `Sa`, moved. -/
theorem exists_face_left {C : Finset (Fin (m + 2))} (hC : C ∈ amalgamFaces Sa Sb)
    (hCa : C ⊆ univ.map (left m)) : ∃ C' ∈ Sa.toCellScheme.faces, C'.map (left m) = C := by
  rcases mem_amalgamFaces.mp hC with rfl | hC | ⟨C', hC', rfl⟩
  · exact absurd (hCa (mem_univ _)) last_notMem_univ_map_left
  · exact hC
  · have hsub := map_right_subset_univ_map_left_iff.mp hCa
    exact ⟨C', (mem_faces_iff_of_subset h hsub).mpr hC', map_left_eq_map_right hsub⟩

include h in
/-- A face of the amalgam inside the second coatom is a face of `Sb`, moved. -/
theorem exists_face_right {C : Finset (Fin (m + 2))} (hC : C ∈ amalgamFaces Sa Sb)
    (hCb : C ⊆ univ.map (right m)) : ∃ C' ∈ Sb.toCellScheme.faces, C'.map (right m) = C := by
  rcases mem_amalgamFaces.mp hC with rfl | ⟨C', hC', rfl⟩ | hC
  · refine absurd (hCb (mem_univ (Fin.castSucc (Fin.last m)))) ?_
    rw [univ_map_right]
    exact notMem_erase _ _
  · have hsub := map_left_subset_univ_map_right_iff.mp hCb
    exact ⟨C', (mem_faces_iff_of_subset h hsub).mp hC', (map_left_eq_map_right hsub).symm⟩
  · exact hC

/-- Every face of the amalgam other than the ground set lies in one of the two coatoms. -/
theorem subset_or_subset_of_mem_amalgamFaces {C : Finset (Fin (m + 2))}
    (hC : C ∈ amalgamFaces Sa Sb) (hne : C ≠ univ) :
    C ⊆ univ.map (left m) ∨ C ⊆ univ.map (right m) := by
  rcases mem_amalgamFaces.mp hC with rfl | ⟨C', -, rfl⟩ | ⟨C', -, rfl⟩
  · exact absurd rfl hne
  · exact Or.inl (map_subset_map.mpr (subset_univ _))
  · exact Or.inr (map_subset_map.mpr (subset_univ _))

/-- No cell of the amalgam has the full scope. -/
theorem amalgamCellScheme_scope_ne_univ (x : AmalgamCell h) :
    (amalgamCellScheme h).scope x ≠ univ := by
  rcases x with i | ⟨j, hj⟩
  · intro he
    have := mem_univ (Fin.last (m + 1))
    rw [← he, amalgamScope_inl] at this
    exact last_notMem_univ_map_left (map_subset_map.mpr (subset_univ _) this)
  · intro he
    have := mem_univ (Fin.castSucc (Fin.last m))
    rw [← he, amalgamScope_inr] at this
    have h' := map_subset_map.mpr (subset_univ (Sb.toCellScheme.scope j)) this
    rw [univ_map_right] at h'
    exact notMem_erase _ _ h'

/-- The faces of `Sa`, moved to the first coatom, form a plan on it. -/
theorem isPlan_map_left (hSa : Sa.IsWellFormed) :
    Geometry.IsPlan (univ.erase (Fin.last (m + 1)))
      (Sa.toCellScheme.faces.map (mapEmbedding (left m)).toEmbedding) := by
  have hP := hSa.isWellFormed.isPlan
  rw [hSa.ground_eq] at hP
  rw [← univ_map_left]
  exact hP.map (left m)

/-- The faces of `Sb`, moved to the second coatom, form a plan on it. -/
theorem isPlan_map_right (hSb : Sb.IsWellFormed) :
    Geometry.IsPlan (univ.erase (Fin.castSucc (Fin.last m)))
      (Sb.toCellScheme.faces.map (mapEmbedding (right m)).toEmbedding) := by
  have hP := hSb.isWellFormed.isPlan
  rw [hSb.ground_eq] at hP
  rw [← univ_map_right]
  exact hP.map (right m)

include h in
/-- Below the common face, the faces of `Sa` moved to the first coatom and the faces of `Sb`
moved to the second coatom are the same. -/
theorem mem_map_left_iff_mem_map_right {C : Finset (Fin (m + 2))}
    (hC : C ⊆ (univ.erase (Fin.last (m + 1))).erase (Fin.castSucc (Fin.last m))) :
    C ∈ Sa.toCellScheme.faces.map (mapEmbedding (left m)).toEmbedding ↔
      C ∈ Sb.toCellScheme.faces.map (mapEmbedding (right m)).toEmbedding := by
  rw [← map_univ_map_face, subset_map_iff] at hC
  obtain ⟨C', hC', rfl⟩ := hC
  have h1 : C'.map (left m) ∈ Sa.toCellScheme.faces.map (mapEmbedding (left m)).toEmbedding ↔
      C' ∈ Sa.toCellScheme.faces :=
    mem_map' (mapEmbedding (left m)).toEmbedding
  have h2 : C'.map (left m) ∈ Sb.toCellScheme.faces.map (mapEmbedding (right m)).toEmbedding ↔
      C' ∈ Sb.toCellScheme.faces := by
    rw [map_left_eq_map_right hC']
    exact mem_map' (mapEmbedding (right m)).toEmbedding
  rw [h1, h2]
  exact mem_faces_iff_of_subset h hC'

include h in
/-- **The faces of the amalgam form a plan**: the glued plan of the recursive step at the last
point and the point `m`, from the plans of `Sa` and `Sb` moved to the two coatoms. -/
theorem isPlan_amalgamFaces (hSa : Sa.IsWellFormed) (hSb : Sb.IsWellFormed)
    (hf : univ.map (face m) ∈ Sa.toCellScheme.faces) :
    Geometry.IsPlan univ (amalgamFaces Sa Sb) := by
  refine Geometry.IsPlan.step (mem_univ _) (mem_univ _) (Fin.castSucc_lt_last _).ne'
    (isPlan_map_left hSa) (isPlan_map_right hSb) ?_ fun C hC ↦ mem_map_left_iff_mem_map_right h hC
  rw [← map_univ_map_face]
  exact mem_map_of_mem _ hf

include h in
/-- A set of points of the first coatom is a face of the amalgam exactly when it is a face of `Sa`,
moved: the glued plan restricts to the plan of `Sa` on the first coatom. -/
theorem map_left_mem_amalgamFaces_iff (hSa : Sa.IsWellFormed) (hSb : Sb.IsWellFormed)
    {C : Finset (Fin (m + 1))} : C.map (left m) ∈ amalgamFaces Sa Sb ↔ C ∈ Sa.toCellScheme.faces :=
  (Geometry.IsPlan.mem_step_left (mem_univ _) (isPlan_map_left hSa) (isPlan_map_right hSb)
    (fun _ ↦ mem_map_left_iff_mem_map_right h)
    (univ_map_left (m := m) ▸ map_subset_map.mpr (subset_univ C))).trans
    (mem_map' (mapEmbedding (left m)).toEmbedding)

include h in
/-- A set of points of the second coatom is a face of the amalgam exactly when it is a face of
`Sb`, moved: the glued plan restricts to the plan of `Sb` on the second coatom. -/
theorem map_right_mem_amalgamFaces_iff (hSa : Sa.IsWellFormed) {C : Finset (Fin (m + 1))} :
    C.map (right m) ∈ amalgamFaces Sa Sb ↔ C ∈ Sb.toCellScheme.faces :=
  (Geometry.IsPlan.mem_step_right (mem_univ _) (isPlan_map_left hSa)
    (fun _ ↦ mem_map_left_iff_mem_map_right h)
    (univ_map_right (m := m) ▸ map_subset_map.mpr (subset_univ C))).trans
    (mem_map' (mapEmbedding (right m)).toEmbedding)

/-- **The amalgam is well formed**: its faces form the glued plan of the recursive step at the
last point and the point `m`, and every cell has a graded face as graded index. -/
theorem isWellFormed_amalgamCellScheme (hSa : Sa.IsWellFormed) (hSb : Sb.IsWellFormed)
    (hf : univ.map (face m) ∈ Sa.toCellScheme.faces) : (amalgamCellScheme h).IsWellFormed where
  finite := inferInstance
  isPlan := isPlan_amalgamFaces h hSa hSb hf
  gradedIndex_mem x := by
    rcases x with i | ⟨j, hj⟩
    · refine ⟨mem_insert_of_mem (mem_union_left _ ?_), hSa.isWellFormed.grade_pos i, ?_⟩
      · exact mem_map_of_mem _ (hSa.isWellFormed.scope_mem i)
      · rw [CellScheme.gradedIndex_snd, CellScheme.gradedIndex_fst, amalgamGrade_inl,
          amalgamScope_inl, card_map]
        exact hSa.isWellFormed.grade_le_card i
    · refine ⟨mem_insert_of_mem (mem_union_right _ ?_), hSb.isWellFormed.grade_pos j, ?_⟩
      · exact mem_map_of_mem _ (hSb.isWellFormed.scope_mem j)
      · rw [CellScheme.gradedIndex_snd, CellScheme.gradedIndex_fst, amalgamGrade_inr,
          amalgamScope_inr, card_map]
        exact hSb.isWellFormed.grade_le_card j

/-- The rows of the amalgam are coded when those of `Sa` and `Sb` are. -/
theorem isCoded_amalgamRows (hSa : Sa.IsCoded) (hSb : Sb.IsCoded) (s : AmalgamCell h)
    (t : (amalgamCellScheme h).below ((amalgamCellScheme h).gradedIndex s)) :
    (amalgamRows h).row s t < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) := by
  rcases s with i | ⟨j, hj⟩
  · exact hSa i _
  · exact hSb j _

/-- **The rows of the amalgam are consistent** when those of `Sa` and `Sb` are. -/
theorem isConsistent_amalgamRows (hSa : Sa.rows.IsConsistent) (hSb : Sb.rows.IsConsistent) :
    (amalgamRows h).IsConsistent := by
  rintro (i | ⟨j, hj⟩)
  · refine (CellScheme.Rows.isLawfulBelow_comap_iff (isLowerEmbedding_left h)
      ((isLowerEmbedding_left h).image_below_gradedIndex i)).mp ?_
    rw [comap_amalgamRows_left]
    convert hSa i using 1
    funext t
    rw [Function.comp_apply, amalgamRows_row_inl, Function.comp_apply, Equiv.symm_apply_apply]
  · refine (CellScheme.Rows.isLawfulBelow_comap_iff (isLowerEmbedding_right h)
      (image_right_below_inr h j hj)).mp ?_
    rw [comap_amalgamRows_right]
    convert hSb j using 1
    funext t
    rw [Function.comp_apply, amalgamRows_row_inr, Function.comp_apply, Equiv.symm_apply_apply]

/-- The rows of the amalgam lift capped between graded faces inside the first coatom when those of
`Sa` are bountiful. -/
theorem cappedLift_left (hSa : Sa.rows.IsBountiful) {X Y : Finset (Fin (m + 1)) × ℕ}
    (hX : X ∈ Sa.toCellScheme.gradedFaces) (hY : Y ∈ Sa.toCellScheme.gradedFaces) (hXY : X ≤ Y) :
    (amalgamRows h).CappedLift (X := Prod.map (Finset.map (left m)) id X)
      (Y := Prod.map (Finset.map (left m)) id Y) ⟨map_subset_map.mpr hXY.1, hXY.2⟩ := by
  refine CellScheme.Rows.CappedLift.of_comap (isLowerEmbedding_left h) (image_left_below h X)
    (image_left_below h Y) le_rfl (h' := hXY) ?_
  rw [comap_amalgamRows_left]
  exact hSa hX hY hXY

/-- The rows of the amalgam lift capped between graded faces inside the second coatom when those
of `Sb` are bountiful. -/
theorem cappedLift_right (hSb : Sb.rows.IsBountiful) {X Y : Finset (Fin (m + 1)) × ℕ}
    (hX : X ∈ Sb.toCellScheme.gradedFaces) (hY : Y ∈ Sb.toCellScheme.gradedFaces) (hXY : X ≤ Y) :
    (amalgamRows h).CappedLift (X := Prod.map (Finset.map (right m)) id X)
      (Y := Prod.map (Finset.map (right m)) id Y) ⟨map_subset_map.mpr hXY.1, hXY.2⟩ := by
  refine CellScheme.Rows.CappedLift.of_comap (isLowerEmbedding_right h) (image_right_below h X)
    (image_right_below h Y) le_rfl (h' := hXY) ?_
  rw [comap_amalgamRows_right]
  exact hSb hX hY hXY

/-- **The rows of the amalgam are bountiful** when those of `Sa` and `Sb` are
[Kni26, Lemma 4.3.2]: below the proper faces the lifts are those of `Sa` and `Sb`, and the lifts
to the full face are boundary lifts, since no cell has the full scope. -/
theorem isBountiful_amalgamRows (hSa : Sa.IsWellFormed) (hSb : Sb.IsWellFormed)
    (hf : univ.map (face m) ∈ Sa.toCellScheme.faces) (hSaB : Sa.rows.IsBountiful)
    (hSbB : Sb.rows.IsBountiful) : (amalgamRows h).IsBountiful := by
  have hD := isWellFormed_amalgamCellScheme h hSa hSb hf
  have hua : univ.map (left m) ∈ amalgamFaces Sa Sb :=
    mem_insert_of_mem (mem_union_left _ (mem_map_of_mem _ hSa.univ_mem_faces))
  have hub : univ.map (right m) ∈ amalgamFaces Sa Sb :=
    mem_insert_of_mem (mem_union_right _ (mem_map_of_mem _ hSb.univ_mem_faces))
  refine CellScheme.Rows.isBountiful_of_coatoms_of_scope_ne (A := univ)
    (a := Fin.last (m + 1)) (b := Fin.castSucc (Fin.last m)) hD (mem_univ _) (mem_univ _)
    (fun B hB hne ↦ ?_) (univ_map_left ▸ hua) (univ_map_right ▸ hub) ?_ ?_
    (amalgamCellScheme_scope_ne_univ h)
  · rw [← univ_map_left, ← univ_map_right]
    exact subset_or_subset_of_mem_amalgamFaces hB hne
  · rw [← map_univ_map_face]
    exact mem_insert_of_mem (mem_union_left _ (mem_map_of_mem _ hf))
  · intro X Y hX hY hXY hYne
    rcases subset_or_subset_of_mem_amalgamFaces hY.1 hYne with hYa | hYb
    · obtain ⟨Y', hY', hYe⟩ := exists_face_left h hY.1 hYa
      obtain ⟨X', hX', hXe⟩ := exists_face_left h hX.1 (hXY.1.trans hYa)
      obtain ⟨X1, X2⟩ := X
      obtain ⟨Y1, Y2⟩ := Y
      simp only at hYe hXe hXY hX hY
      subst hYe hXe
      have hXY' : (X', X2) ≤ (Y', Y2) := ⟨map_subset_map.mp hXY.1, hXY.2⟩
      exact cappedLift_left h hSaB ⟨hX', hX.2.1, by simpa using hX.2.2⟩
        ⟨hY', hY.2.1, by simpa using hY.2.2⟩ hXY'
    · obtain ⟨Y', hY', hYe⟩ := exists_face_right h hY.1 hYb
      obtain ⟨X', hX', hXe⟩ := exists_face_right h hX.1 (hXY.1.trans hYb)
      obtain ⟨X1, X2⟩ := X
      obtain ⟨Y1, Y2⟩ := Y
      simp only at hYe hXe hXY hX hY
      subst hYe hXe
      have hXY' : (X', X2) ≤ (Y', Y2) := ⟨map_subset_map.mp hXY.1, hXY.2⟩
      exact cappedLift_right h hSbB ⟨hX', hX.2.1, by simpa using hX.2.2⟩
        ⟨hY', hY.2.1, by simpa using hY.2.2⟩ hXY'

/-- **Completeness away from the full face**: when `Sa` and `Sb` are complete, every graded face
of the amalgam whose face is not the ground set is the graded index of a cell. -/
theorem exists_gradedIndex_eq_amalgamCellScheme (hSaC : Sa.toCellScheme.IsComplete)
    (hSbC : Sb.toCellScheme.IsComplete) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ (amalgamCellScheme h).gradedFaces) (hne : X.1 ≠ univ) :
    ∃ d, (amalgamCellScheme h).gradedIndex d = X := by
  obtain ⟨X1, X2⟩ := X
  rcases subset_or_subset_of_mem_amalgamFaces hX.1 hne with hXa | hXb
  · obtain ⟨X', hX', rfl⟩ := exists_face_left h hX.1 hXa
    obtain ⟨i, hi⟩ := hSaC (X', X2) ⟨hX', hX.2.1, by simpa using hX.2.2⟩
    have hs : Sa.toCellScheme.scope i = X' := congrArg Prod.fst hi
    have hg : Sa.toCellScheme.grade i = X2 := congrArg Prod.snd hi
    refine ⟨.inl i, Prod.ext ?_ hg⟩
    rw [CellScheme.gradedIndex_fst, amalgamScope_inl, hs]
  · obtain ⟨X', hX', rfl⟩ := exists_face_right h hX.1 hXb
    obtain ⟨j, hj⟩ := hSbC (X', X2) ⟨hX', hX.2.1, by simpa using hX.2.2⟩
    have hs : Sb.toCellScheme.scope j = X' := congrArg Prod.fst hj
    have hg : Sb.toCellScheme.grade j = X2 := congrArg Prod.snd hj
    refine ⟨Merge.rightFun _ _ j, Prod.ext ?_ ?_⟩
    · rw [CellScheme.gradedIndex_fst, amalgamScope_right, hs]
    · rw [CellScheme.gradedIndex_snd, amalgamGrade_right, hg]

end Amalgam

end Coatom

end VaughtConjecture

end

-- VaughtConjecture.Extension.Coding
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CoatomScheme
-- import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Coding of rows, and its preservation by appended cells

Roadmap, Library conventions (legality imposes coding as the range normalization only) and
Layer 3, 3.1, row 6 (the completion of the coatom amalgam by cells of full scope: its coding);
semantic contract, item 3.

The rows of a legal scheme are **coded** (`Scheme.IsCoded`): every row value lies below `ω ^ 2`,
that is, it is bottom or an ordinal `ω · i + j` (`Label.lt_omega0_sq_iff`).  The bound `j ≤ k + 1`
at a row of grade `k`, the offset bound of [Kni26, Lemma 2.5.13], is not correct as stated and is
not part of legality.  This file proves the coding facts that the completion of the amalgam
needs, under the range normalization alone: no input is assumed to satisfy the offset bound.

**Coding of labels.**

* `Label.IsStronglyCoded k x`: `x` is bottom or `ω · i + j` with `j ≤ k + 1`, the range of a row
  of grade `k` in [Kni26, Lemma 2.5.13].  On ordinals, `IsStronglyCoded k o ↔ o < ω ^ 2 ∧
  o % ω ≤ k + 1` (`Label.isStronglyCoded_coe`): strong coding bounds the finite part from above,
  where self-visibility (`Label.isSelfVisible_coe`) bounds it from below.  A label lies below
  `ω ^ 2` exactly when it is strongly coded at some grade
  (`Label.lt_omega0_sq_iff_exists_isStronglyCoded`), so the range normalization is strong coding
  with no bound on the offset in terms of the grade.
* The **coded alphabet** `Label.codedAlphabet i j`, the finite set of `⊥` and the ordinals
  `ω · a + b` with `a ≤ i` and `b ≤ j`: `⊥` together with the ordinals of the blocks
  `[ω · a, ω · a + ω)`, `a ≤ i`, whose finite part is at most `j`.  The labels below `ω ^ 2`
  form an infinite set (`Label.infinite_setOf_lt_omega0_sq`), so a finite catalogue needs a finite
  alphabet; the labels strongly coded at `k` and below `ω · (i + 1)` lie in one
  (`Label.finite_setOf_isStronglyCoded_lt`).

**Coding of rows.**  For rows `R` of a cell scheme (`CellScheme.Rows.IsCoded`, of which
`Scheme.IsCoded` is the instance for the rows of a scheme, `Scheme.isCoded_iff`) and a lower
embedding `φ` of a cell scheme with rows `Q` whose rows pull back to `Q`, the cells outside the
range of `φ` being the new cells:

* (a) the amalgam of two coded schemes is coded: `Coatom.isCoded_amalgam`, in
  `VaughtConjecture.Extension.CoatomAmalgam`;
* (b) coding is **preserved by appending cells**: `R` is coded when `Q` is and every new row takes
  values below `ω ^ 2` (`CellScheme.Rows.isCoded_of_isLowerEmbedding`, and
  `Scheme.isCoded_of_isLowerEmbedding` for schemes), for instance values in a coded alphabet
  (`Label.lt_omega0_sq_of_mem_codedAlphabet`);
* (c) **a bottom row**: a new cell whose row is constantly bottom is strongly coded
  (`CellScheme.Rows.isStronglyCodedAt_of_forall_eq_bot`), so appending it preserves coding;
* (d) **strong coding of the new rows** is a sufficient condition for (b): a cell is strongly
  coded (`CellScheme.Rows.IsStronglyCodedAt`) when its row is strongly coded at its grade, and if
  every new cell is, then `R` is coded when `Q` is
  (`CellScheme.Rows.isCoded_of_isLowerEmbedding_of_isStronglyCodedAt`, and
  `Scheme.isCoded_of_isLowerEmbedding_of_isStronglyCodedAt`).  Strongly coded rows are coded
  (`CellScheme.Rows.IsStronglyCoded.isCoded`), and strong coding pulls back along lower
  embeddings (`CellScheme.Rows.IsStronglyCoded.comap`);
* (e) **finiteness**: over a finite type of cells, the labellings with values in finite sets of
  labels form a finite set, `Set.Finite.pi'`, and a catalogue is finite as a subset of such a set
  (`Set.Finite.subset`); lawfulness plays no role.  The finite sets of labels are given by
  `Label.finite_setOf_isStronglyCoded_lt`.

**Orderliness from consistency.**  Orderliness of rows is not a law of its own: consistent rows
are orderly (`CellScheme.Rows.IsConsistent.isOrderly`), and a labelling lawful below a pair is
orderly by the `orderly` clause of lawfulness (`CellScheme.Rows.isLawfulBelow_iff`).  Consistency
is preserved by appending cells (`CellScheme.Rows.isConsistent_of_isLowerEmbedding`): the
inherited cells keep their laws, and the new rows need theirs.  The orderliness of the extended
rows is then `(isConsistent_of_isLowerEmbedding …).isOrderly`, derived and not assumed.

**Universes.**  Every statement is universe polymorphic: labels are `Label.{u}`, rows
`CellScheme.Rows.{u}`, and schemes `Scheme.{u}`, for an arbitrary universe `u`.

## The coding of the completion

The completion of the amalgam considered here (roadmap, Layer 3, 3.1, row 6) is built grade by
grade over the boundary, in one fixed order of its cells, and ends in a single apex cell; it is
not the completion of [Kni26, Definition 4.3.14].

*Proved here.*  The lemmas (b)–(d) assume of their inputs no coding beyond the range
normalization `Scheme.IsCoded`, and of the new rows only values below `ω ^ 2`; strong coding of
the new rows is sufficient, not necessary.  `VaughtConjecture.Extension.CodingExamples` exhibits
legal schemes with the row values `3` and `ω + 5` at a cell of grade `1`, which are therefore not
strongly coded, and to which these lemmas apply.

*Hypotheses on the completion, not proved here.*  The coding of the completion follows from
(a)–(d) and the coding of its inputs when its rows have the following forms.  The inherited rows
are the rows of the inputs, so (b) applies with the `IsCoded` of the inputs, and the amalgam of
the two inputs is coded by (a).  The apex of the completion carries a row that is not bottom, a
coded copy of the labels; its coding is treated with the apex.  Every other new row, of grade `k`,
takes its values in a coded alphabet fixed by `k` (the ordinals `ω · b + k`, the normal forms of
lawful labellings, and their visibility replacements at grades `≤ k`), so it is coded, indeed
strongly coded (d), whatever the coding of the inputs.  The catalogue is finite when its vectors
take their values in a coded alphabet (e).

*In the construction (not proved here):* consistency, capped lifting, lawful sections, normal
forms, and decoding involve no coding of the inputs.  The coding of an input row, and not its
offset bound, enters once: a new row that extends an input row by one entry puts that entry in a
block `[ω · n, ω · n + ω)` above every value of the input row, and such a block with `n` finite,
which keeps the new entry below `ω ^ 2`, exists because the values of the input row lie below
`ω ^ 2`, which `IsCoded` gives.

## Placement

The label statements belong in `VaughtConjecture.Label.Basic`; `CellScheme.Rows.IsCoded`, its
strong form, and the lemmas on their preservation in `VaughtConjecture.Scheme.Row`; and
`Scheme.isCoded_iff` with the lemmas for schemes in `VaughtConjecture.Stage.Scheme`.  They are
stated here so that those files are unchanged.  The module plan of the library is in
`roadmap/IMPLEMENTATION.md`.

## References

The coding of rows is the range normalization of [Kni26, Lemma 2.5.13], whose offset bound is not
used; the amalgam is [Kni26, Definition 4.3.1]; consistency is [Kni26, Definition 2.5.12].
-/

universe u

open Ordinal

namespace VaughtConjecture

open Finset

namespace Label

variable {k : ℕ} {x : Label.{u}}

/-! ### Labels below `ω ^ 2` -/

/-- The labels below `ω ^ 2` are bottom and the ordinals `ω · i + j`: the range normalization of
[Kni26, Lemma 2.5.13], without its offset bound. -/
theorem lt_omega0_sq_iff :
    x < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) ↔
      x = ⊥ ∨ ∃ i j : ℕ, x = ((ω * i + j : Ordinal.{u}) : Label.{u}) := by
  induction x using recBotCoeTop with
  | bot => simp
  | coe o =>
    simp only [WithBot.coe_lt_coe, WithTop.coe_lt_coe, WithBot.coe_ne_bot, false_or,
      WithBot.coe_inj, WithTop.coe_inj, pow_two, lt_mul_iff, lt_omega0]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩
      exact ⟨i, j, h⟩
    · rintro ⟨i, j, h⟩
      exact ⟨i, ⟨i, rfl⟩, j, ⟨j, rfl⟩, h⟩
  | top =>
    simp only [not_top_lt, false_iff, not_or]
    exact ⟨WithBot.coe_ne_bot, fun ⟨_, _, h⟩ ↦ WithTop.top_ne_coe (WithBot.coe_injective h)⟩

/-- **Left addition by `ω · N`**: `⊥` and `⊤` are fixed, and an ordinal `x` goes to
`ω · N + x`. For a coded ordinal `x = ω · i + j` with `i, j : ℕ`, this is `ω · (N + i) + j`,
the same finite part in the block `N` places higher; no such description is asserted for an
arbitrary ordinal. -/
noncomputable def blockShift (N : ℕ) : Label.{u} → Label.{u} :=
  WithBot.map (WithTop.map fun o ↦ ω * (N : Ordinal.{u}) + o)

/-- The block shift fixes `⊥`. -/
@[simp] theorem blockShift_bot (N : ℕ) : blockShift N (⊥ : Label.{u}) = ⊥ := rfl

/-- The block shift of an ordinal. -/
theorem blockShift_coe (N : ℕ) (o : Ordinal.{u}) :
    blockShift N (o : Label.{u}) = ((ω * (N : Ordinal.{u}) + o : Ordinal.{u}) : Label.{u}) := rfl

/-- **A shifted label other than `⊥` is at least `ω · N`.** -/
theorem le_blockShift {N : ℕ} {x : Label.{u}} (hx : x ≠ ⊥) :
    ((ω * (N : Ordinal.{u}) : Ordinal.{u}) : Label.{u}) ≤ blockShift N x := by
  induction x using recBotCoeTop with
  | bot => exact absurd rfl hx
  | coe o =>
    rw [blockShift_coe]
    exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr le_self_add)
  | top => exact le_top

/-- **The block shift keeps coded labels coded**: below `ω ^ 2`. -/
theorem blockShift_lt_omega0_sq {N : ℕ} {x : Label.{u}}
    (hx : x < ((ω ^ 2 : Ordinal.{u}) : Label.{u})) :
    blockShift N x < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) := by
  rcases lt_omega0_sq_iff.mp hx with rfl | ⟨i, j, rfl⟩
  · exact hx
  · rw [blockShift_coe]
    refine lt_omega0_sq_iff.mpr (.inr ⟨N + i, j, ?_⟩)
    rw [← add_assoc, ← mul_add, Nat.cast_add]

/-- A coded label lies below `ω · N` for every large `N`. -/
theorem eventually_lt_omega0_mul {x : Label.{u}} (hx : x < ((ω ^ 2 : Ordinal.{u}) : Label.{u})) :
    ∀ᶠ N : ℕ in Filter.atTop, x < ((ω * (N : Ordinal.{u}) : Ordinal.{u}) : Label.{u}) := by
  rcases lt_omega0_sq_iff.mp hx with rfl | ⟨i, j, rfl⟩
  · exact Filter.Eventually.of_forall fun _ ↦ WithBot.bot_lt_coe _
  · refine Filter.eventually_atTop.mpr ⟨i + 1, fun N hN ↦ ?_⟩
    refine WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ?_)
    calc ω * (i : Ordinal.{u}) + j < ω * i + ω :=
        (add_lt_add_iff_left _).mpr (natCast_lt_omega0 j)
      _ = ω * ((i + 1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_succ, mul_add_one]
      _ ≤ ω * N := by gcongr

/-- The labels below `ω ^ 2` form an infinite set: they contain all natural numbers.  A finite
catalogue therefore needs a finite alphabet, not merely the range normalization. -/
theorem infinite_setOf_lt_omega0_sq :
    {x : Label.{u} | x < ((ω ^ 2 : Ordinal.{u}) : Label.{u})}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n : Ordinal.{u}) : Label.{u}))
    (fun a b h ↦ ?_) fun n ↦ ?_
  · exact Nat.cast_injective (R := Ordinal.{u}) (WithTop.coe_injective (WithBot.coe_injective h))
  · refine lt_omega0_sq_iff.mpr (.inr ⟨0, n, ?_⟩)
    simp

/-! ### Strong coding -/

/-- A label is **strongly coded** at grade `k`: it is bottom or an ordinal `ω · i + j` with
`j ≤ k + 1`.  This is the range of a row of grade `k` displayed in [Kni26, Lemma 2.5.13]; it is
not part of legality, and a construction that needs it imposes it on the rows it builds. -/
def IsStronglyCoded (k : ℕ) (x : Label.{u}) : Prop :=
  x = ⊥ ∨ ∃ i j : ℕ, j ≤ k + 1 ∧ x = ((ω * i + j : Ordinal.{u}) : Label.{u})

/-- Bottom is strongly coded at every grade. -/
@[simp] theorem isStronglyCoded_bot (k : ℕ) : IsStronglyCoded k (⊥ : Label.{u}) := .inl rfl

/-- The formal top is not strongly coded. -/
@[simp] theorem not_isStronglyCoded_top (k : ℕ) : ¬ IsStronglyCoded k (⊤ : Label.{u}) := by
  rintro (h | ⟨_, _, _, h⟩)
  · exact WithBot.coe_ne_bot h
  · exact WithTop.top_ne_coe (WithBot.coe_injective h)

/-- An ordinal is strongly coded at grade `k` exactly when it lies below `ω ^ 2` and its finite
part is at most `k + 1`.  Strong coding bounds the finite part from above, where self-visibility
at `k` bounds it from below (`Label.isSelfVisible_coe`: `k ≤ o % ω`). -/
@[simp] theorem isStronglyCoded_coe {o : Ordinal.{u}} :
    IsStronglyCoded k (o : Label.{u}) ↔ o < ω ^ 2 ∧ o % ω ≤ k + 1 := by
  simp only [IsStronglyCoded, WithBot.coe_ne_bot, false_or, WithBot.coe_inj, WithTop.coe_inj]
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    refine ⟨WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp
      (lt_omega0_sq_iff.mpr (.inr ⟨i, j, rfl⟩))), ?_⟩
    simp only [mul_add_mod_self, natCast_mod_omega0]
    exact_mod_cast hj
  · rintro ⟨ho, hj⟩
    obtain h | ⟨i, j, h⟩ := lt_omega0_sq_iff.mp (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ho))
    · exact absurd h WithBot.coe_ne_bot
    · have h : o = ω * i + j := WithTop.coe_injective (WithBot.coe_injective h)
      subst h
      simp only [mul_add_mod_self, natCast_mod_omega0] at hj
      exact ⟨i, j, by exact_mod_cast hj, rfl⟩

/-- `ω · i + j` is strongly coded at grade `k` exactly when `j ≤ k + 1`. -/
theorem isStronglyCoded_coe_omega0_mul_add (k i j : ℕ) :
    IsStronglyCoded k ((ω * i + j : Ordinal.{u}) : Label.{u}) ↔ j ≤ k + 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ .inr ⟨i, j, h, rfl⟩⟩
  have h := (isStronglyCoded_coe.mp h).2
  simp only [mul_add_mod_self, natCast_mod_omega0] at h
  exact_mod_cast h

/-- A natural number `n` is strongly coded at grade `k` exactly when `n ≤ k + 1`. -/
@[simp] theorem isStronglyCoded_natCast (k n : ℕ) :
    IsStronglyCoded k (n : Label.{u}) ↔ n ≤ k + 1 := by
  have h : (n : Label.{u}) = ((ω * (0 : ℕ) + n : Ordinal.{u}) : Label.{u}) := by
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rfl
  rw [h, isStronglyCoded_coe_omega0_mul_add]

/-- A numeral `n` is strongly coded at grade `k` exactly when `n ≤ k + 1`. -/
@[simp] theorem isStronglyCoded_ofNat (k n : ℕ) [n.AtLeastTwo] :
    IsStronglyCoded k (ofNat(n) : Label.{u}) ↔ ofNat(n) ≤ k + 1 :=
  isStronglyCoded_natCast k n

/-- Ordinal zero is strongly coded at every grade. -/
@[simp] theorem isStronglyCoded_zero (k : ℕ) : IsStronglyCoded k (0 : Label.{u}) := by
  simpa using (isStronglyCoded_natCast k 0 : IsStronglyCoded k ((0 : ℕ) : Label.{u}) ↔ _)

/-- The ordinal `1` is strongly coded at every grade. -/
@[simp] theorem isStronglyCoded_one (k : ℕ) : IsStronglyCoded k (1 : Label.{u}) := by
  simpa using (isStronglyCoded_natCast k 1 : IsStronglyCoded k ((1 : ℕ) : Label.{u}) ↔ _)

/-- A strongly coded label lies below `ω ^ 2`. -/
theorem IsStronglyCoded.lt_omega0_sq (h : IsStronglyCoded k x) :
    x < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) := by
  rcases h with h | ⟨i, j, -, h⟩
  · exact lt_omega0_sq_iff.mpr (.inl h)
  · exact lt_omega0_sq_iff.mpr (.inr ⟨i, j, h⟩)

/-- A label lies below `ω ^ 2` exactly when it is strongly coded at some grade: the range
normalization is strong coding with no bound on the offset in terms of the grade. -/
theorem lt_omega0_sq_iff_exists_isStronglyCoded :
    x < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) ↔ ∃ k, IsStronglyCoded k x := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.lt_omega0_sq⟩
  rcases lt_omega0_sq_iff.mp h with h | ⟨i, j, h⟩
  · exact ⟨0, .inl h⟩
  · exact ⟨j, .inr ⟨i, j, by omega, h⟩⟩

/-! ### The coded alphabet -/

/-- The **coded alphabet** with block bound `i` and offset bound `j`: bottom together with the
ordinals `ω · a + b` for `a ≤ i` and `b ≤ j`, that is, `⊥` together with the ordinals of the
blocks `[ω · a, ω · a + ω)`, `a ≤ i`, whose finite part is at most `j`.  It is a finite set of
labels below `ω ^ 2`, in which a finite catalogue takes its values; taking values in a coded
alphabet fixed by the grade is the form required of the new rows of the completion (module
docstring). -/
noncomputable def codedAlphabet (i j : ℕ) : Finset Label.{u} :=
  insert ⊥ ((range (i + 1) ×ˢ range (j + 1)).image
    fun ab ↦ ((ω * ab.1 + ab.2 : Ordinal.{u}) : Label.{u}))

/-- Membership in the coded alphabet. -/
theorem mem_codedAlphabet {i j : ℕ} :
    x ∈ codedAlphabet i j ↔
      x = ⊥ ∨ ∃ a ≤ i, ∃ b ≤ j, x = ((ω * a + b : Ordinal.{u}) : Label.{u}) := by
  simp only [codedAlphabet, mem_insert, mem_image, mem_product, mem_range, Prod.exists,
    Nat.lt_succ_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

/-- Every label of the coded alphabet lies below `ω ^ 2`: appending cells whose rows take values
in a coded alphabet preserves coding (`CellScheme.Rows.isCoded_of_isLowerEmbedding`). -/
theorem lt_omega0_sq_of_mem_codedAlphabet {i j : ℕ} (h : x ∈ codedAlphabet i j) :
    x < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) := by
  rcases mem_codedAlphabet.mp h with h | ⟨a, -, b, -, h⟩
  · exact lt_omega0_sq_iff.mpr (.inl h)
  · exact lt_omega0_sq_iff.mpr (.inr ⟨a, b, h⟩)

/-- A label strongly coded at `k` and below `ω · (i + 1)` lies in the coded alphabet with block
bound `i` and offset bound `k + 1`. -/
theorem mem_codedAlphabet_of_isStronglyCoded_of_lt {i : ℕ} (h : IsStronglyCoded k x)
    (hlt : x < ((ω * (i + 1) : Ordinal.{u}) : Label.{u})) : x ∈ codedAlphabet i (k + 1) := by
  rcases h with h | ⟨a, b, hb, rfl⟩
  · exact mem_codedAlphabet.mpr (.inl h)
  · refine mem_codedAlphabet.mpr (.inr ⟨a, ?_, b, hb, rfl⟩)
    have hlt : (ω * a : Ordinal.{u}) < ω * (i + 1) :=
      le_self_add.trans_lt (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hlt))
    have ha : (a : Ordinal.{u}) < i + 1 := (mul_lt_mul_iff_right₀ omega0_pos).mp hlt
    exact Nat.lt_succ_iff.mp (by exact_mod_cast ha)

/-- **Finitely many strongly coded labels lie below `ω · (i + 1)`**: they lie in the coded
alphabet with block bound `i` and offset bound `k + 1`.  The labels below `ω · (i + 1)` alone
do not form a finite set.  This gives the finiteness of a catalogue whose vectors take values
strongly coded at their grade and below `ω · (i + 1)`. -/
theorem finite_setOf_isStronglyCoded_lt (k i : ℕ) :
    {x : Label.{u} | IsStronglyCoded k x ∧ x < ((ω * (i + 1) : Ordinal.{u}) : Label.{u})}.Finite :=
  (codedAlphabet i (k + 1)).finite_toSet.subset fun _ hx ↦
    mem_codedAlphabet_of_isStronglyCoded_of_lt hx.1 hx.2

end Label

/-! ### Coded rows -/

namespace CellScheme.Rows

variable {ι κ α β : Type*} {D : CellScheme ι α} {E : CellScheme κ β} {φ : κ → ι}

/-- Rows are **coded**: every row value lies below `ω ^ 2`, that is, is bottom or an ordinal
`ω · i + j` [Kni26, Lemma 2.5.13, range normalization]. -/
def IsCoded (R : D.Rows.{u}) : Prop :=
  ∀ s t, R.row s t < ((ω ^ 2 : Ordinal.{u}) : Label.{u})

/-- The row of a cell `s` is **strongly coded**: its values are strongly coded at the grade of
`s` (finite part at most the grade plus one). -/
def IsStronglyCodedAt (R : D.Rows.{u}) (s : ι) : Prop :=
  ∀ t, Label.IsStronglyCoded (D.grade s) (R.row s t)

/-- Rows are **strongly coded**: the row of every cell is strongly coded at its grade. -/
def IsStronglyCoded (R : D.Rows.{u}) : Prop := ∀ s, R.IsStronglyCodedAt s

variable {R : D.Rows.{u}} {Q : E.Rows.{u}}

/-- The values of a strongly coded row lie below `ω ^ 2`. -/
theorem IsStronglyCodedAt.lt_omega0_sq {s : ι} (h : R.IsStronglyCodedAt s)
    (t : D.below (D.gradedIndex s)) : R.row s t < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) :=
  (h t).lt_omega0_sq

/-- Strongly coded rows are coded. -/
theorem IsStronglyCoded.isCoded (h : R.IsStronglyCoded) : R.IsCoded :=
  fun s t ↦ (h s).lt_omega0_sq t

/-- A row that is constantly bottom is strongly coded. -/
theorem isStronglyCodedAt_of_forall_eq_bot {s : ι} (h : ∀ t, R.row s t = ⊥) :
    R.IsStronglyCodedAt s :=
  fun t ↦ h t ▸ Label.isStronglyCoded_bot _

/-- Coded rows pull back to coded rows along a lower embedding. -/
theorem IsCoded.comap (h : R.IsCoded) (hφ : E.IsLowerEmbedding D φ) : (R.comap hφ).IsCoded :=
  fun _ _ ↦ h _ _

/-- Strongly coded rows pull back to strongly coded rows along a lower embedding, which preserves
grades. -/
theorem IsStronglyCoded.comap (h : R.IsStronglyCoded) (hφ : E.IsLowerEmbedding D φ) :
    (R.comap hφ).IsStronglyCoded :=
  fun s _ ↦ hφ.grade_eq s ▸ h (φ s) _

/-- The row of an inherited cell `φ s` is the row of `s`, when the rows pull back to `Q` along
the lower embedding `φ`: every cell `t` below `φ s` is the image `φ t'` of a cell `t'` below `s`,
and the row of `φ s` takes at `t` the value of the row of `s` at `t'`. -/
theorem exists_row_eq_of_isLowerEmbedding (hφ : E.IsLowerEmbedding D φ) (hRQ : R.comap hφ = Q)
    (s : κ) (t : D.below (D.gradedIndex (φ s))) :
    ∃ t' : E.below (E.gradedIndex s), φ t' = t ∧ R.row (φ s) t = Q.row s t' := by
  obtain ⟨t', ht'⟩ := hφ.mem_range s t.1 t.2
  refine ⟨⟨t', (hφ.le_iff t' s).mp (ht' ▸ t.2)⟩, ht', ?_⟩
  subst hRQ
  exact R.row_congr rfl ht'.symm

/-- **Coding is preserved by appending cells.**  Let `φ` be a lower embedding along which the rows
`R` pull back to coded rows `Q`.  If the row of every cell outside the range of `φ` (every new cell)
takes values below `ω ^ 2`, then `R` is coded. -/
theorem isCoded_of_isLowerEmbedding (hφ : E.IsLowerEmbedding D φ) (hRQ : R.comap hφ = Q)
    (hQ : Q.IsCoded)
    (hnew : ∀ s ∉ Set.range φ, ∀ t, R.row s t < ((ω ^ 2 : Ordinal.{u}) : Label.{u})) :
    R.IsCoded := by
  intro s t
  by_cases hs : s ∈ Set.range φ
  · obtain ⟨s, rfl⟩ := hs
    obtain ⟨t', -, ht'⟩ := exists_row_eq_of_isLowerEmbedding hφ hRQ s t
    exact ht' ▸ hQ s t'
  · exact hnew s hs t

/-- **Coding is preserved by appending strongly coded cells**: if the rows `R` pull back to coded
rows along `φ` and every new cell is strongly coded, then `R` is coded.  Only the new rows are
assumed to be strongly coded; the inherited rows need only be coded. -/
theorem isCoded_of_isLowerEmbedding_of_isStronglyCodedAt (hφ : E.IsLowerEmbedding D φ)
    (hRQ : R.comap hφ = Q) (hQ : Q.IsCoded) (hnew : ∀ s ∉ Set.range φ, R.IsStronglyCodedAt s) :
    R.IsCoded :=
  isCoded_of_isLowerEmbedding hφ hRQ hQ fun s hs ↦ (hnew s hs).lt_omega0_sq

/-! ### Consistency over appended cells -/

/-- **Consistency is preserved by appending cells**: if the rows `R` pull back to consistent rows
along the lower embedding `φ` and the row of every new cell is lawful below the graded index of its
cell, then `R` is consistent.  The extended rows are then orderly, by `IsConsistent.isOrderly`. -/
theorem isConsistent_of_isLowerEmbedding (hφ : E.IsLowerEmbedding D φ) (hRQ : R.comap hφ = Q)
    (hQ : Q.IsConsistent)
    (hnew : ∀ s ∉ Set.range φ, R.IsLawfulBelow (D.gradedIndex s) (R.row s)) :
    R.IsConsistent := by
  intro s
  by_cases hs : s ∈ Set.range φ
  · obtain ⟨s, rfl⟩ := hs
    refine (isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    subst hRQ
    convert hQ s using 1
    funext t
    exact R.row_congr rfl rfl
  · exact hnew s hs

end CellScheme.Rows

/-! ### Coded schemes -/

namespace Scheme

variable {n m : ℕ}

/-- A scheme is coded exactly when its rows are. -/
theorem isCoded_iff {S : Scheme.{u} n} : S.IsCoded ↔ S.rows.IsCoded := Iff.rfl

/-- **Coding of a scheme with appended cells.**  Let `φ` be a lower embedding of the cells of a
coded scheme `S` into those of `T` along which the rows of `T` pull back to those of `S`.  If the
row of every cell of `T` outside the range of `φ` takes values below `ω ^ 2`, then `T` is coded;
no strong coding of `S` is assumed. -/
theorem isCoded_of_isLowerEmbedding {S : Scheme.{u} m} {T : Scheme.{u} n}
    {φ : Fin S.card → Fin T.card} (hφ : S.toCellScheme.IsLowerEmbedding T.toCellScheme φ)
    (hrows : T.rows.comap hφ = S.rows) (hS : S.IsCoded)
    (hnew : ∀ s ∉ Set.range φ, ∀ t, T.rows.row s t < ((ω ^ 2 : Ordinal.{u}) : Label.{u})) :
    T.IsCoded :=
  CellScheme.Rows.isCoded_of_isLowerEmbedding hφ hrows hS hnew

/-- **Coding of a scheme with strongly coded appended cells**: as `isCoded_of_isLowerEmbedding`,
with every new cell strongly coded. -/
theorem isCoded_of_isLowerEmbedding_of_isStronglyCodedAt {S : Scheme.{u} m} {T : Scheme.{u} n}
    {φ : Fin S.card → Fin T.card} (hφ : S.toCellScheme.IsLowerEmbedding T.toCellScheme φ)
    (hrows : T.rows.comap hφ = S.rows) (hS : S.IsCoded)
    (hnew : ∀ s ∉ Set.range φ, T.rows.IsStronglyCodedAt s) : T.IsCoded :=
  isCoded_of_isLowerEmbedding hφ hrows hS fun s hs ↦ (hnew s hs).lt_omega0_sq

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Extension.CodedSection
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Finset.Sort
-- import Mathlib.Order.Interval.Finset.Fin
-- import VaughtConjecture.Scheme.Row

/-!
# Coded copies of lawful sections

Roadmap, Layer 3 (the coatom extension construction: the row of the apex cell of its completion
must be coded); semantic contract, item 3 (rows are coded labellings).

The rows of a scheme are coded (`Scheme.IsCoded`: every row value lies below `ω ^ 2`), while the
labels of a stage type are arbitrary labels at its stage.  A cell above every other cell whose
label is the formal top (the apex of `VaughtConjecture.Extension.Apex`) needs, as its row, a
coded lawful labelling of the other cells that transforms back to their actual labels.  This file
constructs it: the coded copy of the labels.

**The block coding.**  Fix a finite set `V` of labels and a threshold `K`.  The *value blocks*
(`Label.valueBlocks V`) are the quotients `o / ω` of the ordinals `o` in `V` (a block
`[ω * b, ω * b + ω)` is indexed by `b`), and the *code blocks* (`Label.codeBlocks V`) are the value
blocks with their successors.  The block coding `Label.blockEncode V K` sends an ordinal
`o = ω * b + n` (`n < ω`) to `ω * r + n` if `b` is a value block and to `ω * r + K` otherwise, where
`r` is the number of code blocks at most `b` (`Label.codeRank`); it fixes `⊥` and sends the formal
top to `ω * (N + 1) + K`, `N` the number of code blocks.  Every code lies below `ω ^ 2`
(`Label.blockEncode_lt`).  The block decoding `Label.blockDecode V` sends `ω * (i + 1) + n` to
`ω * e + n` for the `i`-th code block `e`, the codes of rank `0` to `⊥`, and larger codes to the
formal top.  Both depend on `V` (and the coding on `K`); they are not a coding of all labels at
once.

* The coding is monotone (`Label.monotone_blockEncode`), and strictly increasing at the labels of
  `V` (`Label.blockEncode_lt_blockEncode`), since a value block is followed by its successor among
  the code blocks; it commutes with visibility replacement at every threshold `k ≤ K`
  (`Label.blockEncode_visibilityReplace`), since a block that is not a value block is sent to a
  code whose finite part is `K`, and so it keeps self-visibility at those thresholds.
* The decoding recovers every label of `V` and the formal top (`Label.blockDecode_blockEncode`,
  `Label.blockDecode_blockEncode_top`), and with the constant suppressor `⊤` it is a transformation
  witness (`Label.isWitness_blockDecode`): it relabels blocks and fixes finite parts.
* **Witness transfer** (`Label.IsWitness.blockEncode`): a witness `(g, σ)` whose suppressor takes
  its values at grades `≤ K` in `V` gives the witness `(blockEncode ∘ g, blockEncode ∘ σ)`, the
  coded suppressor replaced by bottom above `K` (the shifter is coded at every label).  The guard of
  the coded shifter implies the guard of `σ`, because the coding is strictly increasing at the
  values of `g`.

**Coded copies** (`CellScheme.Rows.IsLawful.exists_blockEncode`).  The *coded copy* of a labelling
`w` relative to a finite set `V` containing its labels is `blockEncode V K ∘ w`: every value lies
below `ω ^ 2`, and the block decoding recovers `w` from it.  For a lawful section `w` of rows over
finitely many cells of grade at most `K`, some finite `V` containing every label of `w` makes the
coded copy `blockEncode V K ∘ w` lawful: take for `V` the labels of `w` and the values of one
locality witness for each cell, and transfer the witnesses.  Nothing about the rows is assumed.

## Placement

The block coding belongs in a `Label/Coding.lean` beside `VaughtConjecture.Label.Transform`, and
`CellScheme.Rows.IsLawful.exists_blockEncode` in `VaughtConjecture.Scheme.Row`, after the lawful
sections.  They are stated here so that those folders are unchanged.

## References

Rows are coded as in the range normalization of [Kni26, Lemma 2.5.13]; transformation witnesses
are [Kni26, Definition 2.3.9], and visibility replacement is [Kni26, Definition 2.2.3].
-/

universe u

namespace VaughtConjecture.Label

open Finset Ordinal

/-! ### Blocks of ordinals -/

section Blocks

variable {a b x y : Ordinal.{u}}

/-- The quotient by `ω` of `ω * a + x`, for `x < ω`. -/
private theorem omega0_mul_add_div (hx : x < ω) : (ω * a + x) / ω = a := by
  rw [Ordinal.mul_add_div _ omega0_ne_zero, Ordinal.div_eq_zero_of_lt hx, add_zero]

/-- The finite part of `ω * a + x`, for `x < ω`. -/
private theorem omega0_mul_add_mod (hx : x < ω) : (ω * a + x) % ω = x := by
  rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hx]

/-- An ordinal in a lower block lies below every ordinal in a higher block. -/
private theorem omega0_mul_add_lt (hx : x < ω) (h : a < b) (y : Ordinal.{u}) :
    ω * a + x < ω * b + y := by
  calc ω * a + x < ω * a + ω := add_lt_add_right hx _
    _ = ω * Order.succ a := (Ordinal.mul_succ _ _).symm
    _ ≤ ω * b := by gcongr; exact Order.succ_le_of_lt h
    _ ≤ ω * b + y := le_self_add

/-- Visibility replacement of `ω * a + x`, for `x < ω`, replaces `x`. -/
private theorem visibilityReplace_omega0_mul_add (hx : x < ω) (k i : ℕ) :
    Ordinal.visibilityReplace k i (ω * a + x) = ω * a + if x < k then (i : Ordinal) else x := by
  rw [Ordinal.visibilityReplace, omega0_mul_add_div hx, omega0_mul_add_mod hx]

/-- In one block, ordinals compare as their finite parts. -/
private theorem mod_le_mod_of_div_eq (h : x ≤ y) (he : x / ω = y / ω) : x % ω ≤ y % ω := by
  have := Ordinal.div_add_mod x ω ▸ Ordinal.div_add_mod y ω ▸ h
  rwa [he, add_le_add_iff_left] at this

/-- In one block, ordinals compare strictly as their finite parts. -/
private theorem mod_lt_mod_of_div_eq (h : x < y) (he : x / ω = y / ω) : x % ω < y % ω := by
  have := Ordinal.div_add_mod x ω ▸ Ordinal.div_add_mod y ω ▸ h
  rwa [he, add_lt_add_iff_left] at this

/-- `ω * n + x` lies below `ω ^ 2` for a natural number `n` and `x < ω`. -/
private theorem omega0_mul_natCast_add_lt (n : ℕ) (hx : x < ω) :
    ω * (n : Ordinal.{u}) + x < ω ^ 2 := by
  have h : ω * (n : Ordinal.{u}) + x < ω * ((n + 1 : ℕ) : Ordinal.{u}) + 0 :=
    omega0_mul_add_lt hx (by exact_mod_cast Nat.lt_succ_self n) 0
  calc ω * (n : Ordinal.{u}) + x < ω * ((n + 1 : ℕ) : Ordinal.{u}) := by rwa [add_zero] at h
    _ ≤ ω * ω := by gcongr; exact (natCast_lt_omega0 _).le
    _ = ω ^ 2 := (sq _).symm

end Blocks

/-! ### The block coding -/

variable (V : Finset Label.{u}) (K : ℕ)

/-- The *value blocks* of a finite set of labels: the quotients by `ω` of its ordinals. -/
noncomputable def valueBlocks : Finset Ordinal.{u} :=
  (V.preimage (fun o : Ordinal.{u} ↦ (o : Label.{u}))
    (WithBot.coe_injective.comp WithTop.coe_injective).injOn).image (· / ω)

/-- The *code blocks*: the value blocks and their successors. -/
noncomputable def codeBlocks : Finset Ordinal.{u} :=
  valueBlocks V ∪ (valueBlocks V).image Order.succ

/-- The *code rank* of a block: the number of code blocks at most it. -/
noncomputable def codeRank (b : Ordinal.{u}) : ℕ := #{e ∈ codeBlocks V | e ≤ b}

/-- The code blocks in increasing order. -/
noncomputable def codeBlockEmb : Fin #(codeBlocks V) ↪o Ordinal.{u} :=
  (codeBlocks V).orderEmbOfFin rfl

open Classical in
/-- The coding of an ordinal: `ω * r + n` for `o = ω * b + n` in a value block `b` of code rank
`r`, and `ω * r + K` if `b` is not a value block. -/
noncomputable def blockEncodeOrd (o : Ordinal.{u}) : Ordinal.{u} :=
  ω * (codeRank V (o / ω) : Ordinal.{u}) + if o / ω ∈ valueBlocks V then o % ω else (K : Ordinal)

/-- The code of the formal top: `ω * (N + 1) + K`, for `N` code blocks. -/
noncomputable def blockTopCode : Ordinal.{u} := ω * ((#(codeBlocks V) + 1 : ℕ) : Ordinal.{u}) + K

/-- The **block coding** of labels: bottom is fixed, an ordinal is sent to `blockEncodeOrd V K`, and
the formal top to `blockTopCode V K`. -/
noncomputable def blockEncode : Label.{u} → Label.{u} :=
  recBotCoeTop ⊥ (fun o ↦ (blockEncodeOrd V K o : Label.{u})) (blockTopCode V K : Label.{u})

open Classical in
/-- The decoding of an ordinal code: `ω * (i + 1) + n` is read as `ω * e + n` for the `i`-th code
block `e`; codes of rank `0` are read as `⊥`, and larger codes as the formal top. -/
noncomputable def blockDecodeOrd (z : Ordinal.{u}) : Label.{u} :=
  if h : ∃ i : Fin #(codeBlocks V), z / ω = ((i + 1 : ℕ) : Ordinal.{u}) then
    ((ω * codeBlockEmb V h.choose + z % ω : Ordinal.{u}) : Label.{u})
  else if z / ω = 0 then ⊥ else ⊤

/-- The **block decoding** of labels: bottom and the formal top are fixed, and an ordinal code is
read by `blockDecodeOrd V`. -/
noncomputable def blockDecode : Label.{u} → Label.{u} :=
  recBotCoeTop ⊥ (blockDecodeOrd V) ⊤

variable {V K}

/-- The coding fixes bottom. -/
@[simp] theorem blockEncode_bot : blockEncode V K ⊥ = ⊥ := rfl

/-- The coding of an ordinal. -/
@[simp] theorem blockEncode_coe (o : Ordinal.{u}) :
    blockEncode V K o = (blockEncodeOrd V K o : Label.{u}) := rfl

/-- The coding of the formal top. -/
@[simp] theorem blockEncode_top : blockEncode V K ⊤ = (blockTopCode V K : Label.{u}) := rfl

/-- The decoding fixes bottom. -/
@[simp] theorem blockDecode_bot : blockDecode V ⊥ = ⊥ := rfl

/-- The decoding of an ordinal code. -/
@[simp] theorem blockDecode_coe (z : Ordinal.{u}) : blockDecode V z = blockDecodeOrd V z := rfl

/-- The decoding fixes the formal top. -/
@[simp] theorem blockDecode_top : blockDecode V ⊤ = ⊤ := rfl

/-! #### Code blocks and ranks -/

/-- A value block is a code block. -/
theorem mem_codeBlocks_of_mem_valueBlocks {b : Ordinal.{u}} (hb : b ∈ valueBlocks V) :
    b ∈ codeBlocks V :=
  mem_union_left _ hb

/-- The successor of a value block is a code block. -/
theorem succ_mem_codeBlocks {b : Ordinal.{u}} (hb : b ∈ valueBlocks V) :
    Order.succ b ∈ codeBlocks V :=
  mem_union_right _ (mem_image_of_mem _ hb)

/-- The block of an ordinal of `V` is a value block. -/
theorem div_mem_valueBlocks {o : Ordinal.{u}} (ho : (o : Label.{u}) ∈ V) :
    o / ω ∈ valueBlocks V :=
  mem_image_of_mem _ (mem_preimage.mpr ho)

/-- The code rank increases with the block. -/
theorem codeRank_mono : Monotone (codeRank V) := fun _ _ h ↦
  card_le_card (monotone_filter_right _ fun _ _ h' ↦ h'.trans h)

/-- The code rank strictly increases past a code block. -/
theorem codeRank_lt_codeRank {b b' e : Ordinal.{u}} (he : e ∈ codeBlocks V) (hbe : b < e)
    (heb : e ≤ b') : codeRank V b < codeRank V b' := by
  refine card_lt_card ⟨monotone_filter_right _ fun _ _ h' ↦ h'.trans (hbe.le.trans heb),
    fun h ↦ ?_⟩
  exact hbe.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨he, heb⟩))).2

/-- The code rank strictly increases past a value block. -/
theorem codeRank_lt_of_mem_valueBlocks {b b' : Ordinal.{u}} (hb : b ∈ valueBlocks V)
    (h : b < b') : codeRank V b < codeRank V b' :=
  codeRank_lt_codeRank (succ_mem_codeBlocks hb) (Order.lt_succ_of_not_isMax (not_isMax b))
    (Order.succ_le_of_lt h)

/-- The code rank is at most the number of code blocks. -/
theorem codeRank_le (b : Ordinal.{u}) : codeRank V b ≤ #(codeBlocks V) :=
  card_filter_le _ _

/-- The code rank of the `i`-th code block is `i + 1`. -/
theorem codeRank_codeBlockEmb (i : Fin #(codeBlocks V)) :
    codeRank V (codeBlockEmb V i) = i + 1 := by
  have : ({e ∈ codeBlocks V | e ≤ codeBlockEmb V i} : Finset Ordinal.{u}) =
      (Iic i).map (codeBlockEmb V).toEmbedding := by
    ext e
    simp only [mem_filter, mem_map, mem_Iic, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨he, hle⟩
      have : e ∈ Set.range (codeBlockEmb V) := by
        rw [codeBlockEmb, range_orderEmbOfFin]
        exact he
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, (codeBlockEmb V).le_iff_le.mp hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ j, (codeBlockEmb V).le_iff_le.mpr hj⟩
  rw [codeRank, this, card_map, Fin.card_Iic]

/-- Every code block is the `i`-th code block for some `i`. -/
theorem exists_codeBlockEmb_eq {e : Ordinal.{u}} (he : e ∈ codeBlocks V) :
    ∃ i, codeBlockEmb V i = e := by
  have : e ∈ Set.range (codeBlockEmb V) := by
    rw [codeBlockEmb, range_orderEmbOfFin]
    exact he
  exact this

/-! #### Properties of the coding -/

/-- The finite part used by the coding is finite. -/
private theorem blockEncodeOrd_mod_lt (o : Ordinal.{u}) :
    (if o / ω ∈ valueBlocks V then o % ω else (K : Ordinal.{u})) < ω := by
  split_ifs
  · exact Ordinal.mod_lt _ omega0_ne_zero
  · exact natCast_lt_omega0 K

/-- A lower code rank gives a lower code. -/
private theorem blockEncodeOrd_lt_of_codeRank_lt {o o' : Ordinal.{u}}
    (h : codeRank V (o / ω) < codeRank V (o' / ω)) : blockEncodeOrd V K o < blockEncodeOrd V K o' :=
  omega0_mul_add_lt (blockEncodeOrd_mod_lt o) (by exact_mod_cast h) _

/-- The code of an ordinal lies below the code of the formal top. -/
private theorem blockEncodeOrd_lt_blockTopCode (o : Ordinal.{u}) :
    blockEncodeOrd V K o < blockTopCode V K :=
  omega0_mul_add_lt (blockEncodeOrd_mod_lt o)
    (by exact_mod_cast Nat.lt_succ_of_le (codeRank_le (o / ω))) _

/-- The coding of ordinals is monotone. -/
private theorem blockEncodeOrd_mono {o o' : Ordinal.{u}} (h : o ≤ o') :
    blockEncodeOrd V K o ≤ blockEncodeOrd V K o' := by
  have hb : o / ω ≤ o' / ω := Ordinal.div_le_left h ω
  rcases (codeRank_mono hb : codeRank V (o / ω) ≤ codeRank V (o' / ω)).lt_or_eq with hr | hr
  · exact (blockEncodeOrd_lt_of_codeRank_lt hr).le
  by_cases hB : o / ω ∈ valueBlocks V
  · -- The block of `o` is followed by its successor among the code blocks: same block.
    have he : o / ω = o' / ω := hb.eq_or_lt.resolve_right fun hlt ↦
      (codeRank_lt_of_mem_valueBlocks hB hlt).ne hr
    rw [blockEncodeOrd, blockEncodeOrd, ← he, hr, ite_eq_left hB, ite_eq_left hB]
    exact add_le_add_right (mod_le_mod_of_div_eq h he) _
  · -- The block of `o'` is not a value block either.
    have hB' : o' / ω ∉ valueBlocks V := fun hB' ↦ by
      rcases hb.eq_or_lt with he | hlt
      · exact hB (he ▸ hB')
      · exact (codeRank_lt_codeRank (mem_codeBlocks_of_mem_valueBlocks hB') hlt le_rfl).ne hr
    rw [blockEncodeOrd, blockEncodeOrd, hr, ite_eq_right hB, ite_eq_right hB']

/-- **The coding is monotone.** -/
theorem monotone_blockEncode : Monotone (blockEncode V K) := by
  intro x y h
  induction x using recBotCoeTop with
  | bot => exact bot_le
  | top => rw [top_le_iff.mp h]
  | coe o =>
    induction y using recBotCoeTop with
    | bot => exact absurd h (not_le.mpr (WithBot.bot_lt_coe _))
    | top =>
      exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (blockEncodeOrd_lt_blockTopCode o).le)
    | coe o' =>
      exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
        (blockEncodeOrd_mono (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp h))))

/-- The coding of a label is bottom only for bottom. -/
@[simp] theorem blockEncode_eq_bot_iff {x : Label.{u}} : blockEncode V K x = ⊥ ↔ x = ⊥ := by
  induction x using recBotCoeTop <;> simp

/-- **The coding is strictly increasing at the labels of `V`.** -/
theorem blockEncode_lt_blockEncode {z y : Label.{u}} (hz : z ∈ V) (h : z < y) :
    blockEncode V K z < blockEncode V K y := by
  induction z using recBotCoeTop with
  | bot =>
    refine bot_lt_iff_ne_bot.mpr fun he ↦ ?_
    exact h.ne' (blockEncode_eq_bot_iff.mp he)
  | top => exact absurd h (not_lt.mpr le_top)
  | coe o =>
    have hB := div_mem_valueBlocks hz
    induction y using recBotCoeTop with
    | bot => exact absurd h (not_lt.mpr bot_le)
    | top =>
      exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (blockEncodeOrd_lt_blockTopCode o))
    | coe o' =>
      have ho : o < o' := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h)
      refine WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ?_)
      rcases (Ordinal.div_le_left ho.le ω).eq_or_lt with he | hlt
      · rw [blockEncodeOrd, blockEncodeOrd, ← he, ite_eq_left hB, ite_eq_left hB]
        exact add_lt_add_right (mod_lt_mod_of_div_eq ho he) _
      · exact blockEncodeOrd_lt_of_codeRank_lt (codeRank_lt_of_mem_valueBlocks hB hlt)

/-- **The coding commutes with visibility replacement** at every threshold `k ≤ K`. -/
theorem blockEncode_visibilityReplace {k : ℕ} (hk : k ≤ K) (i : ℕ) (x : Label.{u}) :
    blockEncode V K (visibilityReplace k i x) = visibilityReplace k i (blockEncode V K x) := by
  have hK : ¬ (K : Ordinal.{u}) < k := by exact_mod_cast hk.not_gt
  induction x using recBotCoeTop with
  | bot => rfl
  | top =>
    simp only [visibilityReplace_top, blockEncode_top, visibilityReplace_coe, blockTopCode]
    rw [visibilityReplace_omega0_mul_add (natCast_lt_omega0 K), ite_eq_right hK]
  | coe o =>
    simp only [visibilityReplace_coe, blockEncode_coe, blockEncodeOrd,
      Ordinal.visibilityReplace_div]
    rw [visibilityReplace_omega0_mul_add (blockEncodeOrd_mod_lt o)]
    by_cases hB : o / ω ∈ valueBlocks V
    · rw [ite_eq_left hB, ite_eq_left hB, Ordinal.visibilityReplace_mod]
    · rw [ite_eq_right hB, ite_eq_right hB, ite_eq_right hK]

/-- The coding keeps self-visibility at every threshold `k ≤ K`. -/
theorem IsSelfVisible.blockEncode {k : ℕ} (hk : k ≤ K) {x : Label.{u}} (hx : IsSelfVisible k x) :
    IsSelfVisible k (blockEncode V K x) := by
  rw [IsSelfVisible, ← blockEncode_visibilityReplace hk, hx]

/-- The code of the formal top is self-visible at every threshold `k ≤ K`. -/
theorem isSelfVisible_blockEncode_top {k : ℕ} (hk : k ≤ K) : IsSelfVisible k (blockEncode V K ⊤) :=
  (isSelfVisible_top k).blockEncode hk

/-- **Every code lies below `ω ^ 2`.** -/
theorem blockEncode_lt (x : Label.{u}) :
    blockEncode V K x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) := by
  induction x using recBotCoeTop with
  | bot => exact WithBot.bot_lt_coe _
  | top => exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
      (omega0_mul_natCast_add_lt _ (natCast_lt_omega0 K)))
  | coe o => exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
      (omega0_mul_natCast_add_lt _ (blockEncodeOrd_mod_lt o)))

/-- Every code lies at most the code of the formal top. -/
theorem blockEncode_le_blockEncode_top (x : Label.{u}) : blockEncode V K x ≤ blockEncode V K ⊤ :=
  monotone_blockEncode le_top

/-! #### The decoding -/

/-- The decoding of a code of rank `i + 1`. -/
theorem blockDecodeOrd_of_eq {z : Ordinal.{u}} (i : Fin #(codeBlocks V))
    (h : z / ω = ((i + 1 : ℕ) : Ordinal.{u})) :
    blockDecodeOrd V z = ((ω * codeBlockEmb V i + z % ω : Ordinal.{u}) : Label.{u}) := by
  have hex : ∃ i : Fin #(codeBlocks V), z / ω = ((i + 1 : ℕ) : Ordinal.{u}) := ⟨i, h⟩
  have hi : hex.choose = i := Fin.ext (by
    have := hex.choose_spec.symm.trans h
    exact Nat.succ_injective (by exact_mod_cast this))
  rw [blockDecodeOrd, dite_eq_left hex, hi]

/-- The decoding of a code of rank `0`. -/
theorem blockDecodeOrd_of_eq_zero {z : Ordinal.{u}} (h : z / ω = 0) : blockDecodeOrd V z = ⊥ := by
  have hex : ¬ ∃ i : Fin #(codeBlocks V), z / ω = ((i + 1 : ℕ) : Ordinal.{u}) := by
    rintro ⟨i, hi⟩
    rw [h] at hi
    exact absurd (by exact_mod_cast hi.symm : (i : ℕ) + 1 = 0) (Nat.succ_ne_zero _)
  rw [blockDecodeOrd, dite_eq_right hex, ite_eq_left h]

/-- The decoding of a code of rank above the number of code blocks. -/
theorem blockDecodeOrd_of_lt {z : Ordinal.{u}} (h : ((#(codeBlocks V) : ℕ) : Ordinal.{u}) < z / ω) :
    blockDecodeOrd V z = ⊤ := by
  have hex : ¬ ∃ i : Fin #(codeBlocks V), z / ω = ((i + 1 : ℕ) : Ordinal.{u}) := by
    rintro ⟨i, hi⟩
    rw [hi] at h
    exact absurd (by exact_mod_cast h : #(codeBlocks V) < i + 1) (not_lt.mpr i.isLt)
  rw [blockDecodeOrd, dite_eq_right hex, ite_eq_right (fun h0 ↦ by simp [h0] at h)]

/-- The three kinds of codes: rank `0`, rank `i + 1` for a code block, and rank above the number
of code blocks. -/
private theorem codeRank_trichotomy (c : Ordinal.{u}) :
    c = 0 ∨ (∃ i : Fin #(codeBlocks V), c = ((i + 1 : ℕ) : Ordinal.{u})) ∨
      ((#(codeBlocks V) : ℕ) : Ordinal.{u}) < c := by
  rcases lt_or_ge ((#(codeBlocks V) : ℕ) : Ordinal.{u}) c with h | h
  · exact Or.inr (Or.inr h)
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (h.trans_lt (natCast_lt_omega0 _))
  have hn : n ≤ #(codeBlocks V) := by exact_mod_cast h
  rcases n with _ | n
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl ⟨⟨n, hn⟩, rfl⟩)

/-- Visibility replacement fixes the decoding of a code, block by block. -/
private theorem blockDecodeOrd_visibilityReplace (k i : ℕ) (z : Ordinal.{u}) :
    blockDecodeOrd V (Ordinal.visibilityReplace k i z) =
      visibilityReplace k i (blockDecodeOrd V z) := by
  have hdiv := Ordinal.visibilityReplace_div k i z
  rcases codeRank_trichotomy (V := V) (z / ω) with h | ⟨j, h⟩ | h
  · rw [blockDecodeOrd_of_eq_zero h, blockDecodeOrd_of_eq_zero (hdiv.trans h),
      visibilityReplace_bot]
  · rw [blockDecodeOrd_of_eq j h, blockDecodeOrd_of_eq j (hdiv.trans h), visibilityReplace_coe,
      visibilityReplace_omega0_mul_add (Ordinal.mod_lt _ omega0_ne_zero),
      Ordinal.visibilityReplace_mod]
  · rw [blockDecodeOrd_of_lt h, blockDecodeOrd_of_lt (hdiv ▸ h), visibilityReplace_top]

/-- The decoding of ordinal codes is monotone. -/
private theorem blockDecodeOrd_mono {z z' : Ordinal.{u}} (hz : z ≤ z') :
    blockDecodeOrd V z ≤ blockDecodeOrd V z' := by
  have hc : z / ω ≤ z' / ω := Ordinal.div_le_left hz ω
  rcases codeRank_trichotomy (V := V) (z / ω) with h | ⟨j, h⟩ | h
  · rw [blockDecodeOrd_of_eq_zero h]
    exact bot_le
  · rcases codeRank_trichotomy (V := V) (z' / ω) with h' | ⟨j', h'⟩ | h'
    · rw [h, h'] at hc
      exact absurd (by exact_mod_cast hc : (j : ℕ) + 1 ≤ 0) (Nat.not_succ_le_zero _)
    · rw [blockDecodeOrd_of_eq j h, blockDecodeOrd_of_eq j' h']
      refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
      have hjj : (j : ℕ) ≤ j' := by
        rw [h, h'] at hc
        exact Nat.succ_le_succ_iff.mp (by exact_mod_cast hc)
      rcases hjj.eq_or_lt with he | hlt
      · obtain rfl : j = j' := Fin.ext he
        exact add_le_add_right (mod_le_mod_of_div_eq hz (h.trans h'.symm)) _
      · exact (omega0_mul_add_lt (Ordinal.mod_lt _ omega0_ne_zero)
          ((codeBlockEmb V).strictMono (Fin.mk_lt_mk.mpr hlt)) _).le
    · rw [blockDecodeOrd_of_lt h']
      exact le_top
  · rw [blockDecodeOrd_of_lt h, blockDecodeOrd_of_lt (h.trans_le hc)]

/-- **The decoding is a transformation witness** with the constant suppressor `⊤`: it fixes
bottom, is monotone, and commutes with every visibility replacement. -/
theorem isWitness_blockDecode : IsWitness (fun _ ↦ (⊤ : Label.{u})) (blockDecode V) where
  antitone := antitone_const
  isSelfVisible _ := isSelfVisible_top _
  map_bot := rfl
  monotone x y h := by
    induction x using recBotCoeTop with
    | bot => exact bot_le
    | top => rw [top_le_iff.mp h]
    | coe z =>
      induction y using recBotCoeTop with
      | bot => exact absurd h (not_le.mpr (WithBot.bot_lt_coe _))
      | top => exact le_top
      | coe z' => exact blockDecodeOrd_mono (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp h))
  visibilityReplace_comm x k _ i _ := by
    induction x using recBotCoeTop with
    | bot => rfl
    | top => rfl
    | coe z => exact blockDecodeOrd_visibilityReplace k i z

/-- The decoding recovers the formal top. -/
theorem blockDecode_blockEncode_top : blockDecode V (blockEncode V K ⊤) = ⊤ :=
  blockDecodeOrd_of_lt (by
    rw [blockTopCode, omega0_mul_add_div (natCast_lt_omega0 K)]
    exact_mod_cast Nat.lt_succ_self _)

/-- **The decoding recovers every label of `V`.** -/
theorem blockDecode_blockEncode {z : Label.{u}} (hz : z ∈ V) :
    blockDecode V (blockEncode V K z) = z := by
  induction z using recBotCoeTop with
  | bot => rfl
  | top => exact blockDecode_blockEncode_top
  | coe o =>
    have hB := div_mem_valueBlocks hz
    obtain ⟨i, hi⟩ := exists_codeBlockEmb_eq (mem_codeBlocks_of_mem_valueBlocks hB)
    have hr : blockEncodeOrd V K o / ω = ((i + 1 : ℕ) : Ordinal.{u}) := by
      rw [blockEncodeOrd, omega0_mul_add_div (blockEncodeOrd_mod_lt o), ← hi, codeRank_codeBlockEmb]
    rw [blockEncode_coe, blockDecode_coe, blockDecodeOrd_of_eq i hr, hi, blockEncodeOrd,
      ite_eq_left hB, omega0_mul_add_mod (Ordinal.mod_lt _ omega0_ne_zero), Ordinal.div_add_mod]

/-! #### Witness transfer -/

variable {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}

/-- **Witness transfer.**  If the suppressor `g` takes its values at the grades `≤ K` in `V`, then
coding the shifter, and coding the suppressor and replacing it by bottom above `K`, gives a
witness. -/
theorem IsWitness.blockEncode (hw : IsWitness g σ) (hV : ∀ n ≤ K, g n ∈ V) :
    IsWitness (fun n ↦ if n ≤ K then blockEncode V K (g n) else ⊥) (blockEncode V K ∘ σ) where
  antitone n n' h := by
    beta_reduce
    split_ifs with h' h''
    · exact monotone_blockEncode (hw.antitone h)
    · exact absurd (h.trans h') h''
    · exact bot_le
    · exact le_rfl
  isSelfVisible n := by
    split_ifs with hn
    · exact (hw.isSelfVisible n).blockEncode hn
    · exact isSelfVisible_bot n
  map_bot := by simp [hw.map_bot]
  monotone := monotone_blockEncode.comp hw.monotone
  visibilityReplace_comm x k hx i hi := by
    simp only [Function.comp_apply] at hx ⊢
    split_ifs at hx with hk
    · -- The guard of `σ` holds: the coding is strictly increasing at the value `g k ∈ V`.
      have hg : σ x ≤ g k :=
        not_lt.mp fun hlt ↦ (blockEncode_lt_blockEncode (hV k hk) hlt).not_ge hx
      rw [hw.visibilityReplace_comm x k hg i hi, blockEncode_visibilityReplace hk]
    · have hb : σ x = ⊥ := blockEncode_eq_bot_iff.mp (le_bot_iff.mp hx)
      rw [hw.visibilityReplace_comm x k (hb ▸ bot_le) i hi, hb, visibilityReplace_bot,
        blockEncode_bot, visibilityReplace_bot]

end VaughtConjecture.Label

/-! ### Coded copies of lawful sections -/

namespace VaughtConjecture.CellScheme.Rows

open Finset Label

variable {ι α : Type*} [Finite ι] {D : CellScheme ι α} {R : D.Rows.{u}} {w : ι → Label.{u}}

/-- **Coded copies of lawful sections.**  If `w` is a lawful section of rows over finitely many
cells of grade at most `K`, then for some finite set `V` of labels containing every label of `w`,
the coded copy `blockEncode V K ∘ w` is lawful: `V` holds the labels of `w` and the values at
grades `≤ K` of one locality witness for each cell, and the witnesses are transferred. -/
theorem IsLawful.exists_blockEncode (hw : R.IsLawful w) {K : ℕ} (hK : ∀ d, D.grade d ≤ K) :
    ∃ V : Finset Label.{u}, (∀ d, w d ∈ V) ∧ R.IsLawful (blockEncode V K ∘ w) := by
  classical
  have := Fintype.ofFinite ι
  choose g σ hg heq using hw.locality
  set V : Finset Label.{u} :=
    univ.image w ∪ (univ ×ˢ range (K + 1)).image fun p : ι × ℕ ↦ g p.1 p.2
  have hgV (s : ι) (n : ℕ) (hn : n ≤ K) : g s n ∈ V :=
    mem_union_right _ (mem_image.mpr
      ⟨(s, n), mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le hn)⟩, rfl⟩)
  refine ⟨V, fun d ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ d)), ?_, ?_, ?_⟩
  · exact fun d ↦ (hw.orderly d).blockEncode (hK d)
  · intro s
    refine ⟨_, _, (hg s).blockEncode (hgV s), fun d ↦ ?_⟩
    simp only [Function.comp_apply, ite_eq_left (hK d)]
    rw [← monotone_blockEncode.map_min, ← monotone_blockEncode.map_min]
    exact congrArg _ (heq s d)
  · intro s t hst hgr
    obtain ⟨u, hu, hle⟩ := hw.availability s t hst hgr
    exact ⟨u, hu, monotone_blockEncode hle⟩

end VaughtConjecture.CellScheme.Rows

end
