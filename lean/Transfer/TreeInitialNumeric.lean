/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeGeneric

/-!
# Numerical witnesses for the initial path

Transport the canonical numerical construction to the actual fibres
of the named tree. At each positive node all representatives occur,
including those outside the chosen core. Inactive nodes and the root
have empty fibres. The list assumptions refer only to the allowed
labels and to their finite principal spans.
-/

namespace Transfer
open Finset Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

namespace Predimension.Node

variable {A B : Type} {n : ℕ} (D : Node A n) (e : B ≃ A)

def pullAlong : Node B n where
  d X := D.d (X.map e.toEmbedding)
  symbols E := by
    obtain ⟨T,dt,S,hs,hS⟩ := D.symbols (E.map e.toEmbedding)
    refine ⟨T,dt,S ∘ e,fun x hx => hs _ (mem_map_of_mem _ hx),?_⟩
    intro X hx
    rw [hS _ (map_subset_map.mpr hx)]
    congr 1
    ext t
    rw [mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      exact ⟨x,hx,h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨_,mem_map_of_mem _ hx,h⟩
  growth X := by
    have h := D.growth (X.map e.toEmbedding)
    rwa [card_map] at h

theorem pull_delta (X : Finset B) :
    (D.pullAlong e).δ X = D.δ (X.map e.toEmbedding) := by
  rw [δ,δ,card_map]
  rfl

theorem pull_strong [DecidableEq B] (X : Finset B) :
    (D.pullAlong e).data.Strong X ↔ D.data.Strong (X.map e.toEmbedding) := by
  constructor
  · intro h Y sub ne
    let W := Y.map e.symm.toEmbedding
    have eq : W.map e.toEmbedding = Y := by
      ext a
      rw [mem_map]
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
        simpa using hb
      · intro ha
        exact ⟨e.symm a,mem_map_of_mem e.symm.toEmbedding ha,e.apply_symm_apply a⟩
    have hs : X ⊆ W := map_subset_map (f := e.toEmbedding) |>.mp (by rw [eq]; exact sub)
    have hne : X ≠ W := fun he => ne (he ▸ eq)
    change D.δ _ < D.δ _
    rw [← eq,← D.pull_delta,← D.pull_delta]
    exact h W hs hne
  · intro h Y sub ne
    change (D.pullAlong e).δ X < (D.pullAlong e).δ Y
    rw [D.pull_delta,D.pull_delta]
    apply h _ (map_subset_map.mpr sub)
    exact fun eq => ne (Subset.antisymm sub (map_subset_map (f := e.toEmbedding) |>.mp
      (by rw [eq])))

theorem pull_closure [DecidableEq B] {X Y : Finset B}
    (h : D.data.IsClosure (X.map e.toEmbedding) (Y.map e.toEmbedding)) :
    (D.pullAlong e).data.IsClosure X Y := by
  obtain ⟨s,t,min⟩ := (D.data.closure_test _ _).mp h
  refine ((D.pullAlong e).data.closure_test _ _).mpr
    ⟨map_subset_map.mp s,(D.pull_strong e _).mpr t,?_⟩
  intro W xw wy hw
  have eq := min _ (map_subset_map.mpr xw) (map_subset_map.mpr wy)
    ((D.pull_strong e W).mp hw)
  exact Subset.antisymm wy (map_subset_map (f := e.toEmbedding) |>.mp (by rw [eq]))

def vacant (A : Type) [IsEmpty A] (n : ℕ) : Node A n where
  d _ := 0
  symbols _ := ⟨ℕ,inferInstance,fun _ => ∅,by simp,by
    intro X _
    have eq : X = ∅ := Finset.eq_empty_of_forall_notMem (fun x _ => isEmptyElim x)
    simp [eq]⟩
  growth X := by
    have eq : X = ∅ := Finset.eq_empty_of_forall_notMem (fun x _ => isEmptyElim x)
    simp [eq]

end Predimension.Node

namespace Tree.Copy
open Realization

universe u
variable {U V I A : Type} {K : ℕ → Type u} {F : Frame U I} [SemilatticeSup A]
  [Nonempty A] {D : Ideals A} {L : Lists D.parts} {p : Realization.Path L}
  (Z : Copy F K V p) {N : ℕ → ℕ} {J : ℕ → Diagrams V K}

/-- The agreed numerical scales and interpretation of the finite list.
No numerical table or strength requirement appears in these hypotheses. -/
structure Profile (Z : Copy F K V p) (N : ℕ → ℕ) (J : ℕ → Diagrams V K) : Prop where
  scale : ∀ n, N (n+1) = (p.level n).N
  value : ∀ n, (J (n+1)).F = Canonical.F (p.level n).b (p.level n).q
  listed : ∀ v X, Z.board.block v X → (J (F.level v)).allowed X (restrictCode Z.code X)
  spans : ∀ v X, Z.board.block v X → ∀ Y ⊆ X,
    (J (F.level v)).span X (restrictCode Z.code X) Y = (D.parts.cl (Z.pull Y)).image Z.i

variable {Z} {v : U}
def fibreEquiv (Z : Copy F K V p) (hv : Z.onPath v) : Subtype (Z.board.point v) ≃ A where
  toFun x := Function.invFun Z.i x.val
  invFun a := ⟨Z.i a,hv,a,rfl⟩
  left_inv x := by
    apply Subtype.ext
    change Z.i (Function.invFun Z.i x.val) = x.val
    obtain ⟨a,e⟩ := x.property.2
    rw [← e,Function.leftInverse_invFun Z.i.injective a]
  right_inv := Function.leftInverse_invFun Z.i.injective

theorem fibre_image (hv : Z.onPath v) {X} (h : Z.board.In v X) :
    (X.subtype (Z.board.point v)).map (Z.fibreEquiv hv).toEmbedding = Z.pull X := by
  ext a
  rw [mem_map,pull,mem_image]
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x.val,mem_subtype.mp hx,e⟩,
    fun ⟨x,hx,e⟩ => ⟨⟨x,h x hx⟩,mem_subtype.mpr hx,e⟩⟩

theorem closure_fibre (hv : Z.onPath v) {X} (h : Z.board.In v X) :
    Z.board.close v X =
      Closure.close ((p.level (F.level v - 1)).node.pullAlong (Z.fibreEquiv hv)) X := by
  let T := (p.level (F.level v - 1)).node
  let e := Z.fibreEquiv hv
  have hw : Within (Z.board.point v) (Z.board.close v X) := Z.valid.closed h
  apply hw.eq (Closure.within _ _)
  refine (T.pullAlong e).data.unique_closure (T.pull_closure e ?_) (Closure.closes _ _)
  rw [Z.fibre_image hv h,Z.fibre_image hv (Z.valid.closed h)]
  change T.data.IsClosure (Z.pull X)
    (Z.pull (((p.level (F.level v - 1)).close (Z.pull X)).image Z.i))
  rw [Z.pull_image]
  exact (p.level _).isClosure _

theorem on_part {X Y} (h : Z.board.block v X) (sub : Y ⊆ X) :
    Z.board.close v Y = (D.parts.cl (Z.pull Y)).image Z.i := by
  obtain ⟨_,B,hb,rfl⟩ := h
  change ((p.level (F.level v - 1)).close (Z.pull Y)).image Z.i = _
  rw [(p.level _).close_on ((Z.pull_sub sub).trans hb.2.1)]

theorem fixed {X} (h : Z.board.block v X) : Z.board.close v X = X := by
  rw [Z.on_part h Subset.rfl]
  obtain ⟨_,B,hb,rfl⟩ := h
  rw [Z.pull_image,hb.2.2]

namespace Profile
variable (h : Profile Z N J)
include h

theorem entry {X} (b : Z.board.block v X) :
    Entry (J (F.level v)) X Z.code where
  allowed := h.listed v X b
  empty := (h.spans v X b ∅ (empty_subset _)).trans
    ((Z.on_part b (empty_subset _)).symm.trans (Z.valid.empty v))
  inside Y sub := by
    rw [h.spans v X b Y sub,← Z.on_part b sub]
    exact Z.valid.inside b sub
  extensive Y sub := by
    rw [h.spans v X b Y sub,← Z.on_part b sub]
    exact Z.geometry.extensive (fun x hx => Z.valid.internal b _ (sub hx))
  intermediate Y sub W yw wy := by
    have inside := Z.valid.inside b sub
    rw [Z.on_part b sub] at inside
    rw [h.spans v X b Y sub] at wy
    have left : Z.pull Y ⊆ Z.pull W := image_subset_image yw
    have right := D.parts.mono (Z.pull_sub wy)
    rw [D.parts.idem] at right
    rw [h.spans v X b Y sub,h.spans v X b W (wy.trans inside),
      Subset.antisymm right (D.parts.mono left)]

theorem canonical (hv : Z.onPath v) {X Y} (b : Z.board.block v X) (sub : Y ⊆ X) :
    ((p.level (F.level v - 1)).node.pullAlong (Z.fibreEquiv hv)).d
        (Y.subtype (Z.board.point v)) =
      (J (F.level v)).F ((J (F.level v)).span X (restrictCode Z.code X) Y).card := by
  have he : (J (F.level v)).F =
      Canonical.F (p.level (F.level v - 1)).b (p.level (F.level v - 1)).q := by
    have hh := h.value (F.level v - 1)
    rwa [Nat.sub_add_cancel (Z.positive hv)] at hh
  have hi : Z.board.In v Y := fun x hx => Z.valid.internal b _ (sub hx)
  change (p.level (F.level v - 1)).raw
    ((Y.subtype (Z.board.point v)).map (Z.fibreEquiv hv).toEmbedding) = _
  rw [Z.fibre_image hv hi,h.spans v X b Y sub,he,card_image_of_injective _ Z.i.injective]
  obtain ⟨_,B,hb,rfl⟩ := b
  have hy : Z.pull Y ⊆ (p.level (F.level v - 1)).B := (Z.pull_sub sub).trans hb.2.1
  rw [Realization.Stage.raw,inter_eq_left.mpr hy,sdiff_eq_empty_iff_subset.mpr hy,
    card_empty,Nat.mul_zero,Nat.add_zero]

theorem decorated (hv : Z.onPath v) :
    Decorated (J (F.level v))
      ((p.level (F.level v - 1)).node.pullAlong (Z.fibreEquiv hv))
      (Z.board.block v) (Z.board.code v) where
  internal _ b := Z.valid.internal b
  nonempty _ b := Z.valid.nonempty b
  entry _ b := h.entry b
  parts X b Y sub ne := by
    change Z.board.block v ((J (F.level v)).span X (restrictCode Z.code X) Y)
    rw [h.spans v X b Y sub,← Z.on_part b sub]
    exact Z.part b sub ne
  canonical _ b _ sub := h.canonical hv b sub
  strong X b := by
    have k := Z.closure_fibre hv (Z.valid.internal b)
    rw [Z.fixed b] at k
    have hs := Closure.strong ((p.level (F.level v - 1)).node.pullAlong (Z.fibreEquiv hv)) X
    rwa [← k] at hs

theorem witness (v : U) :
    ∃ M : Node (Subtype (Z.board.point v)) (N (F.level v)),
      Decorated (J (F.level v)) M (Z.board.block v) (Z.board.code v) ∧
      ∀ X, Z.board.In v X → Z.board.close v X = Closure.close M X := by
  by_cases hv : Z.onPath v
  · have hn := h.scale (F.level v - 1)
    rw [Nat.sub_add_cancel (Z.positive hv)] at hn
    rw [hn]
    exact ⟨_,h.decorated hv,fun _ hX => Z.closure_fibre hv hX⟩
  · let _ : IsEmpty (Subtype (Z.board.point v)) := ⟨fun x => hv x.property.1⟩
    let M := Node.vacant (Subtype (Z.board.point v)) (N (F.level v))
    have no (X) (b : Z.board.block v X) : False := hv b.1
    refine ⟨M,⟨fun _ b => (no _ b).elim,fun _ b => (no _ b).elim,
      fun _ b => (no _ b).elim,fun _ b => (no _ b).elim,fun _ b => (no _ b).elim,
      fun _ b => (no _ b).elim⟩,?_⟩
    intro X hX
    have empty := Finset.eq_empty_of_forall_notMem (s := X) (fun x hx => hv (hX x hx).1)
    rw [empty,Z.valid.empty,Closure.empty]

theorem numerical : Nonempty (Numeric F N J Z.board) := by
  choose Q good eq using h.witness
  exact ⟨⟨Q,good,eq⟩⟩

end Profile
end Tree.Copy
end
end Transfer

#print axioms Transfer.Tree.Copy.Profile.numerical

