/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelActual
import Transfer.TreeProfile

/-!
# Reading the old names on the distinguished path of a generic union

A numbering of the tree preserves the points and arrows on the path.
The only predicate data used below are comparisons and tuple colours
on actual blocks. Hidden colours on unresolved tuples are irrelevant.
-/

namespace Transfer.Concrete.Readout
open Normal Normal.Admission DiagramTypes Sorted.Signature _root_.Transfer.Tree Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000
universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ} {C : Coding c}
    {T : L.Theory} {M : Input T} {I U V : Type}
    {Y : Board U V Menu.Colour} {r : ℕ → U} {P : Path C M}

/-- Relabelling the fibres along a distinguished path in a numbered model. -/
structure Linked (Y : Board U V Menu.Colour) (r : ℕ → U) (P : Path C M) where
  name : P.X → V
  separate : ∀ x y, P.D.level x = P.D.level y → name x = name y → x = y
  point : ∀ x, Y.point (r (P.D.level x)) (name x)
  onto : ∀ n y, Y.point (r n) y → ∃ x, P.D.level x = n ∧ name x = y
  edge : ∀ x y, P.D.level y = P.D.level x + 1 →
    (P.D.edge x = some y ↔ Y.edge (r (P.D.level x + 1)) (name x) = some (name y))
  block : ∀ (W : Finset P.X) n, (∀ x ∈ W, P.D.level x = n) →
    Y.block (r n) (W.image name) → P.D.block W
  order : ∀ (W : Finset P.X) n, (∀ x ∈ W, P.D.level x = n) → Y.block (r n) (W.image name) →
    ∀ x ∈ W, ∀ y ∈ W, Y.rel Prod.snd (r n) (name x) (name y) → P.D.le W x y
  code : ∀ n B, Y.block (r n) B → ∀ k b (z : Fin (k+1) → ℕ),
    Concrete.block M.val.val n z b → ∀ x : Fin (k+1) → P.X,
    (∀ j, name (x j) ∈ B) → (∀ j, P.h.tag (x j) = Nat.pair n (z j)) →
    (Y.code (r n) k (name ∘ x)).1 b
  level : ∀ x n i, P.h.tag x = Nat.pair n i → P.D.level x = n

namespace Linked

variable [LinearOrder I] {F : Frame U I} {d : Table U V I}
    {S : Branch F Y d} {G : Chain F Menu.Colour V} (H : Direct G S)
    (A : Linked Y S.path P)

def limit (H : Direct G S) (A : Linked Y S.path P) : G.Limit P.D where
  name := A.name
  separate := A.separate
  appears x := by
    rw [← H.points,← H.path]
    exact A.point x
  edge x y e := by
    rw [A.edge x y e,H.edges _ _ _ (by rw [H.path]; exact G.edge 0 _),S.parent,H.path,H.path]

variable {W : Type} [SemilatticeSup W] {D : Realization.Ideals W}
    {L : Realization.Lists D.parts} {p : Realization.Path L}
    (Z : Direct.Initial G Prod.snd p)

include H in
theorem occurs (n : ℕ) (a : W) : ∃ x, P.D.level x = n ∧ A.name x = Z.i a := by
  apply A.onto
  rw [H.path,H.points]
  exact ⟨0,(Z.points n _).mpr ⟨a,rfl⟩⟩

def loc (n : ℕ) (a : W) := (A.occurs H Z n a).choose

theorem time (n : ℕ) (a : W) : P.D.level (A.loc H Z n a) = n :=
  (A.occurs H Z n a).choose_spec.1

theorem label (n : ℕ) (a : W) : A.name (A.loc H Z n a) = Z.i a :=
  (A.occurs H Z n a).choose_spec.2

theorem at_level (n : ℕ) (a : W) :
    ∀ x ∈ (D.down a).image (A.loc H Z n), P.D.level x = n := by
  intro x hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  exact A.time H Z n b

theorem kept {n a} (h : p.IsBlock n (D.down a)) :
    Y.block (S.path n) (((D.down a).image (A.loc H Z n)).image A.name) := by
  rw [image_image,show A.name ∘ A.loc H Z n = Z.i from funext (A.label H Z n),H.path]
  exact H.blocks _ _ (Z.block n a h)

def seed (Z : Direct.Initial G Prod.snd p) : Seed G (A.limit H) p where
  loc := A.loc H Z
  time := A.time H Z
  inj n := by
    intro x y h
    exact Z.i.injective ((A.label H Z n x).symm.trans
      ((congrArg A.name h).trans (A.label H Z n y)))
  starts n x := (Z.points n _).mpr ⟨x,(A.label H Z n x).symm⟩
  initial x h := by
    obtain ⟨a,e⟩ := (Z.points _ _).mp h
    exact ⟨a,A.separate _ _ (A.time H Z _ a) ((A.label H Z _ a).trans e)⟩
  map n x := by
    change (G.stages 0).edge (G.path (n+1)) (A.name (A.loc H Z n x)) =
      some (A.name (A.loc H Z (n+1) x))
    rw [A.label H Z,A.label H Z]
    exact Z.same n x
  blocks n a h := A.block _ n (A.at_level H Z n a) (A.kept H Z h)
  top n a h x hx := by
    apply A.order _ n (A.at_level H Z n a) (A.kept H Z h) _
      (mem_image_of_mem _ hx) _ (mem_image_of_mem _ (D.mem.mpr le_rfl))
    rw [A.label H Z,A.label H Z,H.path,Board.rel]
    have pt (j) : (G.stages 0).point (G.path n) (Tree.pair (Z.i x) (Z.i a) j) := by
      rw [Z.points]
      unfold Tree.pair
      split
      · exact ⟨x,rfl⟩
      · exact ⟨a,rfl⟩
    rw [H.codes _ _ _ pt]
    exact Z.below n a h x hx

end Linked


/-- Natural coordinates of a path before quotienting. -/
structure Fibre (a : C.menu.Scene M.val.val) (P : Path C M) where
  num : P.X → ℕ
  tag : ∀ x, P.h.tag x = Nat.pair (P.D.level x) (num x)
  mark : ∀ (W : Finset P.X) n, (∀ x ∈ W, P.D.level x = n) →
    numbered M.val.val n (row.path M (n+1)) (W.image num) → P.D.block W
  order : ∀ W x y, a.relates (P.D.level x) (row.path M (P.D.level x + 1)) (num x) (num y) →
    P.D.le W x y

namespace Fibre
variable {a : C.menu.Scene M.val.val} (F : Fibre a P)
    (typed : signature.Typed M.val.val)

theorem level {x n i} (h : P.h.tag x = Nat.pair n i) :
    P.D.level x = n ∧ F.num x = i := by
  have e := congrArg Nat.unpair ((F.tag x).symm.trans h)
  simpa only [Nat.unpair_pair,Prod.mk.injEq] using e

include typed in
theorem owner (x : P.X) :
    Concrete.owner M.val.val (P.D.level x) (F.num x) (row.path M (P.D.level x + 1)) :=
  (active_iff M typed _ _).mp ((P.h.range _).mpr ⟨x,F.tag x⟩)

include typed in
theorem onto {n i} (h : Concrete.owner M.val.val n i (row.path M (n+1))) :
    ∃ x, P.D.level x = n ∧ F.num x = i := by
  obtain ⟨x,hx⟩ := (P.h.range _).mp ((active_iff M typed n i).mpr h)
  exact ⟨x,F.level hx⟩

private theorem three (u x y : ℕ) :
    Fin.cons u (Sorted.Signature.pair x y) = ![u,x,y] := by
  ext i
  fin_cases i <;> rfl

theorem edge (x y : P.X) (e : P.D.level y = P.D.level x + 1) :
    P.D.edge x = some y ↔ Concrete.edge M.val.val (P.D.level x)
      (row.path M (P.D.level x + 2)) (F.num x) (F.num y) := by
  have z : P.D.edge x = some y ↔ vertices.edge M (P.h.tag x) (P.h.tag y) :=
    ⟨fun h => (P.h.graph _ _).mpr ⟨_,h,rfl⟩,fun h => by
      obtain ⟨w,hw,r⟩ := (P.h.graph _ _).mp h
      exact P.h.tag.injective r ▸ hw⟩
  rw [z,F.tag,F.tag,e]
  refine (vertices.edge_at M (P.D.level x) (F.num x) (F.num y)).trans ?_
  rw [three]
  rw [and_iff_right ((P.h.range _).mpr ⟨x,F.tag x⟩),
    and_iff_right ((P.h.range _).mpr ⟨y,by rw [F.tag,e]⟩)]
  rfl

end Fibre

def fibre (C : Coding c) (M : Input C.menu.theory) (a : C.menu.Scene M.val.val)
    (eq : a = ((C.menu.models_iff M.val.val).mp M.val.property).2.1.scene
      ((C.menu.models_iff M.val.val).mp M.val.property).1) : Fibre a (actualPath C M) := by
  subst a
  refine ⟨fun x => x.val.2, fun _ => rfl, ?_, fun _ _ _ => id⟩
  intro W n hw hb
  refine ⟨n,hw,?_⟩
  have eq : @Finset.image (actualPath C M).X ℕ (fun a b => Classical.propDecidable (a = b))
      (fun x => x.val.2) W = W.image (fun x => x.val.2) := by
    ext i
    simp only [mem_image]
  rw [← eq] at hb
  exact hb

variable [LinearOrder I] {t : ℕ → I} {Y : Board (List ℕ) (ℕ ⊕ ℕ) Menu.Colour}
  {d : Table (List ℕ) (ℕ ⊕ ℕ) I} {S : Branch (listFrame t) Y d}
  {G : Chain (listFrame t) Menu.Colour (ℕ ⊕ ℕ)}
  (H : Direct G S) (A : Linked Y S.path P)

include H A in
theorem Linked.retained {x : Relational.models σ} (X : Representation c x)
    (p : Realization.Path (repLists C.K X))
    (start : letI := X.order; G.stages 0 = (C.zeroCopy (X := X.chart) (hx := X.valid) p t).board)
    (path : G.path = zeroPath) : P.Retained X := by
  let _ := X.order
  let _ : DecidableEq (ℕ ⊕ ℕ) := fun p q => Classical.propDecidable (p = q)
  let B := C.zeroCopy (X := X.chart) (hx := X.valid) p t
  let Z : Direct.Initial G Prod.snd p := B.initial start path
  let E := (A.seed H Z).extension P.F.orders
  refine ⟨p,E,?_⟩
  intro n a h m d z hz f hf tags
  have level : m = n := (A.level _ m _ (tags d.val.root)).symm.trans
    (A.time H Z n (f d.val.root))
  subst m
  have read (b l : ℕ) (pos : 0 < l) (w : Fin l → ℕ)
      (written : signature.holds M.val.val
        ⟨.block n (l-1) b,Nat.sub_add_cancel pos⟩ w)
      (g : Fin l → ℕ) (inside : ∀ i, g i ∈ (repIdeals X).down a)
      (eq : ∀ i, P.h.tag (A.loc H Z n (g i)) = Nat.pair n (w i)) :
      C.Holds X.chart x b g := by
    cases l with
    | zero => exact (Nat.lt_irrefl 0 pos).elim
    | succ k =>
      have atB : Y.block (S.path n) (((repIdeals X).down a).image Z.i) := by
        rw [H.path]
        exact H.blocks _ _ (Z.block n a h)
      have e : A.name ∘ (A.loc H Z n ∘ g) = Z.i ∘ g :=
        funext fun i => A.label H Z n (g i)
      have old (j) : (G.stages 0).point (G.path n) ((Z.i ∘ g) j) :=
        (Z.points n _).mpr ⟨_,rfl⟩
      have printed := A.code n _ atB k b w written (A.loc H Z n ∘ g)
        (fun j => by
          rw [Function.comp_apply,A.label H Z]
          exact mem_image_of_mem _ (inside j)) eq
      rw [e,H.path,H.codes _ _ _ old,start] at printed
      change (B.code k ((oldNames ℕ) ∘ g)).1 b at printed
      rw [show B.code k ((oldNames ℕ) ∘ g) = _ from
        C.zeroCode (X := X.chart) (hx := X.valid) p t k g] at printed
      exact printed
  exact read (C.code d) _ (Fin.pos d.val.root) z hz f hf tags

end
end Transfer.Concrete.Readout

