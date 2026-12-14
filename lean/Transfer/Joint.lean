/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Stabilization
import Transfer.Quotient
import Transfer.Transport
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max

/-!
# Simultaneous occurrence of surviving representatives

Fix a path, with all its representatives tagged by level. We use the
partial edge maps on *all* representatives. A finite set advances by the
operation taking the strong closure of its defined images. We use just
the local properties of this operation from Sections 3 and 4.

A continuing block will be defined to be a block consisting entirely of
survivors. No assumption about joint occurrence, or even about the
existence of any continuing block, is needed. We construct an
`Audit.Ideals.System` and prove the hypotheses of the quotient order
construction from local semilattice laws.
-/

namespace Transfer.Joint
open Audit.Ideals Audit.Stabilization
open scoped Classical
noncomputable section

universe u v
variable {I : Type u} {X : Type v} [Preorder I]

/-- Local data on a path. `advance T` denotes T⁺. Resolved sets here
are those contained in a block. The empty set is handled separately.
The image and injectivity requirements apply only to blocks. -/
structure Data (I : Type u) (X : Type v) [Preorder I] where
  level : X → ℕ
  t : ℕ → I
  increasing : Monotone t
  cofinal : ∀ b, ∃ n, ¬ t n ≤ b
  edge : X → Option X
  nextLevel : ∀ {x y}, edge x = some y → level y = level x + 1
  block : Finset X → Prop
  sameLevel : ∀ {B}, block B → ∀ x ∈ B, ∀ y ∈ B, level x = level y
  advance : Finset X → Finset X
  empty : advance ∅ = ∅
  nextSet : ∀ {T n}, (∀ x ∈ T, level x = n) → ∀ y ∈ advance T, level y = n+1
  forward : ∀ {T x y}, x ∈ T → edge x = some y → y ∈ advance T
  resolved : ∀ {T B}, block B → T ⊆ B → advance T = ∅ ∨ block (advance T)
  onto : ∀ {B}, block B → ∀ y ∈ advance B, ∃ x ∈ B, edge x = some y
  inj : ∀ {B}, block B → ∀ x ∈ B, ∀ y ∈ B, ∀ z,
    edge x = some z → edge y = some z → x = y
  deadline : Finset X → I
  above : ∀ {T n}, (∀ x ∈ T, level x = n) → T.Nonempty →
    (¬ ∃ B, block B ∧ T ⊆ B) → t n ≤ deadline T
  decrease : ∀ {T n}, (∀ x ∈ T, level x = n) → T.Nonempty →
    (¬ ∃ B, block B ∧ T ⊆ B) → (advance T).Nonempty →
    (¬ ∃ B, block B ∧ advance T ⊆ B) → deadline (advance T) ≤ deadline T
  le : Finset X → X → X → Prop
  greatest : ∀ B, block B → ∃ y ∈ B, ∀ x ∈ B, le B x y
  preserve : ∀ {B}, block B → ∀ x ∈ B, ∀ y ∈ B, ∀ x' y',
    edge x = some x' → edge y = some y' →
    (le B x y ↔ le (advance B) x' y')
  overlap : ∀ {B C}, block B → block C → ∀ x ∈ B, ∀ y ∈ B,
    y ∈ C → le B x y → x ∈ C

namespace Data
variable (D : Data I X)

/-- Code the actual partial map with the finite enumerations from
the stabilization lemma. -/
def indexed (T : Finset X) (i : Fin T.card) : Option (Fin (D.advance T).card) :=
  match h : D.edge (T.equivFin.symm i).val with
  | none => none
  | some y => some ((D.advance T).equivFin ⟨y,D.forward (T.equivFin.symm i).property h⟩)

theorem indexed_iff {T : Finset X} (i : Fin T.card) (j : Fin (D.advance T).card) :
    D.indexed T i = some j ↔
      D.edge (T.equivFin.symm i).val = some ((D.advance T).equivFin.symm j).val := by
  unfold indexed
  split
  · rename_i he
    simp [he]
  · rename_i he
    conv => rhs; rw [he]
    rw [Option.some.injEq, Option.some.injEq,← Equiv.eq_symm_apply]
    exact Subtype.ext_iff

theorem perm {T : Finset X} (hb : D.block T) :
    ((List.finRange T.card).filterMap (D.indexed T)).Perm
      (List.finRange (D.advance T).card) := by
  have nd : ((List.finRange T.card).filterMap (D.indexed T)).Nodup := by
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro i j k hi hj
    apply T.equivFin.symm.injective
    apply Subtype.ext
    exact D.inj hb _ (T.equivFin.symm i).property _ (T.equivFin.symm j).property _
      ((D.indexed_iff i k).mp hi) ((D.indexed_iff j k).mp hj)
  refine (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr ?_
  intro j
  refine ⟨fun _ => List.mem_finRange _, fun _ => ?_⟩
  obtain ⟨x,hx,he⟩ := D.onto hb _ ((D.advance T).equivFin.symm j).property
  refine List.mem_filterMap.mpr ⟨T.equivFin ⟨x,hx⟩, List.mem_finRange _, ?_⟩
  rw [D.indexed_iff, Equiv.symm_apply_apply]
  exact he

/-- We need only totality on the stable tail, so we forget the tuple
codes. The actual local order is preserved separately by `D.preserve`. -/
def trace (n : ℕ) (T : Finset X) : Path I where
  level i := D.t (n+i)
  deadline i := D.deadline (walk D.advance i T)
  size i := (walk D.advance i T).card
  resolved i := ∃ B, D.block B ∧ walk D.advance i T ⊆ B
  block i := D.block (walk D.advance i T)
  edge i := D.indexed (walk D.advance i T)
  code _ _ := none

theorem traceRules {n : ℕ} {T : Finset X} (hom : ∀ x ∈ T, D.level x = n) :
    Rules (D.trace n T) 0 := by
  have atLevel (i : ℕ) : ∀ x ∈ walk D.advance i T, D.level x = n+i := by
    induction i with
    | zero => exact hom
    | succ i ih => exact D.nextSet ih
  have ne (i : ℕ) (h : (D.trace n T).Pending i) : (walk D.advance i T).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
  constructor
  · intro i j hij
    exact D.increasing (Nat.add_le_add_left hij n)
  · intro b
    obtain ⟨i,hi⟩ := D.cofinal b
    exact ⟨i, fun h => hi (le_trans (D.increasing (Nat.le_add_left i n)) h)⟩
  · intro i _ h
    exact D.above (atLevel i) (ne i h) h.2
  · intro i _ h k
    exact D.decrease (atLevel i) (ne i h) h.2 (ne (i+1) k) k.2
  · intro i _ h
    change (D.advance (walk D.advance i T)).card = 0
    rw [show walk D.advance i T = ∅ from Finset.card_eq_zero.mp h, D.empty, Finset.card_empty]
  · rintro i _ ⟨B,hB,h⟩
    exact (D.resolved hB h).imp (fun he => Finset.card_eq_zero.mpr he) id
  · exact fun i _ h => ⟨_,h,Finset.Subset.refl _⟩
  · exact fun _ _ h => D.perm h
  · exact fun _ _ _ _ _ _ => rfl


/-- The partial forward orbit is defined forever. -/
def survives (x : X) : Prop :=
  ∃ f : ℕ → X, f 0 = x ∧ ∀ i, D.edge (f i) = some (f (i+1))

abbrev Rep := {x : X // D.survives x}

abbrev Continuing := {B : Finset X // D.block B ∧ ∀ x ∈ B, D.survives x}

theorem survives_next {x y : X} (h : D.survives x) (hy : D.edge x = some y) :
    D.survives y := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨fun i => f (i+1), Option.some.inj ((hf 0).symm.trans hy), fun i => hf (i+1)⟩

theorem defined (x : D.Rep) : ∃ y, D.edge x.val = some y := by
  obtain ⟨f,hf,e⟩ := x.property
  exact ⟨f 1, by rw [← hf]; exact e 0⟩

def step (x : D.Rep) : D.Rep :=
  ⟨(D.defined x).choose,D.survives_next x.property (D.defined x).choose_spec⟩

theorem step_eq (x : D.Rep) : D.edge x.val = some (D.step x).val :=
  (D.defined x).choose_spec

def top (b : D.Continuing) : D.Rep :=
  ⟨(D.greatest _ b.property.1).choose,b.property.2 _ (D.greatest _ b.property.1).choose_spec.1⟩

theorem top_mem (b : D.Continuing) : (D.top b).val ∈ b.val :=
  (D.greatest _ b.property.1).choose_spec.1

theorem advance_continues (b : D.Continuing) :
    D.block (D.advance b.val) ∧ ∀ y ∈ D.advance b.val, D.survives y := by
  constructor
  · have h := D.forward (D.top_mem b) (D.step_eq _)
    exact (D.resolved b.property.1 (Finset.Subset.refl _)).resolve_left
      (Finset.nonempty_iff_ne_empty.mp ⟨_,h⟩)
  · intro y hy
    obtain ⟨x,hx,he⟩ := D.onto b.property.1 y hy
    exact D.survives_next (b.property.2 x hx) he

/-- The system of every survivor and every continuing block, with
the actual one-step maps on representatives and on blocks. -/
def system : System D.Rep D.Continuing where
  level x := D.level x.val
  step := D.step
  up b := ⟨D.advance b.val,D.advance_continues b⟩
  mem b x := x.val ∈ b.val
  localLE b x y := D.le b.val x.val y.val
  top := D.top
  nextLevel x := D.nextLevel (D.step_eq x)
  sameLevel b x y hx hy := D.sameLevel b.property.1 x.val hx y.val hy
  topMem b := D.top_mem b
  toTop b x hx := (D.greatest _ b.property.1).choose_spec.2 _ hx
  forward _ x hx := D.forward hx (D.step_eq x)
  onto := by
    intro b y hy
    obtain ⟨x,hx,he⟩ := D.onto b.property.1 y.val hy
    let z : D.Rep := ⟨x,b.property.2 x hx⟩
    exact ⟨z,hx,Subtype.ext (Option.some.inj ((D.step_eq z).symm.trans he))⟩
  injective := by
    intro b x y hx hy eq
    apply Subtype.ext
    exact D.inj b.property.1 _ hx _ hy _ (D.step_eq x) (by rw [eq]; exact D.step_eq y)
  monotone b x y hx hy := (D.preserve b.property.1 _ hx _ hy _
    _ (D.step_eq x) (D.step_eq y)).mp
  overlap b c x y hx hy hc := D.overlap b.property.1 c.property.1 _ hx _ hy hc

theorem isTotal {T : Finset X} {n i : ℕ} (iso : (D.trace n T).Iso i) :
    ∀ x ∈ walk D.advance i T, ∃ y ∈ walk D.advance (i+1) T, D.edge x = some y := by
  intro x hx
  obtain ⟨f, hf, _⟩ := iso
  let s := walk D.advance i T
  let a := s.equivFin ⟨x,hx⟩
  let b := (D.advance s).equivFin.symm (f a)
  refine ⟨b.val,b.property,?_⟩
  have eq := (D.indexed_iff a (f a)).mp (hf a)
  rw [show s.equivFin.symm a = ⟨x,hx⟩ from s.equivFin.symm_apply_apply _] at eq
  exact eq

theorem stable_survives {T : Finset X} {n k : ℕ}
    (stable : ∀ i, k ≤ i → (D.trace n T).Iso i)
    (x : X) (hx : x ∈ walk D.advance k T) : D.survives x := by
  let State (i : ℕ) := {y : X // y ∈ walk D.advance (k+i) T}
  have move (i : ℕ) (y : State i) : ∃ z : State (i+1), D.edge y.val = some z.val := by
    obtain ⟨z,hz,he⟩ := D.isTotal (stable (k+i) (Nat.le_add_right _ _)) y.val y.property
    exact ⟨⟨z,hz⟩,he⟩
  let orbit : ∀ i, State i := Nat.rec (motive := State) ⟨x,hx⟩
    (fun i y => (move i y).choose)
  exact ⟨fun i => (orbit i).val,rfl,fun i => (move i (orbit i)).choose_spec⟩

theorem carries {T : Finset X} {x : D.Rep} (hx : x.val ∈ T) (i : ℕ) :
    (walk D.system.step i x).val ∈ walk D.advance i T := by
  induction i with
  | zero => exact hx
  | succ i ih => exact D.forward ih (D.step_eq _)

/-- After finitely many steps, one and the same continuing block
contains all the specified representatives at their actual images. -/
theorem same_level {T : Finset X} {n : ℕ} (hom : ∀ x ∈ T, D.level x = n)
    (inhabited : ∃ x : D.Rep, x.val ∈ T) :
    ∃ (i : ℕ) (b : D.Continuing), ∀ x : D.Rep, x.val ∈ T →
      D.system.mem b (walk D.system.step i x) := by
  obtain ⟨k, _, empty | ⟨_,stable⟩⟩ := stabilization (D.traceRules hom)
  · obtain ⟨x,hx⟩ := inhabited
    have h := D.carries (x := x) hx k
    have hz : walk D.advance k T = ∅ := Finset.card_eq_zero.mp (empty k le_rfl)
    rw [hz] at h
    exact False.elim (Finset.notMem_empty _ h)
  · let b : D.Continuing := ⟨walk D.advance k T, (stable k le_rfl).1,
      D.stable_survives (n := n) (k := k) (T := T) (fun i hi => (stable i hi).2.2)⟩
    exact ⟨k,b,fun x hx => D.carries hx k⟩

/-- Selections made at different levels can be aligned at any level past
their last birth, before beginning the closure iteration. At every level
past the cut the same transported block still contains their images. -/
theorem finite_joint (s : Finset D.Rep) (hs : s.Nonempty) (cutoff : ℕ) :
    ∃ (m : ℕ) (b : D.Continuing), cutoff ≤ m ∧ ∀ x ∈ s, D.system.level x ≤ m ∧
      ∀ j, D.system.mem (walk D.system.up j b)
        (walk D.system.step (m+j-D.system.level x) x) := by
  obtain ⟨a,ha,bound⟩ := s.exists_max_image D.system.level hs
  let n := max cutoff (D.system.level a)
  have high (x) (hx : x ∈ s) : D.system.level x ≤ n :=
    le_trans (bound x hx) (le_max_right _ _)
  let shift (x : D.Rep) := walk D.system.step (n - D.system.level x) x
  let T := s.image (fun x => (shift x).val)
  have hom : ∀ y ∈ T, D.level y = n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    change D.system.level (walk D.system.step (n - D.system.level x) x) = n
    rw [D.system.walk_level, Nat.add_sub_of_le (high x hx)]
  have contains (x) (hx : x ∈ s) : (shift x).val ∈ T :=
    Finset.mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨k,b,hb⟩ := D.same_level hom ⟨shift a,contains a ha⟩
  refine ⟨n+k,b,le_trans (le_max_left _ _) (Nat.le_add_right _ _),?_⟩
  intro x hx
  have le := high x hx
  refine ⟨le_trans le (Nat.le_add_right _ _),?_⟩
  intro j
  rw [show n+k+j-D.system.level x = j+(k+(n-D.system.level x)) by omega,
    walk_add,walk_add D.system.step k]
  exact D.system.walk_mem j (hb (shift x) (contains x hx))

/-- This is exactly the joint field of `System.OrderedBlocks`. -/
theorem joint (p q : D.system.Decoded) :
    ∃ b, D.system.occurs b p ∧ D.system.occurs b q := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep p
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  let s : Finset D.Rep := {x,y}
  have hx : x ∈ s := by simp [s]
  have hy : y ∈ s := by simp [s]
  obtain ⟨m,b,_,h⟩ := D.finite_joint s ⟨x,hx⟩ 0
  exact ⟨b,⟨_,(h x hx).2 0,D.system.walk_cls _ x⟩,
    ⟨_,(h y hy).2 0,D.system.walk_cls _ y⟩⟩

/-- The remaining assumptions on the finite diagrams are entirely local. -/
structure LocalOrders : Prop where
  refl : ∀ {B}, D.block B → ∀ x ∈ B, D.le B x x
  antisymm : ∀ {B}, D.block B → ∀ x ∈ B, ∀ y ∈ B, D.le B x y → D.le B y x → x = y
  trans : ∀ {B}, D.block B → ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
    D.le B x y → D.le B y z → D.le B x z
  join : ∀ {B}, D.block B → ∀ x ∈ B, ∀ y ∈ B, ∃ z ∈ B, D.le B x z ∧ D.le B y z ∧
    ∀ w ∈ B, D.le B x w → D.le B y w → D.le B z w
  agree : ∀ {B C}, D.block B → D.block C → ∀ x ∈ B, ∀ y ∈ B, x ∈ C → y ∈ C →
    D.le B x y → D.le C x y

theorem orderedBlocks (h : D.LocalOrders) : System.OrderedBlocks D.system where
  finite b := Set.Finite.preimage (f := fun x : D.Rep => x.val)
    Subtype.val_injective.injOn b.val.finite_toSet
  joint := D.joint
  refl b x hx := h.refl b.property.1 x.val hx
  antisymm b x y hx hy le ge :=
    Subtype.ext (h.antisymm b.property.1 _ hx _ hy le ge)
  trans b x y z hx hy hz := h.trans b.property.1 _ hx _ hy _ hz
  join := by
    intro b x y hx hy
    obtain ⟨z,hz,hxz,hyz,hmin⟩ := h.join b.property.1 x.val hx y.val hy
    exact ⟨⟨z,b.property.2 z hz⟩,hz,hxz,hyz, fun w hw => hmin w.val hw⟩
  reflect b x y hx hy :=
    (D.preserve b.property.1 _ hx _ hy _ _ (D.step_eq x) (D.step_eq y)).mpr
  agree b c x y hx hy hx' hy' :=
    h.agree b.property.1 c.property.1 _ hx _ hy hx' hy'

/-- The decoded quotient is a join-semilattice with finite principal ideals. -/
theorem decoded (h : D.LocalOrders) :
    ∃ s : SemilatticeSup D.system.Decoded,
      (∀ p q, s.le p q ↔ D.system.below p q) ∧
      ∀ p, {q | s.le q p}.Finite :=
  ⟨(D.orderedBlocks h).order,fun _ _ => Iff.rfl,(D.orderedBlocks h).finite_principal⟩

/-- A local closure condition on the list of allowed diagrams. -/
def Subblocks : Prop :=
  ∀ {B}, D.block B → ∀ z ∈ B, ∃ C, D.block C ∧ ∀ x, x ∈ C ↔ x ∈ B ∧ D.le B x z

theorem continuing_subblock (h : D.LocalOrders) (sub : D.Subblocks)
    {b : D.Continuing} {z : D.Rep} (hz : D.system.mem b z) :
    ∃ c : D.Continuing, ∀ x, D.system.mem c x ↔
      D.system.mem b x ∧ D.system.below (D.system.cls x) (D.system.cls z) := by
  obtain ⟨C,hC,eq⟩ := sub b.property.1 z.val hz
  let c : D.Continuing := ⟨C,hC,fun x hx => b.property.2 x ((eq x).mp hx).1⟩
  refine ⟨c,?_⟩
  intro x
  rw [show D.system.mem c x ↔ D.system.mem b x ∧ D.system.localLE b x z from eq x.val]
  exact and_congr_right (fun hx => ((D.orderedBlocks h).local_iff hx hz).symm)

theorem subblock_top (h : D.LocalOrders) (sub : D.Subblocks)
    (b : D.Continuing) (x : D.Rep) (hx : D.system.mem b x) :
    ∃ c, D.system.top c = x := by
  obtain ⟨c,hc⟩ := D.continuing_subblock h sub hx
  have H := D.orderedBlocks h
  have cx := (hc x).mpr ⟨hx,H.reflQ _⟩
  have upper := ((hc _).mp (D.system.topMem c)).2
  have lower := (D.system.whole_ideal c _).mp ⟨x,cx,rfl⟩
  exact ⟨c,D.system.faithful (D.system.topMem c) cx (H.antisymmQ upper lower)⟩

end Data

namespace Data
variable {X Q : Type} (D : Data I X)

/-- Identify the decoded quotient with a common order for the two sides
of the cut. Coverage and restriction follow from cofinal stabilization
and closure of the finite diagrams under principal ideals. -/
def reading (h : D.LocalOrders) (sub : D.Subblocks)
    {below : Q → Q → Prop} (j : D.system.Decoded ≃ Q)
    (ord : ∀ p q, D.system.below p q ↔ below (j p) (j q)) :
    System.Reading D.system below where
  coord := j
  onto := j.surjective
  inj := fun e => j.injective e
  order := ord
  cover p := by
    obtain ⟨b,hb,_⟩ := D.joint p p
    exact ⟨b,hb⟩
  parts := D.subblock_top h sub
  finite b := by
    have hb := (D.orderedBlocks h).finite b
    exact ⟨hb.toFinset.toList,fun x => by rw [Finset.mem_toList,Set.Finite.mem_toFinset]; rfl⟩

end Data
end
end Transfer.Joint

#print axioms Transfer.Joint.Data.finite_joint
#print axioms Transfer.Joint.Data.decoded
#print axioms Transfer.Joint.Data.reading

