/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Admissible
import Transfer.Reindex
import Transfer.GlueDistance
import Mathlib.Data.Fintype.EquivFin

/-!
# Attaching one requested finite diagram

Keep the old numbering below the old top. Reuse exactly the vertices
specified by the identification and give every other vertex a fresh
number. The new top follows the last fresh number. The order is the
union of the two orders, with a new greatest vertex. Restriction to
either side recovers the full predecessor sets on that side.
-/

namespace Transfer.Normal.Admission.Glue

open Construction Schedule
open Audit.Attachments (Upper Side Overlap)

universe u
variable {A : Type} {S : Shape A} {B : Diagram A} {p : B.U → ℕ → Prop}

theorem Shape_pred {x y : ℕ} (h : S.r x y) (hy : y < S.n) : x < S.n :=
  lt_of_le_of_ne (S.mem h).1 (fun e =>
    hy.ne (S.antisymm (S.top hy.le) (e ▸ h : S.r S.n y)))

/-- Data for one attachment. The map `f` is used only on the finite
principal ideal of B. -/
structure Placement (S : Shape A) (B : Diagram A) (p : B.U → ℕ → Prop) where
  law : B.Laws
  iden : Identify B S.frame p
  inside : ∀ {x y}, p x y → B.r x B.top ∧ y < S.n
  N : ℕ
  grows : S.n ≤ N
  count : N ≤ S.n + B.size
  f : B.U → ℕ
  bound : ∀ {x}, B.r x B.top → f x < N
  agree : ∀ {x y}, p x y → f x = y
  prior : ∀ {x}, B.r x B.top → f x < S.n → p x (f x)
  inj : ∀ {x y}, B.r x B.top → B.r y B.top → f x = f y → x = y
  cover : ∀ y, S.n ≤ y → y < N → ∃ x, B.r x B.top ∧ f x = y

theorem place (law : B.Laws) (idn : Identify B S.frame p)
    (inside : ∀ x y, p x y → B.r x B.top ∧ S.r y S.n ∧ y ≠ S.n) :
    Nonempty (Placement S B p) := by
  classical
  have mem {x y} (h : p x y) : B.r x B.top ∧ y < S.n :=
    ⟨(inside x y h).1, lt_of_le_of_ne (S.mem (inside x y h).2.1).1 (inside x y h).2.2⟩
  have single {x y z} (h : p x y) (g : p x z) : y = z :=
    S.antisymm ((idn.order h g).mp (law.refl _ (mem h).1))
      ((idn.order g h).mp (law.refl _ (mem h).1))
  let F := B.finite.toFinset.filter (fun x => ¬ ∃ y, p x y)
  have fresh {x} : x ∈ F ↔ B.r x B.top ∧ ¬ ∃ y, p x y :=
    Finset.mem_filter.trans (and_congr B.finite.mem_toFinset Iff.rfl)
  let e : F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let f (x : B.U) := if h : x ∈ F then S.n + (e ⟨x,h⟩).val else
    if h : ∃ y, p x y then h.choose else 0
  have fnew (x) (h : x ∈ F) : f x = S.n + (e ⟨x,h⟩).val := by
    simp only [f, dite_eq_left h]
  have fold {x y} (hp : p x y) : f x = y := by
    have hx : x ∉ F := fun h => (fresh.mp h).2 ⟨y,hp⟩
    have hy : ∃ z, p x z := ⟨y,hp⟩
    simp only [f, dite_eq_right hx, dite_eq_left hy]
    exact single hy.choose_spec hp
  have prior {x} (hx : B.r x B.top) (ho : f x < S.n) : p x (f x) := by
    by_cases h : ∃ y, p x y
    · obtain ⟨y,hy⟩ := h
      rw [fold hy]
      exact hy
    · rw [fnew x (fresh.mpr ⟨hx,h⟩)] at ho
      exact (Nat.not_lt_of_le (Nat.le_add_right _ _) ho).elim
  refine ⟨⟨law,idn,fun h => mem h,S.n + F.card,Nat.le_add_right _ _,
    Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset _ _)) _,f,
    ?_,fun h => fold h,fun h => prior h,?_,?_⟩⟩
  · intro x hx
    by_cases h : ∃ y, p x y
    · obtain ⟨y,hy⟩ := h
      rw [fold hy]
      exact lt_of_lt_of_le (mem hy).2 (Nat.le_add_right _ _)
    · have h' := fresh.mpr ⟨hx,h⟩
      rw [fnew x h']
      exact Nat.add_lt_add_left (e ⟨x,h'⟩).isLt _
  · intro x y hx hy hxy
    by_cases old : f x < S.n
    · have h1 := prior hx old
      have h2 := prior hy (hxy ▸ old)
      have lt := (mem h1).2
      rw [← hxy] at h2
      exact law.antisymm hy ((idn.order h1 h2).mpr (S.refl lt.le))
        ((idn.order h2 h1).mpr (S.refl lt.le))
    · have xx : x ∈ F := fresh.mpr ⟨hx,fun ⟨_,h⟩ => old ((fold h).symm ▸ (mem h).2)⟩
      have yy : y ∈ F := fresh.mpr ⟨hy,fun ⟨_,h⟩ => old ((hxy.trans (fold h)).symm ▸ (mem h).2)⟩
      rw [fnew x xx, fnew y yy] at hxy
      exact congrArg Subtype.val (e.injective (Fin.ext (Nat.add_left_cancel hxy)))
  · intro y hy hN
    let j : Fin F.card := ⟨y - S.n, by omega⟩
    let b := e.symm j
    refine ⟨b.val,(fresh.mp b.property).1,?_⟩
    rw [fnew _ b.property]
    change S.n + (e (e.symm j)).val = y
    rw [e.apply_symm_apply]
    exact Nat.add_sub_of_le hy

namespace Placement

variable (G : Placement S B p)
include G

theorem closed_dom {a b : B.U} {y} (hab : B.r a b) (hb : p b y) :
    ∃ x, p a x := by
  rcases G.iden.dom with empty | ⟨t, ⟨z,hz⟩, ht⟩
  · exact (empty b ⟨y,hb⟩).elim
  · exact (ht a).mpr (G.law.trans (G.inside hz).1 hab ((ht b).mp ⟨y,hb⟩))

theorem closed_cod {x y : ℕ} {b} (hxy : S.r x y) (hb : p b y) :
    ∃ a, p a x := by
  rcases G.iden.cod with empty | ⟨t, _, ht⟩
  · exact (empty y ⟨b,hb⟩).elim
  · exact (ht x).mpr (S.trans hxy ((ht y).mp ⟨b,hb⟩))

def R (x y : ℕ) : Prop :=
  (x ≤ G.N ∧ y = G.N) ∨ (y < S.n ∧ S.r x y) ∨
    ∃ a b, B.r b B.top ∧ B.r a b ∧ G.f a = x ∧ G.f b = y

theorem old {y} (hy : y < S.n) (x : ℕ) : G.R x y ↔ S.r x y := by
  constructor
  · rintro (h | h | ⟨a,b,hb,hab,rfl,rfl⟩)
    · exact ((lt_of_lt_of_le hy G.grows).ne h.2).elim
    · exact h.2
    · have pb := G.prior hb hy
      obtain ⟨z,hz⟩ := G.closed_dom hab pb
      rw [G.agree hz]
      exact (G.iden.order hz pb).mp hab
  · exact fun h => Or.inr (Or.inl ⟨hy,h⟩)

theorem down {b} (hb : B.r b B.top) (z : ℕ) :
    G.R z (G.f b) ↔ ∃ a, B.r a b ∧ z = G.f a := by
  constructor
  · rintro (h | ⟨ho,h⟩ | ⟨a,c,hc,hac,rfl,hcb⟩)
    · exact ((G.bound hb).ne h.2).elim
    · have pb := G.prior hb ho
      obtain ⟨a,ha⟩ := G.closed_cod h pb
      exact ⟨a,(G.iden.order ha pb).mpr h,(G.agree ha).symm⟩
    · exact ⟨a,(G.inj hc hb hcb) ▸ hac,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact Or.inr (Or.inr ⟨a,b,hb,ha,rfl,rfl⟩)

theorem active {a b} (ha : B.r a b) (hb : B.r b B.top) : B.r a B.top :=
  G.law.trans G.law.root ha hb

theorem on_copy {a b} (ha : B.r a B.top) (hb : B.r b B.top) :
    G.R (G.f a) (G.f b) ↔ B.r a b := by
  rw [G.down hb]
  constructor
  · rintro ⟨u,hu,he⟩
    exact (G.inj ha (G.active hu hb) he).symm ▸ hu
  · exact fun h => ⟨a,h,rfl⟩

theorem mem {x y} (h : G.R x y) : x ≤ G.N ∧ y ≤ G.N := by
  rcases h with ⟨hx,rfl⟩ | ⟨hy,h⟩ | ⟨a,b,hb,hab,rfl,rfl⟩
  · exact ⟨hx,le_rfl⟩
  · exact ⟨(S.mem h).1.trans G.grows,hy.le.trans G.grows⟩
  · exact ⟨(G.bound (G.active hab hb)).le,(G.bound hb).le⟩

theorem top {x} (hx : x ≤ G.N) : G.R x G.N := Or.inl ⟨hx,rfl⟩

theorem cases_lt {x} (hx : x < G.N) :
    x < S.n ∨ ∃ b, B.r b B.top ∧ G.f b = x :=
  (lt_or_ge x S.n).imp_right fun h => G.cover x h hx

theorem refl {x} (hx : x ≤ G.N) : G.R x x := by
  rcases hx.eq_or_lt with eq | lt
  · exact Or.inl ⟨hx,eq⟩
  rcases G.cases_lt lt with ho | ⟨b,hb,rfl⟩
  · exact (G.old ho _).mpr (S.refl ho.le)
  · exact (G.on_copy hb hb).mpr (G.law.refl _ hb)

theorem pred {x y : ℕ} (h : G.R x y) (hy : y < G.N) : x < G.N := by
  rcases G.cases_lt hy with old | ⟨b,hb,rfl⟩
  · exact lt_of_lt_of_le (Shape_pred ((G.old old _).mp h) old) G.grows
  · obtain ⟨a,ha,rfl⟩ := (G.down hb x).mp h
    exact G.bound (G.active ha hb)

theorem trans {x y z} (hxy : G.R x y) (hyz : G.R y z) : G.R x z := by
  rcases (G.mem hyz).2.eq_or_lt with rfl | lt
  · exact G.top (G.mem hxy).1
  rcases G.cases_lt lt with old | ⟨b,hb,rfl⟩
  · have yz := (G.old old _).mp hyz
    have xy := (G.old (Shape_pred yz old) _).mp hxy
    exact (G.old old _).mpr (S.trans xy yz)
  · obtain ⟨a,ha,rfl⟩ := (G.down hb _).mp hyz
    obtain ⟨c,hc,rfl⟩ := (G.down (G.active ha hb) _).mp hxy
    exact (G.down hb _).mpr ⟨c,G.law.trans hb hc ha,rfl⟩

theorem antisymm {x y} (hxy : G.R x y) (hyx : G.R y x) : x = y := by
  rcases (G.mem hxy).2.eq_or_lt with rfl | lt
  · exact (G.mem hxy).1.eq_or_lt.resolve_right (fun h => (lt_irrefl _ (G.pred hyx h)))
  rcases G.cases_lt lt with old | ⟨b,hb,rfl⟩
  · have xy := (G.old old _).mp hxy
    exact S.antisymm xy ((G.old (Shape_pred xy old) _).mp hyx)
  · obtain ⟨a,ha,rfl⟩ := (G.down hb _).mp hxy
    have ha' := G.active ha hb
    exact congrArg G.f (G.law.antisymm hb ha ((G.on_copy hb ha').mp hyx))

noncomputable def labels (x : ℕ) : List A := by
  classical
  exact if h : ∃ b, B.r b B.top ∧ G.f b = x then B.l h.choose else S.l x

theorem marks {b} (hb : B.r b B.top) : G.labels (G.f b) = B.l b := by
  have he : ∃ a, B.r a B.top ∧ G.f a = G.f b := ⟨b,hb,rfl⟩
  rw [labels, dite_eq_left he]
  exact congrArg B.l (G.inj he.choose_spec.1 hb he.choose_spec.2)

theorem old_marks {x} (hx : x < S.n) : G.labels x = S.l x := by
  unfold labels
  split
  · rename_i h
    have hp := G.prior h.choose_spec.1 (h.choose_spec.2.symm ▸ hx)
    exact (G.iden.labels hp).trans (congrArg S.l h.choose_spec.2)
  · rfl

theorem mono {x y} (ne : y ≠ G.N) (h : G.R x y) : ∀ a ∈ G.labels x, a ∈ G.labels y := by
  rcases G.cases_lt (lt_of_le_of_ne (G.mem h).2 ne) with old | ⟨b,hb,rfl⟩
  · have xy := (G.old old _).mp h
    rw [G.old_marks (Shape_pred xy old),G.old_marks old]
    exact S.mono old.ne xy
  · obtain ⟨a,ha,rfl⟩ := (G.down hb _).mp h
    rw [G.marks (G.active ha hb),G.marks hb]
    exact G.law.mono hb ha

def image (x : ℕ) := ∃ b, B.r b B.top ∧ G.f b = x

theorem left_side : Side G.R (fun x => x < S.n) := by
  constructor
  · exact fun h h' => Shape_pred ((G.old h _).mp h') h
  · intro x y z hz upper
    have xz := (G.old hz x).mp upper.1
    have yz := (G.old hz y).mp upper.2
    obtain ⟨j,hx,hy,hj⟩ := S.join (S.mem xz).1 (S.mem yz).1
    have lt := Shape_pred (hj z xz yz) hz
    refine ⟨j,lt,⟨(G.old lt _).mpr hx,(G.old lt _).mpr hy⟩,?_⟩
    intro u hu hu'
    exact (G.old hu _).mpr (hj u ((G.old hu _).mp hu'.1) ((G.old hu _).mp hu'.2))

theorem right_side : Side G.R G.image := by
  constructor
  · rintro x _ ⟨b,hb,rfl⟩ h
    obtain ⟨a,ha,rfl⟩ := (G.down hb _).mp h
    exact ⟨a,G.active ha hb,rfl⟩
  · rintro x y _ ⟨b,hb,rfl⟩ upper
    obtain ⟨a,ha,rfl⟩ := (G.down hb _).mp upper.1
    obtain ⟨c,hc,rfl⟩ := (G.down hb _).mp upper.2
    have ha' := G.active ha hb
    have hc' := G.active hc hb
    obtain ⟨j,hj,haj,hcj,least⟩ := G.law.joins a c ha' hc'
    refine ⟨G.f j,⟨j,hj,rfl⟩,
      ⟨(G.on_copy ha' hj).mpr haj,(G.on_copy hc' hj).mpr hcj⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩ h
    exact (G.on_copy hj hu).mpr (least u hu ((G.on_copy ha' hu).mp h.1)
      ((G.on_copy hc' hu).mp h.2))

theorem overlap : Overlap G.R (fun x => x < S.n) G.image := by
  rintro _ _ hx ⟨a,ha,rfl⟩ hy ⟨b,hb,rfl⟩
  rcases G.iden.cod with empty | ⟨u,⟨c,hc⟩,hu⟩
  · exact (empty _ ⟨a,G.prior ha hx⟩).elim
  have lt := (G.inside hc).2
  exact ⟨u,lt,⟨c,(G.inside hc).1,G.agree hc⟩,
    (G.old lt _).mpr ((hu _).mp ⟨a,G.prior ha hx⟩),
    (G.old lt _).mpr ((hu _).mp ⟨b,G.prior hb hy⟩)⟩

private theorem from_side {L H : ℕ → Prop} (left : Side G.R L) (right : Side G.R H)
    (both : Overlap G.R L H) (cover : ∀ w, w < G.N → L w ∨ H w)
    {x y z} (hz : L z) (upper : Upper G.R x y z) : ∃ j, Join G.R x y j := by
  obtain ⟨j,_,uj,least⟩ := left.joins hz upper
  refine ⟨j,uj.1,uj.2,?_⟩
  intro w xw yw
  rcases (G.mem xw).2.eq_or_lt with rfl | lt
  · exact G.top (G.mem uj.1).2
  rcases cover w lt with lw | hw
  · exact least w lw ⟨xw,yw⟩
  obtain ⟨u,lu,hu,uu⟩ := both x y
    (left.down hz upper.1) (right.down hw xw) (left.down hz upper.2) (right.down hw yw)
  obtain ⟨k,_,uk,least'⟩ := right.joins hw ⟨xw,yw⟩
  have lk := left.down lu (least' u hu uu)
  exact G.trans (least k lk uk) (least' w hw ⟨xw,yw⟩)

theorem join {x y : ℕ} (hx : x ≤ G.N) (hy : y ≤ G.N) : ∃ j, Join G.R x y j := by
  by_cases h : ∃ z, z < G.N ∧ Upper G.R x y z
  · obtain ⟨z,hz,u⟩ := h
    rcases G.cases_lt hz with a | b
    · exact G.from_side G.left_side G.right_side G.overlap (fun _ => G.cases_lt) a u
    · have swap : Overlap G.R G.image (fun x => x < S.n) := by
        intro i j ia ib ja jb
        obtain ⟨k,ka,kb,hk⟩ := G.overlap i j ib ia jb ja
        exact ⟨k,kb,ka,hk⟩
      exact G.from_side G.right_side G.left_side swap (fun _ h => (G.cases_lt h).symm) b u
  · refine ⟨G.N,G.top hx,G.top hy,?_⟩
    intro w xw yw
    rcases (G.mem xw).2.eq_or_lt with rfl | lt
    · exact G.top le_rfl
    · exact (h ⟨w,lt,xw,yw⟩).elim

noncomputable def shape : Shape A where
  n := G.N
  r := G.R
  l := G.labels
  mem := G.mem
  top := G.top
  refl := G.refl
  antisymm := G.antisymm
  trans := G.trans
  join := G.join
  mono := G.mono

theorem copy : Copy B G.shape.frame G.N p := by
  let q (a : B.U) (y : ℕ) := B.r a B.top ∧ G.f a = y
  have dom (a) : (∃ y, q a y) ↔ B.r a B.top :=
    ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨_,h,rfl⟩⟩
  refine ⟨q,⟨Or.inr ⟨B.top,(dom _).mpr G.law.root,dom⟩,?_,?_,?_⟩,
    fun _ _ h => ⟨(G.inside h).1,G.agree h⟩,dom,?_⟩
  · refine Or.inr ⟨G.f B.top,⟨B.top,G.law.root,rfl⟩,?_⟩
    intro y
    change (∃ a, q a y) ↔ G.R y (G.f B.top)
    rw [G.down G.law.root]
    exact exists_congr (fun a => and_congr_right (fun _ => eq_comm))
  · rintro a b _ _ ⟨ha,rfl⟩ ⟨hb,rfl⟩
    exact (G.on_copy ha hb).symm
  · rintro a _ ⟨ha,rfl⟩
    exact (G.marks ha).symm
  · rintro a _ ⟨ha,rfl⟩
    exact ⟨G.top (G.bound ha).le,(G.bound ha).ne⟩

theorem cross (x y : ℕ) (hx : x < S.n) (hy : S.n ≤ y) (hy' : y < G.N)
    (hxy : G.R x y) : ∃ b, p b x := by
  obtain ⟨b,hb,rfl⟩ := G.cover y hy hy'
  obtain ⟨a,ha,rfl⟩ := (G.down hb _).mp hxy
  exact ⟨a,G.prior (G.active ha hb) hx⟩

theorem lower (hl : ∀ a ∈ B.l B.top, a ∈ S.frame.lower S.n) :
    G.shape.frame.lower G.N ⊆ S.frame.lower S.n := by
  rintro a ⟨x,hx,ne,ha⟩
  change a ∈ G.labels x at ha
  rcases G.cases_lt (lt_of_le_of_ne (G.mem hx).1 ne) with old | ⟨b,hb,rfl⟩
  · rw [G.old_marks old] at ha
    exact ⟨x,S.top old.le,old.ne,ha⟩
  · rw [G.marks hb] at ha
    exact hl _ (G.law.mono G.law.root hb _ ha)

theorem old_code {x : ℕ} (hx : x < S.n) :
    ideal G.R G.labels x = ideal S.r S.l x := by
  ext z
  change (G.R z.1 x ∧ z.2.1 = G.labels z.1 ∧ z.2.2 = fun y => G.R y z.1) ↔
    (S.r z.1 x ∧ z.2.1 = S.l z.1 ∧ z.2.2 = fun w => S.r w z.1)
  rw [G.old hx]
  apply and_congr_right
  intro hz
  have hy := Shape_pred hz hx
  rw [G.old_marks hy, show (fun w => G.R w z.1) = (fun w => S.r w z.1)
    from funext fun w => propext (G.old hy w)]

end Placement

variable {R : ℕ → Type u} {σ : Formula R 0} (E : Table (Name σ) A) (c : Codes σ)

/-- The attachment is available for every pending request, even if some
other copy of that request has already been installed. -/
theorem can_glue : CanGlue E c := by
  intro P U B had p hp inside far hl _
  have law := had
  rw [Admissible] at law
  obtain ⟨G⟩ := place law.1 hp inside
  have old (x : ℕ) (hx : x < G.N) : test E c x (ideal G.R G.labels x) := by
    rcases G.cases_lt hx with h | ⟨b,hb,rfl⟩
    · rw [G.old_code h]
      exact U.old x h
    · exact test_of_embedding had G.f G.R G.labels G.inj G.down G.marks hb
  let T : Stage E c P :=
    { S := G.shape
      old := old
      bound := U.bound.trans G.grows
      rel := fun x hx y => (G.old (lt_of_lt_of_le hx U.bound) y).trans (U.rel x hx y)
      marks := fun x hx => (G.old_marks (lt_of_lt_of_le hx U.bound)).trans (U.marks x hx) }
  have dist := glue_distance (S := U.S) (T := G.shape) (B.size_pos law.1)
    far G.grows G.count (fun _ => G.old) G.cross
  exact ⟨T,⟨G.grows,fun _ => G.old,fun _ => G.old_marks,G.lower hl,dist.1,dist.2⟩,G.copy⟩

theorem top_step [Nonempty A] (requests : Requests σ E) :
    TopStep (test E c) :=
  top_step_of_glue E c requests (can_glue E c)

/-- Every nonempty countable model admits a chart with precisely the
given labels and with all the tests of Definition 2.1. -/
theorem present [Nonempty A] [Countable A] (M : Table R A) (model : σ.eval M Fin.elim0) :
    ∃ (s : SemilatticeSup ℕ) (X : @Lift.Chart ℕ A s),
      @Valid A ℕ R σ (expand σ M) c s X :=
  present_of_glue c M model (can_glue _ c)

end Transfer.Normal.Admission.Glue

#print axioms Transfer.Normal.Admission.Glue.can_glue
#print axioms Transfer.Normal.Admission.Glue.top_step
#print axioms Transfer.Normal.Admission.Glue.present
