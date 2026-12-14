/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeLayout

/-!
# Transport on a placed finite diagram
-/

namespace Transfer.Tree.Relabel.Sample
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

variable {U V I : Type} [LinearOrder I] {F : Frame U I} {D : Description}
  {y : D.Slots → Name U V} {v : U} {K : Menu} {z : Fin D.p → I}
  (s : Sample F K D z y) (base : TupleCode V Colour)

def move (v : U) :=
  Scene.move s.M (F.level v-2) (s.home v)

include s in
theorem second (_edge : hasNode y v) {x} (hx : hasPoint y (F.parent v) x)
    (pos : 0 < F.level v) : 2 ≤ F.level v := by
  have := (s.placement.point_node hx).2
  have := F.step v pos
  omega

/-- The source and target in the scene have indices one below the
actual levels, and the names of both agree. -/
theorem routed (edge : hasNode y v) (pos : 2 ≤ F.level v) :
    ∃ w : Scene.Vertex s.M, s.scene.board.Edge s.scene.frame w ∧
      w.1 = F.level v - 1 ∧ w.2.val = s.home v ∧
      (s.scene.frame.parent w).1 = F.level (F.parent v) - 1 ∧
      (s.scene.frame.parent w).2.val = s.home (F.parent v) ∧
      s.scene.board.edge w = s.move v := by
  obtain ⟨i,e⟩ := edge
  have pos' : 0 < F.level v := by omega
  have hv := s.placement.level e
  have hp := F.step v pos'
  let n := F.level v - 2
  have eq : F.level v = n + 2 := by unfold n; omega
  let b : Skeleton.Level s.M (n+2) := ⟨s.home v,by rw [← eq]; exact s.typed e⟩
  have old := s.copy.2.2.1.2.2.1 i (by omega)
  have eh : Concrete.parent s.M (n+1) (s.home v) (s.home (F.parent v)) := by
    rw [s.on_node e,s.on_node (s.placement.up e pos'),show n+1 = D.level i-1 by omega]
    exact old
  have actual := (s.scene.tree (n+1)).2.1 b.val _ _
    ((s.scene.tree (n+1)).1 b.val b.property).choose_spec eh
  refine ⟨⟨n+1,b⟩,⟨trivial,Nat.zero_lt_succ _⟩,?_,rfl,?_,actual,rfl⟩
  · change n+1 = _
    omega
  · change n = _
    omega

theorem to_scene (edge : hasNode y v) (pos : 0 < F.level v) :
    ∃ w : Scene.Vertex s.M, w.1 = F.level v - 1 ∧ w.2.val = s.home v := by
  obtain ⟨i,e⟩ := edge
  exact ⟨⟨F.level v-1,⟨s.home v,by rw [Nat.sub_add_cancel pos]; exact s.typed e⟩⟩,rfl,rfl⟩

theorem target (edge : hasNode y v) (pos : 2 ≤ F.level v)
    {x b} (hx : hasPoint y (F.parent v) x)
    (m : s.move v (s.name (F.parent v) x) = some b) :
    ∃ a, hasPoint y v a ∧ s.name v a = b := by
  obtain ⟨i,e⟩ := edge
  obtain ⟨r,hr⟩ := hx
  apply ((s.naming e).ran b).mp
  rw [move,s.placement.level e,s.on_node e,s.on_point hr] at m
  exact s.copy.edge_target s.scene i (by rw [← s.placement.level e]; exact pos)
    (s.scene.move_iff.mp m)

theorem edge_iff (h : hasNode y v) (pos : 2 ≤ F.level v)
    {x a} (hx : hasPoint y (F.parent v) x) :
    (s.board base).edge v x = some a ↔ hasPoint y v a ∧
      s.move v (s.name (F.parent v) x) = some (s.name v a) := by
  have eq : (s.board base).edge v x =
      (s.move v (s.name (F.parent v) x)).bind (dec s.f) := ite_eq_left pos
  rw [eq]
  constructor
  · intro e
    cases m : s.move v (s.name (F.parent v) x) with
    | none => rw [m] at e; contradiction
    | some b =>
      obtain ⟨a',ha',rfl⟩ := s.target h pos hx m
      rw [m] at e
      change dec s.f (s.name v a') = some a at e
      rw [s.restore ha'] at e
      cases e
      exact ⟨ha',rfl⟩
  · rintro ⟨ha,m⟩
    rw [m]
    exact s.restore ha

theorem live_map (h : hasNode y v) (pos : 2 ≤ F.level v)
    {X} (hx : Within (hasPoint y (F.parent v)) X) :
    s.push (F.parent v) (live ((s.board base).edge v) X) =
      live (s.move v) (s.push (F.parent v) X) := by
  ext z
  rw [mem_live]
  constructor
  · intro hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
    obtain ⟨ha,a,e⟩ := mem_live.mp hx'
    exact ⟨mem_image_of_mem _ ha,_,((s.edge_iff base h pos (hx _ ha)).mp e).2⟩
  · rintro ⟨hz,b,m⟩
    obtain ⟨x,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha',rfl⟩ := s.target h pos (hx _ ha) m
    have e := (s.edge_iff base h pos (hx _ ha)).mpr ⟨ha',m⟩
    exact mem_image_of_mem _ (mem_live.mpr ⟨ha,a,e⟩)

theorem out_map (h : hasNode y v) (pos : 2 ≤ F.level v)
    {X} (hx : Within (hasPoint y (F.parent v)) X) :
    s.push v (out ((s.board base).edge v) X) =
      out (s.move v) (s.push (F.parent v) X) := by
  ext z
  rw [mem_out]
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx',e⟩ := mem_out.mp ha
    exact ⟨_,mem_image_of_mem _ hx',((s.edge_iff base h pos (hx _ hx')).mp e).2⟩
  · rintro ⟨b,hb,m⟩
    obtain ⟨x,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨a,ha',rfl⟩ := s.target h pos (hx _ ha) m
    have e := (s.edge_iff base h pos (hx _ ha)).mpr ⟨ha',m⟩
    exact mem_image_of_mem _ (mem_out.mpr ⟨x,ha,e⟩)

theorem out_within (h : hasNode y v) (pos : 2 ≤ F.level v)
    {X} (hx : Within (hasPoint y (F.parent v)) X) :
    Within (hasPoint y v) (out ((s.board base).edge v) X) := by
  intro a ha
  obtain ⟨x,hx',e⟩ := mem_out.mp ha
  exact ((s.edge_iff base h pos (hx _ hx')).mp e).1

theorem mark_transfer {w : Scene.Vertex s.M} (ew : w.1 = F.level v-1)
    (eh : w.2.val = s.home v) {X} (hx : Within (hasPoint y v) X) :
    s.mark v X ↔ s.scene.board.block w (s.push v X) := by
  change _ ↔ numbered s.M w.1 w.2.val _
  rw [eh,ew,mark,and_iff_right hx]

theorem tag {w : Scene.Vertex s.M} (ew : w.1 = F.level v-1)
    (_eh : w.2.val = s.home v) {X} (h : s.mark v X)
    {k} {x : Fin (k+1) → V} (hx : ∀ i, x i ∈ X) :
    ((s.board base).code v k x).1 = s.scene.board.code w k (s.name v ∘ x) := by
  rw [(s.code_here base h k x hx).1]
  change _ = Concrete.tags s.M w.1 k _
  rw [ew]

theorem comparison {w : Scene.Vertex s.M} (ew : w.1 = F.level v-1)
    (eh : w.2.val = s.home v) {X} (h : s.mark v X)
    {k} {x : Fin (k+1) → V} (hx : ∀ i, x i ∈ X) :
    ((s.board base).code v k x).2 =
    s.scene.ordered.code w 1 (pair (s.name v (x 0)) (s.name v (x (Fin.last k)))) := by
  change (readCode s.scene (F.level v-1) (s.home v) (s.name v) base k x).2 =
    s.scene.relates w.1 w.2.val _ _
  rw [readCode,ite_eq_left (s.mark_on h hx),eh,ew]
  rfl

theorem transports (laws : K.Laws) {X} (ev : (s.board base).Edge F v)
    (h : s.mark (F.parent v) X) : (s.board base).Transports F v X := by
  obtain ⟨a,ha⟩ := s.listed base h laws
  have pos := s.second ev.1 (h.1 _ ha) ev.2
  obtain ⟨w,e,wt,wh,pt,ph,mv⟩ := s.routed ev.1 pos
  have hb := (s.mark_transfer pt ph h.1).mp h
  have tr := (s.scene.valid laws).map e hb
  have target : (out ((s.board base).edge v) X).Nonempty →
      s.mark v (out ((s.board base).edge v) X) := by
    intro ne
    apply (s.mark_transfer wt wh (s.out_within base ev.1 pos h.1)).mpr
    have hn : (s.push v (out ((s.board base).edge v) X)).Nonempty := ne.image _
    rw [s.out_map base ev.1 pos h.1,← mv] at hn ⊢
    exact tr.target hn
  constructor
  · intro ne
    have hi : Within (hasPoint y (F.parent v)) (live ((s.board base).edge v) X) :=
      h.1.mono (Finset.filter_subset (fun x => (((s.board base).edge v) x).isSome = true) X)
    apply (s.mark_transfer pt ph hi).mpr
    have hn : (s.push (F.parent v) (live ((s.board base).edge v) X)).Nonempty := ne.image _
    rw [s.live_map base ev.1 pos h.1,← mv] at hn ⊢
    exact tr.closed hn
  · exact target
  · intro x hx y hy z ex ey
    apply s.injective _ (h.1 _ hx) (h.1 _ hy)
    apply tr.inj _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (s.name v z)
    · rw [mv]; exact ((s.edge_iff base ev.1 pos (h.1 _ hx)).mp ex).2
    · rw [mv]; exact ((s.edge_iff base ev.1 pos (h.1 _ hy)).mp ey).2
  · intro k x y hx maps
    have into (i) : y i ∈ out ((s.board base).edge v) X :=
      mem_out.mpr ⟨x i,hx i,maps i⟩
    have ht := target ⟨_,into 0⟩
    have image (i) : (s.name (F.parent v) ∘ x) i ∈ s.push (F.parent v) X :=
      mem_image_of_mem _ (hx i)
    have move' (i) : s.scene.board.edge w (s.name (F.parent v) (x i)) = some (s.name v (y i)) :=
      (congrFun mv _).trans ((s.edge_iff base ev.1 pos (h.1 _ (hx i))).mp (maps i)).2
    apply Prod.ext
    · rw [s.tag base pt ph h hx,s.tag base wt wh ht into]
      exact tr.code k _ _ image move'
    · rw [s.comparison base pt ph h hx,s.comparison base wt wh ht into]
      apply ((s.scene.order_valid laws).map e hb).code
      · intro j
        unfold pair
        split
        · exact image 0
        · exact image _
      · intro j
        unfold pair
        split
        · exact move' 0
        · exact move' _

theorem valid (laws : K.Laws) : (s.board base).Valid F := by
  apply (s.numeric base laws).board_valid
  constructor
  · exact fun {_ _} h => (s.placement.point_node h).1
  · rintro v ⟨⟨i,e⟩,pos⟩
    exact ⟨_,s.placement.up e pos⟩
  · intro v x a edge hx m
    exact ((s.edge_iff base edge.1 (s.second edge.1 hx edge.2) hx).mp m).1
  · exact s.transports base laws

end
end Transfer.Tree.Relabel.Sample

#print axioms Transfer.Tree.Relabel.Sample.valid

