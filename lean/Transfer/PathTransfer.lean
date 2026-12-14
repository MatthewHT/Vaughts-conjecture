/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathPair

/-!
# From finite comparisons along paths to a global transport isomorphism

The bounded extension statement is the one obtained from the concrete
first-order scheme. The cut may be taken beyond either stabilization.
-/
namespace Transfer.PathLifting
variable {Y Z : Type} {le : Y → Y → Prop} {canon : ∀ _n k : ℕ, (Fin k → Y) → Z}
  {M N : Base le canon} {g : Maps M N} {m : ℕ}

theorem Through.reverse (s : Through M N g m) : Through N M (flipG g) m := by
  constructor
  · intro i hi
    have c := s.cell i hi
    exact ⟨c.right,c.left,fun y x z => c.unique x z y,fun y z x => c.single x y z,
      fun y x h => (c.child x y h).symm,fun k ys xs h => (c.data k xs ys h).symm⟩
  · intro i hi
    have l := s.link i hi
    exact ⟨fun v u h => (l.parents u v h).symm,fun y x h => (l.path x y h).symm,
      fun v u h hv y x e => (l.side u v h (((s.cell _ hi).child u v h).mpr hv) x y e).symm⟩

theorem Through.closed (s : Through M N g m) : M.Closed (left g) m := by
  refine ⟨fun n h => (s.cell n h).left, fun n hn => ⟨?_,?_⟩⟩
  · rintro z ⟨w,hw⟩ x e
    have h := (s.link n hn).parents z w hw
    rw [e] at h
    cases he : N.parent w with
    | none => rw [he] at h; exact False.elim h
    | some v => rw [he] at h; exact ⟨v,h⟩
  · rintro c hc x ⟨y,hy⟩ z he
    have aux : ∀ v, Rel (g (n+1)) (M.edge c x) v → left g (n+1) z := by
      intro v hv
      rw [he] at hv
      cases v with
      | none => exact False.elim hv
      | some v => exact ⟨v,hv⟩
    rcases hc with rfl | ⟨u,⟨v,hv⟩,hu,rfl⟩
    · exact aux _ ((s.link n hn).path x y hy)
    · exact aux _ ((s.link n hn).side u v hv hu x y hy)

end Transfer.PathLifting

namespace Transfer.Concrete.Spine

open PathLifting
noncomputable section

variable {M N : Model} {K : Menu} {l r : ℕ → ℕ}
  {I J X Y Z : Type} [Preorder I] [Preorder J]
  {D : Joint.Data I X} {E : Joint.Data J Y} {le : Z → Z → Prop}
  {canon : ∀ _n k : ℕ, (Fin k → Z) → Facts} {P : Spine K M} {Q : Spine K N}

def Extension (P : Spine K M) (Q : Spine K N) (l r : ℕ → ℕ) :=
  ∀ m (g : Pairs P Q), Compatible m g l r → ∀ G, P.Cut m G →
    (∀ n, n ≤ m → ∀ x, src g n x → G n x) →
    ∃ h : Pairs P Q, Compatible m h l r ∧
      (∀ n, n ≤ m → ∀ x y, g n x y → h n x y) ∧
      ∀ n, n ≤ m → src h n = G n

structure Uses (P : Spine K M) (l : ℕ → ℕ) (R : Decorated D P.U le canon) : Prop where
  time : R.level = P.time
  child : R.child = P.child
  parent : R.parent = P.pred
  edge : R.edge = P.step
  code : R.code = P.facts l
  closed : R.closed = P.Closed

namespace Uses
variable {A : Decorated D P.U le canon} {B : Decorated E Q.U le canon}
  (p : Uses P l A) (q : Uses Q r B)
include p
set_option maxHeartbeats 2600000

theorem closed_iff {m} {F : ℕ → P.U → Prop} : A.base.Closed F m ↔ P.Cut m F := by
  unfold Base.Closed
  simp only [Decorated.base,p.closed,p.child,p.parent,p.edge]
  rfl

theorem enlargement : BoundedEnlargement A.base := by
  intro m F fin time
  change ℕ → P.U → Prop at F
  have t : ∀ i, i ≤ m → ∀ x, F i x → A.level x = i := time
  rw [p.time] at t
  obtain ⟨G,c,h⟩ := P.bounded m F fin t
  exact ⟨G,(p.closed_iff).mpr c,h⟩

theorem hulls : Hulls A.base := A.closure.hulls p.enlargement A.stabilizes

include q

theorem through {g : Pairs P Q} {m} : Through A.base B.base g m ↔ Compatible m g l r := by
  constructor
  · intro s
    refine ⟨p.closed_iff.mp s.closed,q.closed_iff.mp s.reverse.closed,
      fun n h => (s.cell n h).single,fun n h => (s.cell n h).unique,?_,?_,?_,?_,?_⟩
    · intro n h
      simpa only [Decorated.base,p.child,q.child] using (s.cell n h).child
    · intro n h
      simpa only [Decorated.base,p.code,q.code] using (s.cell n h).data
    · intro n h
      simpa only [Decorated.base,p.parent,q.parent] using (s.link n h).parents
    · intro n h
      simpa only [Decorated.base,p.edge,q.edge] using (s.link n h).path
    · intro n h
      simpa only [Decorated.base,p.child,p.edge,q.edge] using (s.link n h).side
  · intro c
    constructor
    · intro n h
      refine ⟨(p.closed_iff.mpr c.left).1 n h,(q.closed_iff.mpr c.right).1 n h,
        c.single n h,c.unique n h,?_,?_⟩
      · simpa only [Decorated.base,p.child,q.child] using c.child n h
      · simpa only [Decorated.base,p.code,q.code] using c.data n h
    · intro n h
      refine ⟨?_,?_,?_⟩
      · simpa only [Decorated.base,p.parent,q.parent] using c.parent n h
      · simpa only [Decorated.base,p.edge,q.edge] using c.path n h
      · simpa only [Decorated.base,p.child,p.edge,q.edge] using c.side n h

theorem extends_base (ext : P.Extension Q l r) : Extends A.base B.base := by
  intro m g s F cf inc
  obtain ⟨h,c,i,t⟩ := ext m g ((p.through q).mp s) F (p.closed_iff.mp cf) inc
  exact ⟨h,(p.through q).mpr c,i,t⟩

theorem lift (ext : P.Extension Q l r) (back : Q.Extension P r l) :
    Nonempty (TransportIso P Q l r) := by
  obtain ⟨a⟩ := Decorated.listing P.U
  obtain ⟨b⟩ := Decorated.listing Q.U
  obtain ⟨f⟩ := PathLifting.lift (p.extends_base q ext) (q.extends_base p back)
    p.hulls q.hulls a b
  refine ⟨⟨f.map,f.inj,f.onto,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [Decorated.base,p.time,q.time] using f.time
  · simpa only [Decorated.base,p.child,q.child] using f.child
  · simpa only [Decorated.base,p.time,p.code,q.code] using f.data
  · simpa only [Decorated.base,p.time,p.parent,q.parent] using f.parent
  · simpa only [Decorated.base,p.edge,q.edge] using f.path
  · simpa only [Decorated.base,p.child,p.time,p.edge,q.edge] using f.side

end Uses
end
end Transfer.Concrete.Spine
#print axioms Transfer.Concrete.Spine.Uses.lift

