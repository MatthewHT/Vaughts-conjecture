/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Ideals
import Transfer.LateCut

/-!
# Matching a continuing block above a prescribed finite match

Use the actual quotient and the maps on representatives of §5. A reading
identifies the quotient on one side with a common order Q. This allows
the two directions of the back-and-forth to use exactly the same lemma.
-/

namespace Audit.Ideals.System

open Audit.LateCut

variable {X Y B C Q : Type} {S : System X B} {T : System Y C}
  {le : Q → Q → Prop}

structure Reading (S : System X B) (le : Q → Q → Prop) where
  coord : S.Decoded → Q
  onto : ∀ q, ∃ p, coord p = q
  inj : ∀ {p q}, coord p = coord q → p = q
  order : ∀ p q, S.below p q ↔ le (coord p) (coord q)
  cover : ∀ p, ∃ b, S.occurs b p
  parts : ∀ b x, S.mem b x → ∃ d, S.top d = x
  finite : ∀ b, ∃ l : List X, ∀ x, x ∈ l ↔ S.mem b x

variable (S) in
def atLevel (n : Nat) (x : X) := walk S.step (n - S.level x) x

variable (S) in
def height (b : B) := S.level (S.top b)

variable (S) in
def later (b : B) (m : Nat) := walk S.up (m - S.height b) b

theorem atLevel_eq {x y : X} (h : S.cls x = S.cls y) :
    ∃ n, ∀ m, n ≤ m → S.atLevel m x = S.atLevel m y := by
  obtain ⟨i,j,e⟩ := S.merged h
  have eq := congrArg S.level e
  rw [S.walk_level,S.walk_level] at eq
  refine ⟨S.level x + i, fun m hm => ?_⟩
  unfold atLevel
  rw [show m - S.level x = m - (S.level x + i) + i by omega,
    show m - S.level y = m - (S.level x + i) + j by omega,
    walk_add,walk_add,e]

theorem height_later {b : B} {m : Nat} (h : S.height b ≤ m) :
    S.height (S.later b m) = m := by
  have hm := S.walk_mem (m - S.height b) (S.topMem b)
  have eq := S.sameLevel _ _ _ (S.topMem _) hm
  change S.height (S.later b m) = _ at eq
  rw [S.walk_level] at eq
  unfold height at *
  omega

theorem push_eq (b : B) (m : Nat) :
    push (S.atLevel m) (S.mem b) = S.mem (S.later b m) := by
  funext y
  apply propext
  constructor
  · rintro ⟨x,hx,rfl⟩
    unfold atLevel
    rw [S.sameLevel _ _ _ hx (S.topMem b)]
    exact S.walk_mem _ hx
  · intro h
    obtain ⟨x,hx,e⟩ := S.walk_onto (m - S.height b) b y h
    refine ⟨x,hx,?_⟩
    unfold atLevel
    rw [S.sameLevel _ _ _ hx (S.topMem b)]
    exact e

theorem later_succ {b : B} {m : Nat} (h : S.height b ≤ m) :
    S.later b (m+1) = S.up (S.later b m) := by
  unfold later
  rw [show m + 1 - S.height b = (m - S.height b) + 1 by omega,walk]

namespace Reading

variable (r : Reading S le) (s : Reading T le)

def label (x : X) := r.coord (S.cls x)

/-- The local subblock axiom only has to supply the right top.
Its vertex set follows from the order on the quotient. -/
theorem part {b : B} {x : X} (h : S.mem b x) :
    ∃ d, S.height d = S.height b ∧
      (fun y => S.mem b y ∧ le (r.label y) (r.label x)) = S.mem d := by
  obtain ⟨d,hd⟩ := r.parts b x h
  refine ⟨d,by unfold height; rw [hd]; exact S.sameLevel _ _ _ h (S.topMem b),?_⟩
  funext y
  apply propext
  have sub : ∀ z, S.mem d z → S.mem b z := fun z hz =>
    S.overlap d b z _ hz (S.topMem d) (hd.symm ▸ h) (S.toTop d z hz)
  constructor
  · rintro ⟨hy,hyx⟩
    have hq := (r.order _ _).mpr hyx
    rw [← hd] at hq
    obtain ⟨z,hz,e⟩ := (S.whole_ideal d _).mpr hq
    exact S.faithful (sub z hz) hy e ▸ hz
  · intro hy
    refine ⟨sub y hy,(r.order _ _).mp ?_⟩
    rw [← hd]
    exact (S.whole_ideal d _).mp ⟨y,hy,rfl⟩

def path (r : Reading S le) : Path Q X le where
  read := r.label
  carry := S.atLevel
  stable i A := ∃ b, S.height b = i ∧ A = S.mem b
  covered t := by
    obtain ⟨p,rfl⟩ := r.onto t
    obtain ⟨b,x,hx,rfl⟩ := r.cover p
    exact ⟨_,_,x,⟨b,rfl,rfl⟩,hx,rfl⟩
  lower := by
    rintro i A x ⟨b,rfl,rfl⟩ hx q hq
    obtain ⟨p,rfl⟩ := r.onto q
    obtain ⟨y,hy,ey⟩ := S.downward hx ((r.order _ _).mpr hq)
    exact ⟨y,hy,congrArg r.coord ey⟩
  restrict := by
    rintro i A x ⟨b,rfl,rfl⟩ hx
    exact r.part hx
  propagate := by
    rintro i A ⟨b,rfl,rfl⟩ m hm
    exact ⟨_,height_later hm,push_eq b m⟩
  preserve := fun _ _ _ _ => congrArg r.coord (S.walk_cls _ _)
  separate := by
    rintro i A x y ⟨b,rfl,rfl⟩ hx hy eq
    exact S.faithful hx hy (r.inj eq)
  merge := fun _ _ eq => atLevel_eq (r.inj eq)

theorem exact (a : B) : exactRange r.path (S.mem a) (r.label (S.top a)) := by
  intro q
  obtain ⟨p,rfl⟩ := r.onto q
  rw [show le (r.coord p) (r.label (S.top a)) ↔ S.occurs a p from
    ((r.order _ _).symm.trans (S.whole_ideal a p).symm)]
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx,r.inj e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx,congrArg r.coord e⟩

theorem label_step (x : X) : r.label (S.step x) = r.label x :=
  congrArg r.coord (S.walk_cls 1 x)

theorem label_inj {b : B} {x z : X} (hx : S.mem b x) (hz : S.mem b z)
    (h : r.label x = r.label z) : x = z := S.faithful hx hz (r.inj h)

/-- Choose a single target block at a sufficiently late level. The old
points may have started at different levels. -/
theorem chooseCut (a : B) (old : List Y)
    (ho : ∀ y ∈ old, ∃ x, S.mem a x ∧ r.label x = s.label y)
    (floor : Nat) :
    ∃ m c, floor ≤ m ∧ S.height a ≤ m ∧ T.height c = m ∧
      (∀ y ∈ old, T.mem c (T.atLevel m y)) ∧
      corresponds r.path s.path (S.mem (S.later a m)) (T.mem c) := by
  have low : ∀ y ∈ old, le (s.path.read y) (r.label (S.top a)) := by
    intro y hy
    exact (r.exact a _).mp (ho y hy)
  obtain ⟨k,A,hk,H⟩ := cut r.path s.path
    (i := S.height a) ⟨a,rfl,rfl⟩ (r.exact a) old low (max floor (S.height a))
  obtain ⟨_,⟨c,hc,eq⟩,incl,matchCut⟩ := H k (Nat.le_refl _)
  change push (T.atLevel k) A = T.mem c at eq
  change ∀ y ∈ old, push (T.atLevel k) A (T.atLevel k y) at incl
  change corresponds r.path s.path (push (S.atLevel k) (S.mem a)) (push (T.atLevel k) A)
    at matchCut
  rw [push_eq,eq] at matchCut
  rw [eq] at incl
  exact ⟨k,c,by omega,by omega,hc,incl,matchCut⟩

end Reading

/-- Empty selections are allowed, including on paths with empty quotient. -/
inductive Slice (S : System X B) (n : Nat) (A : X → Prop) : Prop where
  | empty (e : ∀ x, ¬ A x)
  | block (b : B) (h : S.height b = n) (e : A = S.mem b)

namespace Slice

variable {n : Nat} {A : X → Prop} (r : Reading S le)

theorem enum (h : Slice S n A) (r : Reading S le) : ∃ l : List X, ∀ x, x ∈ l ↔ A x := by
  cases h with
  | empty e => exact ⟨[], fun x => iff_of_false (by simp) (e x)⟩
  | block b _ e => rw [e]; exact r.finite b

theorem level (h : Slice S n A) {x : X} (hx : A x) : S.level x = n := by
  cases h with
  | empty e => exact (e _ hx).elim
  | block b hb e => rw [e] at hx; exact (S.sameLevel _ _ _ hx (S.topMem b)).trans hb

theorem inj (h : Slice S n A) (r : Reading S le) {x y : X} (hx : A x) (hy : A y)
    (he : r.label x = r.label y) : x = y := by
  cases h with
  | empty e => exact (e _ hx).elim
  | block b _ e => rw [e] at hx hy; exact r.label_inj hx hy he

theorem step (h : Slice S n A) : Slice S (n+1) (push S.step A) := by
  cases h with
  | empty e => exact .empty (by rintro _ ⟨x,hx,_⟩; exact e x hx)
  | block b hb e =>
    refine .block (S.up b) ?_ ?_
    · unfold height at hb ⊢
      rw [S.sameLevel _ _ _ (S.topMem _) (S.forward _ _ (S.topMem b)),S.nextLevel,hb]
    · rw [e]
      funext y
      exact propext ⟨by rintro ⟨x,hx,rfl⟩; exact S.forward _ _ hx, S.onto b y⟩

end Slice

/-- A stable run includes every point forwarded from the previous level
and makes no new selections. -/
structure Run (S : System X B) (n : Nat) (A : Nat → X → Prop) : Prop where
  slice : Slice S n (A n)
  next : ∀ i, n ≤ i → A (i+1) = push S.step (A i)

namespace Run

variable {n : Nat} {A : Nat → X → Prop}

theorem sliceAt (h : Run S n A) {m : Nat} (hm : n ≤ m) : Slice S m (A m) := by
  induction hm with
  | refl => exact h.slice
  | step hm ih => rw [h.next _ hm]; exact ih.step

theorem shift (h : Run S n A) {m : Nat} (hm : n ≤ m) : Run S m A :=
  ⟨h.sliceAt hm,fun i hi => h.next i (Nat.le_trans hm hi)⟩

theorem move (h : Run S n A) {m : Nat} (hm : n ≤ m) :
    A m = push (S.atLevel m) (A n) := by
  induction hm with
  | refl =>
    funext y
    apply propext
    have e : ∀ x, A n x → S.atLevel n x = x := by
      intro x hx
      unfold atLevel
      rw [h.slice.level hx,Nat.sub_self,walk]
    exact ⟨fun hy => ⟨y,hy,e y hy⟩,by rintro ⟨x,hx,rfl⟩; rwa [e x hx]⟩
  | @step m hm ih =>
    rw [h.next _ hm,ih]
    have e : ∀ x, A n x → S.atLevel (m+1) x = S.step (S.atLevel m x) := by
      intro x hx
      unfold atLevel
      rw [h.slice.level hx,Nat.succ_sub hm,walk]
    funext y
    apply propext
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,e x hx⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(e x hx).symm⟩

end Run

namespace Reading

variable (r : Reading S le) (s : Reading T le)

/-- Equality of the sets of labels is enough to recover the entire
correspondence because distinct points in one slice have distinct labels. -/
def same (A : X → Prop) (D : Y → Prop) : Prop :=
  (∀ x, A x → ∃ y, D y ∧ r.label x = s.label y) ∧
  (∀ y, D y → ∃ x, A x ∧ r.label x = s.label y)

theorem same_step {A : X → Prop} {D : Y → Prop} (h : r.same s A D) :
    r.same s (push S.step A) (push T.step D) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,e⟩ := h.1 x hx
    exact ⟨_,⟨y,hy,rfl⟩,(r.label_step x).trans (e.trans (s.label_step y).symm)⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,e⟩ := h.2 y hy
    exact ⟨_,⟨x,hx,rfl⟩,(r.label_step x).trans (e.trans (s.label_step y).symm)⟩

theorem start {A : Nat → X → Prop} {O : Nat → Y → Prop} {n : Nat}
    (ha : Run S n A) (ho : Run T n O)
    (sub : ∀ y, O n y → ∃ x, A n x ∧ r.label x = s.label y) :
    ∃ m D, n ≤ m ∧ Slice T m D ∧ (∀ y, O m y → D y) ∧ r.same s (A m) D := by
  cases ha.slice with
  | empty he =>
    refine ⟨n,fun _ => False,Nat.le_refl _,.empty (by simp),?_,
      fun x hx => (he x hx).elim,fun _ h => h.elim⟩
    intro y hy
    obtain ⟨x,hx,_⟩ := sub y hy
    exact he _ hx
  | block a _ ea =>
    obtain ⟨l,hl⟩ := ho.slice.enum s
    rw [ea] at sub
    obtain ⟨m,c,hm,_,hc,inc,f,g⟩ := r.chooseCut s a l
      (fun y hy => sub y ((hl y).mp hy)) n
    refine ⟨m,T.mem c,hm,.block c hc rfl,?_,?_,?_⟩
    · rw [ho.move hm]
      rintro _ ⟨y,hy,rfl⟩
      exact inc y ((hl _).mpr hy)
    · rw [ha.move hm,ea,push_eq]
      intro x hx
      obtain ⟨y,hy,e,_⟩ := f x hx
      exact ⟨y,hy,e⟩
    · rw [ha.move hm,ea,push_eq]
      intro y hy
      obtain ⟨x,hx,e,_⟩ := g y hy
      exact ⟨x,hx,e⟩

/-- Once the target block has been chosen, every later old point is
retained, with its old partner whenever that partner has the right
class. Both collections are transported, even in the empty case. -/
theorem matchRun {A : Nat → X → Prop} {O : Nat → Y → Prop} {n : Nat}
    (ha : Run S n A) (ho : Run T n O)
    (sub : ∀ y, O n y → ∃ x, A n x ∧ r.label x = s.label y) :
    ∃ m D, n ≤ m ∧ Run T m D ∧
      ∀ k, m ≤ k → (∀ y, O k y → D k y) ∧ r.same s (A k) (D k) := by
  obtain ⟨m,d,hm,hd,inc,base⟩ := r.start s ha ho sub
  let D := fun k => walk (push T.step) (k - m) d
  have eq : D m = d := by simp [D,walk]
  have hD : Run T m D := by
    refine ⟨by rw [eq]; exact hd,?_⟩
    intro k hk
    unfold D
    rw [Nat.succ_sub hk,walk]
  refine ⟨m,D,hm,hD,?_⟩
  intro k hk
  induction hk with
  | refl => rw [eq]; exact ⟨inc,base⟩
  | @step k hk ih =>
    have he := Nat.le_trans hm hk
    rw [hD.next k hk,ho.next k he,ha.next k he]
    refine ⟨?_,r.same_step s ih.2⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,ih.1 y hy,rfl⟩

end Reading
end Audit.Ideals.System

#print axioms Audit.Ideals.System.Reading.matchRun
