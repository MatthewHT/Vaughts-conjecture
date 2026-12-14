/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.FiniteLift
import Transfer.BallModel
import Transfer.Orders
import Mathlib.Order.Hom.WithTopBot

/-!
# Changing the value order and label tree of a marked row

The point sets of the row stay fixed. We transport their similarities,
labels and thresholds. The physical marked predicates and all their
projections are unchanged. These lemmas apply to an arbitrary countable
presentation of the row, including the cases with no limiting point.
-/

namespace Transfer.Rows
open Recovery Audit.Balls

section Transport

variable {V W : Type} [LinearOrder V] [LinearOrder W]
  {top : V} {high : W} {A B X Y : ℕ → Type}
  {π : ∀ n, X (n+1) → X n} {ρ : ∀ n, Y (n+1) → Y n}
  {t : ℕ → V} {u : ℕ → W}
  (e : V ≃o W) (he : e top = high)
  (g : ∀ n, X n ≃ Y n) (hg : ∀ n x, g n (π n x) = ρ n (g (n+1) x))

include he in
theorem cofinal_iff (ht : ∀ n, e (t n) = u n) :
    Cofinal top t ↔ Cofinal high u := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← he,e.lt_iff_lt] at hy
    obtain ⟨n,hn⟩ := h x hy
    exact ⟨n,by rw [← ht n,e.lt_iff_lt]; exact hn⟩
  · intro h x hx
    obtain ⟨n,hn⟩ := h (e x) (by rw [← he,e.lt_iff_lt]; exact hx)
    rw [← ht n,e.lt_iff_lt] at hn
    exact ⟨n,hn⟩

include he in
def changeOrder {U : Type} (R : Ultra U top) : Ultra U high where
  v x y := e (R.v x y)
  sym x y := congrArg e (R.sym x y)
  diag x := (congrArg e (R.diag x)).trans he
  off := by
    intro x y ne
    rw [← he,e.lt_iff_lt]
    exact R.off ne
  via := by
    intro a b c s h k
    obtain ⟨v,rfl⟩ := e.surjective s
    rw [e.le_iff_le] at h k ⊢
    exact R.via h k

theorem changeFibers {C D : Type} {R : Ultra C top} {U : Ultra D top} {p : C → D}
    (F : Fibers R U p) : Fibers (changeOrder e he R) (changeOrder e he U) p := by
  constructor
  · intro s c d hs h
    obtain ⟨v,rfl⟩ := e.surjective s
    rw [← he,e.lt_iff_lt] at hs
    obtain ⟨b,hb,hv⟩ := F.lift (c := c) (d := d) hs (e.le_iff_le.mp h)
    exact ⟨b,hb,e.le_iff_le.mpr hv⟩
  · intro s hs c xs h
    obtain ⟨v,rfl⟩ := e.surjective s
    rw [← he,e.lt_iff_lt] at hs
    obtain ⟨y,hy,hc,hz⟩ := F.split hs c xs
      (fun z h' => ⟨(h z h').1,e.le_iff_le.mp (h z h').2⟩)
    exact ⟨y,hy,e.le_iff_le.mpr hc,fun z h' => e.le_iff_le.mpr (hz z h')⟩

variable (S : Tower π A top)

include hg in
def changeTower : Tower ρ A high where
  U n := changeOrder e he (S.U n)
  p := S.p
  lab n a := g n (S.lab n a)
  root := S.root
  trivial := S.trivial
  base y := by
    obtain ⟨x,rfl⟩ := (g 0).surjective y
    exact congrArg (g 0) (S.base x)
  commute n a := by rw [← hg,S.commute]
  onto := S.onto
  proj := fun n a b => e.le_iff_le.mpr (S.proj n a b)
  fibers := fun n => changeFibers e he (S.fibers n)
  dense := by
    intro n d y hy s hs a ha
    obtain ⟨x,rfl⟩ := (g (n+1)).surjective y
    have hx : π n x = S.lab n d := (g n).injective ((hg n x).trans hy)
    obtain ⟨v,rfl⟩ := e.surjective s
    rw [← he,e.lt_iff_lt] at hs
    obtain ⟨z,hz,hv,hl⟩ := S.dense n d x hx hs a ha
    exact ⟨z,hz,e.lt_iff_lt.mpr hv,congrArg (g _) hl⟩

variable {S} (ht : ∀ n, e (t n) = u n) (D : Row S t)

include ht in
def changeRow : Row (changeTower e he g hg S) u where
  mark := D.mark
  finite n := by rw [← ht n,← he,e.lt_iff_lt]; exact D.finite n
  mono := by
    intro i j h
    rw [← ht i,← ht j,e.le_iff_le]
    exact D.mono h
  adjacent n := by
    rw [← ht n]
    exact e.le_iff_le.mpr (D.adjacent n)

theorem change_C (n k) (x : A n) :
    (changeRow e he g hg ht D).C n k x ↔ D.C n k x := by
  induction k generalizing n with
  | zero =>
    rw [Row.C,Row.C]
    change u n ≤ e ((S.U n).v x (D.mark n)) ↔ _
    rw [← ht n,e.le_iff_le]
  | succ k ih =>
    rw [Row.step,Row.step]
    exact exists_congr fun y => and_congr Iff.rfl (ih _ y)

theorem change_rep (n) (x : A n) :
    (changeRow e he g hg ht D).Rep n x ↔ D.Rep n x :=
  forall_congr' fun k => change_C e he g hg ht D n k x

theorem change_levels (n) :
    (changeRow e he g hg ht D).Realized n ↔ D.Realized n :=
  exists_congr fun x => change_rep e he g hg ht D n x

theorem change_bad :
    (changeRow e he g hg ht D).Exceptional ↔ D.Exceptional :=
  imp_congr (cofinal_iff e he ht).symm (not_congr
    (forall_congr' fun n => change_levels e he g hg ht D n))

theorem change_reads (v : ∀ n, X n) :
    (changeRow e he g hg ht D).Reads (fun n => g n (v n)) ↔ D.Reads v :=
  forall_congr' fun n => exists_congr fun x =>
    and_congr (change_rep e he g hg ht D n x) (g n).injective.eq_iff

/-- The lifting criterion for one prescribed identification of the two
bases. No labels or centers are required to match on unrepresented levels. -/
structure Lift {T : Tower ρ B high} (E : Row T u) (f : ∀ n, A n ≃ B n) : Prop where
  metric : ∀ n x y, e ((S.U n).v x y) = (T.U n).v (f n x) (f n y)
  labels : ∀ n x, g n (S.lab n x) = T.lab n (f n x)
  balls : ∀ n x, D.C n 0 x ↔ E.C n 0 (f n x)
  links : ∀ n x, f n (S.p n x) = T.p n (f (n+1) x)

variable {T : Tower ρ B high} (E : Row T u)

theorem lift_iff :
    (∃ f, Lift e g D E f) ↔ (changeRow e he g hg ht D).Isomorphic E := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,h.metric,h.labels,fun n x =>
      (change_C e he g hg ht D n 0 x).trans (h.balls n x),h.links⟩
  · rintro ⟨f,h⟩
    exact ⟨f,h.metric,h.labels,fun n x =>
      (change_C e he g hg ht D n 0 x).symm.trans (h.balls n x),h.links⟩

variable [∀ i, Countable (A i)] [∀ i, Countable (B i)]

include he hg ht in
theorem classify :
    (∃ f, Lift e g D E f) ↔
    ((∀ n, D.Realized n ↔ E.Realized n) ∧
      (Cofinal top t → ∀ n x y, D.Rep n x → E.Rep n y →
        g n (S.lab n x) = T.lab n y)) := by
  rw [lift_iff e he g hg ht D E,Row.classification]
  have cof := cofinal_iff e he ht
  constructor
  · intro h
    exact ⟨fun n => (change_levels e he g hg ht D n).symm.trans (h.levels n),
      fun co n x y hx hy => h.labels (cof.mp co) n x y
        ((change_rep e he g hg ht D n x).mpr hx) hy⟩
  · intro h
    exact ⟨fun n => (change_levels e he g hg ht D n).trans (h.1 n),
      fun co n x y hx hy => h.2 (cof.mpr co) n x y
        ((change_rep e he g hg ht D n x).mp hx) hy⟩

include he hg ht in
theorem lift_of_reads (co : Cofinal top t) {v : ∀ n, X n} {w : ∀ n, Y n}
    (hv : D.Reads v) (hw : E.Reads w) :
    (∃ f, Lift e g D E f) ↔ ∀ n, g n (v n) = w n := by
  rw [lift_iff e he g hg ht D E,
    Row.lift_iff _ E ((cofinal_iff e he ht).mp co) ((change_reads e he g hg ht D v).mpr hv) hw]
  exact funext_iff

end Transport


/-- A marking in the language of the theory. The predicates name balls
and no centers are named. No compatibility of arbitrary chosen centers
over different levels is built into this definition. -/
structure Marking {V : Type} [LinearOrder V] {top : V} {X A : ℕ → Type}
    {π : ∀ n, X (n+1) → X n} (S : Tower π A top) (t : ℕ → V) where
  C : ∀ n, A n → Prop
  ball : ∀ n, ∃ a : A n, ∀ b, C n b ↔ t n ≤ (S.U n).v b a
  projects : ∀ n x, C (n+1) x → C n (S.p n x)

section Semantics

variable {V : Type} [LinearOrder V] {top : V}
  {X A : ℕ → Type} {π : ∀ n, X (n+1) → X n} {t : ℕ → V} {S : Tower π A top}

def forget (D : Row S t) : Marking S t where
  C n := D.C n 0
  ball n := D.ball n 0
  projects n x h := D.next_subset n 0 (D.step.mpr ⟨x,rfl,h⟩)

variable (F : Marking S t) (finite : ∀ n, t n < top) (mono : Monotone t)

include finite in
theorem root_marked (x : A 0) : F.C 0 x := by
  obtain ⟨a,h⟩ := F.ball 0
  apply (h x).mpr
  rw [S.trivial a,S.trivial x,(S.U 0).diag]
  exact (finite _).le

noncomputable def chooseCenters : Row S t where
  finite := finite
  mono := fun {_ _} h => mono h
  mark n := (F.ball n).choose
  adjacent n := by
    apply ((F.ball n).choose_spec _).mp
    apply F.projects n
    apply ((F.ball (n+1)).choose_spec _).mpr
    rw [(S.U _).diag]
    exact (finite _).le

/-- Project the actual marked predicates, without ever choosing a center. -/
def project (n k : ℕ) (x : A n) : Prop :=
  match k with
  | 0 => F.C n x
  | j+1 => ∃ y, S.p n y = x ∧ project (n+1) j y

theorem centers_correct (n k) (x : A n) :
    (chooseCenters F finite mono).C n k x ↔ project F n k x := by
  induction k generalizing n with
  | zero =>
    rw [Row.C,project]
    exact ((F.ball _).choose_spec _).symm
  | succ j ih =>
    rw [Row.step,project]
    exact exists_congr fun y => and_congr Iff.rfl (ih _ y)

/-- Characterization of the assertion that a coherent sequence of points
has the desired labels and represents all the projected predicates. -/
def Witness (u : ∀ n, X n) (a : ∀ n, A n) : Prop :=
  Path S.p a ∧ (∀ n, S.lab n (a n) = u n) ∧ (∀ n k, project F n k (a n)) ∧
  (∀ n k x, project F n k x ↔ t (n+k) ≤ (S.U n).v x (a n))

include finite mono in
theorem witnesses (co : Cofinal top t) (u : ∀ n, X n) :
    (chooseCenters F finite mono).Reads u ↔ ∃ a, Witness F u a := by
  let D := chooseCenters F finite mono
  constructor
  · intro h
    choose a ha hl using h
    refine ⟨a,fun n => D.unique co (D.projects (ha (n+1))) (ha n),hl,
      fun n k => (centers_correct F finite mono n k _).mp (ha n k),?_⟩
    exact fun n k x => (centers_correct F finite mono n k x).symm.trans
      (D.centered (ha n k) x)
  · rintro ⟨a,_,hl,hc,_⟩ n
    exact ⟨a n,fun k => (centers_correct F finite mono n k _).mpr (hc n k),hl n⟩

include finite mono in
/-- A prescribed coherent path admits marked predicates and matching
points even in the bounded case. No recovery claim is made there. -/
theorem mark_path (S : Tower π A top) (u : ∀ n, X n) (hu : Path π u) :
    ∃ (F : Marking S t) (a : ∀ n, A n), Witness F u a := by
  let State := fun n => {a : A n // S.lab n a = u n}
  have step (n) (x : State n) : ∃ y : State (n+1), S.p n y.val = x.val := by
    obtain ⟨z,hz⟩ := S.onto n x.val
    obtain ⟨y,hy,_,hl⟩ := S.dense n x.val (u (n+1))
      ((hu n).trans x.property.symm) (finite n) z hz
    exact ⟨⟨y,hl⟩,hy⟩
  let s : ∀ n, State n := Nat.rec (motive := State) ⟨S.root,S.base (u 0)⟩
    (fun n x => (step n x).choose)
  let a := fun n => (s n).val
  have link : Path S.p a := fun n => (step n (s n)).choose_spec
  let D : Row S t := ⟨finite,fun {_ _} h => mono h,a, fun n => by
    rw [link n,(S.U n).diag]; exact (finite n).le⟩
  let F := forget D
  have h (n k) : project F n k (a n) := by
    induction k generalizing n with
    | zero =>
      change D.C n 0 (a n)
      rw [Row.C]
      change t n ≤ (S.U n).v (a n) (a n)
      rw [(S.U n).diag]
      exact (finite n).le
    | succ k ih =>
      rw [project]
      exact ⟨a (n+1),link n,ih (n+1)⟩
  refine ⟨F,a,link,fun n => (s n).property,h,?_⟩
  intro n k x
  rw [← centers_correct F finite mono n k x]
  exact (chooseCenters F finite mono).centered
    ((centers_correct F finite mono n k _).mpr (h n k)) x

end Semantics

end Transfer.Rows

