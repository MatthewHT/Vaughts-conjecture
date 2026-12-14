/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BallIso
import Mathlib.Basic.Countable.Basic

/-!
# Recovery from projected marked balls

Levels are numbered from zero, with a singleton at level zero. We can set
`t 0 = t 1`. The arguments require only monotonicity and finiteness of the
precisions. The extra value `inf` represents equality. A center of each
marked ball is chosen for the proofs. Morphisms are required to carry
the balls to one another and need not preserve those choices.

The index k in `C n k` is the number of levels projected, so in the
notation of Section 6 this is the set C_{n,n+k}.
-/

namespace Transfer.Recovery
open Audit.Balls

variable {V : Type} [LE V] [LT V] {inf : V}
  {X A B : Nat → Type} {π : ∀ n, X (n+1) → X n} {t : Nat → V}

def Path (π : ∀ n, X (n+1) → X n) (u : ∀ n, X n) : Prop :=
  ∀ n, π n (u (n+1)) = u n

/-- A tower before the marked predicates have been chosen. -/
structure Tower (π : ∀ n, X (n+1) → X n) (A : Nat → Type) (inf : V) where
  U : ∀ n, Ultra (A n) inf
  p : ∀ n, A (n+1) → A n
  lab : ∀ n, A n → X n
  root : A 0
  trivial : ∀ a : A 0, a = root
  base : ∀ x : X 0, lab 0 root = x
  commute : ∀ n a, π n (lab (n+1) a) = lab n (p n a)
  onto : ∀ n d, ∃ a, p n a = d
  proj : ∀ n a b, (U (n+1)).v a b ≤ (U n).v (p n a) (p n b)
  fibers : ∀ n, Fibers (U (n+1)) (U n) (p n)
  dense : ∀ n d x, π n x = lab n d →
    Dense (U (n+1)) (p n) d (fun a => lab (n+1) a = x)

/-- The adjacent center condition expresses inclusion of projected balls,
using nondecrease of similarity under projection. -/
structure Row (S : Tower π A inf) (t : Nat → V) where
  finite : ∀ n, t n < inf
  mono : ∀ {i j}, i ≤ j → t i ≤ t j
  mark : ∀ n, A n
  adjacent : ∀ n, t n ≤ (S.U n).v (S.p n (mark (n+1))) (mark n)

def Cofinal (inf : V) (t : Nat → V) : Prop := ∀ s, s < inf → ∃ i, s < t i

namespace Row
variable {S : Tower π A inf} {T : Tower π B inf} (D : Row S t)

/-- Membership in the image of the marked ball at level n+k. -/
def C (n k : Nat) (x : A n) : Prop :=
  match k with
  | 0 => t n ≤ (S.U n).v x (D.mark n)
  | j+1 => ∃ y, S.p n y = x ∧ C (n+1) j y

theorem step {n k} {x : A n} :
    D.C n (k+1) x ↔ ∃ y, S.p n y = x ∧ D.C (n+1) k y := by
  rw [C]

def Rep (n : Nat) (x : A n) : Prop := ∀ k, D.C n k x

def Realized (n : Nat) : Prop := ∃ x, D.Rep n x

def Reads (u : ∀ n, X n) : Prop := ∀ n, ∃ a, D.Rep n a ∧ S.lab n a = u n

variable [Std.IsLinearOrder V]

theorem next_subset (n k) {x : A n} (hx : D.C n (k+1) x) : D.C n k x := by
  induction k generalizing n with
  | zero =>
    obtain ⟨y, rfl, hy⟩ := (D.step).mp hx
    rw [C] at hy ⊢
    exact (S.U n).via (Std.le_trans (D.mono (Nat.le_succ n))
      (Std.le_trans hy (S.proj n y _))) (D.adjacent n)
  | succ k ih =>
    obtain ⟨y, rfl, hy⟩ := (D.step).mp hx
    exact D.step.mpr ⟨y, rfl, ih (n+1) hy⟩

theorem nested {n i j} {x : A n} (h : i ≤ j) (hx : D.C n j x) : D.C n i x := by
  induction h with
  | refl => exact hx
  | @step k _ ih => exact ih (D.next_subset n k hx)

/-- Every projected ball is the full closed ball of the stated
precision. The reverse implication uses the lifting part of axiom (1). -/
theorem ball (n k) : ∃ a : A n, ∀ x, D.C n k x ↔ t (n+k) ≤ (S.U n).v x a := by
  induction k generalizing n with
  | zero => exact ⟨D.mark n, fun x => by rw [C, Nat.add_zero]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (n+1)
    refine ⟨S.p n a, fun x => ?_⟩
    rw [D.step, show n + k.succ = n+1+k by omega]
    constructor
    · rintro ⟨y,rfl,hy⟩
      exact Std.le_trans ((ha y).mp hy) (S.proj n y a)
    · intro h
      obtain ⟨y,hy,hv⟩ := (S.fibers n).lift (D.finite _) h
      exact ⟨y,hy,(ha y).mpr hv⟩

variable [Std.LawfulOrderLT V]

theorem inhabited (n k) : ∃ a, D.C n k a := by
  obtain ⟨a, ha⟩ := D.ball n k
  exact ⟨a,(ha a).mpr (by rw [(S.U n).diag]; exact Std.le_of_lt (D.finite _))⟩

omit [Std.LawfulOrderLT V] in
theorem centered {n k} {a : A n} (ha : D.C n k a) (x : A n) :
    D.C n k x ↔ t (n+k) ≤ (S.U n).v x a := by
  obtain ⟨c,hc⟩ := D.ball n k
  rw [hc] at ha ⊢
  exact ⟨fun h => (S.U n).via h (by rw [(S.U n).sym a c] at ha; exact ha),
    fun h => (S.U n).via h ha⟩

omit [Std.LawfulOrderLT V] in
theorem projects {n} {x : A (n+1)} (h : D.Rep (n+1) x) : D.Rep n (S.p n x) := by
  exact fun k => D.next_subset n k (D.step.mpr ⟨x,rfl,h k⟩)

omit [Std.LawfulOrderLT V] in
theorem earlier {i j} (h : i ≤ j) (hj : D.Realized j) : D.Realized i := by
  induction h with
  | refl => exact hj
  | step _ ih =>
    obtain ⟨a, ha⟩ := hj
    exact ih ⟨_, D.projects ha⟩

theorem unique (cof : Cofinal inf t) {n} {x y : A n} (hx : D.Rep n x) (hy : D.Rep n y) :
    x = y := by
  by_contra h
  obtain ⟨k,hk⟩ := cof _ ((S.U n).off h)
  exact Std.not_lt_of_ge ((D.centered (hy k) x).mp (hx k))
    (Std.lt_of_lt_of_le hk (D.mono (Nat.le_add_left k n)))

theorem recover (cof : Cofinal inf t) (all : ∀ n, D.Realized n) :
    ∃ a : ∀ n, A n, Path S.p a ∧ (∀ n, D.Rep n (a n)) ∧
      Path π (fun n => S.lab n (a n)) := by
  let a := fun n => (all n).choose
  have ha : ∀ n, D.Rep n (a n) := fun n => (all n).choose_spec
  have hp : Path S.p a := fun n => D.unique cof (D.projects (ha (n+1))) (ha n)
  refine ⟨a, hp, ha, fun n => ?_⟩
  rw [S.commute, hp n]

theorem path_unique (cof : Cofinal inf t) {u v} (hu : D.Reads u) (hv : D.Reads v) :
    u = v := by
  funext n
  obtain ⟨a,ha,e⟩ := hu n
  obtain ⟨b,hb,f⟩ := hv n
  rw [← e, ← f, D.unique cof ha hb]


omit [Std.IsLinearOrder V] in
/-- Every path can be encoded by marking balls in the given tower. -/
theorem encode (S : Tower π A inf) (finite : ∀ n, t n < inf)
    (mono : ∀ {i j}, i ≤ j → t i ≤ t j)
    (u : ∀ n, X n) (hu : Path π u) : ∃ D : Row S t, D.Reads u := by
  let State := fun n => {a : A n // S.lab n a = u n}
  have forward (n : Nat) (a : State n) :
      ∃ b : State (n+1), S.p n b.val = a.val := by
    obtain ⟨z,hz⟩ := S.onto n a.val
    obtain ⟨y,hy,_,hl⟩ := S.dense n a.val (u (n+1))
      ((hu n).trans a.property.symm) (finite n) z hz
    exact ⟨⟨y,hl⟩,hy⟩
  let a : ∀ n, State n := Nat.rec (motive := State)
    ⟨S.root,S.base (u 0)⟩ (fun n x => (forward n x).choose)
  have link : ∀ n, S.p n (a (n+1)).val = (a n).val :=
    fun n => (forward n (a n)).choose_spec
  let E : Row S t := ⟨finite,mono,fun n => (a n).val, fun n => by
    rw [link, (S.U n).diag]; exact Std.le_of_lt (finite n)⟩
  refine ⟨E, fun n => ⟨(a n).val, ?_, (a n).property⟩⟩
  intro k
  induction k generalizing n with
  | zero =>
    rw [C]
    change t n ≤ (S.U n).v (a n).val (a n).val
    rw [(S.U n).diag]
    exact Std.le_of_lt (finite n)
  | succ k ih => exact E.step.mpr ⟨_,link n,ih (n+1)⟩

/-- Empty intersection provides the missed balls used by the
unrepresented-sequence back-and-forth theorem. -/
theorem missed {n} (h : ¬ D.Realized n) :
    ∃ N : Nest (S.U n) (fun k => t (n+k)), ∀ k, D.C n k (N.c k) := by
  let c := fun k => (D.inhabited n k).choose
  have hc : ∀ k, D.C n k (c k) := fun k => (D.inhabited n k).choose_spec
  have misses (x : A n) : ∃ k, (S.U n).v x (c k) < t (n+k) := by
    by_contra hm
    exact h ⟨x, fun k => (D.centered (hc k) x).mpr (Std.not_lt.mp
      (fun hk => hm ⟨k,hk⟩))⟩
  refine ⟨⟨c,fun x => (S.U n).v x (c (misses x).choose),
    fun {_ _} h' => D.mono (Nat.add_le_add_left h' n), ?_, ?_⟩,hc⟩
  · intro i j hij
    rw [(S.U n).sym]
    exact (D.centered (hc i) _).mp (D.nested hij (hc j))
  · exact fun x => ⟨(misses x).choose,rfl,(misses x).choose_spec⟩

variable (E : Row T t)

/-- In addition to the marked ball, the induction retains every
projected later ball. The two label trees have already been identified. -/
structure MatchAt (n : Nat) (e : A n ≃ B n) : Prop where
  metric : ∀ x y, (S.U n).v x y = (T.U n).v (e x) (e y)
  labels : ∀ x, S.lab n x = T.lab n (e x)
  balls : ∀ x k, D.C n k x ↔ E.C n k (e x)

omit [Std.LawfulOrderLT V] in
theorem projected {n k} {d : A n ≃ B n} (hd : D.MatchAt E n d)
    {a : A (n+1)} {b : B (n+1)} (ha : D.C (n+1) k a) (hb : E.C (n+1) k b) :
    t (n+1+k) ≤ (T.U n).v (d (S.p n a)) (T.p n b) := by
  rw [show n + 1 + k = n + (k+1) by omega]
  exact (E.centered (E.step.mpr ⟨b,rfl,hb⟩) _).mp
    ((hd.balls _ _).mp (D.step.mpr ⟨a,rfl,ha⟩))

/-- If constants are bounded, any two representatives can be brought
over the same point with any required admissible label. -/
theorem bounded {n} {d : A n ≃ B n} (hd : D.MatchAt E n d)
    (bd : ¬ Cofinal inf t) {a : A (n+1)} {b : B (n+1)}
    (ha : D.Rep (n+1) a) (hb : E.Rep (n+1) b) :
    ∃ y, E.Rep (n+1) y ∧ d (S.p n a) = T.p n y ∧ S.lab (n+1) a = T.lab (n+1) y := by
  have threshold : ∃ s, s < inf ∧ (∀ k, t (n+1+k) ≤ s) ∧
      s ≤ (T.U n).v (d (S.p n a)) (T.p n b) := by
    by_cases h : d (S.p n a) = T.p n b
    · have upper : ∃ s, s < inf ∧ ∀ i, t i ≤ s := by
        by_contra no
        apply bd
        intro s hs
        by_contra never
        exact no ⟨s,hs,fun i => Std.not_lt.mp (fun hi => never ⟨i,hi⟩)⟩
      obtain ⟨s,hs,hup⟩ := upper
      exact ⟨s,hs,fun _ => hup _,by rw [h,(T.U n).diag]; exact Std.le_of_lt hs⟩
    · exact ⟨_,(T.U n).off h,fun k => D.projected E hd (ha k) (hb k),Std.le_refl _⟩
  obtain ⟨s,hs,hup,hv⟩ := threshold
  obtain ⟨c,hc,near⟩ := (T.fibers n).lift hs hv
  obtain ⟨y,hy,hyc,hl⟩ := T.dense n _ (S.lab (n+1) a)
    ((S.commute n a).trans (hd.labels _)) hs c hc
  exact ⟨y, fun k => (E.centered (hb k) _).mpr (Std.le_trans (hup k)
    ((T.U (n+1)).via (Std.le_of_lt hyc) near)), hy.symm,hl.symm⟩


/-- A classification relative to an identification of the two bases. -/
structure SameData : Prop where
  levels : ∀ n, D.Realized n ↔ E.Realized n
  labels : Cofinal inf t → ∀ n x y, D.Rep n x → E.Rep n y → S.lab n x = T.lab n y

/-- Only the actual predicates, projections, similarities and labels
enter the definition of isomorphism. -/
structure IsIso (e : ∀ n, A n ≃ B n) : Prop where
  metric : ∀ n x y, (S.U n).v x y = (T.U n).v (e n x) (e n y)
  labels : ∀ n x, S.lab n x = T.lab n (e n x)
  balls : ∀ n x, D.C n 0 x ↔ E.C n 0 (e n x)
  links : ∀ n x, e n (S.p n x) = T.p n (e (n+1) x)

def Isomorphic := ∃ e, D.IsIso E e

omit [Std.IsLinearOrder V] [Std.LawfulOrderLT V] in
theorem preserves {e} (h : D.IsIso E e) (n k) (x : A n) :
    D.C n k x ↔ E.C n k (e n x) := by
  induction k generalizing n with
  | zero => exact h.balls n x
  | succ k ih =>
    rw [D.step,E.step]
    constructor
    · rintro ⟨y,rfl,hy⟩
      exact ⟨_,(h.links n y).symm,(ih (n+1) y).mp hy⟩
    · rintro ⟨z,hz,hz'⟩
      obtain ⟨y,rfl⟩ := (e (n+1)).surjective z
      exact ⟨y,(e n).injective ((h.links n y).trans hz),(ih (n+1) y).mpr hz'⟩

theorem necessary (h : D.Isomorphic E) : D.SameData E := by
  obtain ⟨e,he⟩ := h
  have rep (n) (x : A n) : D.Rep n x ↔ E.Rep n (e n x) :=
    ⟨fun hx k => (D.preserves E he n k x).mp (hx k),
     fun hx k => (D.preserves E he n k x).mpr (hx k)⟩
  constructor
  · intro n
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨_,(rep n a).mp ha⟩
    · rintro ⟨b,hb⟩
      obtain ⟨a,rfl⟩ := (e n).surjective b
      exact ⟨a,(rep n a).mpr hb⟩
  · intro cof n x y hx hy
    rw [he.labels, E.unique cof ((rep n x).mp hx) hy]

omit [Std.IsLinearOrder V] [Std.LawfulOrderLT V] in
theorem level (S : Tower π A inf) (n) :
    Level (S.U (n+1)) (S.U n) (S.p n) (S.lab (n+1))
      (fun d z => π n z = S.lab n d) :=
  ⟨S.onto n,S.proj n,S.fibers n,S.commute n,S.dense n⟩

section
variable [∀ i, Countable (A i)] [∀ i, Countable (B i)]

/-- Successor step, including the three cases of the argument. -/
theorem extend (same : D.SameData E) {n} {d : A n ≃ B n} (hd : D.MatchAt E n d) :
    ∃ e : A (n+1) ≃ B (n+1), D.MatchAt E (n+1) e ∧
      ∀ x, d (S.p n x) = T.p n (e x) := by
  have : Nonempty (A (n+1)) := ⟨D.mark _⟩
  have : Nonempty (B (n+1)) := ⟨E.mark _⟩
  have F := (level S n).transport (allowed' := fun b z => π n z = T.lab n b)
    d (Equiv.refl _) hd.metric (fun a z => by
      change (π n z = S.lab n a) ↔ (π n z = T.lab n (d a))
      rw [hd.labels])
  have G := level T n
  by_cases present : D.Realized (n+1)
  · obtain ⟨b,hb⟩ := (same.levels (n+1)).mp present
    obtain ⟨a,ha⟩ := present
    have pair : ∃ y, E.Rep (n+1) y ∧
        d (S.p n a) = T.p n y ∧ S.lab (n+1) a = T.lab (n+1) y := by
      by_cases cof : Cofinal inf t
      · have hp : E.Rep n (d (S.p n a)) := fun k =>
          (hd.balls _ _).mp (D.projects ha k)
        exact ⟨b,hb,E.unique cof hp (E.projects hb),same.labels cof _ _ _ ha hb⟩
      · exact D.bounded E hd cof ha hb
    obtain ⟨y,hy,eqs⟩ := pair
    obtain ⟨e,he,ey⟩ := represented F G ⟨t 0,D.finite 0⟩ (x := a) (y := y) eqs
    refine ⟨e, ⟨he.isometry,fun x => (he.over x).2,?_⟩,fun x => (he.over x).1⟩
    intro x k
    rw [D.centered (ha k),E.centered (hy k),he.isometry,ey]
  · obtain ⟨N,hN⟩ := D.missed present
    obtain ⟨M,hM⟩ := E.missed (fun h => present ((same.levels _).mpr h))
    obtain ⟨e,he,balls⟩ := unrepresented F G N M
      (fun k => D.projected E hd (hN k) (hM k))
    refine ⟨e,⟨he.isometry,fun x => (he.over x).2,?_⟩,fun x => (he.over x).1⟩
    intro x k
    rw [D.centered (hN k),E.centered (hM k)]
    exact balls x k

theorem sufficient (same : D.SameData E) : D.Isomorphic E := by
  let State := fun n => {d : A n ≃ B n // D.MatchAt E n d}
  let e₀ : A 0 ≃ B 0 :=
    ⟨fun _ => T.root, fun _ => S.root, fun a => (S.trivial a).symm,
      fun b => (T.trivial b).symm⟩
  have start : D.MatchAt E 0 e₀ := by
    constructor
    · intro a b
      rw [S.trivial a, S.trivial b, (S.U 0).diag, (T.U 0).diag]
    · intro a
      rw [S.trivial a]
      exact S.base _
    · intro a k
      obtain ⟨x,hx⟩ := D.inhabited 0 k
      obtain ⟨y,hy⟩ := E.inhabited 0 k
      rw [S.trivial x] at hx
      rw [T.trivial y] at hy
      rw [S.trivial a]
      exact ⟨fun _ => hy,fun _ => hx⟩
  have forward (n : Nat) (d : State n) :
      ∃ e : State (n+1), ∀ x, d.val (S.p n x) = T.p n (e.val x) := by
    obtain ⟨e,h,l⟩ := D.extend E same d.property
    exact ⟨⟨e,h⟩,l⟩
  let stages : ∀ n, State n := Nat.rec (motive := State) ⟨e₀,start⟩
    (fun n d => (forward n d).choose)
  exact ⟨fun n => (stages n).val, fun n => (stages n).property.metric,
    fun n => (stages n).property.labels, fun n x => (stages n).property.balls x 0,
    fun n => (forward n (stages n)).choose_spec⟩

theorem classification : D.Isomorphic E ↔ D.SameData E :=
  ⟨D.necessary E,D.sufficient E⟩

/-- In the cofinal, fully represented case a base identification lifts
precisely when the paths agree. -/
theorem lift_iff (cof : Cofinal inf t) {u v} (hu : D.Reads u) (hv : E.Reads v) :
    D.Isomorphic E ↔ u = v := by
  rw [D.classification E]
  constructor
  · intro h
    funext n
    obtain ⟨a,ha,ea⟩ := hu n
    obtain ⟨b,hb,eb⟩ := hv n
    exact ea.symm.trans ((h.labels cof n a b ha hb).trans eb)
  · rintro rfl
    constructor
    · intro n
      obtain ⟨a,ha,_⟩ := hu n
      obtain ⟨b,hb,_⟩ := hv n
      exact ⟨fun _ => ⟨b,hb⟩,fun _ => ⟨a,ha⟩⟩
    · intro _ n a b ha hb
      obtain ⟨x,hx,ex⟩ := hu n
      obtain ⟨y,hy,ey⟩ := hv n
      rw [D.unique cof ha hx,E.unique cof hb hy,ex,ey]

end


/-- Failure of cofinality or representation at some level. -/
def Exceptional := Cofinal inf t → ¬ ∀ n, D.Realized n

/-- A countable cover of the exceptions. The code records the last
represented level and one label there. This already determines all
earlier labels in the cofinal case. In the bounded case the label is
superfluous, so this cover need not be disjoint. -/
def Covered : Option (Σ i, X i) → Prop
  | none => (¬ Cofinal inf t) ∧ ∀ n, D.Realized n
  | some ⟨n,u⟩ => (¬ D.Realized (n+1)) ∧ ∃ a, D.Rep n a ∧ S.lab n a = u

theorem covers (h : D.Exceptional) : ∃ c, D.Covered c := by
  by_cases all : ∀ n, D.Realized n
  · exact ⟨none,fun co => h co all,all⟩
  have last : ∃ k, D.Realized k ∧ ¬ D.Realized (k+1) := by
    by_contra bad
    apply all
    intro n
    induction n with
    | zero =>
      refine ⟨S.root,fun k => ?_⟩
      obtain ⟨x,hx⟩ := D.inhabited 0 k
      rwa [S.trivial x] at hx
    | succ n ih => by_contra hm; exact bad ⟨n,ih,hm⟩
  obtain ⟨n,⟨a,ha⟩,fail⟩ := last
  exact ⟨some ⟨n,S.lab n a⟩,fail,a,ha,rfl⟩

omit [Std.LawfulOrderLT V] in
theorem common_prefix {i n} (h : i ≤ n) :
    (∃ a b, D.Rep n a ∧ E.Rep n b ∧ S.lab n a = T.lab n b) →
      ∃ a b, D.Rep i a ∧ E.Rep i b ∧ S.lab i a = T.lab i b := by
  induction h with
  | refl => exact id
  | @step j _ ih =>
    rintro ⟨a,b,ha,hb,he⟩
    exact ih ⟨_,_,D.projects ha,E.projects hb,by rw [← S.commute,← T.commute,he]⟩

theorem same_code [∀ i, Countable (A i)] [∀ i, Countable (B i)]
    {c} (h : D.Covered c) (g : E.Covered c) : D.Isomorphic E := by
  apply D.sufficient E
  match c with
  | none =>
    rw [Covered] at h g
    exact ⟨fun n => ⟨fun _ => g.2 n,fun _ => h.2 n⟩,fun co => (h.1 co).elim⟩
  | some ⟨n,u⟩ =>
    rw [Covered] at h g
    obtain ⟨hf,a,ha,ea⟩ := h
    obtain ⟨gf,b,hb,eb⟩ := g
    have le {i} (hr : D.Realized i) : i ≤ n :=
      Nat.le_of_not_gt (fun lt => hf (D.earlier lt hr))
    constructor
    · intro i
      exact ⟨fun r => E.earlier (le r) ⟨b,hb⟩,
        fun r => D.earlier (Nat.le_of_not_gt (fun lt => gf (E.earlier lt r))) ⟨a,ha⟩⟩
    · intro cof i x y hx hy
      obtain ⟨x',y',hx',hy',eq⟩ := D.common_prefix E (le ⟨x,hx⟩)
        ⟨a,b,ha,hb,ea.trans eb.symm⟩
      rw [D.unique cof hx hx',E.unique cof hy hy',eq]

end Row

/-- Countable presentations of the exceptional rows over one fixed base. -/
structure Exception (π : ∀ n, X (n+1) → X n) (inf : V) (t : Nat → V) where
  sort : Nat → Type
  small : ∀ i, Countable (sort i)
  tower : Tower π sort inf
  row : Row tower t
  exceptional : row.Exceptional

namespace Exception
variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V]

def iso (π : ∀ n, X (n+1) → X n) (inf : V) (t : Nat → V) :
    Setoid (Exception π inf t) where
  r a b := a.row.Isomorphic b.row
  iseqv := by
    constructor
    · intro a
      exact ⟨fun n => Equiv.refl _,fun _ _ _ => rfl,fun _ _ => rfl,
        fun _ _ => Iff.rfl, fun _ _ => rfl⟩
    · rintro a b ⟨e,h⟩
      refine ⟨fun n => (e n).symm,?_,?_,?_,?_⟩
      · intro n x y
        simpa using (h.metric n ((e n).symm x) ((e n).symm y)).symm
      · intro n x
        simpa using (h.labels n ((e n).symm x)).symm
      · intro n x
        simpa using (h.balls n ((e n).symm x)).symm
      · intro n x
        apply (e n).injective
        simpa using (h.links n ((e (n+1)).symm x)).symm
    · rintro a b c ⟨e,h⟩ ⟨f,k⟩
      exact ⟨fun n => (e n).trans (f n),fun n x y => (h.metric n x y).trans (k.metric n _ _),
        fun n x => (h.labels n x).trans (k.labels n _),
        fun n x => (h.balls n x).trans (k.balls n _),
        fun n x => (congrArg (f n) (h.links n x)).trans (k.links n _)⟩

/-- Countability per base suffices after taking a countable union over
base isomorphism types. -/
theorem countable [∀ i, Countable (X i)] : Countable (Quotient (iso π inf t)) := by
  let code (q : Quotient (iso π inf t)) :=
    (q.out.row.covers q.out.exceptional).choose
  suffices hi : Function.Injective code from hi.countable
  intro a b h
  have ca : a.out.row.Covered (code a) := (a.out.row.covers a.out.exceptional).choose_spec
  have cb : b.out.row.Covered (code b) := (b.out.row.covers b.out.exceptional).choose_spec
  rw [h] at ca
  have ac : ∀ i, Countable (a.out.sort i) := a.out.small
  have bc : ∀ i, Countable (b.out.sort i) := b.out.small
  have eq : (iso π inf t).r a.out b.out := a.out.row.same_code b.out.row ca cb
  exact a.out_eq.symm.trans ((Quotient.sound eq).trans b.out_eq)

end Exception

