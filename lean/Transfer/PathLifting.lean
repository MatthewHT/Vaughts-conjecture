/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Transport

/-!
# Lifting an isomorphism of path quotients (§5.3)

One level contains the off-path nodes and all the selected representatives.
The distinguished nodes and value order are already identified. The symbol
none in the child position denotes the distinguished child. A missing image
is recorded separately from an image outside the current finite selection.

The two inputs to a move are a one-sided closure property and the ordinary
finite extension property. Neither mentions an isomorphism of whole paths.
-/
namespace Transfer.PathLifting
open Audit.Ideals.System Audit.Ideals Audit.LateCut

variable {Q D : Type} {le : Q → Q → Prop} {canon : ∀ _n k : Nat, (Fin k → Q) → D}

abbrev Graph (U V : Type) := U → V → Prop
abbrev Family (U : Type) := Nat → U → Prop

variable {U V : Type}

def dom (g : Graph U V) (x : U) := ∃ y, g x y
def rev (g : Graph U V) : Graph V U := fun y x => g x y
def flipG (g : Nat → Graph U V) := fun n => rev (g n)

def Rel (g : Graph U V) : Option U → Option V → Prop
  | none, none => True
  | some x, some y => g x y
  | _, _ => False

theorem Rel.mono {g h : Graph U V} {x y} (a : Rel g x y)
    (sub : ∀ x y, g x y → h x y) : Rel h x y := by
  cases x <;> cases y <;> first | exact sub _ _ a | exact a

theorem Rel.symm {g : Graph U V} {x y} (a : Rel g x y) : Rel (rev g) y x := by
  cases x <;> cases y <;> exact a

def image {A B : Type} (f : A → B) (s : A → Prop) (y : B) : Prop :=
  ∃ x, s x ∧ f x = y

/-- The points in the image of pt are precisely the surviving path
representatives. The tuple code comprises all local relations. On a
continuing block it is read in the common quotient coordinates. -/
structure Base (le : Q → Q → Prop) (canon : ∀ _n k : Nat, (Fin k → Q) → D) where
  U : Type
  X : Type
  B : Type
  S : System X B
  r : Reading S le
  pt : X → U
  level : U → Nat
  time : ∀ x, level (pt x) = S.level x
  child : U → Prop
  rep : ∀ x, ¬child (pt x)
  parent : U → Option U
  noParent : ∀ x, parent (pt x) = none
  edge : Option U → U → Option U
  onPath : ∀ x, edge none (pt x) = some (pt (S.step x))
  mark : U → Option Q
  read : ∀ x, mark (pt x) = some (r.label x)
  trace : ∀ x, mark x = (edge none x).bind mark
  code : ∀ _n k : Nat, (Fin k → U) → D
  record : ∀ {n A}, Slice S n A → ∀ k (xs : Fin k → U), (∀ i, ∃ x, A x ∧ pt x = xs i) →
    ∀ qs, (∀ i, mark (xs i) = some (qs i)) → code n k xs = canon n k qs
  closed : Nat → (U → Prop) → Prop
  finite : ∀ n A, closed n A → ∃ l : List U, ∀ x, A x → x ∈ l
  timed : ∀ n A, closed n A → ∀ x, A x → level x = n
  strong : ∀ {n A}, Slice S n A → closed n (image pt A)

variable {M N : Base le canon}

def Base.tail (M : Base le canon) (a : Nat → M.X → Prop) : Family M.U :=
  fun n => image M.pt (a n)

def Base.Settled (M : Base le canon) (f : Family M.U) (n : Nat) : Prop :=
  ∃ a, Run M.S n a ∧ ∀ i, n ≤ i → f i = M.tail a i

theorem Base.Settled.shift {f : Family M.U} {n m} (h : M.Settled f n) (hm : n ≤ m) :
    M.Settled f m := by
  obtain ⟨a,r,e⟩ := h
  exact ⟨a,r.shift hm,fun i hi => e i (Nat.le_trans hm hi)⟩

/-- A selected child has its parent selected (unless that parent is
distinguished). Edges impose forward closure only. -/
def Base.Closed (M : Base le canon) (f : Family M.U) (m : Nat) : Prop :=
  (∀ n, n ≤ m → M.closed n (f n)) ∧
  ∀ n, n < m →
    (∀ z, f (n+1) z → ∀ x, M.parent z = some x → f n x) ∧
    (∀ c, (c = none ∨ ∃ z, f (n+1) z ∧ M.child z ∧ c = some z) →
      ∀ x, f n x → ∀ y, M.edge c x = some y → f (n+1) y)

structure Cell (M N : Base le canon) (n : Nat) (g : Graph M.U N.U) : Prop where
  left : M.closed n (dom g)
  right : N.closed n (dom (rev g))
  single : ∀ x y z, g x y → g x z → y = z
  unique : ∀ x y z, g x z → g y z → x = y
  child : ∀ x y, g x y → (M.child x ↔ N.child y)
  data : ∀ k (xs : Fin k → M.U) (ys : Fin k → N.U), (∀ i, g (xs i) (ys i)) →
    M.code n k xs = N.code n k ys

structure Link (M N : Base le canon) (g h : Graph M.U N.U) : Prop where
  parents : ∀ u v, h u v → Rel g (M.parent u) (N.parent v)
  path : ∀ x y, g x y → Rel h (M.edge none x) (N.edge none y)
  side : ∀ u v, h u v → M.child u → ∀ x y, g x y →
    Rel h (M.edge (some u) x) (N.edge (some v) y)

abbrev Maps (M N : Base le canon) := Nat → Graph M.U N.U

def left (g : Maps M N) : Family M.U := fun n => dom (g n)

structure Through (M N : Base le canon) (g : Maps M N) (m : Nat) : Prop where
  cell : ∀ n, n ≤ m → Cell M N n (g n)
  link : ∀ n, n < m → Link M N (g n) (g (n+1))

structure State (M N : Base le canon) (g : Maps M N) : Prop where
  cell : ∀ n, Cell M N n (g n)
  link : ∀ n, Link M N (g n) (g (n+1))
  agree : ∀ n x y, g n x y → M.mark x = N.mark y
  stop : ∃ n, M.Settled (left g) n ∧ N.Settled (left (flipG g)) n

def Inc (g h : Maps M N) := ∀ n x y, g n x y → h n x y

/-- Ordinary extension for bounded configurations. The conclusion
prescribes the source, without prescribing any new target values. -/
def Extends (M N : Base le canon) : Prop :=
  ∀ m (g : Maps M N), Through M N g m → ∀ f, M.Closed f m →
    (∀ n, n ≤ m → ∀ x, left g n x → f n x) →
    ∃ h : Maps M N, Through M N h m ∧ (∀ n, n ≤ m → ∀ x y, g n x y → h n x y) ∧
      ∀ n, n ≤ m → left h n = f n

/-- One-sided enlargement by finite selections and forward closure. -/
def Hulls (M : Base le canon) : Prop :=
  ∀ (f : Family M.U) n, M.Settled f n → (∀ m, M.Closed f m) → ∀ x,
    ∃ F k, n ≤ k ∧ M.level x ≤ k ∧ F (M.level x) x ∧
      (∀ i z, f i z → F i z) ∧ (∀ m, M.Closed F m) ∧ M.Settled F k

variable {g h : Maps M N}

theorem State.closed (s : State M N g) (m : Nat) : M.Closed (left g) m := by
  refine ⟨fun n _ => (s.cell n).left, fun n _ => ⟨?_,?_⟩⟩
  · rintro z ⟨w,hw⟩ x e
    have h := (s.link n).parents z w hw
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
    · exact aux _ ((s.link n).path x y hy)
    · exact aux _ ((s.link n).side u v hv hu x y hy)

theorem State.symm (s : State M N g) : State N M (flipG g) := by
  obtain ⟨n,l,r⟩ := s.stop
  refine ⟨?_,?_,fun i y x hx => (s.agree i x y hx).symm,⟨n,r,l⟩⟩
  · intro i
    have c := s.cell i
    exact ⟨c.right,c.left,fun y x z => c.unique x z y,fun y z x => c.single x y z,
      fun y x h => (c.child x y h).symm,fun k ys xs h => (c.data k xs ys h).symm⟩
  · intro i
    have l := s.link i
    exact ⟨fun v u h => (l.parents u v h).symm,fun y x h => (l.path x y h).symm,
      fun v u h hv y x e => (l.side u v h (((s.cell _).child u v h).mpr hv) x y e).symm⟩

theorem Base.distinct {A : M.X → Prop} {n} (ha : Slice M.S n A)
    {x y} (hx : image M.pt A x) (hy : image M.pt A y) (e : M.mark x = M.mark y) : x = y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [M.read,M.read] at e
  exact congrArg M.pt (ha.inj M.r hu hv (Option.some.inj e))

def pairs (M N : Base le canon) (A : M.X → Prop) (B : N.X → Prop) : Graph M.U N.U :=
  fun x y => image M.pt A x ∧ image N.pt B y ∧ M.mark x = N.mark y

variable {A : M.X → Prop} {B : N.X → Prop}

theorem pair_left (same : M.r.same N.r A B) :
    dom (pairs M N A B) = image M.pt A := by
  funext x
  apply propext
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv,e⟩ := same.1 u hu
    exact ⟨N.pt v,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,by rw [M.read,N.read,e]⟩

theorem pair_right (same : M.r.same N.r A B) :
    dom (rev (pairs M N A B)) = image N.pt B := by
  funext y
  apply propext
  constructor
  · rintro ⟨_,_,h,_⟩
    exact h
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu,e⟩ := same.2 v hv
    exact ⟨M.pt u,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,by rw [M.read,N.read,e]⟩

theorem pair_cell {n} (ha : Slice M.S n A) (hb : Slice N.S n B)
    (same : M.r.same N.r A B) : Cell M N n (pairs M N A B) := by
  refine ⟨by rw [pair_left same]; exact M.strong ha,
    by rw [pair_right same]; exact N.strong hb,?_,?_,?_,?_⟩
  · intro x y z e f
    exact N.distinct hb e.2.1 f.2.1 (e.2.2.symm.trans f.2.2)
  · intro x y z e f
    exact M.distinct ha e.1 f.1 (e.2.2.trans f.2.2.symm)
  · rintro _ _ ⟨⟨u,_,rfl⟩,⟨v,_,rfl⟩,_⟩
    exact iff_of_false (M.rep u) (N.rep v)
  · intro k xs ys hs
    have lab (i : Fin k) : ∃ q, M.mark (xs i) = some q := by
      obtain ⟨u,_,e⟩ := (hs i).1
      exact ⟨_,e ▸ M.read u⟩
    let qs := fun i => (lab i).choose
    exact (M.record ha k xs (fun i => (hs i).1) qs (fun i => (lab i).choose_spec)).trans
      (N.record hb k ys (fun i => (hs i).2.1) qs
        (fun i => (hs i).2.2.symm.trans (lab i).choose_spec)).symm

theorem pair_link :
    Link M N (pairs M N A B) (pairs M N (push M.S.step A) (push N.S.step B)) := by
  constructor
  · rintro _ _ ⟨⟨u,_,rfl⟩,⟨v,_,rfl⟩,_⟩
    rw [M.noParent,N.noParent]
    trivial
  · rintro _ _ ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,e⟩
    rw [M.onPath,N.onPath]
    rw [M.read,N.read] at e
    exact ⟨⟨_,⟨u,hu,rfl⟩,rfl⟩,⟨_,⟨v,hv,rfl⟩,rfl⟩,
      by rw [M.read,N.read,M.r.label_step,N.r.label_step,e]⟩
  · rintro _ _ ⟨⟨u,_,rfl⟩,_⟩ hu
    exact (M.rep u hu).elim

/-- At the cut no new off-path children or parents appear. -/
theorem Link.enlarge {p q : Graph M.U N.U} (l : Link M N p q)
    (sub : ∀ x y, q x y → pairs M N A B x y) : Link M N p (pairs M N A B) := by
  constructor
  · rintro _ _ ⟨⟨u,_,rfl⟩,⟨v,_,rfl⟩,_⟩
    rw [M.noParent,N.noParent]
    trivial
  · exact fun x y e => (l.path x y e).mono sub
  · rintro _ _ ⟨⟨u,_,rfl⟩,_⟩ hu
    exact (M.rep u hu).elim

/-- Work downwards. Each selected point disappears simultaneously on
both sides or has matched successors, whose marks determine its own. -/
theorem Link.back {p q : Graph M.U N.U} (l : Link M N p q)
    (hq : ∀ x y, q x y → M.mark x = N.mark y) :
    ∀ x y, p x y → M.mark x = N.mark y := by
  intro x y h
  have e := l.path x y h
  rw [M.trace,N.trace]
  cases a : M.edge none x <;> cases b : N.edge none y <;> rw [a,b] at e
  · rfl
  · exact False.elim e
  · exact False.elim e
  · exact hq _ _ e

def splice (m : Nat) (p q : Maps M N) : Maps M N := fun i => if i < m then p i else q i

variable {a : Nat → M.X → Prop} {b : Nat → N.X → Prop} {m : Nat}

def byClass (M N : Base le canon) (a : Nat → M.X → Prop) (b : Nat → N.X → Prop) :
    Maps M N := fun n => pairs M N (a n) (b n)

theorem truncate (s : State M N g) (ha : Run M.S m a) (hb : Run N.S m b)
    (same : M.r.same N.r (a m) (b m))
    (enl : ∀ x y, g m x y → pairs M N (a m) (b m) x y) :
    Through M N (splice m g (byClass M N a b)) m := by
  constructor
  · intro i hi
    by_cases e : i < m
    · simpa [splice,e] using s.cell i
    · have eq : i = m := by omega
      subst i
      simpa [splice,byClass] using pair_cell ha.slice hb.slice same
  · intro i hi
    simp only [splice,ite_eq_left hi]
    by_cases e : i+1 < m
    · rw [ite_eq_left e]
      exact s.link i
    · rw [ite_eq_right e]
      have eq : m = i+1 := by omega
      subst m
      exact (s.link i).enlarge enl

/-- The finite extension cannot alter the match at the cut since the
entire enlarged domain there was already matched. -/
theorem unchanged {p q : Graph M.U N.U} (c : Cell M N m q)
    (sub : ∀ x y, p x y → q x y) (eq : dom q = dom p) : q = p := by
  funext x y
  apply propext
  refine ⟨fun h => ?_,sub x y⟩
  have dx : dom p x := eq ▸ (show dom q x from ⟨y,h⟩)
  obtain ⟨z,hz⟩ := dx
  exact (c.single x z y (sub x z hz) h) ▸ hz

theorem assemble (hh : Through M N h m) (ha : Run M.S m a) (hb : Run N.S m b)
    (same : ∀ i, m ≤ i → M.r.same N.r (a i) (b i))
    (eq : h m = pairs M N (a m) (b m)) :
    State M N (splice m h (byClass M N a b)) := by
  let u := splice m h (byClass M N a b)
  have lo : ∀ i, i ≤ m → u i = h i := by
    intro i hi
    unfold u splice
    split
    · rfl
    · have : i = m := by omega
      subst i
      exact eq.symm
  have hi : ∀ i, m ≤ i → u i = pairs M N (a i) (b i) := by
    intro i he
    exact ite_eq_right (Nat.not_lt.mpr he)
  have links : ∀ i, Link M N (u i) (u (i+1)) := by
    intro i
    by_cases e : i < m
    · rw [lo _ (Nat.le_of_lt e),lo _ e]
      exact hh.link i e
    · have he := Nat.le_of_not_lt e
      rw [hi i he,hi (i+1) (Nat.le.step he),ha.next i he,hb.next i he]
      exact pair_link
  change State M N u
  refine ⟨?_,links,?_,⟨m,⟨a,ha,?_⟩,⟨b,hb,?_⟩⟩⟩
  · intro i
    by_cases e : i ≤ m
    · rw [lo i e]
      exact hh.cell i e
    · have he := Nat.le_of_not_ge e
      rw [hi i he]
      exact pair_cell (ha.sliceAt he) (hb.sliceAt he) (same i he)
  · have aux : ∀ d i, m ≤ i + d → ∀ x y, u i x y → M.mark x = N.mark y := by
      intro d
      induction d with
      | zero =>
        intro i he
        rw [hi i he]
        exact fun x y e => e.2.2
      | succ d ih =>
        intro i he
        exact (links i).back (ih (i+1) (by omega))
    exact fun i => aux m i (by omega)
  · intro i he
    unfold left
    rw [hi i he]
    exact pair_left (same i he)
  · intro i he
    unfold left flipG
    rw [hi i he]
    exact pair_right (same i he)

/-- A single move uses the extension axiom once, on a bounded configuration. -/
theorem forth (e : Extends M N) (cl : Hulls M) (s : State M N g) (z : M.U) :
    ∃ h : Maps M N, State M N h ∧ Inc g h ∧ left h (M.level z) z := by
  obtain ⟨n,l,r⟩ := s.stop
  obtain ⟨F,k,hn,hz,sel,inc,cf,a,ha,ea⟩ := cl _ n l s.closed z
  obtain ⟨o,ho,eo⟩ := r.shift hn
  have sub : ∀ v, o k v → ∃ u, a k u ∧ M.r.label u = N.r.label v := by
    intro v hv
    have old : left (flipG g) k (N.pt v) := by
      rw [eo k (Nat.le_refl _)]
      exact ⟨v,hv,rfl⟩
    obtain ⟨x,hx⟩ := old
    have hx' := inc k x ⟨N.pt v,hx⟩
    rw [ea k (Nat.le_refl _)] at hx'
    obtain ⟨u,hu,rfl⟩ := hx'
    have eq := s.agree k _ _ hx
    rw [M.read,N.read] at eq
    exact ⟨u,hu,Option.some.inj eq⟩
  obtain ⟨m,b,hm,hb,hmb⟩ := M.r.matchRun N.r ha ho sub
  have retain : ∀ i, m ≤ i → ∀ x y, g i x y → pairs M N (a i) (b i) x y := by
    intro i hi x y h
    have hx := inc i x ⟨y,h⟩
    have hy : left (flipG g) i y := ⟨x,h⟩
    rw [ea i (Nat.le_trans hm hi)] at hx
    rw [eo i (Nat.le_trans hm hi)] at hy
    obtain ⟨v,hv,hvy⟩ := hy
    exact ⟨hx,⟨v,(hmb i hi).1 v hv,hvy⟩,s.agree i x y h⟩
  have same := (hmb m (Nat.le_refl _)).2
  let t := splice m g (byClass M N a b)
  have ht : Through M N t m :=
    truncate s (ha.shift hm) hb same (retain m (Nat.le_refl _))
  have top : t m = pairs M N (a m) (b m) := ite_eq_right (Nat.lt_irrefl _)
  have dt : left t m = F m := by
    unfold left
    rw [top, pair_left same,ea m hm]
    rfl
  have inside : ∀ i, i ≤ m → ∀ x, left t i x → F i x := by
    intro i hi
    by_cases hi' : i < m
    · have eq : t i = g i := ite_eq_left hi'
      unfold left
      rw [eq]
      exact inc i
    · have eq : i = m := by omega
      subst i
      rw [dt]
      exact fun _ h => h
  obtain ⟨h,hh,ih,dh⟩ := e m t ht F (cf m) inside
  have hrefl := Nat.le_refl m
  have eq := unchanged (hh.cell m hrefl) (ih m hrefl) ((dh m hrefl).trans dt.symm)
  have result := assemble hh (ha.shift hm) hb (fun i hi => (hmb i hi).2) (eq.trans top)
  refine ⟨_,result,?_,?_⟩
  · intro i x y hxy
    unfold splice
    split
    · rename_i hi
      apply ih i (Nat.le_of_lt hi)
      simpa [t,splice,hi] using hxy
    · rename_i hi
      exact retain i (Nat.le_of_not_lt hi) x y hxy
  · have lezm := Nat.le_trans hz hm
    have d := dh (M.level z) lezm
    rw [← d] at sel
    unfold left splice
    split
    · exact sel
    · rename_i hnz
      have he := Nat.le_antisymm lezm (Nat.le_of_not_lt hnz)
      unfold left at sel
      rw [he,eq,top] at sel
      rw [he]
      exact sel

#print axioms forth

theorem initial (M N : Base le canon) : State M N (fun _ _ _ => False) := by
  have aux (P : Base le canon) : P.Settled (fun _ _ => False) 0 := by
    refine ⟨fun _ _ => False,⟨.empty (by simp),?_⟩,?_⟩
    · intro i _
      funext x
      simp [push]
    · intro i _
      funext x
      simp [Base.tail,image]
  have emp (P R : Base le canon) :
      left (M := P) (N := R) (fun _ _ _ => False) = fun _ _ => False := by
    funext i x
    simp [left,dom]
  refine ⟨?_,?_,fun _ _ _ h => h.elim,⟨0,?_,?_⟩⟩
  · intro i
    have same : M.r.same N.r (fun _ => False) (fun _ => False) :=
      ⟨fun _ h => h.elim,fun _ h => h.elim⟩
    have eq : pairs M N (fun _ => False) (fun _ => False) = fun _ _ => False := by
      funext x y
      simp [pairs,image]
    rw [← eq]
    exact pair_cell (.empty (by simp)) (.empty (by simp)) same
  · exact fun _ => ⟨fun _ _ h => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim⟩
  · rw [emp M N]
    exact aux M
  · change N.Settled (left (M := N) (N := M) (fun _ _ _ => False)) 0
    rw [emp N M]
    exact aux N

structure Listing (U : Type) where
  pick : Nat → Option U
  all : ∀ u, ∃ i, pick i = some u

def Meets (M N : Base le canon) (g : Maps M N) (x : Option M.U) :=
  ∀ u, x = some u → left g (M.level u) u

theorem addOne (e : Extends M N) (cl : Hulls M) (s : State M N g) (x : Option M.U) :
    ∃ h, State M N h ∧ Inc g h ∧ Meets M N h x := by
  cases x with
  | none => exact ⟨g,s,fun _ _ _ h => h,by simp [Meets]⟩
  | some x =>
    obtain ⟨h,t,i,a⟩ := forth e cl s x
    exact ⟨h,t,i,by simpa [Meets] using a⟩

structure Exhaustion (M N : Base le canon) where
  seq : Nat → Maps M N
  state : ∀ i, State M N (seq i)
  inc : ∀ i j, i ≤ j → Inc (seq i) (seq j)
  covers : ∀ x, ∃ i, left (seq i) (M.level x) x
  onto : ∀ y, ∃ i, left (flipG (seq i)) (N.level y) y


theorem exhaust (e : Extends M N) (f : Extends N M) (l : Hulls M) (r : Hulls N)
    (p : Listing M.U) (q : Listing N.U) : Nonempty (Exhaustion M N) := by
  let W := {g : Maps M N // State M N g}
  have step (i : Nat) (u : W) : ∃ v : W, Inc u.val v.val ∧ Meets M N v.val (p.pick i) ∧
      Meets N M (flipG v.val) (q.pick i) := by
    obtain ⟨a,sa,ia,ha⟩ := addOne e l u.property (p.pick i)
    obtain ⟨b,sb,ib,hb⟩ := addOne f r sa.symm (q.pick i)
    refine ⟨⟨flipG b,sb.symm⟩,fun n x y h => ib n y x (ia n x y h),?_,hb⟩
    intro x hx
    obtain ⟨y,hy⟩ := ha x hx
    exact ⟨y,ib _ _ _ hy⟩
  let seq : Nat → W := Nat.rec ⟨_,initial M N⟩ (fun i u => (step i u).choose)
  have ss (i : Nat) : Inc (seq i).val (seq (i+1)).val ∧
      Meets M N (seq (i+1)).val (p.pick i) ∧ Meets N M (flipG (seq (i+1)).val) (q.pick i) :=
    (step i (seq i)).choose_spec
  refine ⟨⟨fun i => (seq i).val,fun i => (seq i).property,?_,?_,?_⟩⟩
  · intro i j h
    induction h with
    | refl => exact fun _ _ _ h => h
    | @step j _ ih => exact fun n x y h => (ss j).1 n x y (ih n x y h)
  · intro x
    obtain ⟨i,hi⟩ := p.all x
    exact ⟨i+1,(ss i).2.1 x hi⟩
  · intro y
    obtain ⟨i,hi⟩ := q.all y
    exact ⟨i+1,(ss i).2.2 y hi⟩


/-- An isomorphism over the previously identified order and path.
The last equation expresses the prescribed action on the quotient. -/
structure Iso (M N : Base le canon) where
  map : M.U → N.U
  inj : ∀ x y, map x = map y → x = y
  onto : ∀ y, ∃ x, map x = y
  time : ∀ x, N.level (map x) = M.level x
  child : ∀ x, M.child x ↔ N.child (map x)
  data : ∀ n k (xs : Fin k → M.U), (∀ i, M.level (xs i) = n) →
    M.code n k xs = N.code n k (map ∘ xs)
  parent : ∀ z, 0 < M.level z → (M.parent z).map map = N.parent (map z)
  path : ∀ x, (M.edge none x).map map = N.edge none (map x)
  side : ∀ z x, M.child z → M.level z = M.level x + 1 →
    (M.edge (some z) x).map map = N.edge (some (map z)) (map x)
  prescribed : ∀ x, M.mark x = N.mark (map x)

namespace Exhaustion
variable (t : Exhaustion M N)

noncomputable def send (x : M.U) : N.U := (t.covers x).choose_spec.choose

theorem reaches (x : M.U) : ∃ i, t.seq i (M.level x) x (t.send x) :=
  ⟨_,(t.covers x).choose_spec.choose_spec⟩

theorem levels {n i x y} (h : t.seq i n x y) : M.level x = n ∧ N.level y = n :=
  ⟨M.timed n _ ((t.state i).cell n).left x ⟨y,h⟩,
   N.timed n _ ((t.state i).cell n).right y ⟨x,h⟩⟩

theorem fixed {i n x y} (h : t.seq i n x y) : t.send x = y := by
  obtain ⟨j,hj⟩ := t.reaches x
  rw [(t.levels h).1] at hj
  exact ((t.state (max i j)).cell n).single x _ _
    (t.inc j _ (Nat.le_max_right _ _) n _ _ hj) (t.inc i _ (Nat.le_max_left _ _) n _ _ h)

theorem mapped {i n x y} (h : Rel (t.seq i n) x y) : x.map t.send = y := by
  cases x <;> cases y
  · rfl
  · exact False.elim h
  · exact False.elim h
  · exact congrArg some (t.fixed h)

theorem common {k} (xs : Fin k → M.U) (l : List (Fin k)) :
    ∃ i, ∀ j ∈ l, t.seq i (M.level (xs j)) (xs j) (t.send (xs j)) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons j l ih =>
    obtain ⟨u,hu⟩ := t.reaches (xs j)
    obtain ⟨v,hv⟩ := ih
    refine ⟨max u v,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact t.inc u _ (Nat.le_max_left _ _) _ _ _ hu
    · exact t.inc v _ (Nat.le_max_right _ _) _ _ _ (hv a ha)

theorem time (x : M.U) : N.level (t.send x) = M.level x := by
  obtain ⟨i,hi⟩ := t.reaches x
  exact (t.levels hi).2


noncomputable def iso : Iso M N where
  map := t.send
  inj x y e := by
    obtain ⟨i,hx⟩ := t.reaches x
    obtain ⟨j,hy⟩ := t.reaches y
    have time := (t.time x).symm.trans ((congrArg N.level e).trans (t.time y))
    rw [time,e] at hx
    exact ((t.state (max i j)).cell _).unique x y _
      (t.inc i _ (Nat.le_max_left _ _) _ _ _ hx)
      (t.inc j _ (Nat.le_max_right _ _) _ _ _ hy)
  onto y := by
    obtain ⟨i,x,hx⟩ := t.onto y
    exact ⟨x,t.fixed hx⟩
  time := t.time
  child x := by
    obtain ⟨i,hx⟩ := t.reaches x
    exact ((t.state i).cell _).child _ _ hx
  data n k xs hx := by
    obtain ⟨i,hi⟩ := t.common xs (List.finRange k)
    apply ((t.state i).cell n).data
    intro j
    have h := hi j (List.mem_finRange j)
    rwa [hx j] at h
  parent z hz := by
    obtain ⟨i,h⟩ := t.reaches z
    rw [show M.level z = M.level z - 1 + 1 by omega] at h
    exact t.mapped (((t.state i).link _).parents _ _ h)
  path x := by
    obtain ⟨i,h⟩ := t.reaches x
    exact t.mapped (((t.state i).link _).path _ _ h)
  side z x hc he := by
    obtain ⟨i,hz⟩ := t.reaches z
    obtain ⟨j,hx⟩ := t.reaches x
    rw [he] at hz
    exact t.mapped (((t.state (max i j)).link _).side z _
      (t.inc i _ (Nat.le_max_left _ _) _ _ _ hz) hc x _
      (t.inc j _ (Nat.le_max_right _ _) _ _ _ hx))
  prescribed x := by
    obtain ⟨i,h⟩ := t.reaches x
    exact (t.state i).agree _ _ _ h

end Exhaustion

/-- Relative path lifting. Quotient coordinates and canonical block
codes are shared. No extension property over infinite sets is needed. -/
theorem lift (e : Extends M N) (f : Extends N M) (l : Hulls M) (r : Hulls N)
    (p : Listing M.U) (q : Listing N.U) : Nonempty (Iso M N) := by
  obtain ⟨t⟩ := exhaust e f l r p q
  exact ⟨t.iso⟩

#print axioms lift
end Transfer.PathLifting
