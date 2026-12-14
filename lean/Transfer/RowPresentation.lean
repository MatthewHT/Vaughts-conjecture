/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowsConcrete

/-!
# Numbering a marked row (§7)

One representative sort sits over every positive level of the base.
The extra row sorts are disjoint from all base sorts. They start at
level one, so the singleton point at level zero is represented by the
root itself. A final summand accounts for any unused elements.
-/

namespace Transfer.Rows

open Concrete Recovery

/-- The additional relations on a base, before a row is added. The
deadline symbol has exactly one order argument, placed last. -/
structure Representatives (B : Base) where
  R : ℕ → Type
  inhabited : ∀ n, Nonempty (R n)
  small : ∀ n, Countable (R n)
  owner : ∀ n, R n → B.X (n+1)
  count : ∀ n k (_d : ℕ), (Fin (k+1) → R n) → Prop
  block : ∀ n k (_b : ℕ), (Fin (k+1) → R n) → Prop
  deadline : ∀ n k, (Fin (k+1) → R n) → B.I → Prop
  edge : ∀ n, B.X (n+2) → R n → R (n+1) → Prop
  functional : ∀ {n u r s t}, edge n u r s → edge n u r t → s = t
  endpoints : ∀ {n u r s}, edge n u r s →
    owner (n+1) s = u ∧ B.parent (n+1) u = owner n r

structure Presentation (B : Base) where
  reps : Representatives B
  row : Expansion B

namespace Presentation

variable {B : Base} (P : Presentation B)

def carrier : SortId → Type
  | .value => B.I
  | .node n => B.X n
  | .rep n => P.reps.R n
  | .row n => P.row.A (n+1)

/-- The only non-identity change of points is the identification of
the root sort with the singleton point sort at level zero. -/
def point : ∀ n, P.row.A n ≃ P.carrier (ball n)
  | 0 => ⟨fun _ => B.root,fun _ => P.row.tower.root,
      fun a => (P.row.tower.trivial a).symm,B.single⟩
  | _+1 => Equiv.refl _

theorem nonempty : ∀ i, Nonempty (P.carrier i)
  | .value => ⟨B.t 0⟩
  | .node 0 => ⟨B.root⟩
  | .node (n+1) => ⟨P.reps.owner n (Classical.choice (P.reps.inhabited n))⟩
  | .rep n => P.reps.inhabited n
  | .row n => ⟨P.row.row.mark (n+1)⟩

theorem small : ∀ i, Countable (P.carrier i)
  | .value => B.small
  | .node n => B.smallX n
  | .rep n => P.reps.small n
  | .row n => P.row.small (n+1)

theorem arg_rep (n k) (j : Fin (k+1)) :
    (Symbol.deadline n k).sorts j.castSucc = .rep n := by
  simp [Symbol.sorts,ne_of_lt j.isLt]

theorem arg_last (n k) :
    (Symbol.deadline n k).sorts (Fin.last (k+1)) = .value := by
  simp [Symbol.sorts]

abbrev Tuple (s : Symbol) := ∀ i, P.carrier (s.sorts i)

def retype {a b : SortId} (h : a = b) (x : P.carrier a) : P.carrier b := h ▸ x

def args {n k} (x : P.Tuple (.deadline n k)) (j : Fin (k+1)) : P.reps.R n :=
  P.retype (arg_rep n k j) (x j.castSucc)

def time {n k} (x : P.Tuple (.deadline n k)) : B.I :=
  P.retype (arg_last n k) (x (Fin.last (k+1)))

/-- All twelve relation families. No relation is imposed on unused points. -/
def table : (s : Symbol) → P.Tuple s → Prop
  | .lt => fun x => (fun u v : B.I => u < v) (x (0 : Fin 2)) (x (1 : Fin 2))
  | .threshold n => fun x => x (0 : Fin 1) = B.t n
  | .parent n => fun x => B.parent n (x (0 : Fin 2)) = x (1 : Fin 2)
  | .owner n => fun x => P.reps.owner n (x (0 : Fin 2)) = x (1 : Fin 2)
  | .count n k d => P.reps.count n k d
  | .block n k b => P.reps.block n k b
  | .deadline n k => fun x => P.reps.deadline n k (P.args x) (P.time x)
  | .edge n => fun x => P.reps.edge n (x (0 : Fin 3)) (x (1 : Fin 3)) (x (2 : Fin 3))
  | .proj n => fun x =>
      P.point n (P.row.tower.p n (x (0 : Fin 2))) = x (1 : Fin 2)
  | .lab n => fun x => P.row.tower.lab (n+1) (x (0 : Fin 2)) = x (1 : Fin 2)
  | .sim n => fun x => (P.row.tower.U (n+1)).v (x (0 : Fin 3)) (x (1 : Fin 3)) =
      (fun u : B.I => (↑u : WithTop B.I)) (x (2 : Fin 3))
  | .mark n => fun x => P.row.marking.C (n+1) (x (0 : Fin 1))

def data : signature.Data where
  D := P.carrier
  nonempty := P.nonempty
  small := P.small
  rel := by
    rintro _ ⟨s,rfl⟩ x
    exact P.table s x

abbrev Numbering (J : Type) := P.data.Universe J ≃ ℕ

theorem number (J : Type) [Countable J] : Nonempty (P.Numbering J) :=
  P.data.number unbounded

variable {J : Type} (e : P.Numbering J)

abbrev model : Model := P.data.code e

abbrev put (s : SortId) (x : P.carrier s) := P.data.put e s x
abbrev i (u : B.I) := P.put e .value u
abbrev x (n : ℕ) (a : B.X n) := P.put e (.node n) a
abbrev r (n : ℕ) (a : P.reps.R n) := P.put e (.rep n) a
abbrev a (n : ℕ) (b : P.row.A n) := P.put e (ball n) (P.point n b)

theorem typed : signature.Typed (P.model e) := P.data.typed e

theorem mem_iff (s : SortId) (z : ℕ) :
    mem (P.model e) s z ↔ ∃ a, P.put e s a = z :=
  P.data.mem_iff e s z

theorem inj (s : SortId) : Function.Injective (P.put e s) := P.data.injective e s

/-- Reading any symbol back at numbered points recovers the original
typed relation, including the variable arity symbols. -/
theorem graph (s : Symbol) (v : P.Tuple s) :
    atom (P.model e) s (fun j => P.put e _ (v j)) ↔ P.table s v :=
  P.data.read e ⟨s,rfl⟩ v

def pair (s : Fin 2 → SortId) (a : P.carrier (s 0)) (b : P.carrier (s 1)) :
    ∀ j, P.carrier (s j) :=
  Fin.cases a (Fin.cases b (fun j => Fin.elim0 j))

def triple (s : Fin 3 → SortId) (a : P.carrier (s 0))
    (b : P.carrier (s 1)) (c : P.carrier (s 2)) : ∀ j, P.carrier (s j) :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun j => Fin.elim0 j)))

theorem put_pair (s : Fin 2 → SortId) (a : P.carrier (s 0)) (b : P.carrier (s 1)) :
    (fun j => P.put e (s j) (P.pair s a b j)) = ![P.put e _ a,P.put e _ b] := by
  funext j
  fin_cases j <;> rfl

theorem put_triple (s : Fin 3 → SortId) (a : P.carrier (s 0)) (b : P.carrier (s 1))
    (c : P.carrier (s 2)) :
    (fun j => P.put e (s j) (P.triple s a b c j)) =
      ![P.put e _ a,P.put e _ b,P.put e _ c] := by
  funext j
  fin_cases j <;> rfl

theorem lt_iff (a b : B.I) :
    lt (P.model e) (P.i e a) (P.i e b) ↔ a < b := by
  have h := P.graph e .lt (P.pair Symbol.lt.sorts a b)
  erw [P.put_pair] at h
  exact h

theorem named (n) (a : B.I) : threshold (P.model e) n (P.i e a) ↔ a = B.t n := by
  have h := P.graph e (.threshold n) (fun _ => a)
  have eq : (fun _ : Fin 1 => P.i e a) = ![P.i e a] := by
    funext j; fin_cases j; rfl
  unfold threshold
  rw [← eq]
  exact h

theorem threshold_iff (n z) : threshold (P.model e) n z ↔ z = P.i e (B.t n) := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := (P.mem_iff e .value z).mp
      ((P.typed e).support (n := 1) ⟨.threshold n,rfl⟩ ![z] h 0)
    exact congrArg (P.i e) ((P.named e n _).mp h)
  · rintro rfl
    exact (P.named e n _).mpr rfl

theorem parent_iff (n) (u : B.X (n+1)) (v : B.X n) :
    parent (P.model e) n (P.x e _ u) (P.x e _ v) ↔ B.parent n u = v := by
  have h := P.graph e (.parent n) (P.pair (Symbol.parent n).sorts u v)
  erw [P.put_pair] at h
  exact h

theorem owner_iff (n) (u : P.reps.R n) (v : B.X (n+1)) :
    owner (P.model e) n (P.r e _ u) (P.x e _ v) ↔ P.reps.owner n u = v := by
  have h := P.graph e (.owner n) (P.pair (Symbol.owner n).sorts u v)
  erw [P.put_pair] at h
  exact h

theorem edge_iff (n) (u : B.X (n+2)) (v : P.reps.R n) (w : P.reps.R (n+1)) :
    edge (P.model e) n (P.x e _ u) (P.r e _ v) (P.r e _ w) ↔ P.reps.edge n u v w := by
  have h := P.graph e (.edge n) (P.triple (Symbol.edge n).sorts u v w)
  erw [P.put_triple] at h
  exact h

theorem count_iff (n k d) (v : Fin (k+1) → P.reps.R n) :
    atom (P.model e) (.count n k d) (P.r e n ∘ v) ↔ P.reps.count n k d v :=
  P.graph e (.count n k d) v

theorem block_iff (n k b) (v : Fin (k+1) → P.reps.R n) :
    atom (P.model e) (.block n k b) (P.r e n ∘ v) ↔ P.reps.block n k b v :=
  P.graph e (.block n k b) v

def inputs (n k) (v : Fin (k+1) → P.reps.R n) (u : B.I) : P.Tuple (.deadline n k) :=
  Fin.lastCases (P.retype (arg_last n k).symm u)
    (fun j => P.retype (arg_rep n k j).symm (v j))

theorem retype_back {a b} (f : a = b) (u : P.carrier b) :
    P.retype f (P.retype f.symm u) = u := by cases f; rfl

theorem put_retype {a b} (f : a = b) (u : P.carrier a) :
    P.put e b (P.retype f u) = P.put e a u := by cases f; rfl

theorem deadline_iff (n k) (v : Fin (k+1) → P.reps.R n) (u : B.I) :
    atom (P.model e) (.deadline n k) (Fin.snoc (P.r e n ∘ v) (P.i e u)) ↔
      P.reps.deadline n k v u := by
  have hv : P.args (P.inputs n k v u) = v := by
    funext j
    unfold args inputs
    rw [Fin.lastCases_castSucc]
    exact P.retype_back (arg_rep n k j) (v j)
  have ht : P.time (P.inputs n k v u) = u := by
    unfold time inputs
    rw [Fin.lastCases_last]
    exact P.retype_back (arg_last n k) u
  have h := P.graph e (.deadline n k) (P.inputs n k v u)
  have eq : (fun j => P.put e _ (P.inputs n k v u j)) =
      Fin.snoc (P.r e n ∘ v) (P.i e u) := by
    funext j
    change Fin (k+2) at j
    cases j using Fin.lastCases
    · unfold inputs
      rw [Fin.lastCases_last,Fin.snoc_last]
      exact P.put_retype e (arg_last n k).symm u
    · unfold inputs
      rename_i j
      rw [Fin.lastCases_castSucc,Fin.snoc_castSucc]
      exact P.put_retype e (arg_rep n k j).symm (v j)
  rw [eq] at h
  exact h.trans (by change P.reps.deadline n k _ _ ↔ _; rw [hv,ht])

theorem proj_iff (n) (u : P.row.A (n+1)) (v : P.row.A n) :
    proj (P.model e) n (P.a e _ u) (P.a e _ v) ↔ P.row.tower.p n u = v := by
  have h := P.graph e (.proj n)
    (P.pair (Symbol.proj n).sorts u (P.point n v))
  erw [P.put_pair] at h
  exact h.trans (P.point n).injective.eq_iff

theorem lab_iff (n) (u : P.row.A (n+1)) (v : B.X (n+1)) :
    lab (P.model e) n (P.a e _ u) (P.x e _ v) ↔ P.row.tower.lab (n+1) u = v := by
  have h := P.graph e (.lab n) (P.pair (Symbol.lab n).sorts u v)
  erw [P.put_pair] at h
  exact h

theorem sim_iff (n) (u v : P.row.A (n+1)) (t : B.I) :
    sim (P.model e) n (P.a e _ u) (P.a e _ v) (P.i e t) ↔
      (P.row.tower.U (n+1)).v u v = ↑t := by
  have h := P.graph e (.sim n) (P.triple (Symbol.sim n).sorts u v t)
  erw [P.put_triple] at h
  exact h

theorem mark_iff (n) (u : P.row.A (n+1)) :
    mark (P.model e) n (P.a e _ u) ↔ P.row.marking.C (n+1) u := by
  have h := P.graph e (.mark n) (fun _ => u)
  have eq : (fun _ : Fin 1 => P.a e _ u) = ![P.a e _ u] := by
    funext j; fin_cases j; rfl
  unfold mark
  rw [← eq]
  exact h


def coordinates : Coordinates (P.model e) B P.row.A where
  typed := P.typed e
  i := P.i e
  x := P.x e
  a := P.a e
  injI := P.inj e .value
  injX n := P.inj e (.node n)
  injA n := (P.inj e (ball n)).comp (P.point n).injective
  ranI := P.mem_iff e .value
  ranX n := P.mem_iff e (.node n)
  ranA n z := by
    rw [P.mem_iff e]
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨a,rfl⟩ := (P.point n).surjective b
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨P.point n a,rfl⟩
  order := P.lt_iff e
  constants := P.threshold_iff e
  tree := P.parent_iff e

theorem interprets : (P.coordinates e).Interprets P.row.tower P.row.marking := by
  refine ⟨P.proj_iff e,?_,P.sim_iff e,?_⟩
  · rintro (_|n) a v
    · exact iff_of_true ((P.coordinates e).root a v) ((B.single _).symm.trans (B.single v))
    · exact P.lab_iff e n a v
  · rintro (_|n) a
    · exact iff_of_true ((P.coordinates e).ma 0 a) (root_marked _ B.finite _)
    · exact P.mark_iff e n a

theorem valid : RowTheory (P.model e) := (P.interprets e).valid

theorem lt_args {a b} (h : lt (P.model e) a b) :
    (∃ u, P.i e u = a) ∧ (∃ v, P.i e v = b) :=
  ⟨(P.mem_iff e .value a).mp ((P.typed e).support (n := 2) ⟨.lt,rfl⟩ ![a,b] h 0),
    (P.mem_iff e .value b).mp ((P.typed e).support (n := 2) ⟨.lt,rfl⟩ ![a,b] h 1)⟩

theorem ordered : Ordered (P.model e) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a h
    obtain ⟨u,rfl⟩ := (P.lt_args e h).1
    exact (lt_irrefl u) ((P.lt_iff e u u).mp h)
  · intro a b c h k
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := P.lt_args e h
    obtain ⟨w,rfl⟩ := (P.lt_args e k).2
    exact (P.lt_iff e u w).mpr (((P.lt_iff e _ _).mp h).trans ((P.lt_iff e _ _).mp k))
  · intro a b ha hb
    obtain ⟨u,rfl⟩ := (P.mem_iff e .value a).mp ha
    obtain ⟨v,rfl⟩ := (P.mem_iff e .value b).mp hb
    rcases (fun u v : B.I => lt_trichotomy u v) u v with h | h | h
    · exact Or.inr (Or.inl ((P.lt_iff e _ _).mpr h))
    · exact Or.inl (congrArg (P.i e) h)
    · exact Or.inr (Or.inr ((P.lt_iff e _ _).mpr h))
  · intro a b h
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := P.lt_args e h
    obtain ⟨w,l,r⟩ := exists_between ((P.lt_iff e _ _).mp h)
    exact ⟨P.i e w,(P.lt_iff e _ _).mpr l,(P.lt_iff e _ _).mpr r⟩
  · intro a ha
    obtain ⟨u,rfl⟩ := (P.mem_iff e .value a).mp ha
    obtain ⟨v,hv⟩ := (fun u : B.I => exists_lt u) u
    exact ⟨P.i e v,(P.lt_iff e _ _).mpr hv⟩
  · intro a ha
    obtain ⟨u,rfl⟩ := (P.mem_iff e .value a).mp ha
    obtain ⟨v,hv⟩ := (fun u : B.I => exists_gt u) u
    exact ⟨P.i e v,(P.lt_iff e _ _).mpr hv⟩

theorem constants (n) : Constants (P.model e) n := by
  refine ⟨⟨_,(P.threshold_iff e n _).mpr rfl⟩,?_,?_⟩
  · exact fun u v hu hv => ((P.threshold_iff e _ _).mp hu).trans
      ((P.threshold_iff e _ _).mp hv).symm
  · intro u v hu hv
    rw [(P.threshold_iff e _ _).mp hu,(P.threshold_iff e _ _).mp hv]
    exact (P.lt_iff e _ _).mpr (B.inc (Nat.lt_succ_self n))

theorem parent_args {n a b} (h : parent (P.model e) n a b) :
    (∃ u, P.x e (n+1) u = a) ∧ (∃ v, P.x e n v = b) :=
  ⟨(P.mem_iff e (.node (n+1)) a).mp
      ((P.typed e).support (n := 2) ⟨.parent n,rfl⟩ ![a,b] h 0),
    (P.mem_iff e (.node n) b).mp
      ((P.typed e).support (n := 2) ⟨.parent n,rfl⟩ ![a,b] h 1)⟩

theorem owner_args {n a b} (h : owner (P.model e) n a b) :
    (∃ u, P.r e n u = a) ∧ (∃ v, P.x e (n+1) v = b) :=
  ⟨(P.mem_iff e (.rep n) a).mp
      ((P.typed e).support (n := 2) ⟨.owner n,rfl⟩ ![a,b] h 0),
    (P.mem_iff e (.node (n+1)) b).mp
      ((P.typed e).support (n := 2) ⟨.owner n,rfl⟩ ![a,b] h 1)⟩

theorem edge_args {n a b c} (h : edge (P.model e) n a b c) :
    (∃ u, P.x e (n+2) u = a) ∧ (∃ v, P.r e n v = b) ∧ (∃ w, P.r e (n+1) w = c) :=
  ⟨(P.mem_iff e (.node (n+2)) a).mp
      ((P.typed e).support (n := 3) ⟨.edge n,rfl⟩ ![a,b,c] h 0),
    (P.mem_iff e (.rep n) b).mp
      ((P.typed e).support (n := 3) ⟨.edge n,rfl⟩ ![a,b,c] h 1),
    (P.mem_iff e (.rep (n+1)) c).mp
      ((P.typed e).support (n := 3) ⟨.edge n,rfl⟩ ![a,b,c] h 2)⟩

theorem tree_level (n) : TreeLevel (P.model e) n := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨u,rfl⟩ := (P.mem_iff e (.node (n+1)) _).mp ha
    exact ⟨_,(P.parent_iff e n u _).mpr rfl⟩
  · intro a b c h k
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := P.parent_args e h
    obtain ⟨w,rfl⟩ := (P.parent_args e k).2
    exact congrArg (P.x e n) (((P.parent_iff e n u v).mp h).symm.trans
      ((P.parent_iff e n u w).mp k))
  · intro a ha
    obtain ⟨u,rfl⟩ := (P.mem_iff e (.node n) _).mp ha
    obtain ⟨v,hv⟩ := B.onto n u
    exact ⟨_,(P.parent_iff e n v u).mpr hv⟩
  · intro a ha
    obtain ⟨u,rfl⟩ := (P.mem_iff e (.rep n) _).mp ha
    exact ⟨_,(P.owner_iff e n u _).mpr rfl⟩
  · intro a b c h k
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := P.owner_args e h
    obtain ⟨w,rfl⟩ := (P.owner_args e k).2
    exact congrArg (P.x e (n+1)) (((P.owner_iff e n u v).mp h).symm.trans
      ((P.owner_iff e n u w).mp k))
  · intro a b c d h k
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := P.edge_args e h
    obtain ⟨z,rfl⟩ := (P.edge_args e k).2.2
    exact congrArg (P.r e (n+1)) (P.reps.functional
      ((P.edge_iff e n u v w).mp h) ((P.edge_iff e n u v z).mp k))
  · intro a b c h
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := P.edge_args e h
    obtain ⟨hu,hv⟩ := P.reps.endpoints ((P.edge_iff e n u v w).mp h)
    exact ⟨(P.owner_iff e (n+1) w u).mpr hu,_,(P.owner_iff e n v _).mpr rfl,
      (P.parent_iff e (n+1) u _).mpr hv⟩

theorem skeleton : Skeleton (P.model e) := by
  refine ⟨P.ordered e,?_,fun n => ⟨P.constants e n,P.tree_level e n⟩⟩
  intro a b ha hb
  obtain ⟨u,rfl⟩ := (P.mem_iff e (.node 0) _).mp ha
  obtain ⟨v,rfl⟩ := (P.mem_iff e (.node 0) _).mp hb
  exact congrArg (P.x e 0) ((B.single u).symm.trans (B.single v))

theorem clean (e : P.Numbering Empty) (z : ℕ) :
    ∃ s, mem (P.model e) s z := by
  obtain ⟨⟨s,a⟩|j,rfl⟩ := e.surjective z
  · exact ⟨s,(P.mem_iff e s _).mpr ⟨a,rfl⟩⟩
  · exact nomatch j

theorem exists_clean :
    ∃ e : P.Numbering Empty, signature.Typed (P.model e) ∧
      Skeleton (P.model e) ∧ RowTheory (P.model e) ∧
      (∀ z, ∃ s, mem (P.model e) s z) ∧
      (P.coordinates e).Interprets P.row.tower P.row.marking := by
  obtain ⟨f⟩ := P.number Empty
  exact ⟨f,P.typed f,P.skeleton f,P.valid f,P.clean f,P.interprets f⟩

end Presentation
end Transfer.Rows

#print axioms Transfer.Rows.Presentation.exists_clean
#print axioms Transfer.Rows.Presentation.deadline_iff

