/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Denumerable
import Transfer.Joint
import Transfer.Hulls

/-!
# Path lifting from the local data on actual representatives

The path elements are injected into the set of all items. An item outside
the path has no image along the distinguished edge. The operation advance
is required to be the least closed set containing the defined images.
The mark of a point is derived from its partial orbit. This construction
links the numerical stabilization proof with the bounded extension argument.
-/

namespace Transfer.PathLifting
open Audit.Ideals Audit.Ideals.System Audit.Stabilization
open scoped Classical
noncomputable section

variable {I X U Q K : Type} [Preorder I] {D : Joint.Data I X}
  {le : Q → Q → Prop} {canon : ∀ _n k : ℕ, (Fin k → Q) → K}

def raw (i : X → U) (T : Finset X) (y : U) := ∃ x ∈ T, i x = y

structure Decorated (D : Joint.Data I X) (U : Type)
    (le : Q → Q → Prop) (canon : ∀ _n k : ℕ, (Fin k → Q) → K) where
  orders : D.LocalOrders
  sub : D.Subblocks
  j : D.system.Decoded ≃ Q
  order : ∀ p q, D.system.below p q ↔ le (j p) (j q)
  i : X ↪ U
  level : U → ℕ
  time : ∀ x, level (i x) = D.level x
  child : U → Prop
  rep : ∀ x, ¬child (i x)
  parent : U → Option U
  noParent : ∀ x, parent (i x) = none
  edge : Option U → U → Option U
  along : ∀ x, edge none (i x) = (D.edge x).map i
  source : ∀ x y, edge none x = some y → ∃ a, i a = x
  code : ∀ _n k : ℕ, (Fin k → U) → K
  canon_empty : ∀ n (xs : Fin 0 → U) qs, code n 0 xs = canon n 0 qs
  record : ∀ (b : D.Continuing) k (xs : Fin k → D.Rep), (∀ a, (xs a).val ∈ b.val) →
    code (D.level (D.top b).val) k (fun a => i (xs a).val) =
      canon (D.level (D.top b).val) k (fun a => j (D.system.cls (xs a)))
  closed : ℕ → (U → Prop) → Prop
  finite : ∀ n A, closed n A → ∃ l : List U, ∀ x, A x → x ∈ l
  timed : ∀ n A, closed n A → ∀ x, A x → level x = n
  empty : ∀ n, closed n (fun _ => False)
  block : ∀ b : D.Continuing, closed (D.level (D.top b).val) (raw i b.val)
  forward : ∀ n (T : Finset X), (∀ x ∈ T, D.level x = n) →
    closed (n+1) (raw i (D.advance T))
  least : ∀ n (T : Finset X), (∀ x ∈ T, D.level x = n) →
    ∀ B, closed (n+1) B → (∀ x ∈ T, ∀ y, D.edge x = some y → B (i y)) →
      ∀ y ∈ D.advance T, B (i y)

namespace Decorated

variable (P : Decorated D U le canon)

def mark (u : U) : Option Q :=
  if h : ∃ x : D.Rep, P.i x.val = u then some (P.j (D.system.cls h.choose)) else none

theorem read (x : D.Rep) : P.mark (P.i x.val) = some (P.j (D.system.cls x)) := by
  have h : ∃ y : D.Rep, P.i y.val = P.i x.val := ⟨x,rfl⟩
  have e : h.choose = x := Subtype.ext (P.i.injective h.choose_spec)
  unfold mark
  rw [dite_eq_left h,e]

theorem origin {u q} (e : P.mark u = some q) : ∃ x : D.Rep, P.i x.val = u := by
  by_contra h
  simp [mark,h] at e

theorem before {x y : X} (h : D.edge x = some y) (hy : D.survives y) : D.survives x := by
  obtain ⟨f,rfl,hf⟩ := hy
  exact ⟨fun | 0 => x | k+1 => f k,rfl,by intro k; cases k with
    | zero => exact h
    | succ k => exact hf k⟩

theorem trace (u : U) : P.mark u = (P.edge none u).bind P.mark := by
  by_cases h : ∃ x : D.Rep, P.i x.val = u
  · obtain ⟨x,rfl⟩ := h
    rw [P.read,P.along,D.step_eq]
    change _ = P.mark (P.i (D.step x).val)
    rw [P.read]
    exact congrArg some (congrArg P.j (D.system.walk_cls 1 x).symm)
  · have e : P.mark u = none := by simp [mark,h]
    rw [e]
    cases he : P.edge none u with
    | none => rfl
    | some v =>
      change none = P.mark v
      cases hv : P.mark v with
      | none => rfl
      | some q =>
        obtain ⟨x,rfl⟩ := P.source u v he
        obtain ⟨y,rfl⟩ := P.origin hv
        rw [P.along] at he
        obtain ⟨z,hz,ez⟩ := Option.map_eq_some_iff.mp he
        have ezy := P.i.injective ez
        exact (h ⟨⟨x,before (ezy ▸ hz) y.property⟩,rfl⟩).elim

theorem stored {n A} (s : Slice D.system n A) (k : ℕ) (xs : Fin k → U)
    (hx : ∀ a, ∃ x, A x ∧ P.i x.val = xs a) (qs : Fin k → Q)
    (hq : ∀ a, P.mark (xs a) = some (qs a)) : P.code n k xs = canon n k qs := by
  cases s with
  | empty e =>
    cases k with
    | zero => exact P.canon_empty n xs qs
    | succ k =>
      obtain ⟨x,hx,_⟩ := hx 0
      exact (e x hx).elim
  | block b hb e =>
    subst A
    let ys := fun a => (hx a).choose
    have mem (a) : (ys a).val ∈ b.val := by
      have hm := (hx a).choose_spec.1
      exact hm
    have eq (a) : P.i (ys a).val = xs a := (hx a).choose_spec.2
    have eq' (a) : P.j (D.system.cls (ys a)) = qs a := by
      have ha := hq a
      rw [← eq,P.read] at ha
      exact Option.some.inj ha
    have val := P.record b k ys mem
    change D.level (D.top b).val = n at hb
    rw [hb,funext eq,funext eq'] at val
    exact val

def base : Base le canon where
  U := U
  X := D.Rep
  B := D.Continuing
  S := D.system
  r := D.reading P.orders P.sub P.j P.order
  pt x := P.i x.val
  level := P.level
  time x := P.time x.val
  child := P.child
  rep x := P.rep x.val
  parent := P.parent
  noParent x := P.noParent x.val
  edge := P.edge
  onPath x := by rw [P.along,D.step_eq]; rfl
  mark := P.mark
  read := P.read
  trace := P.trace
  code := P.code
  record := P.stored
  closed := P.closed
  finite := P.finite
  timed := P.timed
  strong := by
    intro n A s
    cases s with
    | empty e =>
      have eq : image (fun x : D.Rep => P.i x.val) A = fun _ => False := by
        funext y
        simp [image,e]
      rw [eq]
      exact P.empty n
    | block b hb e =>
      subst n
      have eq : image (fun x : D.Rep => P.i x.val) A = raw P.i b.val := by
        rw [e]
        funext y
        exact propext ⟨fun ⟨x,hx,ex⟩ => ⟨x.val,hx,ex⟩,
          fun ⟨x,hx,ex⟩ => ⟨⟨x,b.property.2 x hx⟩,hx,ex⟩⟩
      rw [eq]
      exact P.block b

/-- Projection of a finite selection to the representatives over the
distinguished node. -/
def project (A : U → Prop) : Finset X :=
  if hf : {x | A (P.i x)}.Finite then hf.toFinset else ∅

theorem mem_project {n A} (h : P.closed n A) (x : X) :
    x ∈ P.project A ↔ A (P.i x) := by
  obtain ⟨l,hl⟩ := P.finite n A h
  have hf : {u | A u}.Finite := (l.finite_toSet).subset (fun u hu => hl u hu)
  have fin : {x | A (P.i x)}.Finite := hf.preimage P.i.injective.injOn
  rw [project,dite_eq_left fin,Set.Finite.mem_toFinset]
  rfl

theorem timing {n A} (h : P.closed n A) : ∀ x ∈ P.project A, D.level x = n := by
  intro x hx
  rw [← P.time]
  exact P.timed n _ h _ ((P.mem_project h x).mp hx)

theorem project_raw (T : Finset X) : P.project (raw P.i T) = T := by
  have mem (x) : raw P.i T (P.i x) ↔ x ∈ T := by
    constructor
    · rintro ⟨z,hz,e⟩
      exact P.i.injective e ▸ hz
    · exact fun hx => ⟨x,hx,rfl⟩
  have fin : {x | raw P.i T (P.i x)}.Finite :=
    T.finite_toSet.subset (fun x hx => (mem x).mp hx)
  ext x
  rw [project,dite_eq_left fin,Set.Finite.mem_toFinset]
  exact mem x

def closure : ForwardClosure P.base where
  next _ A := raw P.i (D.advance (P.project A))
  closed n A h := P.forward n _ (P.timing h)
  onPath := by
    rintro n A h _ ⟨x,_,rfl⟩
    exact ⟨P.noParent x,P.rep x⟩
  takes := by
    intro n A h u hu y e
    change P.edge none u = some y at e
    obtain ⟨x,rfl⟩ := P.source u y e
    rw [P.along] at e
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨z,D.forward ((P.mem_project h x).mpr hu) hz,rfl⟩
  least := by
    rintro n A B ha hb takes _ ⟨y,hy,rfl⟩
    apply P.least n _ (P.timing ha) B hb _ y hy
    intro x hx z e
    apply takes (P.i x) ((P.mem_project ha x).mp hx)
    change P.edge none (P.i x) = some (P.i z)
    rw [P.along,e]
    rfl

theorem iteration {f : Family P.base.U} {m : ℕ} (it : P.closure.Iterates f m) (k : ℕ) :
    f (m+1+k) = raw P.i (walk D.advance k (D.advance (P.project (f m)))) := by
  induction k with
  | zero => exact it m le_rfl
  | succ k ih =>
    rw [Nat.add_succ,it _ (by omega),ih]
    change raw P.i (D.advance (P.project (raw P.i _))) = _
    rw [P.project_raw]
    rfl

theorem stabilizes : P.closure.Stabilizes := by
  apply P.closure.stabilizes_of_slice
  intro f m hc it
  let T := D.advance (P.project (f m))
  have ht : ∀ x ∈ T, D.level x = m+1 := D.nextSet (P.timing hc)
  have times (k) : ∀ x ∈ walk D.advance k T, D.level x = m+1+k := by
    induction k with
    | zero => exact ht
    | succ k ih => exact D.nextSet ih
  obtain ⟨k,_,emp | ⟨_,st⟩⟩ := stabilization (D.traceRules ht)
  · have z : walk D.advance k T = ∅ := Finset.card_eq_zero.mp (emp k le_rfl)
    refine ⟨m+1+k,by omega,fun _ => False,.empty (by simp),?_⟩
    rw [P.iteration it k]
    change raw P.i (walk D.advance k T) = _
    rw [z]
    funext u
    simp [raw,image]
  · let b : D.Continuing := ⟨walk D.advance k T,(st k le_rfl).1,
      D.stable_survives (n := m+1) (T := T) (k := k) (fun i hi => (st i hi).2.2)⟩
    have he : D.system.height b = m+1+k := times k _ (D.top_mem b)
    refine ⟨m+1+k,by omega,D.system.mem b,.block b he rfl,?_⟩
    rw [P.iteration it k]
    funext u
    exact propext ⟨fun ⟨x,hx,ex⟩ => ⟨⟨x,b.property.2 x hx⟩,hx,ex⟩,
      fun ⟨x,hx,ex⟩ => ⟨x.val,hx,ex⟩⟩

theorem hulls (h : LocalEnlargement P.base) : Hulls P.base :=
  P.closure.hulls h.bounded P.stabilizes

theorem listing (V : Type) [Countable V] : Nonempty (Listing V) := by
  let := Encodable.ofCountable V
  exact ⟨⟨Encodable.decode,fun v => ⟨Encodable.encode v,Encodable.encodek v⟩⟩⟩

variable {J Y V : Type} [Preorder J] {E : Joint.Data J Y}

theorem lift [Countable U] [Countable V] (R : Decorated E V le canon)
    (l : LocalEnlargement P.base) (r : LocalEnlargement R.base)
    (e : Extends P.base R.base) (e' : Extends R.base P.base) :
    ∃ f : Iso P.base R.base, ∀ x : D.Rep, ∃ y : E.Rep,
      f.map (P.i x.val) = R.i y.val ∧ P.j (D.system.cls x) = R.j (E.system.cls y) := by
  obtain ⟨p⟩ := listing U
  obtain ⟨q⟩ := listing V
  obtain ⟨f⟩ := PathLifting.lift e e' (P.hulls l) (R.hulls r) p q
  refine ⟨f,?_⟩
  intro x
  have eq : P.mark (P.i x.val) = R.mark (f.map (P.i x.val)) := f.prescribed _
  rw [P.read] at eq
  obtain ⟨y,hy⟩ := R.origin eq.symm
  rw [← hy,R.read] at eq
  exact ⟨y,hy.symm,Option.some.inj eq⟩

#print axioms lift
end Decorated
end
end Transfer.PathLifting
