/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Mathlib.Tactic.FinCases
import Transfer.Sorted
import Transfer.FirstOrder
import Mathlib.Tactic.DeriveCountable

/-!
# The signature of the complete first-order theory

Positive levels are indexed by their predecessors, so there is no
representative sort over the root. A₀ and X₀ are the same sort. The
variables k below count the arity minus one for a nonempty finite set.
The order elements t₁, t₂, ... are named by singleton predicates.
-/
namespace Transfer.Concrete

inductive SortId where
  | value
  | node (n : ℕ)
  | rep (n : ℕ)
  | row (n : ℕ)
  deriving DecidableEq, Countable

def SortId.height : SortId → ℕ
  | .value => 0
  | .node n => n
  | .rep n | .row n => n+1

def ball : ℕ → SortId
  | 0 => .node 0
  | n+1 => .row n

inductive Symbol where
  | lt
  | threshold (n : ℕ)
  | parent (n : ℕ)
  | owner (n : ℕ)
  | count (n k d : ℕ)
  | block (n k b : ℕ)
  | deadline (n k : ℕ)
  | edge (n : ℕ)
  | proj (n : ℕ)
  | lab (n : ℕ)
  | sim (n : ℕ)
  | mark (n : ℕ)
  deriving DecidableEq, Countable

namespace Symbol

def arity : Symbol → ℕ
  | .lt | .parent _ | .owner _ | .proj _ | .lab _ => 2
  | .threshold _ | .mark _ => 1
  | .count _ k _ | .block _ k _ => k+1
  | .deadline _ k => k+2
  | .edge _ | .sim _ => 3

def sorts : (s : Symbol) → Fin s.arity → SortId
  | .lt => fun _ => .value
  | .threshold _ => fun _ => .value
  | .parent n => ![.node (n+1),.node n]
  | .owner n => ![.rep n,.node (n+1)]
  | .count n _ _ | .block n _ _ => fun _ => .rep n
  | .deadline n k => fun i => if i.val = k+1 then .value else .rep n
  | .edge n => ![.node (n+2),.rep n,.rep (n+1)]
  | .proj n => ![.row n,ball n]
  | .lab n => ![.row n,.node (n+1)]
  | .sim n => ![.row n,.row n,.value]
  | .mark n => fun _ => .row n

def level : Symbol → ℕ
  | .lt => 0
  | .edge n => n+2
  | .threshold n | .parent n | .owner n | .count n _ _ | .block n _ _
  | .deadline n _ | .proj n | .lab n | .sim n | .mark n => n+1

theorem covers (s : Symbol) (i : Fin s.arity) : (s.sorts i).height ≤ s.level := by
  cases s with
  | deadline n k => simp only [sorts,level]; split <;> simp [SortId.height]
  | proj n =>
    change Fin 2 at i
    cases n <;> fin_cases i <;> simp [sorts,ball,SortId.height,level]
  | parent n | owner n | lab n =>
    change Fin 2 at i
    fin_cases i <;> simp [sorts,SortId.height,level]
  | edge n | sim n =>
    change Fin 3 at i
    fin_cases i <;> simp [sorts,SortId.height,level]
  | _ => simp [sorts,SortId.height,level]

end Symbol

def signature : Sorted.Signature where
  Idx := SortId
  symbol n := {s : Symbol // s.arity = n}
  arg r i := r.val.sorts (Fin.cast r.property.symm i)
  ht := SortId.height
  stage r := r.val.level
  covers r i := r.val.covers (Fin.cast r.property.symm i)

instance : Countable signature.Idx := inferInstanceAs (Countable SortId)
instance (n : ℕ) : Countable (signature.symbol n) :=
  inferInstanceAs (Countable {s : Symbol // s.arity = n})

theorem unbounded : signature.Unbounded := fun n => ⟨SortId.node (n+1),Nat.lt_succ_self _⟩

abbrev L := signature.lang
abbrev Model := FO.Str L
abbrev atom (M : Model) (s : Symbol) (v : Fin s.arity → ℕ) :=
  signature.holds M ⟨s,rfl⟩ v
abbrev mem (M : Model) (s : SortId) := signature.member M s

open FO

variable {α : Type}

theorem mem_def (s : SortId) (x : α) : Def (fun M : Model => fun v => mem M s (v x)) :=
  Def.rel (L := L) (n := 1) (.inl ⟨s,rfl⟩) (fun _ => x)

theorem atom_def (s : Symbol) (a : Fin s.arity → α) :
    Def (fun M : Model => fun v => atom M s (v ∘ a)) :=
  Def.rel (L := L) (n := s.arity) (.inr ⟨s,rfl⟩) a

end Transfer.Concrete

