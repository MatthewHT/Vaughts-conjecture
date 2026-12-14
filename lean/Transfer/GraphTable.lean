/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Translate

/-!
# Relational reduction for function symbols

A symbol for a function of arity k has arity k+1 in the new language.
The first argument is the value. We first translate the formula on
actual graphs and then impose totality and uniqueness of all the graphs.
-/

namespace Transfer.Graph
open FirstOrder Normal Relational
open scoped Classical
noncomputable section

universe u v w

inductive Symbol (L : Language.{u,v}) : ℕ → Type (max u v) where
  | rel {n} : L.Relations n → Symbol L n
  | graph {n} : L.Functions n → Symbol L (n+1)

variable {L : Language.{u,v}}

instance [Countable L.Symbols] : Countable (Σ n, Symbol L n) := by
  let g : L.Symbols → Σ n, Symbol L n
    | .inl ⟨n,f⟩ => ⟨n+1,.graph f⟩
    | .inr ⟨n,r⟩ => ⟨n,.rel r⟩
  apply Function.Surjective.countable (f := g)
  rintro ⟨n,r⟩
  cases r with
  | graph f => exact ⟨.inl ⟨_,f⟩,rfl⟩
  | rel r => exact ⟨.inr ⟨_,r⟩,rfl⟩

def graphs (L : Language.{u,v}) (M : L.Structure ℕ) : Table (Symbol L) ℕ
  | _, .rel r, x => @Language.Structure.RelMap L ℕ M _ r x
  | _, .graph f, x => x 0 = @Language.Structure.funMap L ℕ M _ f (Fin.tail x)


abbrev Tables (L : Language.{u,v}) := (Query L.Functions → ℕ) × (Query L.Relations → Bool)

def structureOf (z : Tables L) : L.Structure ℕ where
  funMap := fun {n} f x => z.1 ⟨⟨n,f⟩,x⟩
  RelMap := fun {n} r x => z.2 ⟨⟨n,r⟩,x⟩ = true

def relationalize (z : Tables L) : Code (Symbol L) := fun q =>
  decide (graphs L (structureOf z) q.1.1 q.1.2 q.2)

def Good (c : Code (Symbol L)) :=
  ∀ (k : ℕ) (f : L.Functions k) (x : Fin k → ℕ),
    ∃! b, read c (k+1) (.graph f) (Fin.cons b x)

end
end Transfer.Graph

