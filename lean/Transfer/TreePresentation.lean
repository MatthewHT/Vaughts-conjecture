/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeProfile
import Transfer.RowPresentationFamily
import Transfer.NodeConcreteMenu

/-!
# Numbering a generic labelled tree

The name of a representative includes its vertex. Different vertices
may use the same local name. The list of length zero is the root.
-/

namespace Transfer.Tree

open Concrete Concrete.Menu Configuration Finset Rows
open scoped Classical
noncomputable section

variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
  (Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd)

structure Presentable : Prop where
  root : Y.board.node []
  no_root : ∀ a, ¬Y.board.point [] a
  children : ∀ v, Y.board.node v → ∃ j, Y.board.node (j :: v)
  reps : ∀ n : ℕ, ∃ v : List ℕ, ∃ a, v.length = n+1 ∧ Y.board.point v a

namespace Presentable

abbrev Names (V : Type) := Name (List ℕ) V

def Allowed (v : List ℕ) (k : ℕ) (a : Fin (k+1) → V) (b : ℕ) :=
  Y.board.block v (univ.image a) ∧ (Y.board.code v k a).1 b

structure Encoding (M : Concrete.Model) where
  number : Names V → ℕ
  slot : ℕ → Names V
  value : ℕ → I
  i : I → ℕ
  typed : signature.Typed M
  sk : Skeleton M
  row : RowTheory M
  node : ∀ n x, mem M (.node n) x → kind (listFrame t) (slot x) = .node n ∧
      Y.uses (slot x) ∧ number (slot x) = x
  point : ∀ n x, mem M (.rep n) x → kind (listFrame t) (slot x) = .rep n ∧
      Y.uses (slot x) ∧ number (slot x) = x
  parent : ∀ n x y, Concrete.parent M n x y → parentName (listFrame t) (slot x) = slot y
  owner : ∀ n x y, Concrete.owner M n x y → parentName (listFrame t) (slot x) = slot y
  vertex : ∀ v, Y.board.node v → mem M (.node v.length) (number (.inl v))
  representative : ∀ v a, Y.board.point v a →
      mem M (.rep (v.length - 1)) (number (.inr (v,a)))
  injective : ∀ x y, mem M .value x → mem M .value y → value x = value y → x = y
  inverse : ∀ w, Y.uses w → slot (number w) = w
  one : ∀ v a, Y.board.point v a → 0 < v.length
  val_mem : ∀ u, mem M .value (i u)
  val_inv : ∀ u, value (i u) = u
  val_onto : ∀ x, mem M .value x → i (value x) = x
  lt : ∀ a b, Concrete.lt M (i a) (i b) ↔ a < b
  cut : ∀ n x, threshold M n x ↔ x = i (t (n+1))
  own : ∀ v a, Y.board.point v a →
      Concrete.owner M (v.length-1) (number (.inr (v,a))) (number (.inl v))
  edges : ∀ v, Y.board.node v → 2 ≤ v.length → ∀ a, Y.board.point v.tail a → ∀ z,
      Concrete.edge M (v.length-2) (number (.inl v)) (number (.inr (v.tail,a))) z ↔
        ∃ b, Y.board.edge v a = some b ∧ z = number (.inr (v,b))
  count : ∀ v k (x : Fin (k+1) → V), (∀ j, Y.board.point v (x j)) → ∀ d,
      Concrete.val M (v.length-1) (fun j => number (.inr (v,x j))) d ↔
        Function.Injective x ∧ (Y.num.D v).d ((univ.image x).subtype (Y.board.point v)) = d
  block : ∀ v k (x : Fin (k+1) → V), (∀ j, Y.board.point v (x j)) → ∀ b,
      Concrete.block M (v.length-1) (fun j => number (.inr (v,x j))) b ↔
        Function.Injective x ∧ Allowed Y v k x b
  deadline : ∀ v k (x : Fin (k+1) → V), (∀ j, Y.board.point v (x j)) → ∀ z,
      Concrete.deadline M (v.length-1) (fun j => number (.inr (v,x j))) z ↔
        Function.Injective x ∧ Y.board.Pending v (univ.image x) ∧ z = i (Y.d v (univ.image x))

  valid_count : ∀ n k (x : Fin (k+1) → ℕ) d, Concrete.val M n x d → Located M n x
  valid_block : ∀ n k (x : Fin (k+1) → ℕ) b, Concrete.block M n x b → Located M n x
  valid_deadline : ∀ n k (x : Fin (k+1) → ℕ) z, Concrete.deadline M n x z → Located M n x

end Presentable
end
end Transfer.Tree

