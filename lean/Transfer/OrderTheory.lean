/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Language

/-!
# Order, tree, and carrier axioms (§4)

Each clause below is compiled to finitary first-order syntax. Quantification
over levels belongs to the outer scheme. The predicates themselves refer
only to the unary sorts and relation tables of the challenge presentation.
-/

namespace Transfer.Concrete
set_option maxHeartbeats 1000000
open FO

variable {α : Type}

def lt (M : Model) (x y : ℕ) :=
  atom M (.lt) ![x,y]

theorem lt_def (x y : α) :
    Def (fun (M : Model) v => lt M (v x) (v y)) := by
  apply (atom_def (.lt) ![x,y]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.lt))
  funext j
  change Fin 2 at j
  fin_cases j <;> rfl

def threshold (M : Model) (n : ℕ) (t : ℕ) :=
  atom M (.threshold n) ![t]

theorem threshold_def (n : ℕ) (t : α) :
    Def (fun (M : Model) v => threshold M n (v t)) := by
  apply (atom_def (.threshold n) ![t]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.threshold n))
  funext j
  change Fin 1 at j
  fin_cases j; rfl

def parent (M : Model) (n : ℕ) (x y : ℕ) :=
  atom M (.parent n) ![x,y]

theorem parent_def (n : ℕ) (x y : α) :
    Def (fun (M : Model) v => parent M n (v x) (v y)) := by
  apply (atom_def (.parent n) ![x,y]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.parent n))
  funext j
  change Fin 2 at j
  fin_cases j <;> rfl

def owner (M : Model) (n : ℕ) (r x : ℕ) :=
  atom M (.owner n) ![r,x]

theorem owner_def (n : ℕ) (r x : α) :
    Def (fun (M : Model) v => owner M n (v r) (v x)) := by
  apply (atom_def (.owner n) ![r,x]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.owner n))
  funext j
  change Fin 2 at j
  fin_cases j <;> rfl

def edge (M : Model) (n : ℕ) (u r s : ℕ) :=
  atom M (.edge n) ![u,r,s]

theorem edge_def (n : ℕ) (u r s : α) :
    Def (fun (M : Model) v => edge M n (v u) (v r) (v s)) := by
  apply (atom_def (.edge n) ![u,r,s]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.edge n))
  funext j
  change Fin 3 at j
  fin_cases j <;> rfl

def proj (M : Model) (n : ℕ) (a b : ℕ) :=
  atom M (.proj n) ![a,b]

theorem proj_def (n : ℕ) (a b : α) :
    Def (fun (M : Model) v => proj M n (v a) (v b)) := by
  apply (atom_def (.proj n) ![a,b]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.proj n))
  funext j
  change Fin 2 at j
  fin_cases j <;> rfl

def lab (M : Model) (n : ℕ) (a u : ℕ) :=
  atom M (.lab n) ![a,u]

theorem lab_def (n : ℕ) (a u : α) :
    Def (fun (M : Model) v => lab M n (v a) (v u)) := by
  apply (atom_def (.lab n) ![a,u]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.lab n))
  funext j
  change Fin 2 at j
  fin_cases j <;> rfl

def sim (M : Model) (n : ℕ) (a b t : ℕ) :=
  atom M (.sim n) ![a,b,t]

theorem sim_def (n : ℕ) (a b t : α) :
    Def (fun (M : Model) v => sim M n (v a) (v b) (v t)) := by
  apply (atom_def (.sim n) ![a,b,t]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.sim n))
  funext j
  change Fin 3 at j
  fin_cases j <;> rfl

def mark (M : Model) (n : ℕ) (a : ℕ) :=
  atom M (.mark n) ![a]

theorem mark_def (n : ℕ) (a : α) :
    Def (fun (M : Model) v => mark M n (v a)) := by
  apply (atom_def (.mark n) ![a]).congr
  intro M v
  apply Iff.of_eq
  apply congrArg (atom M (.mark n))
  funext j
  change Fin 1 at j
  fin_cases j; rfl


/-- These tactics prove first-order definability using the formula
constructors in FirstOrder.lean. -/
macro "fo_step" : tactic =>
  `(tactic| first
    | apply Def.and
    | apply Def.iff
    | apply Def.neg
    | apply Def.imp
    | apply Def.or
    | apply Def.all
    | apply Def.ex
    | apply Def.allTuple
    | apply Def.exTuple
    | (apply Def.allFin; intro)
    | (apply Def.exFin; intro)
    | apply Def.var
    | apply mem_def
    | apply lt_def
    | apply threshold_def
    | apply parent_def
    | apply owner_def
    | apply edge_def
    | apply lab_def
    | apply proj_def
    | apply sim_def
    | apply mark_def
    | apply Def.const)

macro "fo_prove" : tactic =>
  `(tactic| repeat' first | fo_step | dsimp only [Function.comp_apply])

def Ordered (M : Model) : Prop :=
  (∀ a, ¬lt M a a) ∧
  (∀ a b c, lt M a b → lt M b c → lt M a c) ∧
  (∀ a b, mem M .value a → mem M .value b → a = b ∨ lt M a b ∨ lt M b a) ∧
  (∀ a b, lt M a b → ∃ c, lt M a c ∧ lt M c b) ∧
  (∀ a, mem M .value a → ∃ b, lt M b a) ∧
  (∀ a, mem M .value a → ∃ b, lt M a b)

theorem ordered_elementary : Elementary Ordered := by
  unfold Ordered
  apply Def.sentence
  fo_prove

def Constants (M : Model) (n : ℕ) : Prop :=
  (∃ t, threshold M n t) ∧
  (∀ t s, threshold M n t → threshold M n s → t = s) ∧
  (∀ t s, threshold M n t → threshold M (n+1) s → lt M t s)

theorem constants_elementary (n : ℕ) : Elementary (fun M => Constants M n) := by
  unfold Constants
  apply Def.sentence
  fo_prove

def Root (M : Model) : Prop := ∀ x y, mem M (.node 0) x → mem M (.node 0) y → x = y

theorem root_elementary : Elementary Root := by
  unfold Root
  apply Def.sentence
  fo_prove

def TreeLevel (M : Model) (n : ℕ) : Prop :=
  (∀ x, mem M (.node (n+1)) x → ∃ y, parent M n x y) ∧
  (∀ x y z, parent M n x y → parent M n x z → y = z) ∧
  (∀ y, mem M (.node n) y → ∃ x, parent M n x y) ∧
  (∀ x, mem M (.rep n) x → ∃ y, owner M n x y) ∧
  (∀ x y z, owner M n x y → owner M n x z → y = z) ∧
  (∀ u r s t, edge M n u r s → edge M n u r t → s = t) ∧
  (∀ u r s, edge M n u r s → owner M (n+1) s u ∧
    ∃ v, owner M n r v ∧ parent M (n+1) u v)

theorem tree_elementary (n : ℕ) : Elementary (fun M => TreeLevel M n) := by
  unfold TreeLevel
  apply Def.sentence
  fo_prove

def Skeleton (M : Model) : Prop :=
  Ordered M ∧ Root M ∧ ∀ n, Constants M n ∧ TreeLevel M n

theorem skeleton_elementary : Elementary Skeleton :=
  ordered_elementary.and (root_elementary.and
    (Elementary.scheme (P := fun M n => Constants M n ∧ TreeLevel M n)
      fun n => (constants_elementary n).and (tree_elementary n)))

end Transfer.Concrete
#print axioms Transfer.Concrete.skeleton_elementary


/-!
# Relations defining the marked row (§6)

A finite similarity has a graph on pairs of distinct points. On the
diagonal every finite radius works. The value ∞ needs no new constant.
-/
namespace Transfer.Concrete
open FO

def closed (M : Model) (n a b t : ℕ) :=
  a = b ∨ ∃ s, sim M n a b s ∧ ¬ lt M s t

def opened (M : Model) (n a b t : ℕ) :=
  a = b ∨ ∃ s, sim M n a b s ∧ lt M t s

/-- At level zero there is one point. -/
def down (M : Model) (n a b t : ℕ) :=
  match n with
  | 0 => a = b
  | k+1 => closed M k a b t

def labels (M : Model) (n a v : ℕ) :=
  match n with
  | 0 => a = v
  | k+1 => lab M k a v

def marked (M : Model) (n a : ℕ) :=
  match n with
  | 0 => mem M (.node 0) a
  | k+1 => mark M k a

variable {α : Type}

theorem closed_def (n : ℕ) (a b t : α) :
    Def (fun (M : Model) v => closed M n (v a) (v b) (v t)) := by
  unfold closed
  fo_prove

theorem opened_def (n : ℕ) (a b t : α) :
    Def (fun (M : Model) v => opened M n (v a) (v b) (v t)) := by
  unfold opened
  fo_prove

theorem down_def (n : ℕ) (a b t : α) :
    Def (fun (M : Model) v => down M n (v a) (v b) (v t)) := by
  cases n
  · exact Def.var a b
  · exact closed_def _ a b t

theorem labels_def (n : ℕ) (a b : α) :
    Def (fun (M : Model) v => labels M n (v a) (v b)) := by
  cases n
  · exact Def.var a b
  · exact lab_def _ a b

theorem marked_def (n : ℕ) (a : α) :
    Def (fun (M : Model) v => marked M n (v a)) := by
  cases n
  · exact mem_def _ a
  · exact mark_def _ a

macro "ball_prove" : tactic =>
  `(tactic| repeat' first
    | apply closed_def
    | apply opened_def
    | apply down_def
    | apply labels_def
    | apply marked_def
    | fo_step
    | dsimp only [Function.comp_apply])

def RowMaps (M : Model) (n : ℕ) : Prop :=
  (∀ a, mem M (.row n) a → ∃ b, proj M n a b) ∧
  (∀ a b c, proj M n a b → proj M n a c → b = c) ∧
  (∀ b, mem M (ball n) b → ∃ a, proj M n a b) ∧
  (∀ a, mem M (.row n) a → ∃ u, lab M n a u) ∧
  (∀ a u v, lab M n a u → lab M n a v → u = v) ∧
  (∀ a b u v, proj M n a b → lab M n a u → labels M n b v → parent M n u v)

def Ultrametric (M : Model) (n : ℕ) : Prop :=
  (∀ a b, mem M (.row n) a → mem M (.row n) b → ¬a = b → ∃ t, sim M n a b t) ∧
  (∀ a b t, sim M n a b t → ¬a = b ∧ sim M n b a t) ∧
  (∀ a b t s, sim M n a b t → sim M n a b s → t = s) ∧
  (∀ a b c t, mem M .value t → closed M n a b t → closed M n b c t → closed M n a c t)

def Projection (M : Model) (n : ℕ) : Prop :=
  (∀ a b x y t, proj M n a x → proj M n b y → mem M .value t →
    closed M n a b t → down M n x y t) ∧
  (∀ a x y t, proj M n a x → mem M (ball n) y → mem M .value t →
    down M n x y t → ∃ b, proj M n b y ∧ closed M n a b t)

def ManyBalls (M : Model) (n k : ℕ) : Prop :=
  ∀ a x t, proj M n a x → mem M .value t →
    ∃ b : Fin k → ℕ,
      (∀ i, proj M n (b i) x ∧ closed M n a (b i) t) ∧
      (∀ i j, ¬ i = j → ¬opened M n (b i) (b j) t)

def AllLabels (M : Model) (n : ℕ) : Prop :=
  ∀ a x u v t, proj M n a x → labels M n x v → parent M n u v →
    mem M .value t → ∃ b, proj M n b x ∧ opened M n a b t ∧ lab M n b u

def OneBall (M : Model) (n : ℕ) : Prop :=
  (∃ a t, mem M (.row n) a ∧ threshold M n t ∧
    ∀ b, mem M (.row n) b → (mark M n b ↔ closed M n a b t)) ∧
  (∀ a x, mark M n a → proj M n a x → marked M n x)

theorem RowMaps_elementary (n : ℕ) :
    Elementary (fun M => RowMaps M n) := by
  unfold RowMaps
  apply Def.sentence
  ball_prove

theorem Ultrametric_elementary (n : ℕ) :
    Elementary (fun M => Ultrametric M n) := by
  unfold Ultrametric
  apply Def.sentence
  ball_prove

theorem Projection_elementary (n : ℕ) :
    Elementary (fun M => Projection M n) := by
  unfold Projection
  apply Def.sentence
  ball_prove

theorem ManyBalls_elementary (n k : ℕ) :
    Elementary (fun M => ManyBalls M n k) := by
  unfold ManyBalls
  apply Def.sentence
  ball_prove

theorem AllLabels_elementary (n : ℕ) :
    Elementary (fun M => AllLabels M n) := by
  unfold AllLabels
  apply Def.sentence
  ball_prove

theorem OneBall_elementary (n : ℕ) :
    Elementary (fun M => OneBall M n) := by
  unfold OneBall
  apply Def.sentence
  ball_prove

def RowTheory (M : Model) : Prop :=
  ∀ n, RowMaps M n ∧ Ultrametric M n ∧ Projection M n ∧ AllLabels M n ∧
    OneBall M n ∧ ∀ k, ManyBalls M n k

theorem rowTheory_elementary : Elementary RowTheory := by
  unfold RowTheory
  apply Elementary.scheme
  intro n
  exact (RowMaps_elementary n).and <| (Ultrametric_elementary n).and <|
    (Projection_elementary n).and <| (AllLabels_elementary n).and <|
    (OneBall_elementary n).and (Elementary.scheme (P := fun M k => ManyBalls M n k)
      (ManyBalls_elementary n))

end Transfer.Concrete
#print axioms Transfer.Concrete.rowTheory_elementary
