/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeInitial
import Transfer.NodeAmalgamPath
import Transfer.Generic

/-!
# Generic extensions over the prescribed infinite path

We keep one fixed ambient set of possible node and representative
names. Each job specifies a finite named base and the finite responses
that count as witnesses. We require that the names on a response can
be chosen fresh outside its base. The stage may have infinitely many
old names. Only the names added after stage zero need to be avoided
by a finite exclusion list.

The actual amalgam uses Span.attachment, including its edge and deadline
assignment. Strong copies and the numerical tables in the union come
from Chain.numerical. Thus the generic extension and the realization of
the prescribed path are proved for the very same structure.
-/

namespace Transfer.Tree
open Finset Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

universe u v
variable {U V I : Type} {K : ℕ → Type u} [LinearOrder I]
  {F : Frame U I} {N : ℕ → ℕ} {J : ℕ → Diagrams V K} {test : K 1 → Prop}

structure Configuration (F : Frame U I) (N : ℕ → ℕ)
    (J : ℕ → Diagrams V K) (test : K 1 → Prop) where
  board : Board U V K
  d : Table U V I
  num : Numeric F N J board
  valid : board.Valid F
  geom : Geometry board test
  legal : board.Legal F d

namespace Configuration
variable (X Y Z : Configuration F N J test)

abbrev Sub := StrongCopy X.num Y.num X.d Y.d

abbrev Name (U V : Type) := U ⊕ (U × V)

def uses : Name U V → Prop
  | .inl v => X.board.node v
  | .inr (v,x) => X.board.point v x

def Small := {w | X.uses w}.Finite

theorem Small.nodes {X : Configuration F N J test} (h : X.Small) :
    {v | X.board.node v}.Finite :=
  h.preimage (f := Sum.inl) (fun _ _ _ _ e => Sum.inl.inj e)

theorem Small.fibres {X : Configuration F N J test} (h : X.Small) (v : U) :
    {x | X.board.point v x}.Finite :=
  h.preimage (f := fun x => Sum.inr (v,x))
    (fun _ _ _ _ e => congrArg Prod.snd (Sum.inr.inj e))

theorem sub_uses {X Y : Configuration F N J test} (h : X.Sub Y) (w) :
    X.uses w → Y.uses w := by
  rcases w with v | ⟨v,x⟩
  · exact h.nodes v
  · exact h.points v x

/-- A finite extension of the original named stage. -/
structure Grown (Z X : Configuration F N J test) : Prop where
  sub : Z.Sub X
  extra : {w | X.uses w ∧ ¬Z.uses w}.Finite

theorem start : X.Grown X := by
  refine ⟨StrongCopy.refl _ _,?_⟩
  simp

structure Step (X Y : Configuration F N J test) : Prop where
  sub : X.Sub Y
  stage : Stage F X.board Y.board

theorem idle : X.Step X :=
  ⟨StrongCopy.refl _ _,⟨fun _ => id,fun _ _ => id,fun _ _ _ _ => rfl,
    ⟨0,fun _ _ _ => id⟩⟩⟩

end Configuration

/-- A request with its parameters and its old slots already instantiated.
Different placements of the same abstract request are different jobs. -/
structure Job (F : Frame U I) (N : ℕ → ℕ) (J : ℕ → Diagrams V K) (test : K 1 → Prop) where
  base : Configuration F N J test
  small : base.Small
  response : Configuration F N J test → Prop

namespace Job
variable {X Y Z : Configuration F N J test} (j : Job F N J test)

/-- Availability of the finite response, up to choosing names. This
mentions neither the generic union nor a single amalgamation. -/
def Supply (Z : Configuration F N J test) :=
  ∀ W : Set (Configuration.Name U V), W.Finite →
    ∃ R, j.response R ∧ R.Small ∧ j.base.Sub R ∧
      ∀ w, R.uses w → Z.uses w ∨ w ∈ W → j.base.uses w

def Solved (X : Configuration F N J test) :=
  ∃ R, j.response R ∧ R.Sub X

def Meets (X Y : Configuration F N J test) := j.base.Sub X → j.Solved Y

theorem persistent (h : j.Solved X) (k : X.Sub Y) : j.Solved Y := by
  obtain ⟨R,r,t⟩ := h
  exact ⟨R,r,t.trans k⟩

theorem choose_fresh (h : j.Supply Z) (g : Z.Grown X) (b : j.base.Sub X) :
    ∃ R, j.response R ∧ R.Small ∧ j.base.Sub R ∧
      ∀ w, j.base.uses w ↔ X.uses w ∧ R.uses w := by
  obtain ⟨R,r,m,br,fr⟩ := h _ g.extra
  refine ⟨R,r,m,br,fun w => ⟨fun a =>
    ⟨Configuration.sub_uses b w a,Configuration.sub_uses br w a⟩,?_⟩⟩
  rintro ⟨x,t⟩
  apply fr w t
  by_cases hz : Z.uses w
  · exact Or.inl hz
  · exact Or.inr ⟨x,hz⟩

variable [Countable V]

/-- A fresh response forms a finite span over the named base. The
nontrivial extension step is exactly numerical tree amalgamation. -/
theorem attach (h : j.Supply Z) (g : Z.Grown X) (b : j.base.Sub X)
    (up : ∀ i : I, ∃ k, i < k) :
    ∃ Y, Z.Grown Y ∧ X.Step Y ∧ j.Solved Y := by
  obtain ⟨R,hr,sm,br,overlap⟩ := j.choose_fresh h g b
  let S : Bool → Configuration F N J test := fun a => if a then X else R
  have a : Span j.base.num (fun i => (S i).num) j.base.d (fun i => (S i).d) := by
    refine ⟨?_,fun v => overlap (.inl v),fun v x => overlap (.inr (v,x)),
      j.small.nodes,j.small.fibres⟩
    intro i
    cases i
    · exact br
    · exact b
  obtain ⟨M,Q,f,ok,geo,leg,st,cp⟩ := a.attachment (fun i => (S i).valid)
    (fun i => (S i).geom) (fun i => (S i).legal) up sm.nodes
  let Y : Configuration F N J test := ⟨M.board F,f,Q,ok,geo,leg⟩
  have xy : X.Sub Y := cp true
  have yr : ∀ w, Y.uses w → X.uses w ∨ R.uses w := by
    rintro (v | ⟨v,x⟩) ⟨i,hx⟩
    · cases i
      · exact Or.inr hx
      · exact Or.inl hx
    · cases i
      · exact Or.inr hx
      · exact Or.inl hx
  refine ⟨Y,⟨g.sub.trans xy,?_⟩,⟨xy,st⟩,R,hr,cp false⟩
  apply (g.extra.union sm).subset
  rintro w ⟨hw,hz⟩
  exact (yr w hw).imp (fun x => ⟨x,hz⟩) id

end Job

variable {ι : Type v} {Z : Configuration F N J test}
  (jobs : ι → Job F N J test)

/-- A countable schedule of stages over the fixed initial tree. -/
structure Run (jobs : ι → Job F N J test) (Z : Configuration F N J test) where
  data : ℕ → Configuration F N J test
  starts : data 0 = Z
  step : ∀ i, (data i).Step (data (i+1))
  met : ∀ j s, ∃ i, s ≤ i ∧ (jobs j).Meets (data i) (data (i+1))

namespace Run
variable [Countable V]

theorem build [Countable ι] (up : ∀ i : I, ∃ k, i < k)
    (supply : ∀ i, (jobs i).Supply Z) : Nonempty (Run jobs Z) := by
  obtain ⟨f,hit⟩ := Generic.Catalogue.schedule ι
  let State := {X : Configuration F N J test // Z.Grown X}
  have step (n : ℕ) (X : State) : ∃ Y : State, X.val.Step Y.val ∧
      ∀ j, f n = some j → (jobs j).Meets X.val Y.val := by
    cases e : f n with
    | none => exact ⟨X,X.val.idle,fun _ eq => nomatch eq⟩
    | some j =>
      have one : ∃ Y : State, X.val.Step Y.val ∧ (jobs j).Meets X.val Y.val := by
        by_cases need : (jobs j).base.Sub X.val
        · obtain ⟨Y,g,t,r⟩ := (jobs j).attach (supply j) X.property need up
          exact ⟨⟨Y,g⟩,t,fun _ => r⟩
        · exact ⟨X,X.val.idle,fun k => (need k).elim⟩
      obtain ⟨Y,h,k⟩ := one
      exact ⟨Y,h,fun _ eq => Option.some.inj eq ▸ k⟩
  let X : ℕ → State := Nat.rec ⟨Z,Z.start⟩ fun n s => (step n s).choose
  refine ⟨⟨fun n => (X n).val,rfl,fun n => (step n (X n)).choose_spec.1,?_⟩⟩
  intro j s
  obtain ⟨n,sn,eq⟩ := hit j s
  exact ⟨n,sn,(step n (X n)).choose_spec.2 j eq⟩

variable {jobs}
omit [Countable V] in
theorem increasing (R : Run jobs Z) {i j} (h : i ≤ j) :
    (R.data i).Sub (R.data j) :=
  StrongCopy.sequence (C := fun i => (R.data i).board) (P := fun i => (R.data i).num)
    (D := fun i => (R.data i).d) (fun i => (R.step i).sub) h

/-- The path was already present at the initial stage. -/
structure Spine (Z : Configuration F N J test) where
  path : ℕ → U
  starts : ∀ n, Z.board.node (path n)
  level : ∀ n, n ≤ F.level (path n)
  parent : ∀ n, F.parent (path (n+1)) = path n

variable (R : Run jobs Z) (P : Spine Z)

def chain : Chain F K V where
  stages n := (R.data n).board
  valid n := (R.data n).valid
  step n := (R.step n).stage
  path := P.path
  starts n := by rw [R.starts]; exact P.starts n
  level := P.level
  parent := P.parent

def times (n : ℕ) := (R.data n).d

omit [Countable V] in
theorem coherent : Coherent (R.chain P) test R.times :=
  ⟨fun i => (R.data i).geom,fun i => (R.data i).legal,fun i => (R.step i).sub.preserved⟩

/-- The final union, with its numerical witnesses and the embeddings of
every earlier stage. The result stores no extension assumption. -/
structure Limit (R : Run jobs Z) (P : Spine Z) where
  num : Numeric F N J (Coherent.board (R.chain P))
  sub : ∀ i, StrongCopy (R.data i).num num (R.data i).d (Coherent.table (R.chain P) R.times)

theorem limit : Nonempty (R.Limit P) := by
  obtain ⟨Q,_,_,_,cp⟩ := Chain.numerical (C := R.chain P) (P := fun i => (R.data i).num)
    (D := R.times) (fun i => (R.step i).sub) (fun i => (R.data i).geom) (fun i => (R.data i).legal)
  exact ⟨⟨Q,cp⟩⟩

end Run

namespace Configuration

def Generic (X : Configuration F N J test) (jobs : ι → Job F N J test) :=
  ∀ j, (jobs j).Meets X X

end Configuration

namespace Run.Limit
variable {jobs} {R : Run jobs Z} {P : Spine Z} (B : R.Limit P)

def result : Configuration F N J test :=
  ⟨Coherent.board (R.chain P),Coherent.table (R.chain P) R.times,B.num,
    (R.coherent P).valid,(R.coherent P).geometry,(R.coherent P).legal_union⟩

theorem initial : Z.Sub B.result := by
  have h : (R.data 0).Sub B.result := B.sub 0
  rwa [R.starts] at h

/-- A request whose finite base occurs in the limit was active before
some scheduled visit. The response given at that visit is still strong
in the final model, so one visit suffices even for a negative edge test. -/
theorem generic : B.result.Generic jobs := by
  intro j h
  obtain ⟨i,hi⟩ := Chain.eventual (C := R.chain P) (P := fun i => (R.data i).num)
    (D := R.times) B.sub h (jobs j).base.valid (jobs j).small.nodes (jobs j).small.fibres
  obtain ⟨k,ik,hk⟩ := R.met j i
  exact (jobs j).persistent (hk (hi.trans (R.increasing ik))) (B.sub (k+1))

end Run.Limit

namespace Configuration

/-- Genericity alone only needs an initial path. The identity copies
and the diagram labels are needed for the realization conclusion. -/
theorem generic_extension [Countable ι] [Countable V] (P : Run.Spine Z)
    (up : ∀ i : I, ∃ k, i < k) (supply : ∀ i, (jobs i).Supply Z) :
    ∃ Y, Z.Sub Y ∧ Y.Generic jobs := by
  obtain ⟨R⟩ := Run.build jobs up supply
  obtain ⟨B⟩ := R.limit P
  exact ⟨B.result,B.initial,B.generic⟩

end Configuration

namespace Copy
open Realization
variable {A : Type} [SemilatticeSup A] [Nonempty A] {D : Ideals A} {L : Lists D.parts}
  {p : Realization.Path L} (Z : Copy F K V p) (T : Numeric F N J Z.board)
  (inc : StrictMono F.t)

def config : Configuration F N J Z.test :=
  ⟨Z.board,Z.deadlines,T,Z.valid,Z.geometry,Z.legal inc⟩

def spine : Run.Spine (Z.config T inc) where
  path := Z.path
  starts n := Or.inr (Z.path_mem n)
  level n := by rw [Z.level]; exact Nat.le_succ n
  parent := Z.parent

/-- The same extension realizes every job and the given decorated path.
Neither the order on decoded classes nor any extra edge equations are
assumed at the limit. -/
theorem generic_realization [Countable ι] [Countable V]
    (jobs : ι → Job F N J Z.test) (cof : ∀ b, ∃ n, ¬ F.t n ≤ b)
    (supply : ∀ i, (jobs i).Supply (Z.config T inc)) :
    ∃ (Y : Configuration F N J Z.test) (P : Branch F Y.board Y.d),
      (Z.config T inc).Sub Y ∧ Y.Generic jobs ∧ P.path = Z.path ∧ P.test = Z.test ∧
      ∃ g : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (g a) (g b) ↔ a ≤ b) ∧
        ∀ m (x : Fin (m+1) → A), ∃ (n : ℕ) (B : P.data.Continuing) (y : Fin (m+1) → P.data.Rep),
          (∀ j, P.data.system.mem B (y j) ∧ P.time (y j).val = n ∧
            P.data.system.cls (y j) = g (x j)) ∧
          Y.board.code (P.path n) m (fun j => P.name (y j).val) = Z.code m (Z.i ∘ x) := by
  have up (b : I) : ∃ i, b < i := by
    obtain ⟨n,h⟩ := cof b
    exact ⟨F.t n,lt_of_not_ge h⟩
  obtain ⟨R⟩ := Run.build jobs up supply
  let S := Z.spine T inc
  obtain ⟨B⟩ := R.limit S
  have e : (R.chain S).stages 0 = Z.board := congrArg Configuration.board R.starts
  exact ⟨B.result,(R.coherent S).branch inc cof,B.initial,B.generic,rfl,rfl,
    Z.realization (R.coherent S) e rfl inc cof⟩

end Copy
end
end Transfer.Tree

#print axioms Transfer.Tree.Job.attach
#print axioms Transfer.Tree.Configuration.generic_extension
#print axioms Transfer.Tree.Copy.generic_realization

