/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import VaughtSolution
import Mathlib.ModelTheory.Semantics
import Mathlib.Topology.Constructions
import Mathlib.Topology.Perfect

/-!
# Vaught's conjecture for finitary first-order logic

The challenge is the perfect-set formulation. A countable language may have
function symbols, constants, and relation symbols. A theory is an arbitrary
set of finitary sentences. We count models of cardinality ℵ₀ by taking their
universe to be ℕ and quotienting by isomorphism.

For the distinction between the perfect-set and cardinal formulations, see
Ackerman, Freer, and Knight, arXiv:2610.15217, §1, pp. 1–2.

Checked with Lean 4.36.0 and Mathlib (fc4f59e577fe).
Run `lake env lean VaughtChallenge.lean` in a Mathlib project.
-/

open FirstOrder

namespace VaughtReference

variable {L : Language.{0, 0}} {T : L.Theory}

/-- Structures on ℕ satisfying all the sentences of T. -/
abbrev NatModel (T : L.Theory) :=
  { M : L.Structure ℕ // @Language.Theory.Model L ℕ M T }

/-- Although the carriers coincide, the two interpretations are supplied separately. -/
def Isomorphic (M N : NatModel T) : Prop :=
  Nonempty (@Language.Equiv L ℕ ℕ M.val N.val)

def isoSetoid (T : L.Theory) : Setoid (NatModel T) where
  r := Isomorphic
  iseqv := by
    constructor
    · exact fun M => ⟨@Language.Equiv.refl L ℕ M.val⟩
    · rintro M N ⟨e⟩
      exact ⟨@Language.Equiv.symm L ℕ ℕ M.val N.val e⟩
    · rintro M N K ⟨e⟩ ⟨f⟩
      exact ⟨@Language.Equiv.comp L ℕ ℕ M.val N.val ℕ K.val f e⟩

abbrev IsoClasses (T : L.Theory) := Quotient (isoSetoid T)

/-- One coordinate for every symbol and tuple of arguments of the correct arity. -/
abbrev Coordinates (S : ℕ → Type) := Σ n, S n × (Fin n → ℕ)

/-- The two interpretation tables have the product topology, with ℕ and Bool discrete.
The unique empty tuple supplies the coordinate of each constant or nullary relation. -/
noncomputable def tables (M : NatModel T) :
    (Coordinates L.Functions → ℕ) × (Coordinates L.Relations → Bool) := by
  classical
  exact (fun ⟨n, f, a⟩ => @Language.Structure.funMap L ℕ M.val n f a,
         fun ⟨n, r, a⟩ => decide (@Language.Structure.RelMap L ℕ M.val n r a))

theorem tables_injective (T : L.Theory) : Function.Injective (tables (T := T)) := by
  intro M N h
  apply Subtype.ext
  apply Language.Structure.ext
  · funext n f a
    exact congrFun (congrArg Prod.fst h) ⟨n, f, a⟩
  · funext n r a
    have hr := congrFun (congrArg Prod.snd h) ⟨n, r, a⟩
    exact propext (by simpa [tables] using congrArg (· = true) hr)

/-- Perfectness is taken in the ambient space of labelled structures, before
quotienting. Nonemptiness is required because the empty set is perfect. -/
def HasPerfectSet (T : L.Theory) : Prop :=
  ∃ P : Set (NatModel T), P.Nonempty ∧ Perfect (tables '' P) ∧
    P.Pairwise fun M N => ¬ Isomorphic M N

/-- The absolute formulation of Vaught's conjecture. -/
def Statement : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    Countable (IsoClasses T) ∨ HasPerfectSet T

/-- Restriction to complete theories. Every complete theory with a countably
infinite model has the same models as the full theory of some structure A on ℕ. -/
def CompleteStatement : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (A : L.Structure ℕ),
    let T := @Language.completeTheory L ℕ A
    Countable (IsoClasses T) ∨ HasPerfectSet T

theorem Statement.complete (h : Statement) : CompleteStatement :=
  fun L _ A => h L (@Language.completeTheory L ℕ A)

/-- The cardinal formulation, for comparison. Under CH this follows from
the upper bound of continuum on the number of structures on ℕ. -/
def CardinalStatement : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    Countable (IsoClasses T) ∨ Cardinal.mk (IsoClasses T) = 2 ^ Cardinal.aleph0

/-- A refutation requires one theory with uncountably many isomorphism classes
and no perfect set of pairwise nonisomorphic models. -/
def Counterexample : Prop :=
  ∃ (L : Language.{0, 0}), Countable L.Symbols ∧
    ∃ T : L.Theory, Uncountable (IsoClasses T) ∧ ¬ HasPerfectSet T

theorem counterexample_iff : Counterexample ↔ ¬ Statement := by
  simp only [Counterexample, Statement, not_forall, not_or, not_countable_iff]
  simp

/-- The disproof target specified in the original challenge. -/
theorem challenge : Counterexample := VaughtChallenge.challenge

theorem refutation : ¬ Statement := counterexample_iff.mp challenge

theorem refutation_complete : ¬ CompleteStatement := VaughtChallenge.not_complete

end VaughtReference

#print axioms VaughtReference.challenge
#print axioms VaughtReference.refutation
#print axioms VaughtReference.refutation_complete

/- Run from the project root after building VaughtSolution.
   This check accepts the supplied original template either at the root
   or at its path in the source archive. When both exist, it checks both.
   It ignores the template proof hole and compares the whole preceding
   source including all definitions, normalizing line endings. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let actual := (← getFileMap).source.replace "\r\n" "\n"
  let mut found := false
  for file in ["reference/VaughtChallenge.lean.txt", "VaughtChallenge.lean"] do
    let path := System.FilePath.mk file
    if ← path.pathExists then
      let src := (← IO.FS.readFile path).replace "\r\n" "\n"
      let [before, _] := src.splitOn "/-- Prove the conjecture" |
        throwError "Expected the original challenge template in {file}"
      let expected :=
        "/-\n" ++
        "Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.\n" ++
        "Released under Apache 2.0 license as described in the file LICENSE.\n" ++
        "Authors: Matthew Harrison-Trainor\n" ++
        "-/\n" ++
        "\n" ++
        "import VaughtSolution\n" ++
        before.replace "namespace VaughtChallenge" "namespace VaughtReference" ++
        "/-- The disproof target specified in the original challenge. -/"
      unless actual.startsWith expected do
        throwError "The challenge definitions differ from {file}"
      found := true
      logInfo m!"Challenge definitions agree with {file}."
  unless found do
    throwError "Run from the project root with the original challenge file available."
  for decl in [``VaughtReference.challenge, ``VaughtReference.refutation,
      ``VaughtReference.refutation_complete] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
  logInfo "Challenge proof and axiom checks passed."
