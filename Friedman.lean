import Friedman.Finish
import Friedman.Encoder
import Friedman.Countable
import Lean.Util.CollectAxioms

/-!
# Friedman's question

All presentations have domain ℕ, and structures use the σ-algebras induced by
the relation and function tables. Any countable first-order signature is allowed.
The quantified sentence uses the infinitary syntax from InfinitaryLogic.
The main theorem is `solution`. The maps in `BorelIso` induce inverse maps on
classes. The two-sided reduction conditions are expanded in `bireducible`.
-/
namespace Friedman
open FirstOrder VaughtChallenge
open scoped Transfer.ModelBorel

theorem all_encoders : Encoders := by
  intro R hR σ c C
  exact encoder C

variable {L : Language.{0,0}} [Countable L.Symbols]

theorem invariant_borel {C : Set (Infinitary.Structures L)}
    (hm : MeasurableSet C) (hc : Infinitary.Invariant C) :
    Elementary (Infinitary.isoOn C) :=
  general all_encoders hm hc

theorem invariant_borel_strong {C : Set (Infinitary.Structures L)}
    (hm : MeasurableSet C) (hc : Infinitary.Invariant C)
    [Infinite (Quotient (Infinitary.isoOn C))] :
    SmallComplete (Infinitary.isoOn C) :=
  general_strong all_encoders hm hc

/-- A first-order theory in the Borel degree of every infinitary sentence. -/
theorem solution (φ : L.Sentenceω) :
    ∃ L' : Language.{0,0}, Countable L'.Symbols ∧ ∃ T : L'.Theory,
      BorelIso (Infinitary.iso φ) (isoSetoid T) :=
  invariant_borel (Infinitary.models_measurable φ) (Infinitary.invariant φ)

/-- With infinitely many isomorphism classes the witness is complete and small. -/
theorem strong (φ : L.Sentenceω) [Infinite (Quotient (Infinitary.iso φ))] :
    ∃ L' : Language.{0,0}, Countable L'.Symbols ∧ ∃ A : L'.Structure ℕ,
      let T := @Language.completeTheory L' ℕ A
      BorelIso (Infinitary.iso φ) (isoSetoid T) ∧
        ∀ n : ℕ, Countable (T.CompleteType (Fin n)) := by
  have : Infinite (Quotient (Infinitary.isoOn (Infinitary.models φ))) :=
    inferInstanceAs (Infinite (Quotient (Infinitary.iso φ)))
  exact invariant_borel_strong (Infinitary.models_measurable φ) (Infinitary.invariant φ)

theorem bireducible (φ : L.Sentenceω) :
    ∃ L' : Language.{0,0}, Countable L'.Symbols ∧ ∃ T : L'.Theory,
    ∃ F : Infinitary.models φ → NatModel T,
    ∃ D : NatModel T → Infinitary.models φ, Measurable F ∧ Measurable D ∧
    (∀ M N : Infinitary.models φ, Isomorphic M.val N.val ↔ Isomorphic (F M) (F N)) ∧
    (∀ A B, Isomorphic A B ↔ Isomorphic (D A).val (D B).val) ∧
    (∀ M, Isomorphic (D (F M)).val M.val) ∧ (∀ A, Isomorphic (F (D A)) A) := by
  obtain ⟨S,hS,T,F,D,mf,md,f,g,left,right⟩ := solution φ
  let r := Infinitary.iso φ
  let s := isoSetoid T
  refine ⟨S,hS,T,F,D,mf,md,?_,?_,left,right⟩
  · exact fun M N => ⟨f M N,fun h => r.trans (r.symm (left M))
      (r.trans (g _ _ h) (left N))⟩
  · exact fun A B => ⟨g A B,fun h => s.trans (s.symm (right A))
      (s.trans (f _ _ h) (right B))⟩

end Friedman

#print Friedman.Infinitary.models
#print Friedman.Infinitary.isoOn
#print VaughtChallenge.Isomorphic
#print Friedman.BorelIso
#check Friedman.solution
#check Friedman.bireducible
#check Friedman.strong
#check Friedman.invariant_borel
#check Friedman.invariant_borel_strong
#print axioms Friedman.solution
#print axioms Friedman.bireducible
#print axioms Friedman.strong
#print axioms Friedman.invariant_borel
#print axioms Friedman.invariant_borel_strong

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  for decl in [``Friedman.solution, ``Friedman.bireducible, ``Friedman.strong,
      ``Friedman.invariant_borel, ``Friedman.invariant_borel_strong] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
  logInfo "All five endpoints passed the transitive axiom audit."
