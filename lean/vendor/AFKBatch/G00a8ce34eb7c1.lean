-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.Gede2e8602cda1
import AFKBatch.G348036b02106f
import AFKBatch.G3b71da7504669
import AFKBatch.Gc07a484e1bf61
import VaughtConjecture.Label.StepWitness
import AFKBatch.G145c172bfe096
import AFKBatch.G2021fa9b6b506
import AFKBatch.Gf4ea621f161c7
import InfinitaryLogic.Descriptive.PerfectSetDichotomy


-- VaughtConjecture.MainTheorem.Assembly
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Expansion.Agreement
-- import VaughtConjecture.MainTheorem.Scatteredness
-- import VaughtConjecture.MainTheorem.Spectrum

/-!
# The main theorem as a conditional composition

Roadmap, the reduction of the main theorem to expansion domains, Layer 5 (expansion domains and
logical agreement) and Layer 6 (the upper and lower bounds); `IMPLEMENTATION.md`, checkpoints 5
and 6; semantic contract, items 1, 8 and 9.  The second route: roadmap, "Reduction to full
presentations", and `IMPLEMENTATION.md`, "The full-presentation route".

This file states, as named hypotheses, the statements of Layers 3–6 of the roadmap that the main
theorem needs, and proves that they suffice.  **None of these hypotheses is proved here, and
nothing here constructs the objects they describe**: they are statements still to be proved by the
finite extension constructions of Layer 3, the terminal comparisons and counting of Layer 4, the
expansion domains and logical agreement of Layer 5, and the lower bound of Layer 6.  An instance
of any of these structures is not a substitute for those constructions (semantic contract, closing
paragraph; roadmap, Summit 6).  The main theorem of the roadmap has no such hypotheses; the
theorems here are conditional.

## The hypotheses

The classes are `DensityClass`, the countable models of the density sentence coded on `ℕ`, up to
isomorphism (the infinitary-logic library's `Quotient (isoSetoid densitySentence)`).  The
hypotheses are those of the reduction of the main theorem to expansion domains in the roadmap,
for a family `D ξ` of sets of classes indexed by the ordinals `ξ < ω₁`, where `D ξ` is to be the
set of classes admitting a model expansion to the stage `ω + ω · ξ`:

* `ExpansionDomains` (reduction item 1; Layer 5): `D 0` is every class, the domains decrease, and
  at a nonzero limit below `ω₁` the domain contains the intersection of the earlier ones.  For the
  actual expansion domains this is proved in `VaughtConjecture.MainTheorem.ModelExpansionDomains`
  (`modelExpansionDomains`), conditional on the cap-to-model theorem (for `D 0`) and on next-block
  uniqueness of models (for the limit clause, through unique limit expansions; Layer 4, output 2;
  checkpoint 5), both still to be proved.  As for a `Filtration`, the domains at and above `ω₁`
  are empty, so expansion domains are determined by their stages below `ω₁`
  (`ExpansionDomains.ext`).
* `ExpansionDomains.HasCountableLosses` (reduction item 2; **terminal countability**): each
  successor loss `D ξ \ D (ξ + 1)` below `ω₁` is countable.  Layer 5 is to map each loss into the
  terminal classes at a fixed stage, and Layer 4 to count those by the countable family of
  singleton conditions, through the rigid-core, residual, and hollow comparisons (the first uses
  of rows 2 and 3 of the table of Layer 3; checkpoint 5; semantic contract, item 8).
* `ExpansionDomains.HasLogicalAgreement` (**increasing logical agreement**, the consequence of
  reduction item 3 used here): the truth of every sentence is constant on some domain below `ω₁`,
  the form of `SentenceAgreementDomains` in the roadmap sketch `SuggestedInterfaces.lean`.  Layer 5
  is to prove reduction item 3 itself, the sharp comparison that the classes in `D η` agree on
  every sentence of quantifier rank at most `η`, by the one-sided finite-donor transfer (the first
  use of row 1 of the table of Layer 3); `ExpansionDomains.HasLogicalAgreement.of_qrank_le`
  derives the hypothesis from it.  `ExpansionDomains.hasLogicalAgreement_of_modelExpansions`
  derives it, conditional on finite-extension receiving of models, which follows from finite-cut
  receiving of models ((R1) of the table of Layer 3, still to be proved;
  `Expansion.FiniteCutReceiving.finiteExtensionReceiving`), when every class in `D η` has a coded
  representative with a model expansion to the block stage `λ_η = ω + ω · η`
  (`VaughtConjecture.Expansion.Agreement`).
* `ExpansionDomains.HasNonemptyLosses` (reduction item 4; **the lower bound**): each successor
  loss below `ω₁` is nonempty.  Layer 6 is to construct a top-free terminal model at every
  countable block (the top-free chain construction, with the top-free pinned extension, row 5 of
  the table of Layer 3; checkpoint 3) and place its base class in the loss by expansion
  uniqueness (Layer 5).
* `HasModelOnNat` (**existence**): the density sentence has a model on `ℕ`, which general model
  existence is to provide (the exact-family chain construction, with the exact pinned extension,
  row 6 of the table of Layer 3; checkpoint 3).  It is not a premise of the composition: it follows
  from the lower bound (`ExpansionDomains.HasNonemptyLosses.hasModelOnNat`).
* `CapToModel` (the **cap-to-model theorem** of Layer 3, item 3.4; checkpoint 4): a realization at
  stage `ω` with legal types on a nonempty carrier that is exactly consistent, covering, and has
  the finite-cut receiving property is a model.  In the compositions here it is used only for the
  absence of finite models of the density sentence, hence for the reduction of every countable
  model to a code; for the actual expansion domains it also gives `D 0 = univ`
  (`Expansion.expansionDomain_zero`, through `CapToModel.{0}`).

Scott separation and descriptive separation are not hypotheses: they are proved in
`VaughtConjecture.MainTheorem.Spectrum` (`classTruth_separates`,
`isThinOnNatModels_of_countable_truth_sides`) as instantiations of theorems of the
infinitary-logic library.
The persistent core `⋂ ξ < ω₁, D ξ` is proved to be a subsingleton from Scott separation and
logical agreement (`ExpansionDomains.core_subsingleton`); it need not be empty, and no eventual
departure of every class is assumed.

## The conditional theorems

* `ExpansionDomains.hasLogicalAgreement_of_modelExpansions`: finite-extension receiving and model
  expansions of representatives give logical agreement;
* `densitySentence_isThinOnNatModels_of_expansionDomains`: expansion domains with countable
  losses and logical agreement give thinness (no lower bound is used);
* `ExpansionDomains.aleph_one_le_mk`: nonempty losses give at least `ℵ₁` classes (neither
  countability of losses nor logical agreement is used);
* `densitySentence_hasThinAlephOneSpectrum_of_expansionDomains`: all four give the thin `ℵ₁`
  spectrum of the density sentence, through the filtration `ExpansionDomains.toFiltration` and
  `hasThinAlephOneSpectrum_of_filtration` (`Filtration.mk_eq_aleph_one_of_separation` and
  descriptive separation);
* `exists_mem_modelsOf_densitySentence_equiv_of_capToModel`: under the cap-to-model theorem, every
  countable model of the density sentence, on a carrier in any universe, is isomorphic to a coded
  model on `ℕ`;
* `vaughtCounterexample_of_expansionDomains`: under all these hypotheses, a countable relational
  language and a sentence of `L_{ω₁,ω}` whose models coded on `ℕ` have exactly `ℵ₁` isomorphism
  classes with no perfect set of pairwise nonisomorphic ones, and every countable model of which,
  on a carrier in any universe, is isomorphic to a coded one.  The spectrum statement counting the
  isomorphism classes of the countable models on the carriers of a universe `w` is not made here:
  it is `HasThinAlephOneSpectrumOnCountableCarriers` in `VaughtConjecture.MainTheorem.AllCarriers`
  (`vaughtCounterexample_allCarriers_of_expansionDomains`), by the reduction to `ℕ`.  The
  conclusion states a counterexample to Vaught's Conjecture by the number of classes and
  thinness: it gives the negation, for this sentence, of Vaught's Conjecture in the form of the
  introduction to [Mon, Chapter XII] (the models of a sentence of `L_{ω₁,ω}` are countably many
  up to isomorphism or contain a perfect set of nonisomorphic presentations on `ℕ`).  Cf. the
  scattered, unbounded sentences of [Mon, §XII.1], recalled in the module docstring of
  `VaughtConjecture.MainTheorem.Spectrum`.

The hypothesis structures on the domains are stated for an arbitrary type of classes, so that
their composition can be checked on examples (`VaughtConjecture.MainTheorem.Examples`).

## The full-presentation route

A second conditional composition reaches the same conclusion from different hypotheses (roadmap,
"Reduction to full presentations"), in addition to the composition through expansion domains
above, which it leaves unchanged.  A countable structure is **full** for a class of finite closed
diagrams (a prescribed age) when its finite closed diagrams are exactly that class, every finite
subset lies in one of them, and every embedding into the structure of a diagram of the class
extends along every embedding of that diagram into a larger diagram of the class; a **full
presentation** of a class at level `α < ω₁` is a countable structure full for one of the
prescribed ages at level `α` whose base reduct lies in the class.  The hypotheses, none of them
proved here, are:

* `FullPresentations` (**full presentations at countable levels**): sets `presentedAt α` of
  classes, for the levels `α < ω₁`, each countable, together containing every class, and empty
  at the levels `α ≥ ω₁`.  For the density sentence, `presentedAt α` is to be the set of classes
  with a full presentation at level `α`; its countability is to come from the isomorphism of two
  countable structures full for the same prescribed age, together with the countability of the
  prescribed ages at each level, which is folded into the countability of `presentedAt α` here.
  That **every** class has a full presentation, including any class admitting model expansions
  to every countable stage, is part of this hypothesis.
* `FullPresentations.HasBoundedComparison` (**bounded comparison**, in sentence form): the
  classes in the tail `FullPresentations.tail η`, those with no full presentation below level
  `η`, agree on every sentence of quantifier rank at most `η`.  This is the sharp comparison of
  `ExpansionDomains.HasLogicalAgreement.of_qrank_le`, taken on the least-level tails in place of
  the expansion domains.
* `FullPresentations.HasScatteredTails` (**scattered tails**, the scatteredness form): for each
  `η < ω₁`, the codes of the models whose classes lie in the tail at `η` fall into countably many
  classes of `bfEquivSetoid densitySentence η`.
* `UncountablyManyClasses` (**noncollapse**): there are at least `ℵ₁` classes.  The existence of
  full presentations cannot give it: `FullPresentations` and `HasBoundedComparison` hold for a
  single class (`VaughtConjecture.MainTheorem.Examples`).
* `CapToModel`, as above, for the reduction of every countable model to a code.

Bounded comparison is stated in its **minimality form**: on the least-level tails, all classes
of the tail at `η` agree up to quantifier rank `η`.  Its proof by back-and-forth is to start from
a common observation of presentations at high levels (such as the common empty chart).  With it,
thinness follows from countable truth sides through `isThinOnNatModels_of_countable_truth_sides`.
The weaker **scatteredness form**, `FullPresentations.HasScatteredTails` (weaker in mathematics,
through formulas of quantifier rank `η` defining back-and-forth classes; that implication is not
proved here), says that the codes of the models whose classes lie in the tail at each `η < ω₁`
fall into only countably many classes of back-and-forth equivalence at `η` (the library's
`CodeBFEquiv η`, restricted to the codes of models of the density sentence:
`bfEquivSetoid densitySentence η`); it counts classes of that relation, not codes.  It also gives
thinness, but not through countable truth sides: the tail at `η` has countable complement, so all
the codes of models fall into countably many classes at `η`
(`FullPresentations.HasScatteredTails.countable_quotient`), and
`isThinOnNatModels_of_countable_bfClasses` (`VaughtConjecture.MainTheorem.Scatteredness`)
excludes a nonempty perfect set of pairwise nonisomorphic coded models by the library's uniform
back-and-forth separation of analytic sets of nonisomorphic pairs (`exists_uniform_bfSeparation`,
the boundedness of analytic families of well-founded trees).  Neither sentence separation (Scott
or descriptive) nor López–Escobar nor bounded comparison is used in this composition.
Back-and-forth scatteredness of the codes of models of the density sentence (InfinitaryLogic's
`BFScattered`) gives scattered tails to every family of full presentations
(`FullPresentations.HasScatteredTails.of_bfScattered`).

The **least presentation level** of a class, the least `α < ω₁` with the class in
`presentedAt α`, is a rank into the countable ordinals with countable fibres, and its tails form
the filtration `FullPresentations.toFiltration` (`Counting.Filtration.ofCountableCover`, through
`Counting.Filtration.ofRank`) on an uncountable type of classes.  What the count of this route
uses and does not use:

* the bound `#X ≤ ℵ₁` uses only `FullPresentations`: the classes are covered by `ℵ₁` countable
  sets (`FullPresentations.mk_le_aleph_one`); the lower bound is `UncountablyManyClasses`, and
  bounded comparison is used only for thinness;
* the count uses neither expansion uniqueness nor same-carrier transport.  Departure is not
  removed from the assumptions: the least presentation level is a total rank below `ω₁`, so
  every class leaves the tail just above its least presentation level, which is part of
  `FullPresentations`.  What this route does not need is a separate termination theorem for
  expansion domains;
* Scott separation on the persistent core (the step of `Filtration.mk_eq_aleph_one_of_separation`
  that bounds the core by one class) is not used: the core of the least-level filtration is empty
  (`FullPresentations.core_toFiltration`), so the count is `Filtration.mk_eq_aleph_one` with an
  empty core.  Descriptive separation (separation of invariant analytic sets by a sentence, the
  library's `sentence_separates_analytic_classes` behind
  `SmallVocabulary.isThinOnNatModels_of_countable_sentence_splits`) is still used for thinness in
  the minimality-form composition, through `isThinOnNatModels_of_filtration`, the thinness half of
  `hasThinAlephOneSpectrum_of_filtration`.  That composition applies to the same filtration; its
  two halves are taken separately here so that the count does not pass through Scott separation.
  The scatteredness-form composition uses no sentence separation;
* `ExpansionDomains.HasNonemptyLosses` is replaced by uncountability: the losses of the
  least-level filtration are nonempty only cofinally often, not at every successor, and
  cofinally many nonempty losses are equivalent to uncountability
  (InfinitaryLogic's `InfinitaryLogic.rankTail_cofinal_losses_iff`).

The conditional theorems of this route:

* `densitySentence_isThinOnNatModels_of_presentations`: full presentations and bounded
  comparison give thinness (no lower bound is used);
* `densitySentence_hasThinAlephOneSpectrum_of_presentations`: with uncountability, the thin
  `ℵ₁` spectrum of the density sentence;
* `densitySentence_isThinOnNatModels_of_scatteredTails`: full presentations with scattered tails
  give thinness (neither bounded comparison nor the lower bound is used);
* `densitySentence_hasThinAlephOneSpectrum_of_scatteredTails`: with uncountability, the thin
  `ℵ₁` spectrum of the density sentence, the count as in
  `densitySentence_hasThinAlephOneSpectrum_of_presentations`, thinness from scattered tails;
* `vaughtCounterexample_of_presentations`: with the cap-to-model theorem, the counterpart of
  `vaughtCounterexample_of_expansionDomains`;
* `vaughtCounterexample_of_scatteredTails`: with the cap-to-model theorem, the counterpart of
  `vaughtCounterexample_of_presentations` with scattered tails in place of bounded comparison.

## References

The cardinality statement of the main theorem, exactly `ℵ₁` countable models up to isomorphism,
is [Kni26, Theorem 11.1.9], and the failure of Vaught's Conjecture in `L_{ω₁,ω}` is
[Kni26, Theorem 11.1.10], immediate from it, for R. W. Knight, *A counterexample to Vaught's
Conjecture using generalised Stone spaces* (draft, 20 February 2026).

Vaught's Conjecture in the form that a sentence of `L_{ω₁,ω}` has countably many models up to
isomorphism or a perfect set of nonisomorphic presentations on `ℕ` is stated in the
introduction to [Mon, Chapter XII], and a counterexample to
Vaught's Conjecture is, in [Mon, §XII.1], a scattered sentence of `L_{ω₁,ω}` that is unbounded
in the sense of [Mon, Definition XII.1], for A. Montalbán, *Computable Structure Theory: Beyond
the arithmetic* (draft, 22 April 2025).
-/

universe u v w x y

namespace VaughtConjecture.MainTheorem

open FirstOrder Language Structure Cardinal Set Counting baseLanguage
open scoped Ordinal

/-! ### Expansion domains and their hypotheses -/

/-- **Expansion domains** on a type `X` of classes (reduction item 1 of the roadmap; Layer 5): a
family of sets of classes indexed by the stages below `ω₁`, with `D 0` every class, decreasing,
and continuous at the nonzero limits below `ω₁`.  As in `Counting.Filtration`, the index is
`Ordinal.{0}` and the domains at stages `ξ ≥ ω₁` are empty, so expansion domains are determined
by their stages below `ω₁` (`ExpansionDomains.ext`).  For the density sentence, the domain at
`ξ < ω₁` is to be the set of classes admitting a model expansion to the stage `ω + ω · ξ`; that
it has these properties is a statement of Layer 5, not proved here. -/
structure ExpansionDomains (X : Type u) where
  /-- The domain at stage `ξ`. -/
  domain : Ordinal.{0} → Set X
  /-- The first domain is every class. -/
  zero : domain 0 = Set.univ
  /-- The domains decrease. -/
  antitone : Antitone domain
  /-- At a nonzero limit below `ω₁`, the domain contains the intersection of the earlier ones
  (for the actual expansion domains: the coherent countable-limit expansions of Layer 5). -/
  limit : ∀ l, Order.IsSuccLimit l → l < ω₁ → (⋂ ξ < l, domain ξ) ⊆ domain l
  /-- No data is carried at or above `ω₁`: the domains there are empty. -/
  domain_eq_empty_of_omega_one_le : ∀ ξ, ω₁ ≤ ξ → domain ξ = ∅

namespace ExpansionDomains

variable {X : Type u} (D : ExpansionDomains X)

/-- Expansion domains agreeing below `ω₁` are equal: at and above `ω₁` both domains are empty. -/
@[ext]
theorem ext {D E : ExpansionDomains X} (h : ∀ ξ, ξ < ω₁ → D.domain ξ = E.domain ξ) : D = E := by
  obtain ⟨D, _, _, _, hD⟩ := D
  obtain ⟨E, _, _, _, hE⟩ := E
  congr
  funext ξ
  rcases lt_or_ge ξ ω₁ with hξ | hξ
  · exact h ξ hξ
  · rw [hD ξ hξ, hE ξ hξ]

/-- **Terminal countability** (reduction item 2 of the roadmap): every successor loss below `ω₁`
is countable.  For the density sentence this is a statement of Layers 4–5 (the losses mapped
into the terminal classes at a fixed stage, counted through the three terminal comparisons),
not proved here. -/
structure HasCountableLosses : Prop where
  /-- Each successor loss below `ω₁` is countable. -/
  countable_loss : ∀ ξ, ξ < ω₁ → (D.domain ξ \ D.domain (ξ + 1)).Countable

/-- **The lower bound** (reduction item 4 of the roadmap): every successor loss below `ω₁` is
nonempty.  For the density sentence this is a statement of Layer 6 (a top-free terminal model at
every countable block, placed in the loss by expansion uniqueness), not proved here. -/
structure HasNonemptyLosses : Prop where
  /-- Each successor loss below `ω₁` is nonempty. -/
  nonempty_loss : ∀ ξ, ξ < ω₁ → (D.domain ξ \ D.domain (ξ + 1)).Nonempty

/-- **Increasing logical agreement** (the consequence of reduction item 3 of the roadmap used
here; see `of_qrank_le`), for observations `truth s` on the classes: each observation is constant
on some domain below `ω₁`.  For the density sentence, with the sentences as observations, this is
a statement of Layer 5, not proved here. -/
structure HasLogicalAgreement {S : Type v} (truth : S → X → Prop) : Prop where
  /-- Each observation is constant on some domain below `ω₁`. -/
  uniform : ∀ s, ∃ ξ, ξ < ω₁ ∧ ∀ p ∈ D.domain ξ, ∀ q ∈ D.domain ξ, (truth s p ↔ truth s q)

variable {D}

/-- **Logical agreement from the sharp comparison**: if the classes in each domain `D η` below
`ω₁` agree on every sentence of quantifier rank at most `η`, then every sentence is constant on
some domain below `ω₁` (its quantifier rank is countable). -/
theorem HasLogicalAgreement.of_qrank_le {L : Language.{x, y}} {truth : L.Sentenceω → X → Prop}
    (h : ∀ η, η < ω₁ → ∀ p ∈ D.domain η, ∀ q ∈ D.domain η, ∀ θ : L.Sentenceω,
      θ.qrank ≤ η → (truth θ p ↔ truth θ q)) :
    D.HasLogicalAgreement truth :=
  ⟨fun θ ↦ ⟨θ.qrank, qrank_lt_omega_one θ, fun p hp q hq ↦
    h _ (qrank_lt_omega_one θ) p hp q hq θ le_rfl⟩⟩

/-- Countable losses and continuity give countable complements below `ω₁` (the infinitary-logic
library's `compl_countable_of_loss`). -/
theorem compl_countable (hc : D.HasCountableLosses) {β : Ordinal.{0}} (hβ : β < ω₁) :
    (D.domain β)ᶜ.Countable :=
  InfinitaryLogic.compl_countable_of_loss D.domain D.zero hc.countable_loss D.limit β hβ

/-- **Countable truth sides**: with countable losses, an observation constant on some domain below
`ω₁` holds at only countably many classes or fails at only countably many classes.  The lower
bound is not used. -/
theorem countable_truth_side (hc : D.HasCountableLosses) {S : Type v} {truth : S → X → Prop}
    (ha : D.HasLogicalAgreement truth) (s : S) :
    {x | truth s x}.Countable ∨ {x | ¬ truth s x}.Countable :=
  have ⟨_, hξ, h⟩ := ha.uniform s
  countable_split_of_uniform_domain (truth s) (D.compl_countable hc hξ) h

/-- **The persistent core is a subsingleton**: if the observations separate distinct classes and
each is constant on some domain below `ω₁`, then at most one class lies in every domain below
`ω₁`.  The core need not be empty, so the upper bound assumes no eventual departure of every
class (no global eventual-departure theorem occurs in the reduction). -/
theorem core_subsingleton {S : Type v} {truth : S → X → Prop} (ha : D.HasLogicalAgreement truth)
    (hsep : ∀ p q, p ≠ q → ∃ s, ¬ (truth s p ↔ truth s q)) :
    (⋂ ξ < ω₁, D.domain ξ).Subsingleton :=
  persistent_subsingleton_of_separation D.domain truth hsep ha.uniform

/-- **The lower bound**: nonempty successor losses give at least `ℵ₁` classes.  Neither
countability of the losses nor logical agreement is used, so the lower bound does not rest on the
upper bound, and it uses no cardinality conclusion or eventual departure. -/
theorem aleph_one_le_mk (hn : D.HasNonemptyLosses) : ℵ₁ ≤ #X :=
  aleph_one_le_mk_of_cofinal D.antitone fun β hβ ↦ ⟨β, le_rfl, hβ, hn.nonempty_loss β hβ⟩

variable (D)

/-- The **filtration** of expansion domains with countable and nonempty losses: the same
domains. -/
def toFiltration (hc : D.HasCountableLosses) (hn : D.HasNonemptyLosses) : Filtration X where
  domain := D.domain
  zero := D.zero
  antitone := D.antitone
  limit := D.limit
  loss_countable := hc.countable_loss
  cofinal_losses β hβ := ⟨β, le_rfl, hβ, hn.nonempty_loss β hβ⟩
  domain_eq_empty_of_omega_one_le := D.domain_eq_empty_of_omega_one_le

variable {D}

/-- **Logical agreement on the filtration**: an observation constant on some expansion domain
below `ω₁` is constant on the domain of the filtration at the same stage. -/
theorem HasLogicalAgreement.uniform_toFiltration {S : Type v} {truth : S → X → Prop}
    (ha : D.HasLogicalAgreement truth) (hc : D.HasCountableLosses) (hn : D.HasNonemptyLosses)
    (s : S) : ∃ ξ, ξ < ω₁ ∧ ∀ p ∈ (D.toFiltration hc hn).domain ξ,
      ∀ q ∈ (D.toFiltration hc hn).domain ξ, (truth s p ↔ truth s q) :=
  ha.uniform s

/-- **Exactly `ℵ₁` classes** from expansion domains with countable and nonempty losses and
logical agreement for observations separating distinct classes, through
`Filtration.mk_eq_aleph_one_of_separation`. -/
theorem mk_eq_aleph_one (hc : D.HasCountableLosses) (hn : D.HasNonemptyLosses) {S : Type v}
    {truth : S → X → Prop} (ha : D.HasLogicalAgreement truth)
    (hsep : ∀ p q, p ≠ q → ∃ s, ¬ (truth s p ↔ truth s q)) : #X = ℵ₁ :=
  (D.toFiltration hc hn).mk_eq_aleph_one_of_separation truth hsep (ha.uniform_toFiltration hc hn)

end ExpansionDomains

/-! ### Full presentations and bounded comparison -/

/-- **Full presentations at countable levels** on a type `X` of classes: sets `presentedAt α` of
classes for the levels `α < ω₁`, each countable, together containing every class; the sets at the
levels `α ≥ ω₁` are empty, so full presentations are determined by their levels below `ω₁`
(`FullPresentations.ext`).  For the density sentence, `presentedAt α` is to be the set of classes
with a full presentation at level `α` (a countable structure full for one of the countably many
prescribed ages at level `α`, whose base reduct lies in the class); that every class has one, and
that only countably many classes have one at each level, are statements of the full-presentation
route (roadmap, "Reduction to full presentations"), not proved here. -/
structure FullPresentations (X : Type u) where
  /-- The classes with a full presentation at level `α`. -/
  presentedAt : Ordinal.{0} → Set X
  /-- Only countably many classes have a full presentation at a given level below `ω₁`. -/
  countable_presentedAt : ∀ α, α < ω₁ → (presentedAt α).Countable
  /-- Every class has a full presentation at some level below `ω₁`. -/
  exists_mem_presentedAt : ∀ x, ∃ α, α < ω₁ ∧ x ∈ presentedAt α
  /-- No data is carried at or above `ω₁`: no class is presented at a level `α ≥ ω₁`. -/
  presentedAt_eq_empty_of_omega_one_le : ∀ α, ω₁ ≤ α → presentedAt α = ∅

namespace FullPresentations

variable {X : Type u} (P : FullPresentations X)

/-- Full presentations agreeing below `ω₁` are equal: at and above `ω₁` both are empty. -/
@[ext]
theorem ext {P₁ P₂ : FullPresentations X}
    (h : ∀ α, α < ω₁ → P₁.presentedAt α = P₂.presentedAt α) : P₁ = P₂ := by
  obtain ⟨Q₁, _, _, h₁⟩ := P₁
  obtain ⟨Q₂, _, _, h₂⟩ := P₂
  congr
  funext α
  rcases lt_or_ge α ω₁ with hα | hα
  · exact h α hα
  · rw [h₁ α hα, h₂ α hα]

/-- The **tail** at `η`: the classes with no full presentation at a level below `η`. -/
def tail (η : Ordinal.{0}) : Set X :=
  (⋃ α < η, P.presentedAt α)ᶜ

/-- The tail at a countable stage has countable complement: the classes presented at the
countably many levels below it. -/
theorem countable_compl_tail {η : Ordinal.{0}} (hη : η < ω₁) : (P.tail η)ᶜ.Countable := by
  rw [tail, compl_compl]
  exact (InfinitaryLogic.setCountable_Iio_of_lt_omega1 η hη).biUnion fun α hα ↦
    P.countable_presentedAt α (lt_trans hα hη)

include P in
/-- **At most `ℵ₁` classes**: the classes are covered by the `ℵ₁` countable sets `presentedAt α`
(`Counting.mk_le_aleph_one_of_countable_cover`). -/
theorem mk_le_aleph_one : #X ≤ ℵ₁ :=
  mk_le_aleph_one_of_countable_cover P.countable_presentedAt P.exists_mem_presentedAt

/-- The **least-level filtration** of an uncountable type of classes with full presentations: the
domain at `η` is the tail at `η` (`domain_toFiltration`). -/
noncomputable def toFiltration (hX : ¬ Countable X) : Filtration X :=
  .ofCountableCover P.presentedAt P.countable_presentedAt P.exists_mem_presentedAt hX

/-- The domain of the least-level filtration at `η` is the tail at `η`. -/
theorem domain_toFiltration (hX : ¬ Countable X) (η : Ordinal.{0}) :
    (P.toFiltration hX).domain η = P.tail η :=
  Filtration.domain_ofCountableCover η

/-- **The persistent core of the least-level filtration is empty**: every class leaves the tail just
above its least presentation level. -/
@[simp]
theorem core_toFiltration (hX : ¬ Countable X) : (P.toFiltration hX).core = ∅ :=
  InfinitaryLogic.biInter_rankTail_eq_empty _ fun x ↦
    (leastLevel_lt_and_mem P.exists_mem_presentedAt x).1

/-- **Bounded comparison** (in sentence form), for a truth predicate `truth θ` of the sentences `θ`
of a language `L` on the classes: the classes in the tail at each `η < ω₁` agree on every sentence
of quantifier rank at most `η`.  This is the minimality form of bounded comparison: the sharp
comparison of `ExpansionDomains.HasLogicalAgreement.of_qrank_le`, taken on the least-level tails.
The weaker scatteredness form, for the density sentence, is `FullPresentations.HasScatteredTails`.
For the density sentence, with the truth of sentences on its classes, bounded comparison is a
statement of the full-presentation route (the projections of full presentations at levels `≥ η`
are back-and-forth equivalent at `η`; roadmap, "Reduction to full presentations"), not proved
here. -/
structure HasBoundedComparison {L : Language.{x, y}} (truth : L.Sentenceω → X → Prop) :
    Prop where
  /-- The classes in the tail at `η` agree on the sentences of quantifier rank at most `η`. -/
  agree : ∀ η, η < ω₁ → ∀ p ∈ P.tail η, ∀ q ∈ P.tail η, ∀ θ : L.Sentenceω,
    θ.qrank ≤ η → (truth θ p ↔ truth θ q)

variable {P}

/-- **Countable truth sides from bounded comparison**: each sentence is constant on the tail at
its quantifier rank, whose complement is countable, so it holds at only countably many classes or
fails at only countably many classes.  No lower bound is used. -/
theorem HasBoundedComparison.countable_truth_side {L : Language.{x, y}}
    {truth : L.Sentenceω → X → Prop} (hb : P.HasBoundedComparison truth) (θ : L.Sentenceω) :
    {x | truth θ x}.Countable ∨ {x | ¬ truth θ x}.Countable :=
  countable_split_of_uniform_domain (truth θ) (P.countable_compl_tail (qrank_lt_omega_one θ))
    fun p hp q hq ↦ hb.agree _ (qrank_lt_omega_one θ) p hp q hq θ le_rfl

end FullPresentations

/-! ### The density sentence -/

/-- The **classes of the density sentence**: its models coded on `ℕ`, up to isomorphism. -/
abbrev DensityClass : Type 1 :=
  Quotient (isoSetoid (densitySentence.{0}))

/-- The truth of a sentence of the base language on a class of models of the density sentence. -/
abbrev densityTruth (θ : baseLanguage.{0}.Sentenceω) : DensityClass → Prop :=
  classTruth densitySentence θ

/-- **Existence** of a model of the density sentence on `ℕ`.  General model existence (the
exact-family chain construction, with the exact pinned extension, row 6 of the table of Layer 3
of the roadmap) is to provide it; it is not proved here.  It is not a premise of the
composition, being implied by the lower bound (`ExpansionDomains.HasNonemptyLosses.hasModelOnNat`).
-/
structure HasModelOnNat : Prop where
  /-- Some code on `ℕ` satisfies the density sentence. -/
  exists_mem_modelsOf : ∃ c : StructureSpace baseLanguage.{0}, c ∈ ModelsOf densitySentence.{0}

/-- The density sentence has a model on `ℕ` exactly when it has a class. -/
theorem hasModelOnNat_iff : HasModelOnNat ↔ Nonempty DensityClass :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨Quotient.mk _ ⟨c, hc⟩⟩, fun ⟨q⟩ ↦ q.inductionOn fun c ↦ ⟨c.1, c.2⟩⟩

/-- The lower bound gives a model on `ℕ`: a nonempty loss contains a class. -/
theorem ExpansionDomains.HasNonemptyLosses.hasModelOnNat {D : ExpansionDomains DensityClass}
    (hn : D.HasNonemptyLosses) : HasModelOnNat :=
  hasModelOnNat_iff.mpr ((hn.nonempty_loss 0 (Ordinal.omega_pos 1)).to_subtype.map Subtype.val)

/-- **The cap-to-model theorem** (Layer 3 of the roadmap, item 3.4), for the realizations at stage
`ω` on the carriers in the universe `w`: a realization with legal types on a nonempty carrier that
is exactly consistent, covering, and has the finite-cut receiving property is a model.  It is a
statement of Layer 3, not proved here; it follows from the coatom extension property with apex at
`ω` (`CapToModel.of_hasApexCoatomExtensions`, in `VaughtConjecture.MainTheorem.CapToModel`), which
is compiled (`StageType.hasApexCoatomExtensions`; with it, `MainTheorem.capToModel`). -/
structure CapToModel : Prop where
  /-- The realizations with the structural clauses and finite-cut receiving are models. -/
  isModel : ∀ {M : Type w} (R : Realization.{0, w} ω M), Nonempty M → R.HasLegalTypes →
    R.IsConsistent → R.IsCovering → R.HasFiniteCutReceiving → R.IsModel

/-- **No finite models, given the cap-to-model theorem**: a model of the density sentence is
infinite. -/
theorem CapToModel.infinite (hcap : CapToModel.{w}) {M : Type w}
    [baseLanguage.{0}.Structure M] (h : densitySentence.Realize M) : Infinite M :=
  infinite_of_realize_densitySentence_of_capToModel (fun R ↦ hcap.isModel R) h

/-- **All countable carriers, given the cap-to-model theorem**: every countable model of the
density sentence, on a carrier in the universe `w`, is isomorphic to a coded model on `ℕ`. -/
theorem exists_mem_modelsOf_densitySentence_equiv_of_capToModel (hcap : CapToModel.{w})
    {M : Type w} [baseLanguage.{0}.Structure M] [Countable M] (h : densitySentence.Realize M) :
    ∃ c : StructureSpace baseLanguage.{0}, c ∈ ModelsOf densitySentence.{0} ∧
      Nonempty (@Language.Equiv baseLanguage.{0} M ℕ _ c.toStructure) :=
  have := hcap.infinite h
  exists_mem_modelsOf_equiv h

/-- **Logical agreement from model expansions**: if every class in each domain `D η` below `ω₁`
has a coded representative whose structure has a model expansion to the block stage `λ_η`, the
classes in `D η` agree on every sentence of quantifier rank at most `η`
(`Expansion.mem_modelsOf_iff_of_modelExpansions`), so the domains have logical agreement.  The
representative is existential, so no invariance of model expansions under isomorphism is used.

This is conditional on finite-extension receiving of models (`hrec`), which follows from
finite-cut receiving of models (`Expansion.FiniteCutReceiving.finiteExtensionReceiving`); that is
(R1) of the table of Layer 3, still to be proved. -/
theorem ExpansionDomains.hasLogicalAgreement_of_modelExpansions
    (hrec : Expansion.FiniteExtensionReceiving.{0}) {D : ExpansionDomains DensityClass}
    (hD : ∀ η, η < ω₁ → ∀ q ∈ D.domain η, ∃ c : ModelsOf densitySentence.{0},
      Quotient.mk _ c = q ∧ Nonempty (@ModelExpansion ℕ c.1.toStructure (blockStage η))) :
    D.HasLogicalAgreement densityTruth :=
  HasLogicalAgreement.of_qrank_le fun η hη p hp q hq θ hθ ↦ by
    obtain ⟨c₁, rfl, h₁⟩ := hD η hη p hp
    obtain ⟨c₂, rfl, h₂⟩ := hD η hη q hq
    rw [densityTruth, classTruth_mk, classTruth_mk]
    exact Expansion.mem_modelsOf_iff_of_modelExpansions hrec hη c₁.1 c₂.1 h₁ h₂ θ hθ

/-- **Thinness, conditionally**: expansion domains of the classes of the density sentence with
countable losses (terminal countability) and logical agreement give no perfect set of pairwise
nonisomorphic coded models.  The lower bound is not used.  The hypotheses are statements of
Layers 3–5 of the roadmap, not proved here. -/
theorem densitySentence_isThinOnNatModels_of_expansionDomains (D : ExpansionDomains DensityClass)
    (ha : D.HasLogicalAgreement densityTruth) (hc : D.HasCountableLosses) :
    densitySentence.{0}.IsThinOnNatModels :=
  isThinOnNatModels_of_countable_truth_sides (D.countable_truth_side hc ha)

/-- **The main theorem, conditionally**: expansion domains of the classes of the density sentence
with logical agreement (Layer 5), countable losses (terminal countability, Layers 4–5), and
nonempty losses (the lower bound, Layer 6) give exactly `ℵ₁` classes of models coded on `ℕ` and
no perfect set of pairwise nonisomorphic ones.  The hypotheses are statements of Layers 3–6 of
the roadmap, not proved here. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_expansionDomains
    (D : ExpansionDomains DensityClass) (ha : D.HasLogicalAgreement densityTruth)
    (hc : D.HasCountableLosses) (hn : D.HasNonemptyLosses) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  hasThinAlephOneSpectrum_of_filtration (D.toFiltration hc hn) (ha.uniform_toFiltration hc hn)

/-- **A thin uncountable infinitary class, conditionally**: under the hypotheses of the main
theorem and the cap-to-model theorem, there are a countable relational language and a sentence
of `L_{ω₁,ω}` whose models coded on `ℕ` have exactly `ℵ₁` isomorphism classes with no perfect
set of pairwise nonisomorphic ones, and every countable model of which, on a carrier in the
universe `w`, is isomorphic to a coded one.  The hypotheses are statements of Layers 3–6 of the
roadmap, not proved here.  The conclusion states a counterexample to Vaught's Conjecture by the
number of classes and thinness, the negation of the form of the conjecture in the introduction
to [Mon, Chapter XII] (cf. also [Mon, §XII.1]). -/
theorem vaughtCounterexample_of_expansionDomains (D : ExpansionDomains DensityClass)
    (ha : D.HasLogicalAgreement densityTruth) (hc : D.HasCountableLosses)
    (hn : D.HasNonemptyLosses) (hcap : CapToModel.{w}) :
    ∃ (L : Language.{0, 1}) (_ : L.IsRelational) (_ : Countable (Σ n, L.Relations n))
      (φ : L.Sentenceω), HasThinAlephOneSpectrum φ ∧
        ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
          ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
            Nonempty (@Language.Equiv L M ℕ _ c.toStructure) :=
  ⟨baseLanguage.{0}, inferInstance, inferInstance, densitySentence,
    densitySentence_hasThinAlephOneSpectrum_of_expansionDomains D ha hc hn,
    fun _ _ _ h ↦ exists_mem_modelsOf_densitySentence_equiv_of_capToModel hcap h⟩

/-! ### The full-presentation route -/

/-- **Noncollapse**: the density sentence has at least `ℵ₁` classes of models coded on `ℕ`.  For the
full-presentation route (roadmap, "Reduction to full presentations") this is a separate statement
(full presentations alone do not give it), not proved here. -/
structure UncountablyManyClasses : Prop where
  /-- There are at least `ℵ₁` classes. -/
  aleph_one_le_mk : ℵ₁ ≤ #DensityClass

/-- Uncountably many classes: the type of classes is not countable. -/
theorem UncountablyManyClasses.not_countable (hu : UncountablyManyClasses) :
    ¬ Countable DensityClass := by
  rw [← mk_le_aleph0_iff, not_le]
  exact aleph0_lt_aleph_one.trans_le hu.aleph_one_le_mk

/-- Noncollapse gives a model on `ℕ`. -/
theorem UncountablyManyClasses.hasModelOnNat (hu : UncountablyManyClasses) : HasModelOnNat :=
  hasModelOnNat_iff.mpr (mk_ne_zero_iff.1 ((aleph_pos 1).trans_le hu.aleph_one_le_mk).ne')

/-- **Uniformity on the least-level filtration**: bounded comparison for the classes of the
density sentence makes every sentence uniform on the least-level filtration
(`IsUniformOnFiltration.of_qrank_le`). -/
theorem FullPresentations.HasBoundedComparison.isUniformOnFiltration
    {P : FullPresentations DensityClass} (hb : P.HasBoundedComparison densityTruth)
    (hX : ¬ Countable DensityClass) :
    IsUniformOnFiltration densitySentence (P.toFiltration hX) :=
  .of_qrank_le fun η hη p hp q hq ↦ by
    rw [P.domain_toFiltration] at hp hq
    exact hb.agree η hη p hp q hq

/-- **Thinness, conditionally, by full presentations**: full presentations of the classes of the
density sentence at countable levels with bounded comparison give no perfect set of pairwise
nonisomorphic coded models.  The lower bound is not used.  The hypotheses are statements of the
full-presentation route (roadmap, "Reduction to full presentations"), not proved here. -/
theorem densitySentence_isThinOnNatModels_of_presentations (P : FullPresentations DensityClass)
    (hb : P.HasBoundedComparison densityTruth) : densitySentence.{0}.IsThinOnNatModels :=
  isThinOnNatModels_of_countable_truth_sides hb.countable_truth_side

/-- **The main theorem, conditionally, by full presentations**: full presentations of the classes of
the density sentence at countable levels, bounded comparison, and noncollapse give exactly `ℵ₁`
classes of models coded on `ℕ` and no perfect set of pairwise nonisomorphic ones.  The count is
`Filtration.mk_eq_aleph_one` on the least-level filtration, whose persistent core is empty; thinness
is `isThinOnNatModels_of_filtration` with the uniformity of `IsUniformOnFiltration.of_qrank_le`.
The hypotheses are statements of the full-presentation route (roadmap, "Reduction to full
presentations"), not proved here. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_presentations
    (P : FullPresentations DensityClass) (hb : P.HasBoundedComparison densityTruth)
    (hu : UncountablyManyClasses) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  ⟨(P.toFiltration hu.not_countable).mk_eq_aleph_one (by simp),
    isThinOnNatModels_of_filtration _ (hb.isUniformOnFiltration hu.not_countable)⟩

/-- **A thin uncountable infinitary class, conditionally, by full presentations**: under full
presentations at countable levels, bounded comparison, noncollapse, and the cap-to-model theorem,
there are a countable relational language and a sentence of `L_{ω₁,ω}` whose models coded on `ℕ`
have exactly `ℵ₁` isomorphism classes with no perfect set of pairwise nonisomorphic ones, and every
countable model of which, on a carrier in the universe `w`, is isomorphic to a coded one.  The
hypotheses are statements of the full-presentation route (roadmap, "Reduction to full
presentations") and of Layer 3 of the roadmap, not proved here. -/
theorem vaughtCounterexample_of_presentations (P : FullPresentations DensityClass)
    (hb : P.HasBoundedComparison densityTruth) (hu : UncountablyManyClasses)
    (hcap : CapToModel.{w}) :
    ∃ (L : Language.{0, 1}) (_ : L.IsRelational) (_ : Countable (Σ n, L.Relations n))
      (φ : L.Sentenceω), HasThinAlephOneSpectrum φ ∧
        ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
          ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
            Nonempty (@Language.Equiv L M ℕ _ c.toStructure) :=
  ⟨baseLanguage.{0}, inferInstance, inferInstance, densitySentence,
    densitySentence_hasThinAlephOneSpectrum_of_presentations P hb hu,
    fun _ _ _ h ↦ exists_mem_modelsOf_densitySentence_equiv_of_capToModel hcap h⟩

/-! ### The full-presentation route in scatteredness form -/

/-- **Scattered tails** (the scatteredness form of bounded comparison, weaker in mathematics;
that implication is not proved here): for every `η < ω₁`, the codes of the models of the density
sentence whose classes lie in the tail at `η` (the classes with no full presentation below level
`η`) fall into only countably many classes of back-and-forth equivalence at `η` (the library's
`bfEquivSetoid densitySentence η`, the restriction of `CodeBFEquiv η` to the codes of models).  It
counts classes of that relation, not codes.  Since the tail has countable complement, this is
equivalent, for every `P`, to countably many classes of `bfEquivSetoid densitySentence η` among
all the codes of models, for every `η < ω₁` (`HasScatteredTails.countable_quotient` and
`HasScatteredTails.of_countable_quotient`).  It is a statement of the full-presentation route
(roadmap, "Reduction to full presentations": countably many observed types at every level), not
proved here. -/
structure FullPresentations.HasScatteredTails (P : FullPresentations DensityClass) : Prop where
  /-- The codes of the models in the tail at `η` meet countably many classes at `η`. -/
  countable_bfClasses : ∀ η, η < ω₁ →
    (Quotient.mk (bfEquivSetoid densitySentence.{0} η) ''
      {c | Quotient.mk (isoSetoid densitySentence.{0}) c ∈ P.tail η}).Countable

/-- **Countably many back-and-forth classes at every level from scattered tails**: the tail at
`η` has countable complement, and isomorphic codes are back-and-forth equivalent, so all the
codes of models of the density sentence fall into countably many classes at `η`. -/
theorem FullPresentations.HasScatteredTails.countable_quotient
    {P : FullPresentations DensityClass} (hs : P.HasScatteredTails) {η : Ordinal.{0}}
    (hη : η < ω₁) : Countable (Quotient (bfEquivSetoid densitySentence.{0} η)) := by
  let g : DensityClass → Quotient (bfEquivSetoid densitySentence.{0} η) :=
    Quotient.lift (Quotient.mk _) fun _ _ h ↦
      Quotient.sound (isoSetoid_refines_bfEquivSetoid _ η h)
  refine countable_univ_iff.mp
    (((hs.countable_bfClasses η hη).union ((P.countable_compl_tail hη).image g)).mono ?_)
  rintro q -
  induction q using Quotient.inductionOn with
  | h c =>
    by_cases hc : Quotient.mk (isoSetoid densitySentence.{0}) c ∈ P.tail η
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨_, hc, rfl⟩

/-- **Scattered tails from countably many back-and-forth classes at every level**: the converse of
`FullPresentations.HasScatteredTails.countable_quotient`, for any full presentations. -/
theorem FullPresentations.HasScatteredTails.of_countable_quotient
    {P : FullPresentations DensityClass}
    (h : ∀ η, η < ω₁ → Countable (Quotient (bfEquivSetoid densitySentence.{0} η))) :
    P.HasScatteredTails :=
  ⟨fun η hη ↦ have := h η hη; Set.to_countable _⟩

/-- **Scattered tails from back-and-forth scatteredness**: if the codes of models of the density
sentence are back-and-forth scattered (InfinitaryLogic's `BFScattered`), every family of full
presentations has scattered tails (`FullPresentations.HasScatteredTails.of_countable_quotient`,
with the quotient of `bfEquivSetoid densitySentence η` that of the restriction of
`codeBFEquivSetoid` to the codes of models, by InfinitaryLogic's `bfEquivSetoid_eq_comap`). -/
theorem FullPresentations.HasScatteredTails.of_bfScattered (P : FullPresentations DensityClass)
    (h : BFScattered (ModelsOf densitySentence.{0})) : P.HasScatteredTails :=
  of_countable_quotient fun η hη ↦
    FirstOrder.Language.bfEquivSetoid_eq_comap densitySentence η ▸ h η hη

/-- **Thinness, conditionally, by full presentations with scattered tails**: full presentations
of the classes of the density sentence at countable levels with scattered tails give no perfect
set of pairwise nonisomorphic coded models (`isThinOnNatModels_of_countable_bfClasses`, by the
library's uniform back-and-forth separation).  Neither bounded comparison nor the lower bound is
used.  The hypotheses are statements of the full-presentation route (roadmap, "Reduction to full
presentations"), not proved here. -/
theorem densitySentence_isThinOnNatModels_of_scatteredTails (P : FullPresentations DensityClass)
    (hs : P.HasScatteredTails) : densitySentence.{0}.IsThinOnNatModels :=
  isThinOnNatModels_of_countable_bfClasses fun _ hη ↦ hs.countable_quotient hη

/-- **The main theorem, conditionally, by full presentations with scattered tails**: full
presentations of the classes of the density sentence at countable levels, scattered tails, and
noncollapse give exactly `ℵ₁` classes of models coded on `ℕ` and no perfect set of pairwise
nonisomorphic ones.  The count is that of `densitySentence_hasThinAlephOneSpectrum_of_presentations`
(`Filtration.mk_eq_aleph_one` on the least-level filtration, whose persistent core is empty);
thinness is `densitySentence_isThinOnNatModels_of_scatteredTails`.  The hypotheses are statements
of the full-presentation route (roadmap, "Reduction to full presentations"), not proved here. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_scatteredTails
    (P : FullPresentations DensityClass) (hs : P.HasScatteredTails)
    (hu : UncountablyManyClasses) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  ⟨(P.toFiltration hu.not_countable).mk_eq_aleph_one (by simp),
    densitySentence_isThinOnNatModels_of_scatteredTails P hs⟩

/-- **A thin uncountable infinitary class, conditionally, by full presentations with scattered
tails**: under full presentations at countable levels, scattered tails, noncollapse, and the
cap-to-model theorem, there are a countable relational language and a sentence of `L_{ω₁,ω}` whose
models coded on `ℕ` have exactly `ℵ₁` isomorphism classes with no perfect set of pairwise
nonisomorphic ones, and every countable model of which, on a carrier in the universe `w`, is
isomorphic to a coded one.  The hypotheses are statements of the full-presentation route (roadmap,
"Reduction to full presentations") and of Layer 3 of the roadmap, not proved here. -/
theorem vaughtCounterexample_of_scatteredTails (P : FullPresentations DensityClass)
    (hs : P.HasScatteredTails) (hu : UncountablyManyClasses) (hcap : CapToModel.{w}) :
    ∃ (L : Language.{0, 1}) (_ : L.IsRelational) (_ : Countable (Σ n, L.Relations n))
      (φ : L.Sentenceω), HasThinAlephOneSpectrum φ ∧
        ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
          ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
            Nonempty (@Language.Equiv L M ℕ _ c.toStructure) :=
  ⟨baseLanguage.{0}, inferInstance, inferInstance, densitySentence,
    densitySentence_hasThinAlephOneSpectrum_of_scatteredTails P hs hu,
    fun _ _ _ h ↦ exists_mem_modelsOf_densitySentence_equiv_of_capToModel hcap h⟩

end VaughtConjecture.MainTheorem

end

-- VaughtConjecture.MainTheorem.ReceivingDomains
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Expansion.Losses
-- import VaughtConjecture.Expansion.ReceivingAgreement
-- import VaughtConjecture.Expansion.ReceivingModels
-- import VaughtConjecture.MainTheorem.Assembly

/-!
# The receiving expansion domains of the density sentence

Roadmap, the reduction of the main theorem to expansion domains (conditions 1–3), Layers 4–5, for
the auxiliary class `𝒞_α` of receiving models (`Realization.IsReceivingModel`); semantic contract,
items 5, 8, 9 and 12.

**The receiving expansion domains.**  The **receiving expansion domain** at `η`
(`Expansion.receivingExpansionDomain`) is the set of classes of models of the density sentence
coded on `ℕ` with a code whose structure has a model expansion to `λ_η` with the finite-cut
receiving property.  It is contained in the expansion domain at `η`
(`Expansion.receivingExpansionDomain_subset`).  The clauses of `ExpansionDomains`:
* `zero`, conditional on the cap-to-model theorem at `ω` on `ℕ`
  (`Expansion.receivingExpansionDomain_zero`): the model expansion to `λ_0 = ω` is the realization
  of the base structure, which receives because the density sentence says so
  (`ModelExpansion.hasFiniteCutReceiving_blockStage_zero`);
* `antitone`, unconditional: receiving descends along reduction
  (`ModelExpansion.hasFiniteCutReceiving_reduceBlock`);
* `limit`, conditional on next-block uniqueness of receiving models
  (`Expansion.biInter_receivingExpansionDomain_subset`): the receiving expansions below a limit
  are coherent by uniqueness of receiving expansions, glue to a model expansion, and the glued
  expansion receives by the receiving-limit lemma
  (`ModelExpansion.exists_hasFiniteCutReceiving_of_forall_lt`);
* emptiness at and above `ω₁`, unconditional.
These form `MainTheorem.receivingExpansionDomains hcap hu`.

**Logical agreement** (`MainTheorem.receivingExpansionDomains_hasLogicalAgreement`), with no
hypothesis beyond those of the domains: the receiving expansion-match data
(`Expansion.realize_iff_of_receivingModelExpansions`).

**Countable losses** (`Expansion.receivingExpansionDomain_loss_countable`).  Every receiving
expansion of a class in the loss at `ξ` is receiving-terminal at `ξ`
(`ModelExpansion.isReceivingTerminalAt_of_mem_receivingLoss`).  Under the continuation criterion
for receiving models, a receiving-terminal receiving model has a terminal property
(`Realization.exists_hasTerminalProperty_of_isReceivingTerminalAt`): with unbounded growth it is
cover-hollow (`Realization.IsReceivingTerminalAt.isCoverHollow`), and otherwise it has a globally
rigid core or is residual, as for models.  Two receiving expansions sharing a terminal property
have isomorphic base structures
(`ModelExpansion.nonempty_equiv_of_hasTerminalProperty_of_hasFiniteCutReceiving`):
* the rigid-core comparison takes finite-extension receiving of the two given expansions, which
  they have; (R1) is not used;
* the residual comparison takes **(R2) for receiving models**
  (`Realization.ReceivingResidualReceiving`, the statement of `Realization.ResidualReceiving`
  asked only of models with finite-cut receiving);
* the hollow comparison takes **(R3) for receiving models**: `Realization.HollowReceiving` for the
  predicate `Realization.IsReceivingCoverHollowAtBlock` (cover-hollow at a block stage, with
  finite-cut receiving), an instance of the existing parametrized statement.
(R2) and (R3) give their receiving forms (`Realization.ResidualReceiving.receiving`,
`Realization.HollowReceiving.receiving`); the converses are not claimed.

**Receiving-terminal classes** (`MainTheorem.receivingTerminalClasses`): the classes with a
receiving expansion to `λ_β` that is receiving-terminal at `β`; countable at every countable `β`
under the same hypotheses (`MainTheorem.countable_receivingTerminalClasses`).

**Status.**  Proved from the explicit hypotheses named: the cap-to-model theorem at `ω` (first
domain), next-block uniqueness of receiving models (limit clause), the continuation criterion for
receiving models, (R2) and (R3) for receiving models (countable losses).  (R1) is not used.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Ordinal FirstOrder Language Structure baseLanguage Expansion

/-! ### Receiving model expansions -/

section ModelExpansion

variable {M : Type w} [baseLanguage.{0}.Structure M]

/-- Transport along an isomorphism of base structures keeps finite-cut receiving. -/
theorem ModelExpansion.hasFiniteCutReceiving_map_iff {N : Type w}
    [baseLanguage.{0}.Structure N] {α : Ordinal.{0}} (f : ModelExpansion M α)
    (e : M ≃[baseLanguage.{0}] N) :
    (f.map e).1.HasFiniteCutReceiving ↔ f.1.HasFiniteCutReceiving := by
  rw [ModelExpansion.map_val]
  exact Realization.hasFiniteCutReceiving_map_iff _

/-- **Receiving at `λ_0`**: every model expansion to `λ_0 = ω` of a model of the density sentence
has finite-cut receiving.  It is the realization of its base structure
(`ModelExpansion.val_eq_toRealization`), which receives by the density sentence
(`realize_densitySentence_iff`). -/
theorem ModelExpansion.hasFiniteCutReceiving_blockStage_zero
    (hM : densitySentence.{0}.Realize M) (e : ModelExpansion M (blockStage 0)) :
    e.1.HasFiniteCutReceiving := by
  have key : ∀ {α : Ordinal.{0}} (_ : α = ω) (e : ModelExpansion M α),
      e.1.HasFiniteCutReceiving := by
    rintro _ rfl e
    rw [e.val_eq_toRealization]
    exact ((realize_densitySentence_iff M).mp hM).2.2.2.2
  exact key blockStage_zero e

/-- **Limit existence for receiving expansions**, given next-block uniqueness of receiving models:
for a nonzero limit `δ < ω₁`, a base structure with a receiving model expansion to every `λ_ξ`,
`ξ < δ`, has one to `λ_δ`.  The chosen expansions are coherent by uniqueness of receiving
expansions (`ModelExpansion.eq_of_hasFiniteCutReceiving`); they glue to a model expansion
(`ModelExpansion.glue`), which receives by the receiving-limit lemma
(`Realization.hasFiniteCutReceiving_of_forall_reduce_blockStage`). -/
theorem ModelExpansion.exists_hasFiniteCutReceiving_of_forall_lt
    (hu : ReceivingNextBlockUniqueness.{w}) {δ : Ordinal.{0}} (hδ : Order.IsSuccLimit δ)
    (hδω : δ < ω₁)
    (h : ∀ ξ < δ, ∃ e : ModelExpansion M (blockStage ξ), e.1.HasFiniteCutReceiving) :
    ∃ e : ModelExpansion M (blockStage δ), e.1.HasFiniteCutReceiving := by
  choose e he using h
  have hcoh : ∀ ζ (hζ : ζ < δ) ξ (hξ : ξ < δ) (h : ζ ≤ ξ), (e ξ hξ).reduceBlock h = e ζ hζ :=
    fun ζ hζ ξ hξ h ↦ ModelExpansion.eq_of_hasFiniteCutReceiving hu (hζ.trans hδω)
      (ModelExpansion.hasFiniteCutReceiving_reduceBlock (he ξ hξ) h) (he ζ hζ)
  refine ⟨ModelExpansion.glue hδ e hcoh,
    Realization.hasFiniteCutReceiving_of_forall_reduce_blockStage hδ fun ξ hξ ↦ ?_⟩
  have h1 := congrArg Subtype.val (ModelExpansion.glue_reduceBlock (hδ := hδ) hcoh hξ)
  rw [ModelExpansion.reduceBlock_val] at h1
  rw [h1]
  exact he ξ hξ

end ModelExpansion

/-! ### The receiving expansion domains -/

namespace Expansion

/-- The **receiving expansion domain** at `η`: the classes of models of the density sentence coded
on `ℕ` with a coded representative whose structure has a model expansion to `λ_η` with the
finite-cut receiving property. -/
def receivingExpansionDomain (η : Ordinal.{0}) : Set (Quotient (isoSetoid densitySentence.{0})) :=
  {q | ∃ c : ModelsOf densitySentence.{0}, Quotient.mk _ c = q ∧
    ∃ e : @ModelExpansion ℕ c.1.toStructure (blockStage η), e.1.HasFiniteCutReceiving}

/-- **Membership up to isomorphism**: a class is in the receiving expansion domain at `η` exactly
when the structure of a given code of it has a receiving model expansion to `λ_η`. -/
theorem mem_receivingExpansionDomain_iff {η : Ordinal.{0}} (c : ModelsOf densitySentence.{0}) :
    Quotient.mk _ c ∈ receivingExpansionDomain η ↔
      ∃ e : @ModelExpansion ℕ c.1.toStructure (blockStage η), e.1.HasFiniteCutReceiving := by
  refine ⟨fun ⟨c', hc', e, he⟩ ↦ ?_, fun h ↦ ⟨c, rfl, h⟩⟩
  obtain ⟨i⟩ := (isoSetoid_r_iff (c₁ := c') (c₂ := c)).mp (Quotient.exact hc')
  exact ⟨@ModelExpansion.map ℕ c'.1.toStructure _ ℕ c.1.toStructure e i,
    (@ModelExpansion.hasFiniteCutReceiving_map_iff ℕ c'.1.toStructure ℕ c.1.toStructure _ e i).mpr
      he⟩

/-- The receiving expansion domain is contained in the expansion domain. -/
theorem receivingExpansionDomain_subset (η : Ordinal.{0}) :
    receivingExpansionDomain η ⊆ expansionDomain η :=
  fun _ ⟨c, hc, e, _⟩ ↦ ⟨c, hc, ⟨e⟩⟩

/-- **The receiving expansion domains decrease**: a receiving expansion reduces to a receiving
expansion (`ModelExpansion.hasFiniteCutReceiving_reduceBlock`). -/
theorem receivingExpansionDomain_antitone : Antitone receivingExpansionDomain := by
  rintro _ _ h _ ⟨c, hc, e, he⟩
  let := c.1.toStructure
  exact ⟨c, hc, e.reduceBlock h, ModelExpansion.hasFiniteCutReceiving_reduceBlock he h⟩

/-- The receiving expansion domains are empty at and above `ω₁`. -/
theorem receivingExpansionDomain_eq_empty {η : Ordinal.{0}} (h : ω₁ ≤ η) :
    receivingExpansionDomain η = ∅ :=
  Set.subset_eq_empty (receivingExpansionDomain_subset η) (expansionDomain_eq_empty h)

/-- **The receiving domain at `0` is every class**, conditional on the cap-to-model theorem at
`ω` on `ℕ` (`hcap`, unbundled as in `expansionDomain_zero`): the expansion to `λ_0` receives by
the density sentence. -/
theorem receivingExpansionDomain_zero
    (hcap : ∀ R : Realization.{0, 0} ω ℕ, Nonempty ℕ → R.HasLegalTypes → R.IsConsistent →
      R.IsCovering → R.HasFiniteCutReceiving → R.IsModel) :
    receivingExpansionDomain 0 = Set.univ :=
  Set.eq_univ_of_forall fun q ↦ Quotient.inductionOn q fun c ↦ by
    let := c.1.toStructure
    obtain ⟨e⟩ := (mem_expansionDomain_iff c).mp
      ((expansionDomain_zero hcap).symm ▸ Set.mem_univ (Quotient.mk _ c))
    exact (mem_receivingExpansionDomain_iff c).mpr
      ⟨e, e.hasFiniteCutReceiving_blockStage_zero c.2⟩

/-- **The limit clause of the receiving expansion domains**, given next-block uniqueness of
receiving models: at a nonzero limit `l < ω₁`, the receiving domain at `l` contains the
intersection of the earlier ones (`ModelExpansion.exists_hasFiniteCutReceiving_of_forall_lt`). -/
theorem biInter_receivingExpansionDomain_subset (hu : ReceivingNextBlockUniqueness.{0})
    {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) (hlω : l < ω₁) :
    (⋂ ξ < l, receivingExpansionDomain ξ) ⊆ receivingExpansionDomain l := by
  intro q hq
  induction q using Quotient.inductionOn with
  | h c =>
    simp only [Set.mem_iInter] at hq
    let := c.1.toStructure
    exact (mem_receivingExpansionDomain_iff c).mpr
      (ModelExpansion.exists_hasFiniteCutReceiving_of_forall_lt hu hl hlω
        fun ξ hξ ↦ (mem_receivingExpansionDomain_iff c).mp (hq ξ hξ))

end Expansion

/-! ### Terminal properties of receiving-terminal receiving models -/

namespace Realization

section Terminal

variable {ξ : Ordinal.{0}} {M : Type w} {R : Realization.{0, w} (blockStage ξ) M}

/-- **The cover of the receiving-terminal receiving models**: under the continuation criterion for
receiving models, every receiving model at `λ_ξ`, `ξ < ω₁`, that is receiving-terminal at `ξ` has
some terminal property.  With unbounded growth it is cover-hollow
(`IsReceivingTerminalAt.isCoverHollow`); with top-grade supremum `K` it has a globally rigid core
or is residual, as in `exists_hasTerminalProperty`. -/
theorem exists_hasTerminalProperty_of_isReceivingTerminalAt
    (hcont : ReceivingContinuationCriterion.{w}) (hξ : ξ < ω₁) (hR : R.IsReceivingModel)
    (ht : R.IsReceivingTerminalAt ξ) : ∃ P, R.HasTerminalProperty P := by
  by_cases htop : R.topGradeSup = ⊤
  · exact ⟨.inr (.inr ()), ht.isCoverHollow hcont hξ hR htop, htop⟩
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp htop
  by_cases hcore : ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M),
      R.Covers p c ∧ R.IsGloballyRigidCore c
  · obtain ⟨k, p, hp⟩ := hcore
    exact ⟨.inl ⟨k, p⟩, hp⟩
  · exact ⟨.inr (.inl K), hcore, hK.symm⟩

end Terminal

/-! ### (R2) and (R3) for receiving models -/

/-- **Exact residual receiving for receiving models**: the statement of `ResidualReceiving`, (R2)
of the table of Layer 3, asked only of models with the finite-cut receiving property. -/
structure ReceivingResidualReceiving : Prop where
  /-- Over every cover, every one-point coface of top grade at most `K` is received exactly. -/
  exists_covers ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ ⦃K : ℕ⦄ :
    Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving →
      (¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
        R.IsGloballyRigidCore c) →
      R.topGradeSup = K → ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c →
        ∀ D ∈ t.cofaces, D.topGrade ≤ K → ∃ y : M, R.Covers D (Fin.snoc c y)

/-- (R2) gives its form for receiving models. -/
theorem ResidualReceiving.receiving (h : ResidualReceiving.{u, w}) :
    ReceivingResidualReceiving.{u, w} :=
  ⟨fun _ _ _ _ hα hR _ ↦ h.exists_covers hα hR⟩

/-- **Cover-hollow receiving realizations at a block stage**: cover-hollowness at a block stage
together with the finite-cut receiving property.  (R3) for receiving models is `HollowReceiving`
for this predicate. -/
def IsReceivingCoverHollowAtBlock {α : Ordinal.{u}} {M : Type w} (R : Realization.{u, w} α M) :
    Prop :=
  R.IsCoverHollowAtBlock ∧ R.HasFiniteCutReceiving

/-- (R3) for cover-hollowness at a block stage gives (R3) for receiving models. -/
theorem HollowReceiving.receiving (h : HollowReceiving.{u, w} IsCoverHollowAtBlock) :
    HollowReceiving.{u, w} IsReceivingCoverHollowAtBlock :=
  ⟨fun _ _ _ hα hR hH ↦ h.exists_covers hα hR hH.1⟩

section Comparison

variable {α : Ordinal.{u}} {M N : Type w} [baseLanguage.{u}.Structure M]
  [baseLanguage.{u}.Structure N] [Countable M] [Countable N] {R : Realization.{u, w} α M}
  {R' : Realization.{u, w} α N}

/-- **The residual comparison for receiving expansions**, under (R2) for receiving models: two
expansions of countable base structures at a limit stage, with finite-cut receiving, no cover
that is a globally rigid core, and the same top-grade supremum `K`, have isomorphic base
structures.  The argument is that of `nonempty_equiv_of_residual`: one-point exact receiving
within the legal types of top grade at most `K`, from the empty covers. -/
theorem nonempty_equiv_of_receivingResidual (hres : ReceivingResidualReceiving.{u, w})
    (hα : Order.IsSuccLimit α) (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hr : R.HasFiniteCutReceiving) (hr' : R'.HasFiniteCutReceiving)
    (hcore : ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c)
    (hcore' : ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → N), R'.Covers p c ∧
      R'.IsGloballyRigidCore c)
    {K : ℕ} (hK : R.topGradeSup = K) (hK' : R'.topGradeSup = K) :
    Nonempty (M ≃[baseLanguage.{u}] N) := by
  have hA : ∀ ⦃m k : ℕ⦄ (D : StageType.{u} α m) (f : Fin k ↪ Fin m) (p : StageType.{u} α k),
      D ∈ {D : StageType.{u} α m | D.IsLegal ∧ D.topGrade ≤ K} →
        StageType.restrictFace f D = some p → p ∈ {p : StageType.{u} α k | p.IsLegal ∧
          p.topGrade ≤ K} :=
    fun _ _ _ _ _ hD hf ↦ StageType.isLegal_and_topGrade_le_of_restrictFace hD hf
  obtain ⟨p, hp⟩ := he.isModel.exists_covers_zero
  obtain ⟨p', hp'⟩ := he'.isModel.exists_covers_zero
  refine nonempty_equiv_of_exactReceivingWithin (A := fun _ ↦ {D | D.IsLegal ∧ D.topGrade ≤ K})
    he he' (fun _ _ _ hs ↦ he.isModel.isLegal_and_topGrade_le hK hs)
    (fun _ _ _ hs ↦ he'.isModel.isLegal_and_topGrade_le hK' hs)
    (.of_one_point he.isModel.isConsistent hA fun _ t c hc D hD hDt ↦ ?_)
    (.of_one_point he'.isModel.isConsistent hA fun _ t c hc D hD hDt ↦ ?_) hp
    (StageType.eq_of_zero p' p ▸ hp')
  · obtain ⟨y, hy⟩ := hres.exists_covers hα he.isModel hr hcore hK t c hc D ⟨hD.1, hDt⟩ hD.2
    exact ⟨Fin.snoc c y, hy, Fin.snoc_comp_castSucc⟩
  · obtain ⟨y, hy⟩ := hres.exists_covers hα he'.isModel hr' hcore' hK' t c hc D ⟨hD.1, hDt⟩ hD.2
    exact ⟨Fin.snoc c y, hy, Fin.snoc_comp_castSucc⟩

end Comparison

end Realization

/-! ### Comparison of receiving expansions sharing a terminal property -/

open Realization in
/-- **Two receiving model expansions sharing a terminal property have isomorphic base
structures**, for countable carriers at `λ_ξ`, `ξ < ω₁`: the rigid-core comparison with the
receiving of the two expansions (no (R1)), the residual comparison under (R2) for receiving models
(`hres`), and the hollow comparison under (R3) for receiving models (`hhol`). -/
theorem ModelExpansion.nonempty_equiv_of_hasTerminalProperty_of_hasFiniteCutReceiving
    {M N : Type w} [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N] [Countable M]
    [Countable N] (hres : ReceivingResidualReceiving.{0, w})
    (hhol : HollowReceiving.{0, w} IsReceivingCoverHollowAtBlock) {ξ : Ordinal.{0}}
    {P : TerminalProperty ξ} (e : ModelExpansion M (blockStage ξ))
    (e' : ModelExpansion N (blockStage ξ)) (he : e.1.HasFiniteCutReceiving)
    (he' : e'.1.HasFiniteCutReceiving) (h : e.1.HasTerminalProperty P)
    (h' : e'.1.HasTerminalProperty P) : Nonempty (M ≃[baseLanguage.{0}] N) := by
  have hα := isSuccLimit_blockStage ξ
  rcases P with ⟨_, p⟩ | K | ⟨⟩
  · obtain ⟨x, hx, hcx⟩ := h
    obtain ⟨y, hy, hcy⟩ := h'
    exact nonempty_equiv_of_isGloballyRigidCore hα e.2 e'.2
      (ModelExpansion.hasFiniteExtensionReceiving_of_hasFiniteCutReceiving he)
      (ModelExpansion.hasFiniteExtensionReceiving_of_hasFiniteCutReceiving he') hx hy hcx hcy
  · exact nonempty_equiv_of_receivingResidual hres hα e.2 e'.2 he he' h.1 h'.1 h.2 h'.2
  · exact nonempty_equiv_of_hollow hhol hα e.2 e'.2 ⟨⟨ξ, rfl, h.1⟩, he⟩ ⟨⟨ξ, rfl, h'.1⟩, he'⟩
      h.2 h'.2

/-- **Receiving expansions of a class in the receiving loss are receiving-terminal**: every
receiving model expansion to `λ_ξ` of a code whose class lies in the receiving loss at `ξ` is
receiving-terminal at `ξ`.  A receiving model at `λ_{ξ+1}` reducing to it would be a receiving
model expansion of the same code.  Unconditional. -/
theorem ModelExpansion.isReceivingTerminalAt_of_mem_receivingLoss {ξ : Ordinal.{0}}
    {c : ModelsOf densitySentence.{0}}
    (hq : Quotient.mk _ c ∈ receivingExpansionDomain ξ \ receivingExpansionDomain (ξ + 1))
    (e : @ModelExpansion ℕ c.1.toStructure (blockStage ξ)) : e.1.IsReceivingTerminalAt ξ := by
  let := c.1.toStructure
  intro R' hR' heq
  refine hq.2 ((mem_receivingExpansionDomain_iff c).mpr ⟨⟨R', hR'.1, ?_⟩, hR'.2⟩)
  rw [← R'.reduce_reduce (isSuccPrelimit_blockStage ξ) Ordinal.isSuccLimit_omega0.isSuccPrelimit
    (omega0_le_blockStage ξ), heq]
  exact e.2.toStructure_reduce

namespace Expansion

open Realization

/-- **At most one class per terminal property among receiving expansions**: for `ξ < ω₁`, the
classes with a code having a receiving model expansion to `λ_ξ` with the terminal property `P`
form a subsingleton, under (R2) and (R3) for receiving models. -/
theorem subsingleton_receivingClasses_of_property (hres : ReceivingResidualReceiving.{0, 0})
    (hhol : HollowReceiving.{0, 0} IsReceivingCoverHollowAtBlock) {ξ : Ordinal.{0}}
    (P : TerminalProperty ξ) :
    {q : Quotient (isoSetoid densitySentence.{0}) | ∃ (c : ModelsOf densitySentence.{0})
      (e : @ModelExpansion ℕ c.1.toStructure (blockStage ξ)),
        Quotient.mk _ c = q ∧ e.1.HasFiniteCutReceiving ∧
          e.1.HasTerminalProperty P}.Subsingleton := by
  rintro _ ⟨c, e, rfl, he, h⟩ _ ⟨c', e', rfl, he', h'⟩
  obtain ⟨i⟩ := @ModelExpansion.nonempty_equiv_of_hasTerminalProperty_of_hasFiniteCutReceiving ℕ ℕ
    c.1.toStructure c'.1.toStructure _ _ hres hhol ξ P e e' he he' h h'
  exact Quotient.sound (isoSetoid_r_iff.mpr ⟨i⟩)

/-- **The successor losses of the receiving expansion domains are countable**, under the
continuation criterion for receiving models (`hcont`) and (R2) (`hres`) and (R3) (`hhol`) for
receiving models.  (R1) is not used. -/
theorem receivingExpansionDomain_loss_countable (hcont : ReceivingContinuationCriterion.{0})
    (hres : ReceivingResidualReceiving.{0, 0})
    (hhol : HollowReceiving.{0, 0} IsReceivingCoverHollowAtBlock) :
    ∀ ξ < ω₁, (receivingExpansionDomain ξ \ receivingExpansionDomain (ξ + 1)).Countable := by
  intro ξ hξ
  have := countable_terminalProperty hξ
  refine Counting.countable_of_subsingleton_cover _
    (subsingleton_receivingClasses_of_property (ξ := ξ) hres hhol) fun q hq ↦ ?_
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
  let := c.1.toStructure
  obtain ⟨e, he⟩ := (mem_receivingExpansionDomain_iff c).mp hq.1
  obtain ⟨P, hP⟩ := exists_hasTerminalProperty_of_isReceivingTerminalAt hcont hξ ⟨e.2.isModel, he⟩
    (e.isReceivingTerminalAt_of_mem_receivingLoss hq)
  exact Set.mem_iUnion.mpr ⟨P, c, e, rfl, he, hP⟩

end Expansion

/-! ### The receiving expansion domains as expansion domains -/

namespace MainTheorem

/-- **The receiving expansion domains of the density sentence**: the domain at `η` is
`Expansion.receivingExpansionDomain η`.  The first domain is every class conditional on the
cap-to-model theorem (`hcap`), and the limit clause is conditional on next-block uniqueness of
receiving models (`hu`; from forcing donors alone,
`Expansion.ReceivingNextBlockUniqueness.of_forcingDonors`). -/
def receivingExpansionDomains (hcap : CapToModel.{0}) (hu : ReceivingNextBlockUniqueness.{0}) :
    ExpansionDomains DensityClass where
  domain := receivingExpansionDomain
  zero := receivingExpansionDomain_zero fun R ↦ hcap.isModel R
  antitone := receivingExpansionDomain_antitone
  limit _ hl hlω := biInter_receivingExpansionDomain_subset hu hl hlω
  domain_eq_empty_of_omega_one_le _ h := receivingExpansionDomain_eq_empty h

/-- The domains of `receivingExpansionDomains` are the receiving expansion domains. -/
@[simp] theorem receivingExpansionDomains_domain (hcap : CapToModel.{0})
    (hu : ReceivingNextBlockUniqueness.{0}) :
    (receivingExpansionDomains hcap hu).domain = receivingExpansionDomain :=
  rfl

/-- **Logical agreement of the receiving expansion domains**: classes in the receiving domain at
`η` agree on the sentences of quantifier rank at most `η`
(`Expansion.realize_iff_of_receivingModelExpansions`).  (R1) is not used. -/
theorem receivingExpansionDomains_hasLogicalAgreement (hcap : CapToModel.{0})
    (hu : ReceivingNextBlockUniqueness.{0}) :
    (receivingExpansionDomains hcap hu).HasLogicalAgreement densityTruth :=
  ExpansionDomains.HasLogicalAgreement.of_qrank_le fun η hη p hp q hq θ hθ ↦ by
    obtain ⟨c₁, rfl, h₁⟩ := hp
    obtain ⟨c₂, rfl, h₂⟩ := hq
    rw [densityTruth, classTruth_mk, classTruth_mk]
    -- membership in `ModelsOf θ` is the realization of `θ` in the structure of the code
    exact @realize_iff_of_receivingModelExpansions ℕ ℕ c₁.1.toStructure c₂.1.toStructure η hη h₁
      h₂ θ hθ

/-- The **receiving-terminal classes at `β`**: the classes with a code whose structure has a
receiving model expansion to `λ_β` that is receiving-terminal at `β`. -/
def receivingTerminalClasses (β : Ordinal.{0}) : Set DensityClass :=
  {q | ∃ (c : ModelsOf densitySentence.{0})
    (e : @ModelExpansion ℕ c.1.toStructure (blockStage β)),
      Quotient.mk _ c = q ∧ e.1.HasFiniteCutReceiving ∧ e.1.IsReceivingTerminalAt β}

/-- **Receiving losses are receiving-terminal classes.**  Unconditional. -/
theorem receivingLoss_subset_receivingTerminalClasses (ξ : Ordinal.{0}) :
    receivingExpansionDomain ξ \ receivingExpansionDomain (ξ + 1) ⊆ receivingTerminalClasses ξ := by
  intro q hq
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
  let := c.1.toStructure
  obtain ⟨e, he⟩ := (mem_receivingExpansionDomain_iff c).mp hq.1
  exact ⟨c, e, rfl, he, e.isReceivingTerminalAt_of_mem_receivingLoss hq⟩

/-- **Countably many receiving-terminal classes at each level**, for `β < ω₁`, under the
continuation criterion for receiving models (`hcont`) and (R2) (`hres`) and (R3) (`hhol`) for
receiving models. -/
theorem countable_receivingTerminalClasses (hcont : ReceivingContinuationCriterion.{0})
    (hres : Realization.ReceivingResidualReceiving.{0, 0})
    (hhol : Realization.HollowReceiving.{0, 0} Realization.IsReceivingCoverHollowAtBlock)
    {β : Ordinal.{0}} (hβ : β < ω₁) : (receivingTerminalClasses β).Countable := by
  have := countable_terminalProperty hβ
  refine Counting.countable_of_subsingleton_cover _
    (subsingleton_receivingClasses_of_property (ξ := β) hres hhol) ?_
  rintro _ ⟨c, e, rfl, he, ht⟩
  let := c.1.toStructure
  obtain ⟨P, hP⟩ := Realization.exists_hasTerminalProperty_of_isReceivingTerminalAt hcont hβ
    ⟨e.2.isModel, he⟩ ht
  exact Set.mem_iUnion.mpr ⟨P, c, e, rfl, he, hP⟩

end MainTheorem

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthExactCarrier
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.TiedRootCapRootBottom
-- import VaughtConjecture.Realization.GrowthCarrier
-- import VaughtConjecture.MainTheorem.ReceivingDomains

/-!
# (R3) as the actual evaluation of a growth carrier

Roadmap, Layer 3 ((R3), the evaluation by actual labels).  The growth engine
(`GrowthCarrier.exists_recovered`, in `VaughtConjecture.Realization.GrowthCarrier`) is evaluated by
the **actual labels** of a model.  If a growth carrier over an acquired context recovers the
labels of a one-point coface `d` **exactly** from the labels of the context, the formal top
included, then generalized saturation receives `d` exactly over the root
(`GrowthCarrier.exists_eval_eq_of_recovers_eq`).  No finite-cut receiving of the model is used:
the realization is a clause of the model.

## Main definitions

* `StageType.HasExactGrowthCarriers C`, a **finite** statement about stage types (open): over every
  legal context `t'` at a limit stage with `C t' h d`, for a one-point coface `d` of the face of
  `t'` along `h`, some growth carrier recovers the labels of `d`
  exactly from the labels of `t'`.  The calibration `C` may depend on the donor `d`.
* `Realization.HollowGrowthAcquisition H C`, a statement about models: every cover in a model
  satisfying `H` with unbounded top-grade growth extends, for each one-point coface `d` of its
  type, to a cover of a context `t'` with `C t' h d`.

## Main statements

* `Realization.hollowReceiving_of_hasExactGrowthCarriers`: `HollowReceiving H` from acquisition
  and exact growth carriers for one calibration.
* `Realization.HollowGrowthAcquisition.of_hollowAcquisition`: an acquisition that does not depend
  on the donor is a growth acquisition; with `Realization.rootBottomAcquisition` (compiled, no
  hypothesis) this gives `Realization.hollowReceiving_of_hasExactGrowthCarriers_markedCap`: (R3) for
  cover-hollowness at a block stage, hence its receiving form
  `HollowReceiving IsReceivingCoverHollowAtBlock`, from exact growth carriers over the marked-cap
  contexts respecting the root bottoms alone.
* `StageType.HasExactGrowthCarriers.schemeDetermination`: for a calibration not depending on the
  donor, exact growth carriers give scheme determination (`Realization.SchemeDetermination`): every
  stage type on the carrier with face `t'` is a lawful section of its rows.

* `StageType.HollowReferenceCalibration` and its acquisition
  `Realization.hollowGrowthAcquisition_reference` (compiled, no hypothesis): the marked-cap
  contexts along an enlarged root carrying a reference cell in the block of every ordinal label of
  the donor; so `Realization.hollowReceiving_of_hasExactGrowthCarriers_reference` reduces (R3)
  for cover-hollowness at a block stage to exact growth carriers for this calibration alone.

The marked-cap contexts alone carry no reference cell for the blocks of the proper labels of `d`;
the reference calibration adds them, as the margin calibration does for (R4)
(`StageType.GradedCapMarginCalibration`).

## References

Generalized saturation is [Kni26, Definition 3.2.1, clause 4(a)i]; the hollow case of the
continuation of a model is [Kni26, §4].
-/

universe u w

namespace VaughtConjecture

open Finset Label StageType

namespace StageType

/-- **Exact growth carriers** for a calibration `C` on contexts and donors, a finite statement
about stage types (no realization), open: over every legal `t'` at a limit stage, for every
one-point coface `d` of the face `t` of `t'` along `h` with `C t' h d`, some growth carrier over
the scheme of `t'` with donor scheme that of `d` along `h` recovers the labels of `d` exactly, the
formal top included, from the labels of `t'`.  A coface of `t'` on the carrier is automatic
(`GrowthCarrier.nonempty_cofaces_inter_saturationFamily_of_isSuccPrelimit`). -/
def HasExactGrowthCarriers
    (C : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop) : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
    Order.IsSuccLimit α → t'.IsLegal → ∀ t : StageType.{u} α n, restrictFace h t' = some t →
      ∀ d ∈ t.cofaces, C t' h d → ∃ G : GrowthCarrier t'.toScheme d.toScheme h,
        G.Recovers t'.label fun j ℓ ↦ ℓ = d.label j

/-- **A carrier with exact recovery determines the donor**: every stage type on the carrier with
face `t'` along the first points has face `d` along `h` followed by the new point. -/
theorem _root_.VaughtConjecture.GrowthCarrier.isDeterminedWithin {α : Ordinal.{u}} {n k : ℕ}
    {t' : StageType.{u} α k} {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)}
    (G : GrowthCarrier t'.toScheme d.toScheme h)
    (hrec : G.Recovers t'.label fun j ℓ ↦ ℓ = d.label j) :
    IsDeterminedWithin (saturationFamily G.scheme) t' h d := by
  intro q hq hface
  obtain ⟨S, lab, hwf, hcod, hlaw, hst⟩ := q
  change S = G.scheme at hq
  subst hq
  set q : StageType.{u} α (k + 1) := ⟨G.scheme, lab, hwf, hcod, hlaw, hst⟩
  have hc : univ.map Fin.castSuccEmb ∈ q.toCellScheme.faces := G.context_mem
  have hctx : q.comap Fin.castSuccEmb hc = t' := by
    rw [restrictFace_of_mem q _ hc] at hface
    exact Option.some_injective _ hface
  rw [restrictFace_of_mem q _ G.donor_mem]
  exact congrArg some (StageType.ext G.comap_donor fun i j hij ↦
    hrec lab hlaw (fun i' j' hij' ↦ StageType.label_congr hctx hij') i j hij)

/-- **Exact growth carriers give scheme determination** for a calibration that does not depend
on the donor. -/
theorem HasExactGrowthCarriers.schemeDetermination
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hcar : HasExactGrowthCarriers fun t' h _ ↦ P t' h) :
    Realization.SchemeDetermination.{u} P where
  exists_coface _ _ _ t' h hα ht' hP t ht d hd := by
    obtain ⟨G, hrec⟩ := hcar t' h hα ht' t ht d hd hP
    obtain ⟨D', hD', hD'E⟩ :=
      G.nonempty_cofaces_inter_saturationFamily_of_isSuccPrelimit hα.isSuccPrelimit rfl
    exact ⟨D', hD', hD'E ▸ G.isDeterminedWithin hrec⟩

end StageType

namespace Realization

/-- **Hollow growth acquisition** for a calibration `C`, a statement about models: in every model
at a limit stage satisfying `H` with top-grade supremum `⊤`, every cover `c` of a stage type `t`
extends, for each one-point coface `d` of `t`, to a cover `c'` of some `t'` along some `h`
(`c' ∘ h = c`) with `C t' h d`. -/
structure HollowGrowthAcquisition
    (H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop)
    (C : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop) : Prop where
  /-- Every cover extends, for each coface, to a cover of a calibrated context. -/
  exists_context ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄ :
    Order.IsSuccLimit α → R.IsModel → H R → R.topGradeSup = ⊤ →
      ∀ ⦃n : ℕ⦄ (t : StageType.{u} α n) (c : Fin n → M), R.Covers t c → ∀ d ∈ t.cofaces,
        ∃ (k : ℕ) (t' : StageType.{u} α k) (c' : Fin k → M) (h : Fin n ↪ Fin k),
          R.Covers t' c' ∧ c' ∘ h = c ∧ C t' h d

/-- A hollow acquisition, which does not depend on the donor, is a hollow growth acquisition. -/
theorem HollowGrowthAcquisition.of_hollowAcquisition
    {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) → Prop}
    (hacq : HollowAcquisition.{u, w} H P) : HollowGrowthAcquisition.{u, w} H fun t' h _ ↦ P t' h :=
  ⟨fun _ _ _ hα hR hH htop _ t c hc _ _ ↦ hacq.exists_context hα hR hH htop t c hc⟩

/-- **(R3) from hollow growth acquisition and exact growth carriers**, for one calibration `C`:
over the acquired context the carrier is realized by generalized saturation and read with the
actual labels; the donor is received exactly over the root, the formal top included.  No
finite-cut receiving is used. -/
theorem hollowReceiving_of_hasExactGrowthCarriers
    {H : ∀ {α : Ordinal.{u}} {M : Type w}, Realization.{u, w} α M → Prop}
    {C : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop}
    (hacq : HollowGrowthAcquisition.{u, w} H C) (hcar : HasExactGrowthCarriers.{u} C) :
    HollowReceiving.{u, w} H where
  exists_covers α M R hα hR hH htop n t c hc d hd := by
    obtain ⟨k, t', c', h, hc', hcc', hC⟩ := hacq.exists_context hα hR hH htop t c hc d hd
    let x : R.Occurrence := ⟨k, ⟨c', hc'.injective⟩, t', hc'.eval_eq⟩
    obtain ⟨G, hrec⟩ := hcar t' h hα (hR.isLegal _ _ hc'.eval_eq) t
      (restrictFace_of_covers hR.isConsistent hc hc' hcc') d hd hC
    obtain ⟨u, hu, -, hev⟩ := GrowthCarrier.exists_eval_eq_of_recovers_eq hR x G
      (G.nonempty_cofaces_inter_saturationFamily_of_isSuccPrelimit hα.isSuccPrelimit rfl) hrec
    refine ⟨u (Fin.last n), ?_⟩
    have hfun : Fin.snoc c (u (Fin.last n)) = ⇑u := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        rw [Fin.snoc_castSucc, ← hcc']
        exact (DFunLike.congr_fun hu i).symm
    rw [hfun]
    exact covers_of_eval u hev

/-- **(R3) from exact growth carriers over the acquired marked-cap contexts**: exact growth
carriers for the marked-cap contexts with root offsets below the cap that respect the root
bottoms (`TiedRootCapRelabel.MarkedCapContextBelow'`), a finite statement about stage types
(open), give (R3) for cover-hollowness at a block stage; the acquisition is compiled
(`Realization.rootBottomAcquisition`). -/
theorem hollowReceiving_of_hasExactGrowthCarriers_markedCap
    (hcar : HasExactGrowthCarriers.{u}
      fun t' h _ ↦ TiedRootCapRelabel.MarkedCapContextBelow' t' h) :
    HollowReceiving.{u, w} IsCoverHollowAtBlock :=
  hollowReceiving_of_hasExactGrowthCarriers
    (HollowGrowthAcquisition.of_hollowAcquisition rootBottomAcquisition) hcar

/-- **(R3) for receiving models from exact growth carriers over the acquired marked-cap
contexts**: the third hypothesis of the three-hypothesis main theorem, conditional on the finite
statement of `hollowReceiving_of_hasExactGrowthCarriers_markedCap` (open). -/
theorem receivingHollowReceiving_of_hasExactGrowthCarriers_markedCap
    (hcar : HasExactGrowthCarriers.{u}
      fun t' h _ ↦ TiedRootCapRelabel.MarkedCapContextBelow' t' h) :
    HollowReceiving.{u, w} IsReceivingCoverHollowAtBlock :=
  (hollowReceiving_of_hasExactGrowthCarriers_markedCap hcar).receiving

end Realization

/-! ### The reference calibration -/

namespace StageType

/-- The **hollow reference calibration** of a context `t'` along `h` for a donor `d`: `h` factors
through an enlarged root `g` along which `t'` is a marked-cap context with root offsets below the
cap that respects the root bottoms (`TiedRootCapRelabel.MarkedCapContextBelow'`), and every
ordinal label `o = μ + m` of `d`, `μ` zero or a limit, has a **reference cell** of the enlarged
root in its block: a cell visible through `g` labelled `μ + r` for some `r : ℕ`. -/
def HollowReferenceCalibration {α : Ordinal.{u}} {n k : ℕ} (t' : StageType.{u} α k)
    (h : Fin n ↪ Fin k) (d : StageType.{u} α (n + 1)) : Prop :=
  ∃ (j : ℕ) (g : Fin j ↪ Fin k) (h₀ : Fin n ↪ Fin j), h₀.trans g = h ∧
    TiedRootCapRelabel.MarkedCapContextBelow' t' g ∧
    ∀ (i : Fin d.card) (o : Ordinal.{u}), d.label i = o →
      ∃ (μ : Ordinal.{u}) (m r : ℕ) (a : Fin t'.card), Order.IsSuccPrelimit μ ∧ o = μ + m ∧
        a ∈ t'.visibleCells g ∧ t'.label a = ((μ + r : Ordinal.{u}) : Label.{u})

/-- At a limit stage every label of a stage type lies in a block below the stage: an ordinal
label is `μ + m` with `μ` zero or a limit below the stage. -/
theorem exists_block {α : Ordinal.{u}} {n : ℕ} (hα : Order.IsSuccLimit α)
    (d : StageType.{u} α n) (i : Fin d.card) :
    ∃ μ : Ordinal.{u}, (Order.IsSuccPrelimit μ ∧ μ < α) ∧
      ∀ o : Ordinal.{u}, d.label i = o → ∃ m : ℕ, o = μ + m := by
  have hpos : (0 : Ordinal.{u}) < α := hα.bot_lt
  rcases atStage_iff.mp (d.atStage i) with h | ⟨o, ho, h⟩ | h
  · exact ⟨0, ⟨Ordinal.isSuccPrelimit_zero, hpos⟩, fun o ho ↦ by simp [h] at ho⟩
  · obtain ⟨m, hm⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0
      (Ordinal.mul_div_le o Ordinal.omega0)
      (Ordinal.lt_mul_div_add o Ordinal.omega0_ne_zero)
    refine ⟨Ordinal.omega0 * (o / Ordinal.omega0),
      ⟨Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _),
        (Ordinal.mul_div_le o Ordinal.omega0).trans_lt ho⟩, fun o' ho' ↦ ⟨m, ?_⟩⟩
    rw [← h] at ho'
    exact (WithTop.coe_injective (WithBot.coe_injective ho')).symm.trans hm
  · exact ⟨0, ⟨Ordinal.isSuccPrelimit_zero, hpos⟩, fun o ho ↦ by simp [h] at ho⟩

end StageType

namespace Realization

/-- **Acquisition of the hollow reference calibration**, with no hypothesis: in a model at a
limit stage that is cover-hollow at a block stage with top-grade supremum `⊤`, every cover `c` of
`t` extends, for each one-point coface `d` of `t`, to a cover of a context calibrated for `d`.
Uniformity gives an occurrence `y` containing `c` with a reference cell in the block of every
ordinal label of `d` (`Realization.IsModel.exists_extend_uniformity`); the acquisition of
marked-cap contexts (`Realization.rootBottomAcquisition`) over the cover `y` gives the context,
along an enlarged root through which the reference cells are visible with their labels. -/
theorem hollowGrowthAcquisition_reference :
    HollowGrowthAcquisition.{u, w} IsCoverHollowAtBlock StageType.HollowReferenceCalibration where
  exists_context α M R hα hR hH htop n t c hc d _ := by
    choose ν hν hνo using StageType.exists_block hα d
    let x : R.Occurrence := ⟨n, ⟨c, hc.injective⟩, t, hc.eval_eq⟩
    obtain ⟨y, fy, K, B, hfy, -, -, href⟩ :=
      hR.exists_extend_uniformity x hα.bot_lt (List.ofFn ν) fun μ hμ ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hμ
        exact hν i
    obtain ⟨k, t', c', g, hc', hcg, hP⟩ := rootBottomAcquisition.exists_context hα hR hH htop
      y.type y.tuple (covers_of_eval _ y.eval_tuple)
    have hface : restrictFace g t' = some y.type :=
      restrictFace_of_covers hR.isConsistent (covers_of_eval _ y.eval_tuple) hc' hcg
    refine ⟨k, t', c', fy.trans g, hc', ?_, y.arity, g, fy, rfl, hP, fun i o ho ↦ ?_⟩
    · funext i
      change (c' ∘ g) (fy i) = c i
      rw [hcg]
      exact DFunLike.congr_fun hfy i
    · obtain ⟨m, hm⟩ := hνo i o ho
      obtain ⟨z, r, -, hz, -⟩ := href (ν i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      obtain ⟨z', -, hz'l, -⟩ := exists_cellMap_of_restrictFace_eq hface z
      exact ⟨ν i, m, r, t'.cellMap g z', (hν i).1, hm, t'.cellMap_mem g z', hz'l.trans hz⟩

/-- **(R3) from exact growth carriers for the hollow reference calibration**: exact growth
carriers over the contexts of `StageType.HollowReferenceCalibration`, a finite statement about
stage types (open), give (R3) for cover-hollowness at a block stage; the acquisition is compiled
(`Realization.hollowGrowthAcquisition_reference`). -/
theorem hollowReceiving_of_hasExactGrowthCarriers_reference
    (hcar : HasExactGrowthCarriers.{u} StageType.HollowReferenceCalibration) :
    HollowReceiving.{u, w} IsCoverHollowAtBlock :=
  hollowReceiving_of_hasExactGrowthCarriers hollowGrowthAcquisition_reference hcar

/-- **(R3) for receiving models from exact growth carriers for the hollow reference
calibration**: the third hypothesis of the three-hypothesis main theorem, conditional on the
finite statement of `hollowReceiving_of_hasExactGrowthCarriers_reference` (open). -/
theorem receivingHollowReceiving_of_hasExactGrowthCarriers_reference
    (hcar : HasExactGrowthCarriers.{u} StageType.HollowReferenceCalibration) :
    HollowReceiving.{u, w} IsReceivingCoverHollowAtBlock :=
  (hollowReceiving_of_hasExactGrowthCarriers_reference hcar).receiving

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthReferenceCalibration
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthExactCarrier

/-!
# The hollow reference calibration with donor offsets below the cap

Roadmap, Layer 3 ((R3), acquisition of calibrated contexts).  The recovery of a growth carrier
reads a proper donor label `μ + m` through a reference cell `μ + r` of the context, replacing its
finite part at the grade `N` of the cap: `visibilityReplace N m (μ + r) = μ + m` needs `r < N`, and
the cap-agreement step of the recovery needs `m ≤ N` (the offset of each exact request at most the
grade of the cap).  The first bound is the root offset bound of the acquired marked-cap contexts
(`StageType.RootOffsetsBelow`).  The second is **not** a consequence of the donor being a coface of
the root: a new cell of a coface can carry `μ + m` with `m` arbitrarily large (self-visibility at
its grade bounds `m` from below, not from above).  It is acquired here with no further hypothesis
and no further clause of a model: the root is first enlarged to an occurrence with more points
than every donor offset, and the cap of a marked-cap context along a root of `j` points has grade
above `j + 1`.

## Main definitions

* `StageType.HollowReferenceCalibration'`: `StageType.HollowReferenceCalibration` with the cap and
  marker named and every donor offset below the grade of the cap.

## Main statements

* `StageType.HollowReferenceCalibration'.hollowReferenceCalibration`: it is a reference
  calibration.
* `Realization.hollowGrowthAcquisition_reference'`: its acquisition, with no hypothesis.
* `Realization.hollowReceiving_of_hasExactGrowthCarriers_reference'`: (R3) for cover-hollowness at
  a block stage from exact growth carriers for it.

## References

Uniformity and generalized saturation are [Kni26, Definition 3.2.1, clauses 4(a)i and 4(b)].
-/

universe u w

namespace VaughtConjecture

open Finset Label StageType

namespace StageType

/-- The **hollow reference calibration with bounded donor offsets** of a context `t'` along `h` for
a donor `d`: `h` factors through an enlarged root `g` along which `t'` is a marked-cap context at
the cap `c` and marker `r`, with root offsets below the grade of `c` and root bottoms respected,
and every ordinal label `o` of `d` is `μ + m`, `μ` zero or a limit, with `m` below the grade of
`c` and a reference cell `μ + r'` of the enlarged root. -/
def HollowReferenceCalibration' {α : Ordinal.{u}} {n k : ℕ} (t' : StageType.{u} α k)
    (h : Fin n ↪ Fin k) (d : StageType.{u} α (n + 1)) : Prop :=
  ∃ (j : ℕ) (g : Fin j ↪ Fin k) (h₀ : Fin n ↪ Fin j) (c r : Fin t'.card), h₀.trans g = h ∧
    t'.IsMarkedCapContextAt g c r ∧ t'.RootOffsetsBelow g (t'.toCellScheme.grade c) ∧
    t'.RootBottomRespected g c ∧
    ∀ (i : Fin d.card) (o : Ordinal.{u}), d.label i = o →
      ∃ (μ : Ordinal.{u}) (m r' : ℕ) (a : Fin t'.card), Order.IsSuccPrelimit μ ∧
        o = μ + m ∧ m < t'.toCellScheme.grade c ∧ a ∈ t'.visibleCells g ∧
          t'.label a = ((μ + r' : Ordinal.{u}) : Label.{u})

/-- The calibration with bounded donor offsets is a reference calibration. -/
theorem HollowReferenceCalibration'.hollowReferenceCalibration {α : Ordinal.{u}} {n k : ℕ}
    {t' : StageType.{u} α k} {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)}
    (hC : HollowReferenceCalibration' t' h d) : HollowReferenceCalibration t' h d := by
  obtain ⟨j, g, h₀, c, r, hh, hmc, hoff, hbot, href⟩ := hC
  refine ⟨j, g, h₀, hh, ⟨c, r, hmc, hoff, hbot⟩, fun i o ho ↦ ?_⟩
  obtain ⟨μ, m, r', a, hμ, hm, -, ha, hal⟩ := href i o ho
  exact ⟨μ, m, r', a, hμ, hm, ha, hal⟩

/-- **Exact growth carriers are antitone in the calibration**: carriers for a calibration give
carriers for every stronger one. -/
theorem HasExactGrowthCarriers.mono
    {C C' : ∀ {α : Ordinal.{u}} {n k : ℕ}, StageType.{u} α k → (Fin n ↪ Fin k) →
      StageType.{u} α (n + 1) → Prop}
    (hcar : HasExactGrowthCarriers C)
    (hCC' : ∀ {α : Ordinal.{u}} {n k : ℕ} (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
      (d : StageType.{u} α (n + 1)), C' t' h d → C t' h d) :
    HasExactGrowthCarriers C' :=
  fun _ _ _ t' h hα ht' t ht d hd hC ↦ hcar t' h hα ht' t ht d hd (hCC' t' h d hC)

/-- **Blocks with a bound on the offsets**: at a limit stage every ordinal label of a stage type
is `μ + m` with `μ` zero or a limit below the stage and `m` below a bound depending on the cell. -/
theorem exists_block_bound {α : Ordinal.{u}} {n : ℕ} (hα : Order.IsSuccLimit α)
    (d : StageType.{u} α n) (i : Fin d.card) :
    ∃ μ : Ordinal.{u}, (Order.IsSuccPrelimit μ ∧ μ < α) ∧
      ∃ B : ℕ, ∀ o : Ordinal.{u}, d.label i = o → ∃ m < B, o = μ + m := by
  obtain ⟨μ, hμ, hm⟩ := exists_block hα d i
  rcases atStage_iff.mp (d.atStage i) with h | ⟨o, -, h⟩ | h
  · exact ⟨μ, hμ, 0, fun o ho ↦ by simp [h] at ho⟩
  · obtain ⟨m, hm'⟩ := hm o h.symm
    refine ⟨μ, hμ, m + 1, fun o' ho' ↦ ⟨m, m.lt_succ_self, ?_⟩⟩
    rw [← h] at ho'
    exact (WithTop.coe_injective (WithBot.coe_injective ho')).symm.trans hm'
  · exact ⟨μ, hμ, 0, fun o ho ↦ by simp [h] at ho⟩

end StageType

namespace Realization

/-- **Acquisition of the hollow reference calibration with bounded donor offsets**, with no
hypothesis.  Uniformity gives an occurrence `y` containing the cover with a reference cell in the
block of every ordinal label of the donor; covering gives an occurrence `w` containing `y` and an
occurrence with more points than every donor offset; the acquisition of marked-cap contexts over
`w` (`Realization.rootBottomAcquisition`) gives a cap of grade above the number of points of `w`,
hence above every donor offset. -/
theorem hollowGrowthAcquisition_reference' :
    HollowGrowthAcquisition.{u, w} IsCoverHollowAtBlock StageType.HollowReferenceCalibration' where
  exists_context α M R hα hR hH htop n t c hc d _ := by
    classical
    choose ν hν B hB using StageType.exists_block_bound hα d
    let x : R.Occurrence := ⟨n, ⟨c, hc.injective⟩, t, hc.eval_eq⟩
    obtain ⟨y, fy, K, B₁, hfy, -, -, href⟩ :=
      hR.exists_extend_uniformity x hα.bot_lt (List.ofFn ν) fun μ hμ ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hμ
        exact hν i
    obtain ⟨z, hz⟩ := hR.exists_le_arity hα.bot_lt (univ.sup B)
    obtain ⟨w, hw⟩ := hR.isCovering.exists_subset_support (univ.map y.tuple ∪ univ.map z.tuple)
    obtain ⟨gy, hgy⟩ := w.exists_trans_eq (subset_union_left.trans hw)
    obtain ⟨gz, -⟩ := w.exists_trans_eq (subset_union_right.trans hw)
    have hzw : z.arity ≤ w.arity := by simpa using Fintype.card_le_of_embedding gz
    obtain ⟨k, t', c', g, hc', hcg, ⟨cc, rr, hmc, hoff, hbot⟩⟩ :=
      rootBottomAcquisition.exists_context hα hR hH htop w.type w.tuple
        (covers_of_eval _ w.eval_tuple)
    have hface : restrictFace g t' = some w.type :=
      restrictFace_of_covers hR.isConsistent (covers_of_eval _ w.eval_tuple) hc' hcg
    have hgrade : w.arity + 1 < t'.toCellScheme.grade cc := hmc.2.2.1
    refine ⟨k, t', c', (fy.trans gy).trans g, hc', ?_, w.arity, g, fy.trans gy, cc, rr, rfl,
      hmc, hoff, hbot, fun i o ho ↦ ?_⟩
    · funext i
      change (c' ∘ g) (gy (fy i)) = c i
      rw [hcg]
      change (gy.trans w.tuple) (fy i) = c i
      rw [hgy]
      exact DFunLike.congr_fun hfy i
    · obtain ⟨m, hmB, hm⟩ := hB i o ho
      obtain ⟨zc, r', -, hzc, -⟩ := href (ν i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      obtain ⟨zw, hzw', -⟩ := Occurrence.exists_label_grade_eq_of_trans_eq hR.isConsistent hgy zc
      obtain ⟨z', -, hz'l, -⟩ := exists_cellMap_of_restrictFace_eq hface zw
      have hmN : m < t'.toCellScheme.grade cc := by
        have := le_sup (f := B) (mem_univ i)
        omega
      exact ⟨ν i, m, r', t'.cellMap g z', (hν i).1, hm, hmN, t'.cellMap_mem g z',
        hz'l.trans (hzw'.trans hzc)⟩

/-- **(R3) from exact growth carriers for the reference calibration with bounded donor offsets**:
exact growth carriers for `StageType.HollowReferenceCalibration'`, a finite statement about stage
types (open), give (R3) for cover-hollowness at a block stage; the acquisition is compiled
(`Realization.hollowGrowthAcquisition_reference'`). -/
theorem hollowReceiving_of_hasExactGrowthCarriers_reference'
    (hcar : HasExactGrowthCarriers.{u} StageType.HollowReferenceCalibration') :
    HollowReceiving.{u, w} IsCoverHollowAtBlock :=
  hollowReceiving_of_hasExactGrowthCarriers hollowGrowthAcquisition_reference' hcar

/-- The receiving form: the third hypothesis of the three-hypothesis main theorem from exact
growth carriers for `StageType.HollowReferenceCalibration'` (open). -/
theorem receivingHollowReceiving_of_hasExactGrowthCarriers_reference'
    (hcar : HasExactGrowthCarriers.{u} StageType.HollowReferenceCalibration') :
    HollowReceiving.{u, w} IsReceivingCoverHollowAtBlock :=
  (hollowReceiving_of_hasExactGrowthCarriers_reference' hcar).receiving

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableReceiving
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Continuation
-- import VaughtConjecture.Realization.Receiving

/-!
# (R4) at one occurrence

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), and Layer 3,
3.2–3.4 ((R4) of the table of Layer 3: its occurrence, its evaluation, and its recovery
statement); semantic contract, item 8.

Throughout, `R` is a realization at the block stage `λ_ξ = blockStage ξ` on a carrier `M`, stably
lawful, with stable candidate `R.stableCandidate hlaw` at `λ_{ξ+1} = λ_ξ + ω`.  Fix an occurrence
`x` of the candidate (a tuple typed in `R`, with its stable type), a coface `D` of the type of `x`
at `λ_{ξ+1}` (a legal stage type on one more point whose face along the first points is that type),
and an ordinal `γ`.  **(R4) at `(x, D, γ)`** (`Realization.StablyReceivesAt`) is the body of
`StableCappedReceiving`: some point extends `x` to a tuple whose candidate type `Q` is on the scheme
of `D`, equals `D` at every cell where `D` is not the formal top, and exceeds `γ` at every cell
where `D` is the formal top.  `StableCappedReceiving` is (R4) at every `(x, D, γ)` with `x` of
positive arity and `γ < λ_{ξ+1}`, for every model `R` at `λ_ξ`, `ξ < ω₁`, that is not cover-hollow
and has top-grade supremum `⊤` (`stableCappedReceiving_iff_forall_stablyReceivesAt`).  Larger `γ`
is stronger (`Realization.StablyReceivesAt.mono`), so only `γ = λ_ξ + K`, `K : ℕ`, matters
(`Realization.forall_lt_stablyReceivesAt_iff`).

**The two parts** (`Realization.stablyReceivesAt_iff`, for `λ_ξ ≤ γ`).  (R4) at `(x, D, γ)` holds
exactly when some point `y` extending `x` has

1. **exact receiving of the reduction of the donor in `R`**: the type of `x⌢y` in `R` is exactly
   `D↓λ_ξ`, the formal top included (a statement about `R` at `λ_ξ`); and
2. **calibration of the stable labels**: at each cell `d` with `D↓λ_ξ` the formal top there, the
   stable label of `d` at `x⌢y` is `D d` when `D d` is an ordinal (in the block
   `[λ_ξ, λ_ξ + ω)`), and exceeds `γ` when `D d` is the formal top.

The point `y` is the same in both parts.  Two points with one type in `R` can have different stable
labels: the stable offset is a supremum over the rooted covers of the tuple in `R`, not a function
of its type.  So the two parts cannot be supplied separately, by two receiving statements.

**The old cells are automatic** (`Realization.stableType_label_eq_of_mem_visibleCells`): at a cell
whose scope lies in the first points (a cell **visible through** the face of `x`), the candidate
type of every `x⌢y` with type `D↓λ_ξ` in `R` has the label of `D`, by exact consistency of the
candidate (`Realization.isConsistent_stableCandidate`).  So the content of (R4) is at the **new
cells reducing to the top**: the cells of `D` whose scope contains the new point and whose label is
at least `λ_ξ` (`Realization.stablyReceivesAt_iff_of_mem_cofaces`).

**Donors without new top cells**
(`Realization.exists_stableCandidate_eval_eq_of_hasFiniteCutReceiving`, a special case proved
conditionally on finite-cut receiving of `R`, which is (R1) of the table of Layer 3 for the model
`R`): if every cell of `D` reducing to the top at `λ_ξ` is visible
through the face of `x`, the candidate receives `D` exactly over `x`.  Finite-cut receiving at a
cutoff below `λ_ξ` above every other label of `D↓λ_ξ` gives the type `D↓λ_ξ` exactly, since the
cells where it could differ from `D↓λ_ξ` (the top cells) are old.  At a new cell reducing to the
top no cutoff below `λ_ξ` separates the formal top from a large ordinal, and finite-cut receiving
says nothing about the stable label there.

**(R4) at a model is finite-cut receiving of its candidate.**  For a fixed stably lawful `R`,
finite-cut receiving of the candidate gives (R4) at every `(x, D, γ)` with `γ < λ_{ξ+1}`
(`Realization.stablyReceivesAt_of_hasFiniteCutReceiving`: one cutoff above `γ` and above every
label of `D` other than the formal top, `StageType.capped_of_mem_receivingFamily`).  Conversely,
for a model `R`, (R4) at every occurrence of positive arity and the amalgam over the empty face at
`λ_{ξ+1}` give finite-cut receiving of the candidate
(`Realization.forall_stablyReceivesAt_iff_hasFiniteCutReceiving`).  So (R4) at `R` is an exact
reformulation of finite-cut receiving of the candidate, which is (R1) for the candidate read as a
model.

**Models with a model expansion** (`Realization.eq_stableCandidate_of_reduce_eq`,
`Realization.stablyReceivesAt_of_reduce_eq`).  If `R` is the reduction of an exactly consistent
realization `R'` at `λ_{ξ+1}` with legal types and finite-extension receiving, given forcing donors
at `ξ`, then `R'` is the candidate (normalization, `Realization.label_eq_stableLabel`), and if `R'`
has finite-cut receiving, (R4) holds at every `(x, D, γ)` of `R`.  Apart from its reformulation
as finite-cut receiving of the candidate, this is the only class of models at which (R4) is proved
here; it is derived from the expansion, so it cannot be used to construct the expansion.  The
resulting equivalence of `StableCappedReceiving` with the continuation criterion, under (R1),
forcing donors and the coface instances, is
`Expansion.stableCappedReceiving_iff_continuationCriterion`, in
`VaughtConjecture.Expansion.StableReceiving`.

**The evaluation step** (`Realization.stablyReceivesAt_of_isStableRecoveryScheme`, proved with no
hypothesis beyond modelhood of `R`).  This is the occurrence and the evaluation of (R4) in the
roadmap (Layer 3, 3.2): let `w` be an occurrence of `R` containing `x` along `f`, and let `E` be a
scheme on the points of `w` and one more that is a **stable recovery scheme** for the stable type
`T⁺` of `w`, `f`, `D` and `γ` (`StageType.IsStableRecoveryScheme`): some coface of `T⁺↓λ_ξ` (the
type of `w`) lies on `E`, and every stage type at `λ_{ξ+1}` on `E` with face `T⁺` along the first
points has, along `f` followed by the new point, a face that satisfies (R4)'s conclusion for `D`
and `γ`.  Then generalized saturation realizes `E` over `w`; the candidate type of the realized
tuple is a stage type at `λ_{ξ+1}` on `E` (stable lawfulness, `Realization.IsModel.isStablyLawful`)
with face `T⁺` (exact consistency of the candidate); and its face along `f` followed by the new
point is the candidate type of the received tuple.  The recovery is required for every stage type
on `E` with face `T⁺`, the form of the recovery statement of the roadmap (3.2: for every
restriction-compatible labelling), here applied to the stable labelling.  Since a coface of
`T⁺↓λ_ξ` lies on `E`, for `m > 0` a set of points of `T⁺` with no extreme point of `T⁺` lies, with
the new point, in a face of `E` other than its ground set
(`StageType.IsStableRecoveryScheme.exists_face_ne_univ`).

**The reduction of (R4)** (`StableCappedReceiving.of_stableRecoveryContexts`,
`Realization.stablyReceivesAt_of_acquiresCalibratedContexts`).  (R4) follows from

* `StageType.HasStableRecoverySchemes ξ C`, a **finite** statement about stage types (no
  realization): every legal stage type `T⁺` at `λ_{ξ+1}` that satisfies a predicate `C` (a
  calibration) for `f`, `D` and `γ` has a stable recovery scheme; and
* `Realization.AcquiresCalibratedContexts ξ C`, a statement about one model: over every occurrence
  `x` of its candidate of positive arity, for every `D` and `γ`, some occurrence `w` containing `x`
  has a stable type satisfying `C`.

The calibration `C` is a parameter, so the theorem holds for every choice.  For the **marker and
cap calibration** (`StageType.MarkerCapCalibration`: a cell labelled `λ_ξ + i` and a cell labelled
at least `λ_ξ` and above `γ`) the acquisition is proved for every model that is not cover-hollow
and has top-grade supremum `⊤` (`Realization.IsModel.acquiresCalibratedContexts_markerCap`: the
attained proper stable label, a stable label above `λ_ξ + K` from unbounded growth, and covering).
So (R4) follows from the single finite statement `StageType.HasStableRecoverySchemes ξ
(StageType.MarkerCapCalibration ξ)` at every `ξ < ω₁`
(`StableCappedReceiving.of_hasStableRecoverySchemes_markerCap`).  That statement is false at every
`ξ` (`Continuation.StableRecoveryCounterexample.not_hasStableRecoverySchemes_markerCap`, in
`VaughtConjecture.Continuation.StableRecoveryCounterexample`): over a root with no private point
(`f` the identity) a stable recovery scheme is the scheme of `D`, and two lifts of one five-cell
type order its twins both ways.  Its cap is already the formal top at `λ_ξ` (a label at least
`λ_ξ` reduces to `⊤`, `Label.reduce_of_le`).  What it lacks relative to the roadmap's design
(Layer 3, 3.3) and to the coupled gate form of (R1) (`StageType.HasCoupledGatedPinnedExtensions`)
is a cap of full scope and full grade `N` with stable value above `λ_ξ + ℓ > γ`, a marker offset
below `N` (in the design only), a reference cell (an anchor, `StageType.IsAnchored`) for each
block of a proper label of `D`, and the arity bound `k + 1 < m` for a root of `k` points in `T⁺`
on `m` points.  The form of (R1) without the coupling, `StageType.HasGatedPinnedExtensions`, is
refuted
(`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`).  The recovery clause covers every
stage type on the scheme with face `T⁺`, so every proper label of `D` at a new cell, also in a
block below `λ_ξ` with no cell of `T⁺`, must be determined by the rows of the scheme from the
labels of `T⁺` alone.  The graded cap calibration (`StageType.GradedCapCalibration`, in
`VaughtConjecture.Continuation.StableRecovery`) adds a cap of grade above the arity of the root,
the reference offsets and the finite parts of `D`, labelled at least `λ_ξ` plus its grade, and
reference cells of grade at most that of the cap; its acquisition is proved, and stable recovery
schemes for it are open.  The acquisition of the roadmap's calibration, in particular a cap of full
scope and full grade with a large stable value, is not proved.  The apex coatom extension property
does not enter (R4): it enters output 3 only through the coface instances at `λ_{ξ+1}`.

## References

Generalized saturation, which realizes a stable recovery scheme over an occurrence, is
[Kni26, Definition 3.2.1, clause 4(a)i].

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Finset Ordinal Label StageType

/-! ### Capped agreement and receiving families -/

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ}

/-- **Receiving gives capped agreement**: a member `Q` of the receiving family of `D` at a cutoff
`c` above every label of `D` other than the formal top and above `γ` equals `D` at every cell where
`D` is not the formal top and exceeds `γ` at every cell where `D` is the formal top.  The converse
of `StageType.mem_receivingFamily_of_capped`. -/
theorem capped_of_mem_receivingFamily {D Q : StageType.{u} α n} {c : Label.{u}} {γ : Ordinal.{u}}
    (hQ : Q ∈ receivingFamily D c) (hD : ∀ j, D.label j ≠ ⊤ → D.label j < c)
    (hγ : (γ : Label.{u}) < c) (i : Fin Q.card) (j : Fin D.card) (hij : (i : ℕ) = j) :
    (D.label j ≠ ⊤ → Q.label i = D.label j) ∧ (D.label j = ⊤ → (γ : Label.{u}) < Q.label i) := by
  have h := hQ.2 i j hij
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [min_eq_left (hD j hj).le] at h
    rcases le_or_gt c (Q.label i) with hc | hc
    · rw [min_eq_right hc] at h
      exact absurd h (hD j hj).ne'
    · rwa [min_eq_left hc.le] at h
  · rw [hj, min_eq_right le_top] at h
    exact hγ.trans_le (min_eq_right_iff.mp h)

/-- **A cutoff for capped agreement**: at a limit stage `α`, for `γ < α`, some permitted cutoff
lies above `γ` and above every label of `D` other than the formal top. -/
theorem exists_isPermittedCutoff_capped (hα : Order.IsSuccLimit α) (D : StageType.{u} α n)
    {γ : Ordinal.{u}} (hγ : γ < α) :
    ∃ c : Label.{u}, IsPermittedCutoff α c ∧ (∀ j, D.label j ≠ ⊤ → D.label j < c) ∧
      (γ : Label.{u}) < c := by
  obtain ⟨δ, hδ, hD⟩ := D.exists_lt_forall_label_lt hα
  refine ⟨((max δ (Order.succ γ) : Ordinal.{u}) : Label.{u}),
    isPermittedCutoff_coe.mpr (max_lt hδ (hα.succ_lt hγ)), fun j hj ↦ ?_, ?_⟩
  · exact (hD j hj).trans_le (by exact_mod_cast le_max_left δ (Order.succ γ))
  · exact_mod_cast (Order.lt_succ γ).trans_le (le_max_right δ (Order.succ γ))

/-- **Equal faces give equal labels at the visible cells**: two stage types on one scheme with the
same face along `f` have the same label at every cell visible through `f` (its scope lies in the
range of `f`). -/
theorem label_eq_of_mem_visibleCells {P : StageType.{u} α m} {f : Fin m ↪ Fin n}
    {Q D : StageType.{u} α n} (hS : Q.toScheme = D.toScheme) (hQ : restrictFace f Q = some P)
    (hD : restrictFace f D = some P) {i : Fin Q.card} {j : Fin D.card} (hij : (i : ℕ) = j)
    (hj : j ∈ D.toScheme.visibleCells f) : Q.label i = D.label j := by
  obtain ⟨S, ℓ, _, _, _, _⟩ := Q
  obtain ⟨S', ℓ', _, _, _, _⟩ := D
  obtain rfl : S = S' := hS
  obtain rfl : i = j := Fin.ext hij
  obtain ⟨hf, hQP⟩ := (restrictFace_eq_some_iff _ f).mp hQ
  obtain ⟨hf', hDP⟩ := (restrictFace_eq_some_iff _ f).mp hD
  obtain ⟨a, rfl⟩ : i ∈ Set.range (S.cellMap f) := by
    rw [Scheme.range_cellMap]
    exact hj
  exact label_congr (hQP.trans hDP.symm) rfl

variable {ξ : Ordinal.{u}}

/-- A **stable recovery scheme** for a stage type `T⁺` at `λ_{ξ+1}` on `m` points, an embedding
`f` of `k` points into them, a stage type `D` on `k + 1` points and an ordinal `γ`: a scheme `E` on
`m + 1` points such that

* some coface of `T⁺↓λ_ξ` lies on `E` (so generalized saturation realizes `E` over an occurrence of
  type `T⁺↓λ_ξ`); and
* **recovery**: every stage type `Q'` at `λ_{ξ+1}` on `E` whose face along the first `m` points is
  `T⁺` has, along `f` followed by the new point, a face `Q` on the scheme of `D` that equals `D` at
  every cell where `D` is not the formal top and exceeds `γ` at every cell where `D` is the formal
  top.

The recovery clause is the counterpart for (R4) of the recovery of a coupled gated extension in
(R1), where every stage type on the display with literal private face has a donor face in the
receiving family (`StageType.CoupledGatedExtension.exists_restrictFace_mem_receivingFamily`, for a
given coupled gated extension). -/
def IsStableRecoveryScheme (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
    (D : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (γ : Ordinal.{u}) (E : Scheme.{u} (m + 1)) :
    Prop :=
  (∃ q ∈ (Tp.reduce (isSuccPrelimit_blockStage ξ)).cofaces, q.toScheme = E) ∧
    ∀ Q' : StageType.{u} (blockStage (ξ + 1)) (m + 1), Q'.toScheme = E →
      restrictFace Fin.castSuccEmb Q' = some Tp →
        ∃ Q, restrictFace (extendByLast f) Q' = some Q ∧ Q.toScheme = D.toScheme ∧
          ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
            (D.label j ≠ ⊤ → Q.label i = D.label j) ∧
              (D.label j = ⊤ → (γ : Label.{u}) < Q.label i)

/-- **Every stable recovery scheme over an interior set has a second face**: if `E` is a stable
recovery scheme for `T⁺` on `m > 0` points and `S` is a set of points of `T⁺` containing no
extreme point of its ground set (no `y` with `univ \ {y}` a face of `T⁺`), then some face of `E`
other than its ground set contains `S` and the new point.  With `S` the scope of a cap of grade
`N` this gives two graded faces of grade `N` of `E` containing the cap and the new point: that
face and the ground set (informal; not compiled: that the face has at least `N` points, since it
contains the scope of the cap).  The proof is `Scheme.exists_face_ne_univ_of_not_mem` at a
coface of `T⁺↓λ_ξ` on `E`. -/
theorem IsStableRecoveryScheme.exists_face_ne_univ {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    {E : Scheme.{u} (m + 1)}
    (h : Tp.IsStableRecoveryScheme f D γ E) (hm : 0 < m) {S : Finset (Fin m)}
    (hS : ∀ y : Fin m, Finset.univ.erase y ∈ Tp.toCellScheme.faces → y ∉ S) :
    ∃ F ∈ E.toCellScheme.faces, F ≠ Finset.univ ∧ S.map Fin.castSuccEmb ⊆ F ∧ Fin.last m ∈ F := by
  obtain ⟨⟨q, ⟨hql, hqf⟩, rfl⟩, -⟩ := h
  obtain ⟨hf, hcomap⟩ := (restrictFace_eq_some_iff _ _).mp hqf
  have hT : q.toScheme.comap Fin.castSuccEmb = Tp.toScheme :=
    (congrArg StageType.toScheme hcomap).trans (reduce_toScheme _ _)
  refine Scheme.exists_face_ne_univ_of_not_mem hql.isWellFormed hf hm fun y hy ↦ hS y ?_
  rw [← hT, Scheme.mem_comap_faces]
  exact hy
variable (ξ) in
/-- **Stable recovery schemes for a calibration `C`**, a finite statement about stage types with no
realization: every legal stage type `T⁺` at `λ_{ξ+1}` satisfying `C` for an embedding `f`
(of positive length), a coface `D` of the face of `T⁺` along `f`, and an ordinal `γ < λ_{ξ+1}`,
has a stable recovery scheme.  In the roadmap's design (Layer 3, 3.1 and 3.3) `C` is the calibrated
data of (R4) and the scheme is the growth construction, shared with (R3).  For the marker and cap
calibration (`StageType.MarkerCapCalibration`, acquisition proved) it is **false** at every `ξ`
(`Continuation.StableRecoveryCounterexample.not_hasStableRecoverySchemes_markerCap`); for the
graded cap calibration (`StageType.GradedCapCalibration`, acquisition proved) it is open; its
conclusion holds at one input
(`Continuation.StableRecoveryReading.exists_isStableRecoveryScheme_gradedCap`) and at the twin
donors of the refutation above, with a context of three points
(`Continuation.StableRecoveryTwin.exists_isStableRecoveryScheme_twinDonors`), with a proper cap and
in lower blocks (`Continuation.StableRecoveryTwinFamily.exists_isStableRecoveryScheme_twinFamily`),
with a new cell labelled the formal top
(`Continuation.StableRecoveryTopCell.exists_isStableRecoveryScheme_topCell`), and with an interior
cap (`Continuation.StableRecoveryInterior.exists_isStableRecoveryScheme_interiorCap`). -/
def HasStableRecoverySchemes
    (C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop) : Prop :=
  ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
    (P : StageType.{u} (blockStage (ξ + 1)) k), Tp.IsLegal → 0 < k →
    restrictFace f Tp = some P → ∀ D ∈ P.cofaces, ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) →
      C Tp f D γ → ∃ E : Scheme.{u} (m + 1), Tp.IsStableRecoveryScheme f D γ E

variable (ξ) in
/-- The **marker and cap calibration**: a stage type `T⁺` at `λ_{ξ+1}` has a cell labelled
`λ_ξ + i` for some `i : ℕ` (a **marker**) and a cell labelled at least `λ_ξ` and above `γ` (a
**cap**).  It does not depend on `f` and `D`.  The cap is the formal top at `λ_ξ` (a label at least
`λ_ξ` reduces to `⊤`).  This is less than the calibrated data of the roadmap (Layer 3, 3.3) and of
the coupled gate form of (R1) (`StageType.HasCoupledGatedPinnedExtensions`), which also ask for a
cap of full scope and full grade `N`, a marker offset below `N` (in the design only), reference
cells for the blocks of the proper labels of `D` (anchors, `StageType.IsAnchored`), and the arity
bound `k + 1 < m`.  Stable recovery schemes for it do not exist
(`Continuation.StableRecoveryCounterexample.not_hasStableRecoverySchemes_markerCap`). -/
def MarkerCapCalibration ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m) (_ : Fin k ↪ Fin m)
    (_ : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (γ : Ordinal.{u}) : Prop :=
  (∃ (a : Fin Tp.card) (i : ℕ), Tp.label a = ((blockStage ξ + i : Ordinal.{u}) : Label.{u})) ∧
    ∃ b : Fin Tp.card, (γ : Label.{u}) < Tp.label b ∧ (blockStage ξ : Label.{u}) ≤ Tp.label b

end StageType

namespace Realization

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

/-! ### (R4) at one occurrence -/

section AtOccurrence

variable (R) (hlaw : R.IsStablyLawful)

/-- **(R4) at one occurrence**: over the occurrence `x` of the stable candidate, for the stage type
`D` on one more point and the ordinal `γ`, some point extends `x` to a tuple whose candidate type
is on the scheme of `D`, equals `D` at every cell where `D` is not the formal top, and exceeds `γ`
at every cell where `D` is the formal top. -/
def StablyReceivesAt (x : (R.stableCandidate hlaw).Occurrence)
    (D : StageType.{u} (blockStage (ξ + 1)) (x.arity + 1)) (γ : Ordinal.{u}) : Prop :=
  ∃ u : Fin (x.arity + 1) ↪ M, Fin.castSuccEmb.trans u = x.tuple ∧
    ∃ Q, (R.stableCandidate hlaw).eval u = some Q ∧ Q.toScheme = D.toScheme ∧
      ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
        (D.label j ≠ ⊤ → Q.label i = D.label j) ∧ (D.label j = ⊤ → (γ : Label.{u}) < Q.label i)

end AtOccurrence

variable {hlaw : R.IsStablyLawful} {x : (R.stableCandidate hlaw).Occurrence}
  {D : StageType.{u} (blockStage (ξ + 1)) (x.arity + 1)} {γ γ' : Ordinal.{u}}

/-- Every ordinal below `λ_{ξ+1}` is at most `λ_ξ + K` for some `K : ℕ`. -/
theorem exists_le_blockStage_add_natCast (hγ : γ < blockStage (ξ + 1)) :
    ∃ K : ℕ, γ ≤ blockStage ξ + K := by
  rcases lt_or_ge γ (blockStage ξ) with hlt | hle
  · exact ⟨0, by simpa using hlt.le⟩
  · rw [blockStage_add_one] at hγ
    obtain ⟨K, hK⟩ := lt_omega0.mp ((Ordinal.sub_lt_of_le hle).mpr hγ)
    exact ⟨K, by rw [← hK, Ordinal.add_sub_cancel_of_le hle]⟩

/-- **Larger `γ` is stronger.** -/
theorem StablyReceivesAt.mono (h : R.StablyReceivesAt hlaw x D γ) (hγ : γ' ≤ γ) :
    R.StablyReceivesAt hlaw x D γ' := by
  obtain ⟨u, hu, Q, hQ, hS, hl⟩ := h
  exact ⟨u, hu, Q, hQ, hS, fun i j hij ↦ ⟨(hl i j hij).1, fun hj ↦
    (by exact_mod_cast hγ : (γ' : Label.{u}) ≤ γ).trans_lt ((hl i j hij).2 hj)⟩⟩

/-- **Only `γ = λ_ξ + K` matters**: (R4) at every `γ < λ_{ξ+1}` is (R4) at every `λ_ξ + K`,
`K : ℕ`. -/
theorem forall_lt_stablyReceivesAt_iff :
    (∀ γ < blockStage (ξ + 1), R.StablyReceivesAt hlaw x D γ) ↔
      ∀ K : ℕ, R.StablyReceivesAt hlaw x D (blockStage ξ + K) := by
  refine ⟨fun h K ↦ h _ ?_, fun h γ hγ ↦ ?_⟩
  · rw [blockStage_add_one]
    exact add_lt_add_right (natCast_lt_omega0 K) _
  · obtain ⟨K, hK⟩ := exists_le_blockStage_add_natCast hγ
    exact (h K).mono hK

/-- **The two parts of (R4) at one occurrence**, for `λ_ξ ≤ γ`: (R4) at `(x, D, γ)` holds exactly
when some point `y` extending `x` has type `D↓λ_ξ` in `R` (exact receiving of the reduction of the
donor, the formal top included) and, at each cell where `D↓λ_ξ` is the formal top, a stable label
equal to the label of `D` when that label is an ordinal and above `γ` when it is the formal top
(calibration).  The point is the same in both parts. -/
theorem stablyReceivesAt_iff (hγ : blockStage ξ ≤ γ) :
    R.StablyReceivesAt hlaw x D γ ↔
      ∃ u : Fin (x.arity + 1) ↪ M, Fin.castSuccEmb.trans u = x.tuple ∧
        R.eval u = some (D.reduce (isSuccPrelimit_blockStage ξ)) ∧
        ∀ d : Fin D.card, (D.reduce (isSuccPrelimit_blockStage ξ)).label d = ⊤ →
          (D.label d ≠ ⊤ → R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u
              (D.reduce (isSuccPrelimit_blockStage ξ)) d = D.label d) ∧
          (D.label d = ⊤ → (γ : Label.{u}) < R.stableLabel (blockStage (ξ + 1))
              (isSuccPrelimit_blockStage ξ) u (D.reduce (isSuccPrelimit_blockStage ξ)) d) := by
  constructor
  · rintro ⟨u, hu, Q, hQ, hS, hl⟩
    obtain ⟨t, ht, rfl⟩ := exists_eq_stableType_of_stableCandidate_eval hQ
    obtain rfl : t = D.reduce (isSuccPrelimit_blockStage ξ) := by
      refine StageType.ext hS fun i j hij ↦ ?_
      refine (reduce_stableSection (R := R) (u := u) i).symm.trans ?_
      -- `(D.reduce _).label j` is `Label.reduce (blockStage ξ) (D.label j)` by definition
      -- (`StageType.reduce_label`, which `rw` does not match here)
      change _ = Label.reduce (blockStage ξ) (D.label j)
      by_cases hj : D.label j = ⊤
      · have hle : ((blockStage ξ : Ordinal.{u}) : Label.{u}) ≤ R.stableSection u t i :=
          le_trans (by exact_mod_cast hγ) ((hl i j hij).2 hj).le
        exact (Label.reduce_of_le hle).trans
          ((congrArg (Label.reduce (blockStage ξ)) hj).trans Label.reduce_top).symm
      · exact congrArg _ ((hl i j hij).1 hj)
    refine ⟨u, hu, ht, fun d hd ↦ ?_⟩
    have e : R.stableSection u (D.reduce (isSuccPrelimit_blockStage ξ)) d =
        R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u
          (D.reduce (isSuccPrelimit_blockStage ξ)) d := stableSection_of_eq_top hd
    exact ⟨fun h1 ↦ e.symm.trans ((hl d d rfl).1 h1), fun h1 ↦ ((hl d d rfl).2 h1).trans_eq e⟩
  · rintro ⟨u, hu, ht, hcal⟩
    refine ⟨u, hu, _, stableCandidate_eval_of_eval ht, rfl, fun i j hij ↦ ?_⟩
    obtain rfl : i = j := Fin.ext hij
    by_cases hd : (D.reduce (isSuccPrelimit_blockStage ξ)).label i = ⊤
    · have e : R.stableSection u (D.reduce (isSuccPrelimit_blockStage ξ)) i =
          R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u
            (D.reduce (isSuccPrelimit_blockStage ξ)) i := stableSection_of_eq_top hd
      exact ⟨fun h1 ↦ e.trans ((hcal i hd).1 h1), fun h1 ↦ ((hcal i hd).2 h1).trans_eq e.symm⟩
    · have e : R.stableSection u (D.reduce (isSuccPrelimit_blockStage ξ)) i =
          (D.reduce (isSuccPrelimit_blockStage ξ)).label i := stableSection_of_ne_top hd
      have hlt : D.label i < (blockStage ξ : Label.{u}) := by
        by_contra hge
        exact hd (Label.reduce_of_le (not_lt.mp hge))
      exact ⟨fun _ ↦ e.trans (Label.reduce_of_lt hlt),
        fun hi ↦ absurd ((congrArg (Label.reduce (blockStage ξ)) hi).trans Label.reduce_top) hd⟩

/-- **The reduction of a coface is a coface**: for a coface `D` of the type of an occurrence `x`
of the candidate, `D↓λ_ξ` is a coface of the type in `R` of the tuple of `x`. -/
theorem reduce_mem_cofaces {t : StageType.{u} (blockStage ξ) x.arity}
    (ht : R.eval x.tuple = some t) (hD : D ∈ x.type.cofaces) :
    D.reduce (isSuccPrelimit_blockStage ξ) ∈ t.cofaces := by
  refine ⟨hD.1.reduce _, ?_⟩
  have hx := x.eval_tuple
  rw [stableCandidate_eval_of_eval ht, Option.some_inj] at hx
  rw [restrictFace_reduce, hD.2, Option.map_some, ← hx, reduce_stableType]

/-- **The old cells are automatic**: if `x⌢y` has type `D↓λ_ξ` in `R`, the candidate type of
`x⌢y` has the label of `D` at every cell visible through the face of `x`, by exact consistency of
the candidate. -/
theorem stableType_label_eq_of_mem_visibleCells (hR : R.IsConsistent) (hc : R.IsCovering)
    (hD : D ∈ x.type.cofaces) {u : Fin (x.arity + 1) ↪ M} (hu : Fin.castSuccEmb.trans u = x.tuple)
    (ht : R.eval u = some (D.reduce (isSuccPrelimit_blockStage ξ))) {d : Fin D.card}
    (hd : d ∈ D.toScheme.visibleCells Fin.castSuccEmb) :
    (R.stableType hlaw u _ ht).label d = D.label d := by
  have hface : restrictFace Fin.castSuccEmb (R.stableType hlaw u _ ht) = some x.type := by
    rw [← isConsistent_stableCandidate hR hc u _ Fin.castSuccEmb (stableCandidate_eval_of_eval ht),
      hu, x.eval_tuple]
  exact label_eq_of_mem_visibleCells (Q := R.stableType hlaw u _ ht) (D := D) rfl hface hD.2 rfl hd

/-- **(R4) at one occurrence is calibration at the new cells reducing to the top**: for a coface
`D`, in an exactly consistent covering `R` and for `λ_ξ ≤ γ`, (R4) at `(x, D, γ)` holds exactly
when some point `y` extending `x` has type `D↓λ_ξ` in `R` and the calibrated stable labels at the
cells reducing to the top that are not visible through the face of `x`. -/
theorem stablyReceivesAt_iff_of_mem_cofaces (hR : R.IsConsistent) (hc : R.IsCovering)
    (hD : D ∈ x.type.cofaces) (hγ : blockStage ξ ≤ γ) :
    R.StablyReceivesAt hlaw x D γ ↔
      ∃ u : Fin (x.arity + 1) ↪ M, Fin.castSuccEmb.trans u = x.tuple ∧
        R.eval u = some (D.reduce (isSuccPrelimit_blockStage ξ)) ∧
        ∀ d : Fin D.card, d ∉ D.toScheme.visibleCells Fin.castSuccEmb →
          (D.reduce (isSuccPrelimit_blockStage ξ)).label d = ⊤ →
          (D.label d ≠ ⊤ → R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u
              (D.reduce (isSuccPrelimit_blockStage ξ)) d = D.label d) ∧
          (D.label d = ⊤ → (γ : Label.{u}) < R.stableLabel (blockStage (ξ + 1))
              (isSuccPrelimit_blockStage ξ) u (D.reduce (isSuccPrelimit_blockStage ξ)) d) := by
  rw [stablyReceivesAt_iff hγ]
  refine ⟨fun ⟨u, hu, ht, h⟩ ↦ ⟨u, hu, ht, fun d _ hd ↦ h d hd⟩,
    fun ⟨u, hu, ht, h⟩ ↦ ⟨u, hu, ht, fun d hd ↦ ?_⟩⟩
  by_cases hv : d ∈ D.toScheme.visibleCells Fin.castSuccEmb
  · have hl := stableType_label_eq_of_mem_visibleCells (hlaw := hlaw) hR hc hD hu ht hv
    have e : R.stableSection u (D.reduce (isSuccPrelimit_blockStage ξ)) d =
        R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u
          (D.reduce (isSuccPrelimit_blockStage ξ)) d := stableSection_of_eq_top hd
    have key := e.symm.trans hl
    exact ⟨fun _ ↦ key, fun h1 ↦ (lt_of_lt_of_eq (WithBot.coe_lt_coe.mpr
      (WithTop.coe_lt_top γ)) h1.symm).trans_eq key.symm⟩
  · exact h d hv hd

/-! ### Where non-hollowness and unbounded growth are used -/

/-- **(R4) fails at a cover-hollow realization for every donor with a label in the new block**: if
`R` is cover-hollow, the candidate types have no label in `[λ_ξ, λ_ξ + ω)`, so (R4) fails at
`(x, D, γ)` for every `D` with a label `λ_ξ + i` and every `γ`.  Cover-hollow models are excluded
by the hypotheses of `StableCappedReceiving`, so this refutes nothing. -/
theorem not_stablyReceivesAt_of_isCoverHollow (hh : R.IsCoverHollow) {j : Fin D.card} {i : ℕ}
    (hj : D.label j = ((blockStage ξ + i : Ordinal.{u}) : Label.{u})) (γ : Ordinal.{u}) :
    ¬ R.StablyReceivesAt hlaw x D γ := by
  rintro ⟨u, -, Q, hQ, hS, hl⟩
  obtain ⟨t, ht, rfl⟩ := exists_eq_stableType_of_stableCandidate_eval hQ
  have hne : D.label j ≠ ⊤ := by
    rw [hj]
    exact (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)).ne
  set k : Fin (R.stableType hlaw u t ht).card := ⟨j, j.2.trans_eq (congrArg Scheme.card hS).symm⟩
  have h : R.stableSection u t k = ((blockStage ξ + i : Ordinal.{u}) : Label.{u}) :=
    ((hl k j rfl).1 hne).trans hj
  rw [congrFun (stableSection_eq_label_of_isCoverHollow hh ht) k] at h
  rcases t.atStage k with hlt | htop
  · rw [h] at hlt
    exact (Label.coe_le_coe_add (blockStage ξ) i).not_gt hlt
  · rw [h] at htop
    exact (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)).ne htop

/-- **(R4) fails at bounded stable labels for every donor with a top cell**: if every stable label
of `R` at a cell labelled the formal top is at most `λ_ξ + K`, every label of the candidate is at
most `λ_ξ + K`, so (R4) fails at `(x, D, λ_ξ + K)` for every `D` with a cell labelled the formal
top.  Under top-grade supremum `⊤` the stable labels are unbounded
(`Realization.not_forall_stableLabel_le_of_topGradeSup_eq_top`), so `hK` is excluded by the
hypotheses of `StableCappedReceiving`, and this refutes nothing. -/
theorem not_stablyReceivesAt_of_stableLabel_le {K : ℕ}
    (hK : ∀ ⦃n : ℕ⦄ (u : Fin n ↪ M) (t : StageType.{u} (blockStage ξ) n), R.eval u = some t →
      ∀ d, t.label d = ⊤ → R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u t d ≤
        ((blockStage ξ + K : Ordinal.{u}) : Label.{u}))
    {j : Fin D.card} (hj : D.label j = ⊤) : ¬ R.StablyReceivesAt hlaw x D (blockStage ξ + K) := by
  rintro ⟨u, -, Q, hQ, hS, hl⟩
  obtain ⟨t, ht, rfl⟩ := exists_eq_stableType_of_stableCandidate_eval hQ
  set k : Fin (R.stableType hlaw u t ht).card := ⟨j, j.2.trans_eq (congrArg Scheme.card hS).symm⟩
  have h : ((blockStage ξ + K : Ordinal.{u}) : Label.{u}) < R.stableSection u t k :=
    (hl k j rfl).2 hj
  refine h.not_ge ?_
  by_cases hd : t.label k = ⊤
  · rw [stableSection_of_eq_top hd]
    exact hK u t ht k hd
  · rw [stableSection_of_ne_top hd]
    exact ((t.atStage k).resolve_right hd).le.trans (Label.coe_le_coe_add _ K)

/-- **Unbounded growth excludes bounded stable labels**: for a stably lawful `R` with top-grade
supremum `⊤`, the stable labels at the cells labelled the formal top are not all at most
`λ_ξ + K`, since some label of the candidate exceeds `λ_ξ + K`
(`Realization.exists_lt_stableCandidate_label`).  So the hypothesis of
`Realization.not_stablyReceivesAt_of_stableLabel_le` is excluded by those of
`StableCappedReceiving`. -/
theorem not_forall_stableLabel_le_of_topGradeSup_eq_top (hgrow : R.topGradeSup = ⊤)
    (hlaw : R.IsStablyLawful) (K : ℕ) :
    ¬ ∀ ⦃n : ℕ⦄ (u : Fin n ↪ M) (t : StageType.{u} (blockStage ξ) n), R.eval u = some t →
      ∀ d, t.label d = ⊤ → R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u t d ≤
        ((blockStage ξ + K : Ordinal.{u}) : Label.{u}) := by
  intro hK
  obtain ⟨⟨n, u, T, hT⟩, a, ha⟩ := exists_lt_stableCandidate_label hgrow hlaw K
  obtain ⟨t, ht, rfl⟩ := exists_eq_stableType_of_stableCandidate_eval hT
  -- the label of the stable type at `a` is the stable section there
  change ((blockStage ξ + K : Ordinal.{u}) : Label.{u}) < R.stableSection u t a at ha
  refine ha.not_ge ?_
  by_cases hd : t.label a = ⊤
  · rw [stableSection_of_eq_top hd]
    exact hK u t ht a hd
  · rw [stableSection_of_ne_top hd]
    exact ((t.atStage a).resolve_right hd).le.trans (Label.coe_le_coe_add _ K)

/-! ### Donors without new top cells -/

/-- **Exact receiving of a donor without new top cells**, conditional on finite-cut receiving of
`R` ((R1) for `R`): in an exactly consistent covering `R` with finite-cut receiving, if every cell
of the coface `D` reducing to the top at `λ_ξ` is visible through the face of `x`, some point
extends `x` to a tuple whose candidate type is `D`. -/
theorem exists_stableCandidate_eval_eq_of_hasFiniteCutReceiving (hR : R.IsConsistent)
    (hc : R.IsCovering) (hrec : R.HasFiniteCutReceiving) (hD : D ∈ x.type.cofaces)
    (hnew : ∀ d : Fin D.card, (D.reduce (isSuccPrelimit_blockStage ξ)).label d = ⊤ →
      d ∈ D.toScheme.visibleCells Fin.castSuccEmb) :
    ∃ u : Fin (x.arity + 1) ↪ M, Fin.castSuccEmb.trans u = x.tuple ∧
      (R.stableCandidate hlaw).eval u = some D := by
  obtain ⟨t, ht, -⟩ := exists_eq_stableType_of_stableCandidate_eval x.eval_tuple
  have hd := reduce_mem_cofaces ht hD
  obtain ⟨c, hcut, hDc, hγc⟩ := exists_isPermittedCutoff_capped (isSuccLimit_blockStage ξ)
    (D.reduce (isSuccPrelimit_blockStage ξ)) (isSuccLimit_blockStage ξ).bot_lt
  obtain ⟨u, hu, q, hq, hqe⟩ := hrec ⟨x.arity, x.tuple, t, ht⟩ _ hd c hcut
  have hqt : restrictFace Fin.castSuccEmb q = some t := by
    rw [← hR u q _ hqe, hu]
    exact ht
  obtain rfl : q = D.reduce (isSuccPrelimit_blockStage ξ) := by
    refine StageType.ext hq.1 fun i j hij ↦ ?_
    by_cases hj : (D.reduce (isSuccPrelimit_blockStage ξ)).label j = ⊤
    · exact label_eq_of_mem_visibleCells hq.1 hqt hd.2 hij (hnew j hj)
    · exact (capped_of_mem_receivingFamily hq hDc hγc i j hij).1 hj
  refine ⟨u, hu, (stableCandidate_eval_of_eval hqe).trans
    (congrArg some (StageType.ext rfl fun i j hij ↦ ?_))⟩
  obtain rfl : i = j := Fin.ext hij
  by_cases hj : (D.reduce (isSuccPrelimit_blockStage ξ)).label i = ⊤
  · exact stableType_label_eq_of_mem_visibleCells hR hc hD hu hqe (hnew i hj)
  · have e : R.stableSection u (D.reduce (isSuccPrelimit_blockStage ξ)) i =
        (D.reduce (isSuccPrelimit_blockStage ξ)).label i := stableSection_of_ne_top hj
    have hlt' : D.label i < (blockStage ξ : Label.{u}) := by
      by_contra hge
      exact hj (Label.reduce_of_le (not_lt.mp hge))
    exact e.trans (Label.reduce_of_lt hlt')

/-! ### (R4) at a model as finite-cut receiving of its candidate -/

/-- **Finite-cut receiving of the candidate gives (R4)** at every occurrence, every coface and
every `γ < λ_{ξ+1}`: one cutoff above `γ` and above every label of `D` other than the formal top. -/
theorem stablyReceivesAt_of_hasFiniteCutReceiving
    (hr : (R.stableCandidate hlaw).HasFiniteCutReceiving) (hD : D ∈ x.type.cofaces)
    (hγ : γ < blockStage (ξ + 1)) : R.StablyReceivesAt hlaw x D γ := by
  obtain ⟨c, hc, hDc, hγc⟩ := exists_isPermittedCutoff_capped (isSuccLimit_blockStage (ξ + 1)) D hγ
  obtain ⟨u, hu, Q, hQ, hQe⟩ := hr x D hD c hc
  exact ⟨u, hu, Q, hQe, hQ.1, capped_of_mem_receivingFamily hQ hDc hγc⟩

/-- **(R4) at a model is finite-cut receiving of its candidate**: for a model `R`, given the
amalgam over the empty face at `λ_{ξ+1}`, (R4) at every occurrence of the candidate of positive
arity, every coface and every `γ < λ_{ξ+1}` is equivalent to finite-cut receiving of the
candidate. -/
theorem forall_stablyReceivesAt_iff_hasFiniteCutReceiving (hR : R.IsModel)
    (hamal : ∀ ⦃n : ℕ⦄ (P : StageType.{u} (blockStage (ξ + 1)) n)
      (d : StageType.{u} (blockStage (ξ + 1)) 1), P.IsLegal → d.IsLegal →
        ∃ Q ∈ P.cofaces, restrictFace (Fin.natAddEmb n) Q = some d) :
    (∀ x : (R.stableCandidate hR.isStablyLawful).Occurrence, 0 < x.arity →
      ∀ D ∈ x.type.cofaces, ∀ γ < blockStage (ξ + 1),
        R.StablyReceivesAt hR.isStablyLawful x D γ) ↔
      (R.stableCandidate hR.isStablyLawful).HasFiniteCutReceiving := by
  refine ⟨fun h ↦ hasFiniteCutReceiving_of_pos hR.nonempty
    (hasLegalTypes_stableCandidate hR.hasLegalTypes)
    (isConsistent_stableCandidate hR.isConsistent hR.isCovering)
    (isCovering_stableCandidate hR.isCovering) hamal fun x hx D hD c hc ↦ ?_,
    fun hr x _ D hD γ hγ ↦ stablyReceivesAt_of_hasFiniteCutReceiving hr hD hγ⟩
  induction c using Label.recBotCoeTop with
  | bot => exact absurd hc not_isPermittedCutoff_bot
  | top => exact absurd hc not_isPermittedCutoff_top
  | coe γ =>
    obtain ⟨u, hu, Q, hQ, hS, hl⟩ := h x hx D hD γ (isPermittedCutoff_coe.mp hc)
    exact ⟨u, hu, Q, mem_receivingFamily_of_capped hS hl, hQ⟩

/-! ### Models with a model expansion -/

/-- **A model expansion is the candidate**, conditional on forcing donors at `ξ` (compiled in this
repository (theorem named) at every block index, `forcingDonors_blockStage`) and on finite-extension
receiving of the expansion (from (R1), still to be proved): an exactly consistent realization `R'`
at `λ_{ξ+1}` with legal types and reduction `R` is the stable candidate of `R` (normalization,
`Realization.label_eq_stableLabel`). -/
theorem eq_stableCandidate_of_reduce_eq (hF : ForcingDonors.{u} ξ)
    {R' : Realization.{u, v} (blockStage (ξ + 1)) M} (hR' : R'.IsConsistent)
    (hl' : R'.HasLegalTypes) (hrec' : R'.HasFiniteExtensionReceiving)
    (h : R'.reduce (isSuccPrelimit_blockStage ξ) = R) : R' = R.stableCandidate hlaw := by
  subst h
  refine Realization.ext fun u ↦ ?_
  cases hT : R'.eval u with
  | none =>
    refine (stableCandidate_eval_eq_none_iff.mpr ?_).symm
    rw [reduce_eval, hT, Option.map_none]
  | some T =>
    have hTu : (R'.reduce (isSuccPrelimit_blockStage ξ)).eval u =
        some (T.reduce (isSuccPrelimit_blockStage ξ)) := by
      rw [reduce_eval, hT, Option.map_some]
    rw [stableCandidate_eval_of_eval hTu]
    have heq : (R'.reduce (isSuccPrelimit_blockStage ξ)).stableSection u
        (T.reduce (isSuccPrelimit_blockStage ξ)) = T.label := funext fun d ↦ by
      by_cases hd : (T.reduce (isSuccPrelimit_blockStage ξ)).label d = ⊤
      · rw [stableSection_of_eq_top hd]
        exact (label_eq_stableLabel hR' hl' hrec' hF (covers_of_eval u hT) d hd).symm
      · rw [stableSection_of_ne_top hd]
        have hlt : Label.reduce (blockStage ξ) (T.label d) < blockStage ξ :=
          ((T.reduce _).atStage d).resolve_right hd
        exact Label.reduce_of_lt (Label.reduce_lt_iff.mp hlt)
    refine congrArg some (StageType.ext rfl fun i j hij ↦ ?_)
    obtain rfl : i = j := Fin.ext hij
    exact (congrFun heq i).symm

/-- **(R4) at a model with a model expansion**, conditional on forcing donors at `ξ` (compiled in
this repository (theorem named) at every block index, `forcingDonors_blockStage`): if `R` is the
reduction of an exactly consistent realization `R'` at `λ_{ξ+1}` with legal types and finite-cut
receiving, then (R4) holds at every occurrence of the candidate of `R`, every coface and every
`γ < λ_{ξ+1}`.  Non-hollowness and unbounded growth are not used.  This is derived from the
expansion `R'` and cannot be used to construct it. -/
theorem stablyReceivesAt_of_reduce_eq (hF : ForcingDonors.{u} ξ)
    {R' : Realization.{u, v} (blockStage (ξ + 1)) M} (hR' : R'.IsConsistent)
    (hl' : R'.HasLegalTypes) (hrec' : R'.HasFiniteCutReceiving)
    (h : R'.reduce (isSuccPrelimit_blockStage ξ) = R) (hD : D ∈ x.type.cofaces)
    (hγ : γ < blockStage (ξ + 1)) : R.StablyReceivesAt hlaw x D γ := by
  have heq := eq_stableCandidate_of_reduce_eq (hlaw := hlaw) hF hR' hl'
    (HasFiniteCutReceiving.hasFiniteExtensionReceiving hrec' hR'
      (isSuccPrelimit_blockStage (ξ + 1))) h
  exact stablyReceivesAt_of_hasFiniteCutReceiving (heq ▸ hrec') hD hγ

/-! ### The evaluation step -/

/-- **The evaluation step of (R4)**: for a model `R`, if an occurrence `w` of `R` contains the
tuple of `x` along `f` and `E` is a stable recovery scheme for the stable type of `w`, `f`, `D` and
`γ`, then (R4) holds at `(x, D, γ)`.  Generalized saturation realizes `E` over `w`; the candidate
type of the realized tuple has face the stable type of `w`, and its face along `f` followed by the
new point is the candidate type of the received tuple. -/
theorem stablyReceivesAt_of_isStableRecoveryScheme (hR : R.IsModel) (w : R.Occurrence)
    {f : Fin x.arity ↪ Fin w.arity} (hf : f.trans w.tuple = x.tuple) {E : Scheme.{u} (w.arity + 1)}
    (hE : (R.stableType hlaw w.tuple w.type w.eval_tuple).IsStableRecoveryScheme f D γ E) :
    R.StablyReceivesAt hlaw x D γ := by
  obtain ⟨⟨q, hq, hqE⟩, hrec⟩ := hE
  rw [reduce_stableType] at hq
  obtain ⟨v, hv, q', hq'E, hvq⟩ := hR.saturation w E ⟨q, hq, hqE⟩
  have hcons := isConsistent_stableCandidate (hlaw := hlaw) hR.isConsistent hR.isCovering
  have hQ'v := stableCandidate_eval_of_eval (hlaw := hlaw) hvq
  have hface : restrictFace Fin.castSuccEmb (R.stableType hlaw v q' hvq) =
      some (R.stableType hlaw w.tuple w.type w.eval_tuple) := by
    rw [← hcons v _ Fin.castSuccEmb hQ'v, hv]
    exact stableCandidate_eval_of_eval w.eval_tuple
  obtain ⟨Q, hQ, hS, hl⟩ := hrec (R.stableType hlaw v q' hvq) hq'E hface
  refine ⟨(extendByLast f).trans v, ?_, Q, ?_, hS, hl⟩
  · rw [← hf, ← hv, ← Function.Embedding.trans_assoc, castSuccEmb_trans_extendByLast,
      Function.Embedding.trans_assoc]
  · rw [hcons v _ _ hQ'v, hQ]

/-! ### The reduction of (R4) to acquisition and a finite construction -/

variable (ξ) in
/-- **Acquisition of calibrated contexts** for a calibration `C`, a statement about one model,
open: over every occurrence `x` of the candidate of positive arity, for every coface `D` of its
type and every `γ < λ_{ξ+1}`, some occurrence `w` of `R` contains the tuple of `x` along some `f`
and its stable type satisfies `C` for `f`, `D` and `γ`. -/
def AcquiresCalibratedContexts
    (C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop)
    (R : Realization.{u, v} (blockStage ξ) M) (hlaw : R.IsStablyLawful) : Prop :=
  ∀ x : (R.stableCandidate hlaw).Occurrence, 0 < x.arity → ∀ D ∈ x.type.cofaces,
    ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) →
      ∃ (w : R.Occurrence) (f : Fin x.arity ↪ Fin w.arity), f.trans w.tuple = x.tuple ∧
        C (R.stableType hlaw w.tuple w.type w.eval_tuple) f D γ

/-- **(R4) at a model from acquisition and stable recovery schemes**: for a model `R` and a
calibration `C`, acquisition of calibrated contexts in `R` and stable recovery schemes for `C`
give (R4) at every occurrence of the candidate of positive arity, every coface and every
`γ < λ_{ξ+1}`. -/
theorem stablyReceivesAt_of_acquiresCalibratedContexts {C : ∀ ⦃m k : ℕ⦄,
      StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
        StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop}
    (hR : R.IsModel) (hS : StageType.HasStableRecoverySchemes ξ C)
    (hA : AcquiresCalibratedContexts ξ C R hR.isStablyLawful)
    (x : (R.stableCandidate hR.isStablyLawful).Occurrence) (hx : 0 < x.arity)
    (D : StageType.{u} (blockStage (ξ + 1)) (x.arity + 1)) (hD : D ∈ x.type.cofaces)
    (γ : Ordinal.{u}) (hγ : γ < blockStage (ξ + 1)) :
    R.StablyReceivesAt hR.isStablyLawful x D γ := by
  obtain ⟨w, f, hf, hC⟩ := hA x hx D hD γ hγ
  have hface : restrictFace f (R.stableType hR.isStablyLawful w.tuple w.type w.eval_tuple) =
      some x.type := by
    rw [← isConsistent_stableCandidate hR.isConsistent hR.isCovering w.tuple _ f
      (stableCandidate_eval_of_eval w.eval_tuple), hf]
    exact x.eval_tuple
  obtain ⟨E, hE⟩ := hS _ f x.type (hR.hasLegalTypes w.tuple w.type w.eval_tuple) hx hface D hD γ
    hγ hC
  exact stablyReceivesAt_of_isStableRecoveryScheme hR w hf hE

/-- **Acquisition of the marker and cap calibration**: a model `R` at `λ_ξ` that is not
cover-hollow and has top-grade supremum `⊤` acquires calibrated contexts for the marker and cap
calibration.  Over an occurrence `x` of the candidate and for `γ ≤ λ_ξ + K`, non-hollowness gives
an occurrence of the candidate with a label `λ_ξ + i`
(`Realization.exists_stableCandidate_label_eq_coe_add`), unbounded growth one with a label above
`λ_ξ + K` (`Realization.exists_lt_stableCandidate_label`), covering one occurrence `w` of `R`
containing the three tuples, and exact consistency of the candidate carries both labels to the
stable type of `w`. -/
theorem IsModel.acquiresCalibratedContexts_markerCap (hR : R.IsModel) (hnh : ¬ R.IsCoverHollow)
    (hgrow : R.topGradeSup = ⊤) :
    AcquiresCalibratedContexts ξ (StageType.MarkerCapCalibration ξ) R hR.isStablyLawful := by
  classical
  intro x _ D _ γ hγ
  obtain ⟨K, hK⟩ := exists_le_blockStage_add_natCast hγ
  obtain ⟨z₀, a, i, ha⟩ := exists_stableCandidate_label_eq_coe_add hnh hR.isStablyLawful
  obtain ⟨z₁, b, hb⟩ := exists_lt_stableCandidate_label hgrow hR.isStablyLawful K
  obtain ⟨w, hw⟩ := hR.isCovering.exists_subset_support
    (univ.map x.tuple ∪ univ.map z₀.tuple ∪ univ.map z₁.tuple)
  obtain ⟨f, hf⟩ := w.exists_trans_eq (subset_union_left.trans (subset_union_left.trans hw))
  obtain ⟨f₀, hf₀⟩ := w.exists_trans_eq (subset_union_right.trans (subset_union_left.trans hw))
  obtain ⟨f₁, hf₁⟩ := w.exists_trans_eq (subset_union_right.trans hw)
  have hcons := isConsistent_stableCandidate (hlaw := hR.isStablyLawful) hR.isConsistent
    hR.isCovering
  let W : (R.stableCandidate hR.isStablyLawful).Occurrence :=
    ⟨w.arity, w.tuple, _, stableCandidate_eval_of_eval w.eval_tuple⟩
  obtain ⟨a', ha'⟩ := Occurrence.exists_label_eq_of_trans_eq hcons (y := W) hf₀ a
  obtain ⟨b', hb'⟩ := Occurrence.exists_label_eq_of_trans_eq hcons (y := W) hf₁ b
  refine ⟨w, f, hf, ⟨a', i, ha'.trans ha⟩, b', ?_, ?_⟩
  · exact lt_of_le_of_lt (by exact_mod_cast hK) (hb.trans_eq hb'.symm)
  · exact (Label.coe_le_coe_add _ K).trans (hb.trans_eq hb'.symm).le

end Realization

/-! ### (R4) as the conjunction of its occurrences -/

/-- **(R4) is (R4) at every occurrence**: `StableCappedReceiving` is `Realization.StablyReceivesAt`
at every occurrence of positive arity of the candidate of every model at `λ_ξ`, `ξ < ω₁`, that is
not cover-hollow and has top-grade supremum `⊤`, every coface and every `γ < λ_{ξ+1}`. -/
theorem stableCappedReceiving_iff_forall_stablyReceivesAt :
    StableCappedReceiving.{w} ↔
      ∀ ⦃ξ : Ordinal.{0}⦄ ⦃M : Type w⦄ (R : Realization.{0, w} (blockStage ξ) M),
        ξ < ω₁ → ∀ hR : R.IsModel, ¬ R.IsCoverHollow → R.topGradeSup = ⊤ →
          ∀ x : (R.stableCandidate hR.isStablyLawful).Occurrence, 0 < x.arity →
            ∀ D ∈ x.type.cofaces, ∀ γ : Ordinal.{0}, γ < blockStage (ξ + 1) →
              R.StablyReceivesAt hR.isStablyLawful x D γ :=
  ⟨fun h ↦ h.receive, fun h ↦ ⟨h⟩⟩

/-- **Stable recovery contexts** on the carriers in the universe `w`, open: for every `ξ < ω₁`
there is a calibration `C` with stable recovery schemes at `ξ` that every model at `λ_ξ` which is
not cover-hollow and has top-grade supremum `⊤` acquires. -/
structure StableRecoveryContexts : Prop where
  /-- The calibration at `ξ`, with its stable recovery schemes and its acquisition. -/
  exists_calibration ⦃ξ : Ordinal.{0}⦄ : ξ < ω₁ →
    ∃ C : ∀ ⦃m k : ℕ⦄, StageType.{0} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
        StageType.{0} (blockStage (ξ + 1)) (k + 1) → Ordinal.{0} → Prop,
      StageType.HasStableRecoverySchemes ξ C ∧
        ∀ ⦃M : Type w⦄ (R : Realization.{0, w} (blockStage ξ) M) (hR : R.IsModel),
          ¬ R.IsCoverHollow → R.topGradeSup = ⊤ →
            Realization.AcquiresCalibratedContexts ξ C R hR.isStablyLawful

/-- **(R4) from stable recovery contexts**: acquisition of calibrated contexts and stable recovery
schemes, for one calibration at each `ξ < ω₁`, give (R4).  The evaluation step is
`Realization.stablyReceivesAt_of_isStableRecoveryScheme`. -/
theorem StableCappedReceiving.of_stableRecoveryContexts (h : StableRecoveryContexts.{w}) :
    StableCappedReceiving.{w} :=
  stableCappedReceiving_iff_forall_stablyReceivesAt.mpr fun _ _ R hξ hR hnh hgrow x hx D hD γ hγ ↦
    have ⟨_, hS, hA⟩ := h.exists_calibration hξ
    Realization.stablyReceivesAt_of_acquiresCalibratedContexts hR hS (hA R hR hnh hgrow) x hx D
      hD γ hγ

/-- **(R4) from one finite statement**: stable recovery schemes for the marker and cap calibration
at every `ξ < ω₁`, a finite statement about stage types, give (R4); the acquisition is proved
(`Realization.IsModel.acquiresCalibratedContexts_markerCap`).  The hypothesis is false
(`Continuation.StableRecoveryCounterexample.not_forall_hasStableRecoverySchemes_markerCap`). -/
theorem StableCappedReceiving.of_hasStableRecoverySchemes_markerCap
    (h : ∀ ξ < ω₁,
      StageType.HasStableRecoverySchemes.{0} ξ (StageType.MarkerCapCalibration.{0} ξ)) :
    StableCappedReceiving.{w} :=
  StableCappedReceiving.of_stableRecoveryContexts ⟨fun ξ hξ ↦ ⟨_, h ξ hξ,
    fun _ _ hR hnh hgrow ↦ Realization.IsModel.acquiresCalibratedContexts_markerCap hR hnh hgrow⟩⟩

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecovery
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableReceiving
-- import VaughtConjecture.Realization.PrivateContext

/-!
# Stable recovery schemes: over the whole occurrence, and through a reading cell

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion), and Layer 3,
3.3 (the private context, its private cap, marker and reference cells, and the decoder of (R4));
semantic contract, item 8.

(R4) (`StableCappedReceiving`) follows from acquisition of calibrated contexts and stable recovery
schemes for one calibration `C` (`StableCappedReceiving.of_stableRecoveryContexts`, in
`VaughtConjecture.Continuation.StableReceiving`).  A stable recovery scheme `E` for `T⁺`, `f`, `D`
and `γ` (`StageType.IsStableRecoveryScheme`) carries a coface of `T⁺↓λ_ξ`, and every stage type
at `λ_{ξ+1}` on `E` with face `T⁺` has, along `f` followed by the new point, a face equal to `D` off
the formal top and above `γ` at the formal top.

**The recovery clause is not vacuous** (`StageType.IsStableRecoveryScheme.exists_stageType`): the
labels of `T⁺` extend from the face to a lawful section of the scheme of the coface, so some stage
type at `λ_{ξ+1}` on `E` has face `T⁺`.

**Over the whole occurrence** (`f` the identity, no private point) a stable recovery scheme is the
scheme of `D` (`StageType.IsStableRecoveryScheme.eq_toScheme_of_refl`), and it exists only if every
stage type on that scheme with face `T⁺` agrees with `D` off the formal top
(`StageType.IsStableRecoveryScheme.label_eq_of_refl`).  Twins of `D` whose order is not fixed by
the face refute this; the marker and cap calibration (`StageType.MarkerCapCalibration`) allows
this case, and stable recovery schemes for it fail at every `ξ`
(`Continuation.StableRecoveryCounterexample.not_hasStableRecoverySchemes_markerCap`).

**The decoder at one reading cell** (`Label.TransformsTo.eq_coe_add_of_reading`,
`CellScheme.Rows.IsLawful.label_eq_of_reading`, `CellScheme.Rows.IsLawful.le_label_of_reading`,
`CellScheme.Rows.IsLawful.label_eq_bot_of_reading`, in `VaughtConjecture.Label.Transform` and
`VaughtConjecture.Scheme.Row`).  In a lawful section `p`, let `s` be a cell
whose label is at least that of a cap `b`, and let the row of `s` read a reference cell `a` and a
new cell `e` in one block, at `ω · c + i` and `ω · c + o`, with the grades of `a` and `e` at most
that of `b`, `i < grade b` and `o ≤ grade b`.  If `p a = μ + i` (`μ` zero or a limit) and `μ + i`,
`μ + o` lie strictly below `p b`, then `p e = μ + o`.  The cap keeps the suppressor of the
witness of locality at `s` above the reference value, so the shifter sends `ω · c + i` to `μ + i`
exactly; the reference offset `i` is below the threshold `grade b`, so the guard holds at that
threshold, and visibility replacement there turns `i` into `o`.  A new cell read like the cap is
at least the cap, and a new cell read as `⊥` is `⊥`.  This is the decoder of the roadmap (Layer 3,
3.3) at one row; it uses no continuation, block-stage or calibration hypothesis.

**A stable recovery scheme from cells reading through the cap**
(`StageType.IsStableRecoveryScheme.of_readsThroughCap`).  Let a scheme `E` carry a coface of
`T⁺↓λ_ξ` and have the scheme of `D` as its face along `f` followed by the new point, let `b` be a
cell of `T⁺` (the cap) labelled at least `λ_ξ` plus its grade `N`, with `γ < λ_ξ + N`, and let `s`
be a cell of `E` of grade `N` whose scope contains that of `b`.  If every new cell of `D` lies below
the graded index of `s`, and every cell of that graded index reads it through the cap
(`StageType.ReadsThroughCap`: as `⊥`, as the cap, or in the block of a reference cell of `T⁺`
labelled `μ + i`, with `i` and the finite part of the label below `N`), then `E` is a stable
recovery scheme for `T⁺`, `f`, `D` and `γ`.  The old cells of `D` take their labels from the face
of `T⁺` (`StageType.label_eq_of_mem_visibleCells`); at a new cell, availability against the cap
gives a cell of the graded index of `s` labelled at least the cap, and the decoder at it recovers
the label of `D`.  A reference cell read there lies below a graded index of grade `N`, so its grade
is at most `N`.  (Informal; not compiled: the hypothesis is not confined to the graded index of
`s`.  By bountifulness at the cap `⊥` and completeness, the reading forces the label of a new cell
for the lawful labellings below every graded face of grade `N` of `E` containing the cap, a
reference cell and that new cell.  For a cap of full scope the only such graded face is
`(univ, N)`: `Scheme.setOf_gradedFaces_univCap_eq_singleton`, in
`VaughtConjecture.Continuation.StableRecoveryFullCap`.)

**The graded cap calibration** (`StageType.GradedCapCalibration`): a cap `b` of grade `N > k`
labelled at least `λ_ξ + N`, with `γ < λ_ξ + N`, and for every ordinal label `μ + n` of `D`
(`μ` zero or a limit) `n < N` and a reference cell of grade at most `N` labelled `μ + i` with
`i < N` (for `μ = λ_ξ`, a marker).  These are the data that a scheme reading through the cap reads.
It forces a private point, `k < m` (`StageType.GradedCapCalibration.lt`), so it excludes the
refutation over the whole occurrence.  The cap need not have full scope.  Its acquisition is
proved for every model that is not cover-hollow and has top-grade supremum `⊤`
(`Realization.IsModel.acquiresCalibratedContexts_gradedCap`): reference cells below `λ_ξ` by
uniformity (`Realization.IsModel.exists_extend_uniformity`), the marker by non-hollowness, the cap
by unbounded growth (`Realization.exists_coe_add_grade_le_stableCandidate_label`: a cell labelled
the formal top in `R` of grade `N` has stable label at least `λ_ξ + N`, by the order law) with `N`
above the arities of the occurrences of the reference cells and the marker, which bound their
grades, and one occurrence containing them by covering, with exact consistency to carry labels and
grades (`Realization.Occurrence.exists_label_grade_eq_of_trans_eq`).  No premise beyond the
hypotheses of (R4) and the clauses of a model is used.  The proof acquires more: the **margin
calibration** (`StageType.GradedCapMarginCalibration`, an offset `R < N` with `γ < λ_ξ + R` and a
marker labelled `λ_ξ + i` with `i < N` and grade at most `N`), acquired by the same argument
(`Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin`); the acquisition of the graded
cap calibration is derived from it
(`StageType.GradedCapMarginCalibration.gradedCapCalibration`).  So (R4) follows from stable recovery
schemes for the graded cap calibration at every `ξ < ω₁`
(`StableCappedReceiving.of_hasStableRecoverySchemes_gradedCap`), a finite statement that is open.
By `StageType.IsStableRecoveryScheme.of_readsThroughCap` it holds at every instance at which some
scheme satisfies the hypotheses of that theorem; the calibration supplies a cap and reference cells
for such a scheme to read.  Such a scheme exists at one input, at every `ξ`
(`Continuation.StableRecoveryReading.exists_isStableRecoveryScheme_gradedCap`, in
`VaughtConjecture.Continuation.StableRecoveryReading`), and at the twin donors of the refutation
of the marker and cap calibration, with one context of three points for both
(`Continuation.StableRecoveryTwin.exists_isStableRecoveryScheme_twinDonors`, in
`VaughtConjecture.Continuation.StableRecoveryTwin`); its existence at every input with the
calibration is not proved.  Further inputs with a scheme
(`VaughtConjecture.Continuation.StableRecoveryTwinFamily`,
`VaughtConjecture.Continuation.StableRecoveryTopCell`,
`VaughtConjecture.Continuation.StableRecoveryInterior`): a cap labelled a proper ordinal, down to
`λ_ξ + N` with `γ = λ_ξ + N - 1`; reference cells and donor labels in a block below `λ_ξ`; a donor
with a new cell labelled the formal top, recovered as the proper value of the cap; and an interior
cap, where every scheme has a face other than its ground set containing the cap and the new
point, and a scheme with reading cells at two graded faces of grade `N`, across which the reading
constraints agree.  The lower bound `λ_ξ + N` on the cap is the order law for a cell
labelled at least `λ_ξ` (`StageType.coe_add_grade_le_label`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Finset Ordinal Label StageType

namespace StageType

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-! ### The recovery clause is not vacuous -/

/-- **A stable recovery scheme carries a stage type with the given face**: if `E` is a stable
recovery scheme for `T⁺`, some stage type at `λ_{ξ+1}` on `E` has face `T⁺` along the first
points, so the recovery clause is never vacuous.  The labels of `T⁺` extend from the face to a
lawful section of the scheme of the coface of `T⁺↓λ_ξ` on `E` (bountifulness of that legal coface
at the cap `⊥`), read at `λ_{ξ+1}`. -/
theorem IsStableRecoveryScheme.exists_stageType {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    {E : Scheme.{u} (m + 1)} (h : Tp.IsStableRecoveryScheme f D γ E) :
    ∃ Q' : StageType.{u} (blockStage (ξ + 1)) (m + 1), Q'.toScheme = E ∧
      restrictFace Fin.castSuccEmb Q' = some Tp := by
  obtain ⟨⟨q, ⟨hql, hqf⟩, rfl⟩, -⟩ := h
  obtain ⟨hf, hcomap⟩ := (restrictFace_eq_some_iff _ _).mp hqf
  have hp : q.toScheme.comap Fin.castSuccEmb = Tp.toScheme := congrArg StageType.toScheme hcomap
  obtain ⟨ρ, hρ, hext⟩ := exists_isLawful_extend_label hql hf hp
  exact ⟨ofIsLawful (isSuccPrelimit_blockStage (ξ + 1)) q.toScheme q.isWellFormed q.isCoded ρ hρ,
    rfl, restrictFace_ofIsLawful _ hf hp hext⟩

/-! ### The root without a private point -/

section Refl

variable {Tp : StageType.{u} (blockStage (ξ + 1)) m}
  {D : StageType.{u} (blockStage (ξ + 1)) (m + 1)} {γ : Ordinal.{u}} {E : Scheme.{u} (m + 1)}

/-- **Over the whole occurrence the recovery scheme is the scheme of the donor**: a stable recovery
scheme for `T⁺`, the identity of its points and `D` is the scheme of `D`. -/
theorem IsStableRecoveryScheme.eq_toScheme_of_refl
    (h : Tp.IsStableRecoveryScheme (Function.Embedding.refl (Fin m)) D γ E) : E = D.toScheme := by
  obtain ⟨Q', hQ'E, hQ'f⟩ := h.exists_stageType
  obtain ⟨Q, hQ, hS, -⟩ := h.2 Q' hQ'E hQ'f
  rw [extendByLast_refl, restrictFace_refl, Option.some_inj] at hQ
  rw [← hQ'E, hQ, hS]

/-- **Over the whole occurrence recovery is rigidity of the donor**: if a stable recovery scheme
exists for `T⁺`, the identity of its points and `D`, then every stage type at `λ_{ξ+1}` on the
scheme of `D` with face `T⁺` along the first points agrees with `D` at every cell where `D` is not
the formal top.  The scheme leaves no room for a private cell above the new cells. -/
theorem IsStableRecoveryScheme.label_eq_of_refl
    (h : Tp.IsStableRecoveryScheme (Function.Embedding.refl (Fin m)) D γ E)
    (Q' : StageType.{u} (blockStage (ξ + 1)) (m + 1)) (hQ'S : Q'.toScheme = D.toScheme)
    (hQ'f : restrictFace Fin.castSuccEmb Q' = some Tp) (i : Fin Q'.card) (j : Fin D.card)
    (hij : (i : ℕ) = j) (hj : D.label j ≠ ⊤) : Q'.label i = D.label j := by
  obtain ⟨Q, hQ, -, hl⟩ := h.2 Q' (hQ'S.trans h.eq_toScheme_of_refl.symm) hQ'f
  rw [extendByLast_refl, restrictFace_refl, Option.some_inj] at hQ
  subst hQ
  exact (hl i j hij).1 hj

end Refl

/-! ### The graded cap calibration -/

variable (ξ) in
/-- The **graded cap calibration**: a stage type `T⁺` at `λ_{ξ+1}` on `m` points has a cell `b`
(the **cap**) of grade `N` above `k`, labelled at least `λ_ξ + N`, with `γ < λ_ξ + N`; and every
ordinal label of `D` is `μ + n` with `μ` zero or a limit and `n < N`, and `T⁺` has a **reference
cell** of grade at most `N` labelled `μ + i` with `i < N` (for `μ = λ_ξ`, a **marker**).  The
decoder reads a reference cell at a cell of grade `N`
(`CellScheme.Rows.IsLawful.label_eq_of_reading` asks for its grade to be at most that of the cap);
a cell of grade above `N` lies below no graded index of grade `N`.  Since the grades of `T⁺` are
at most `m`, the calibration asks for a point outside the range of `f`
(`GradedCapCalibration.lt`).  The cap need not have full scope. -/
def GradedCapCalibration ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m)
    (_ : Fin k ↪ Fin m) (D : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (γ : Ordinal.{u}) :
    Prop :=
  ∃ b : Fin Tp.card,
    ((blockStage ξ + Tp.toCellScheme.grade b : Ordinal.{u}) : Label.{u}) ≤ Tp.label b ∧
    k < Tp.toCellScheme.grade b ∧ γ < blockStage ξ + Tp.toCellScheme.grade b ∧
    ∀ (j : Fin D.card) (o : Ordinal.{u}), D.label j = o →
      ∃ (μ : Ordinal.{u}) (n i : ℕ) (a : Fin Tp.card), Order.IsSuccPrelimit μ ∧ o = μ + n ∧
        n < Tp.toCellScheme.grade b ∧ i < Tp.toCellScheme.grade b ∧
        Tp.toCellScheme.grade a ≤ Tp.toCellScheme.grade b ∧
        Tp.label a = ((μ + i : Ordinal.{u}) : Label.{u})

/-- **The graded cap calibration asks for a private point**: it forces `k < m`, so it never holds
over the whole occurrence (`f` a bijection), where the marker and cap calibration fails
(`Continuation.StableRecoveryCounterexample.not_hasStableRecoverySchemes_markerCap`). -/
theorem GradedCapCalibration.lt {Tp : StageType.{u} (blockStage (ξ + 1)) m} {f : Fin k ↪ Fin m}
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    (h : GradedCapCalibration ξ Tp f D γ) : k < m := by
  obtain ⟨b, -, hk, -⟩ := h
  exact hk.trans_le (Tp.grade_le b)

/-- **The lower bound on a cap is the order law**: in a stage type at `λ_{ξ+1}`, a cell labelled
at least `λ_ξ` is labelled at least `λ_ξ` plus its grade, since its label is self-visible at its
grade.  So the clause `λ_ξ + N ≤ T⁺ b` of `StageType.GradedCapCalibration` and of
`StageType.IsStableRecoveryScheme.of_readsThroughCap` asks only that the cap be labelled at least
`λ_ξ`: the formal top, or a proper ordinal `λ_ξ + M` with `M ≥ N`. -/
theorem coe_add_grade_le_label (T : StageType.{u} (blockStage (ξ + 1)) m) {b : Fin T.card}
    (hb : ((blockStage ξ : Ordinal.{u}) : Label.{u}) ≤ T.label b) :
    ((blockStage ξ + T.toCellScheme.grade b : Ordinal.{u}) : Label.{u}) ≤ T.label b :=
  Label.coe_add_le_of_isSelfVisible (isSuccPrelimit_blockStage ξ) hb (T.isLawful.orderly b)
/-! ### A stable recovery scheme from cells reading through the cap -/

/-- **A cell reads a new cell through the cap**: in a scheme `E` on `m + 1` points carrying `T⁺`
on its first points (the cells of `E.comap Fin.castSuccEmb` matched with the cells of `T⁺` at
equal positions), the row of the cell `u` reads the cell `e` as a cell labelled `ℓ`, relative to
the cap `b`: as `⊥` if `ℓ = ⊥`; as it reads `b` if `ℓ = ⊤`; and, if `ℓ = μ + n` with `μ` zero or
a limit, with `n` below the grade of `b` and at `ω · c + n`, where it reads at `ω · c + i` a
**reference cell** of `T⁺` labelled `μ + i`, with `i` below the grade of `b`. -/
def ReadsThroughCap {α : Ordinal.{u}} (Tp : StageType.{u} α m) (E : Scheme.{u} (m + 1))
    (b : Fin (E.comap Fin.castSuccEmb).card) (u e : Fin E.card) (ℓ : Label.{u}) : Prop :=
  ∀ (he : e ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u))
    (hb : E.cellMap Fin.castSuccEmb b ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex u)),
    (ℓ = ⊥ → E.rows.row u ⟨e, he⟩ = ⊥) ∧
    (ℓ = ⊤ → E.rows.row u ⟨e, he⟩ = E.rows.row u ⟨_, hb⟩) ∧
    ∀ (μ : Ordinal.{u}) (n : ℕ), Order.IsSuccPrelimit μ →
      ℓ = ((μ + n : Ordinal.{u}) : Label.{u}) →
        n < E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b) ∧
        ∃ (a : Fin (E.comap Fin.castSuccEmb).card) (a₀ : Fin Tp.card) (i : ℕ) (c : Ordinal.{u}),
          (a : ℕ) = a₀ ∧ Tp.label a₀ = ((μ + i : Ordinal.{u}) : Label.{u}) ∧
          i < E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b) ∧
          ∃ ha : E.cellMap Fin.castSuccEmb a ∈
              E.toCellScheme.below (E.toCellScheme.gradedIndex u),
            E.rows.row u ⟨_, ha⟩ = ((ω * c + i : Ordinal.{u}) : Label.{u}) ∧
            E.rows.row u ⟨e, he⟩ = ((ω * c + n : Ordinal.{u}) : Label.{u})

/-- **A stable recovery scheme from cells reading through the cap** (the decoder at one row, with
availability).  Let `E` carry a coface of `T⁺↓λ_ξ` and have the scheme of `D` as its face along
`f` followed by the new point; let `b` be a cell of `T⁺` (the cap), labelled at least `λ_ξ` plus
its grade `N`, with `γ < λ_ξ + N`; and let `s` be a cell of `E` of grade `N` whose scope contains
that of `b`, such that every new cell `e` of `D` (a cell whose scope contains the new point) lies
below the graded index of `s` and every cell of that graded index reads `e` through the cap
(`StageType.ReadsThroughCap`) as a cell labelled as in `D`.  Then `E` is a stable recovery scheme
for `T⁺`, `f`, `D` and `γ`.  The old cells of `D` take their labels from the face `P` of `T⁺`;
at a new cell, availability against the cap gives a cell `u` of the graded index of `s` labelled
at least the cap, and the decoder at `u` recovers the label of `D`
(`CellScheme.Rows.IsLawful.label_eq_of_reading`, `CellScheme.Rows.IsLawful.le_label_of_reading`,
`CellScheme.Rows.IsLawful.label_eq_bot_of_reading`). -/
theorem IsStableRecoveryScheme.of_readsThroughCap {Tp : StageType.{u} (blockStage (ξ + 1)) m}
    {f : Fin k ↪ Fin m} {P : StageType.{u} (blockStage (ξ + 1)) k}
    (hP : restrictFace f Tp = some P) {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)}
    (hD : D ∈ P.cofaces) {γ : Ordinal.{u}} {E : Scheme.{u} (m + 1)}
    (hq : ∃ q ∈ (Tp.reduce (isSuccPrelimit_blockStage ξ)).cofaces, q.toScheme = E)
    (hf : univ.map (extendByLast f) ∈ E.toCellScheme.faces)
    (hED : E.comap (extendByLast f) = D.toScheme) {b : Fin (E.comap Fin.castSuccEmb).card}
    {b₀ : Fin Tp.card} (hbb₀ : (b : ℕ) = b₀)
    (hb : ((blockStage ξ + E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b) : Ordinal.{u}) :
      Label.{u}) ≤ Tp.label b₀)
    (hγ : γ < blockStage ξ + E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b)) {s : Fin E.card}
    (hbs : E.cellMap Fin.castSuccEmb b ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex s))
    (hgs : E.toCellScheme.grade s = E.toCellScheme.grade (E.cellMap Fin.castSuccEmb b))
    (hread : ∀ (i : Fin (E.comap (extendByLast f)).card) (j : Fin D.card), (i : ℕ) = j →
      Fin.last k ∈ D.toCellScheme.scope j →
        E.cellMap (extendByLast f) i ∈ E.toCellScheme.below (E.toCellScheme.gradedIndex s) ∧
        ∀ u, E.toCellScheme.gradedIndex u = E.toCellScheme.gradedIndex s →
          Tp.ReadsThroughCap E b u (E.cellMap (extendByLast f) i) (D.label j)) :
    Tp.IsStableRecoveryScheme f D γ E := by
  refine ⟨hq, fun Q' hQ'E hQ'f ↦ ?_⟩
  subst hQ'E
  refine ⟨Q'.comap (extendByLast f) hf, restrictFace_of_mem _ _ hf, hED, fun i j hij ↦ ?_⟩
  -- the labels of `Q'` at the cells of `T⁺`
  obtain ⟨_, hcT⟩ := (restrictFace_eq_some_iff _ _).mp hQ'f
  have hlab {a : Fin (Q'.toScheme.comap Fin.castSuccEmb).card} {a₀ : Fin Tp.card}
      (h : (a : ℕ) = a₀) : Q'.label (Q'.cellMap Fin.castSuccEmb a) = Tp.label a₀ :=
    label_congr hcT h
  by_cases hj : Fin.last k ∈ D.toCellScheme.scope j
  swap
  · -- an old cell: the face along `f` followed by the new point and `D` have the face `P`
    have hQP : restrictFace Fin.castSuccEmb (Q'.comap (extendByLast f) hf) = some P := by
      rw [restrictFace_trans Q' _ _ (restrictFace_of_mem Q' _ hf),
        castSuccEmb_trans_extendByLast, ← restrictFace_trans Q' _ _ hQ'f, hP]
    have hvis : j ∈ D.visibleCells Fin.castSuccEmb := by
      rw [Scheme.mem_visibleCells]
      intro x hx
      induction x using Fin.lastCases with
      | last => exact absurd hx hj
      | cast x => exact ⟨x, rfl⟩
    have hl := label_eq_of_mem_visibleCells hED hQP hD.2 hij hvis
    refine ⟨fun _ ↦ hl, fun h ↦ ?_⟩
    rw [hl, h]
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  -- a new cell `e`: availability against the cap `b` gives a cell `u` at the graded index of `s`
  obtain ⟨he, hread⟩ := hread i j hij hj
  have hpb := hb.trans_eq (hlab hbb₀).symm
  obtain ⟨u, hu, hbu⟩ := Q'.isLawful.availability _ s hbs.1 hgs.symm
  have hgu : Q'.toCellScheme.grade u = Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb b) :=
    (congrArg Prod.snd hu).trans hgs
  have he' : Q'.cellMap (extendByLast f) i ∈
      Q'.toCellScheme.below (Q'.toCellScheme.gradedIndex u) := by
    rwa [hu]
  have hb' : Q'.cellMap Fin.castSuccEmb b ∈
      Q'.toCellScheme.below (Q'.toCellScheme.gradedIndex u) := by
    rwa [hu]
  have heb : Q'.toCellScheme.grade (Q'.cellMap (extendByLast f) i) ≤
      Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb b) :=
    he.2.trans hgs.le
  have hpu : Q'.label u ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) (hpb.trans hbu)
  obtain ⟨hbot, htop, hord⟩ := hread u hu he' hb'
  -- the label of the face at `i` is the label of `Q'` at `e`
  change (D.label j ≠ ⊤ → Q'.label (Q'.cellMap (extendByLast f) i) = D.label j) ∧
    (D.label j = ⊤ → (γ : Label.{u}) < Q'.label (Q'.cellMap (extendByLast f) i))
  rcases atStage_iff.mp (D.atStage j) with h | ⟨o, ho, h⟩ | h
  · -- `D` is `⊥` at `j`: the row reads `e` as `⊥`
    refine ⟨fun _ ↦ ?_, fun h' ↦ absurd (h.symm.trans h') bot_ne_top⟩
    rw [h]
    exact CellScheme.Rows.IsLawful.label_eq_bot_of_reading Q'.isLawful he' (hbot h) hpu
  · -- `D` is an ordinal `μ + n` at `j`: the decoder through a reference cell
    obtain ⟨μ, n, hμ, rfl, hμξ⟩ : ∃ (μ : Ordinal.{u}) (n : ℕ), Order.IsSuccPrelimit μ ∧
        o = μ + n ∧ (μ < blockStage ξ ∨ μ = blockStage ξ) := by
      rcases lt_or_ge o (blockStage ξ) with hlt | hge
      · obtain ⟨n, hn⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0
          (Ordinal.mul_div_le o ω) (Ordinal.lt_mul_div_add o Ordinal.omega0_ne_zero)
        exact ⟨ω * (o / ω), n, Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _),
          hn, Or.inl ((Ordinal.mul_div_le o ω).trans_lt hlt)⟩
      · rw [blockStage_add_one] at ho
        obtain ⟨n, hn⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0 hge ho
        exact ⟨blockStage ξ, n, isSuccPrelimit_blockStage ξ, hn, Or.inr rfl⟩
    obtain ⟨hnN, a, a₀, i', c, haa₀, ha₀, hiN, ha, hra, hre⟩ := hord μ n hμ h.symm
    -- every `μ + x` with `x` below the grade of the cap lies below the cap
    have hlt (x : ℕ) (hx : x < Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb b)) :
        ((μ + x : Ordinal.{u}) : Label.{u}) < Q'.label (Q'.cellMap Fin.castSuccEmb b) := by
      refine lt_of_lt_of_le ?_ hpb
      have : μ + x < blockStage ξ + Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb b) := by
        rcases hμξ with hμξ | rfl
        · exact ((isSuccPrelimit_blockStage ξ).add_natCast_lt hμξ x).trans_le
            le_self_add
        · exact add_lt_add_right (Nat.cast_lt.mpr hx) _
      exact_mod_cast this
    refine ⟨fun _ ↦ ?_, fun h' ↦ absurd (h.trans h') (WithBot.coe_lt_coe.mpr
      (WithTop.coe_lt_top _)).ne⟩
    rw [← h]
    exact CellScheme.Rows.IsLawful.label_eq_of_reading Q'.isLawful ha hb' he' hμ
      (ha.2.trans hgu.le) hiN hnN.le heb hra hre ((hlab haa₀).trans ha₀) hbu (hlt i' hiN)
      (hlt n hnN)
  · -- `D` is the formal top at `j`: the row reads `e` as the cap
    refine ⟨fun h' ↦ absurd h h', fun _ ↦ ?_⟩
    have hγ' : (γ : Label.{u}) <
        ((blockStage ξ + Q'.toCellScheme.grade (Q'.cellMap Fin.castSuccEmb b) : Ordinal.{u}) :
          Label.{u}) := by
      exact_mod_cast hγ
    exact hγ'.trans_le (hpb.trans (CellScheme.Rows.IsLawful.le_label_of_reading Q'.isLawful hb'
      he' heb (htop h) hbu))

/-! ### The calibration margin -/

variable (ξ) in
/-- The **graded cap calibration with a margin**: the graded cap calibration
(`StageType.GradedCapCalibration`) with, for the same cap `b` of grade `N`, (M1) an offset `R < N`
with `γ < λ_ξ + R`, and (M2) a marker in the block of `λ_ξ`: a cell `a` labelled `λ_ξ + i` with
`i < N` and of grade at most `N`. -/
def GradedCapMarginCalibration ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m)
    (_ : Fin k ↪ Fin m) (D : StageType.{u} (blockStage (ξ + 1)) (k + 1)) (γ : Ordinal.{u}) :
    Prop :=
  ∃ b : Fin Tp.card,
    ((blockStage ξ + Tp.toCellScheme.grade b : Ordinal.{u}) : Label.{u}) ≤ Tp.label b ∧
    k < Tp.toCellScheme.grade b ∧
    (∃ R : ℕ, R < Tp.toCellScheme.grade b ∧ γ < blockStage ξ + R) ∧
    (∃ (a : Fin Tp.card) (i : ℕ), i < Tp.toCellScheme.grade b ∧
      Tp.toCellScheme.grade a ≤ Tp.toCellScheme.grade b ∧
      Tp.label a = ((blockStage ξ + i : Ordinal.{u}) : Label.{u})) ∧
    ∀ (j : Fin D.card) (o : Ordinal.{u}), D.label j = o →
      ∃ (μ : Ordinal.{u}) (n i : ℕ) (a : Fin Tp.card), Order.IsSuccPrelimit μ ∧ o = μ + n ∧
        n < Tp.toCellScheme.grade b ∧ i < Tp.toCellScheme.grade b ∧
        Tp.toCellScheme.grade a ≤ Tp.toCellScheme.grade b ∧
        Tp.label a = ((μ + i : Ordinal.{u}) : Label.{u})

/-- **The margin calibration is a graded cap calibration**: `γ < λ_ξ + R < λ_ξ + N`. -/
theorem GradedCapMarginCalibration.gradedCapCalibration
    {Tp : StageType.{u} (blockStage (ξ + 1)) m} {f : Fin k ↪ Fin m}
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    (h : GradedCapMarginCalibration ξ Tp f D γ) : GradedCapCalibration ξ Tp f D γ := by
  obtain ⟨b, hb, hk, ⟨R, hR, hγ⟩, -, href⟩ := h
  exact ⟨b, hb, hk, hγ.trans (add_lt_add_right (Nat.cast_lt.mpr hR) _), href⟩

end StageType

namespace Realization

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

/-- **Unbounded growth gives a cap of every grade**: if the top-grade supremum of `R` is `⊤`, then
for every `K : ℕ` some type of the candidate has a cell of grade above `K` labelled at least
`λ_ξ + grade`: a cell labelled the formal top in `R`, whose stable label is self-visible at its
grade (the order law). -/
theorem exists_coe_add_grade_le_stableCandidate_label (hgrow : R.topGradeSup = ⊤)
    (hlaw : R.IsStablyLawful) (K : ℕ) : ∃ (x : (R.stableCandidate hlaw).Occurrence)
      (b : Fin x.type.card), K < x.type.toCellScheme.grade b ∧
        ((blockStage ξ + x.type.toCellScheme.grade b : Ordinal.{u}) : Label.{u}) ≤
          x.type.label b := by
  obtain ⟨x, hx⟩ : ∃ x : R.Occurrence, K < x.type.topGrade := by
    by_contra! h
    have hle : R.topGradeSup ≤ K := iSup_le fun x ↦ Nat.cast_le.mpr (h x)
    simp [hgrow] at hle
  obtain ⟨d, hd, hKd⟩ : ∃ d, x.type.label d = ⊤ ∧ K < x.type.toCellScheme.grade d := by
    by_contra! h
    exact hx.not_ge (topGrade_le_iff.mpr h)
  refine ⟨⟨x.arity, x.tuple, _, stableCandidate_eval_of_eval x.eval_tuple⟩, d, hKd, ?_⟩
  -- the label of the stable type at `d` is the stable section there
  change _ ≤ R.stableSection x.tuple x.type d
  rcases stableSection_eq_top_or_exists x.eval_tuple hd with h | ⟨i, hi, h⟩
  · rw [h]
    exact le_top
  · rw [h]
    exact_mod_cast add_le_add_right (Nat.cast_le.mpr hi) _

/-- **Acquisition of the margin calibration**: a model `R` at `λ_ξ` that is not cover-hollow and
has top-grade supremum `⊤` acquires calibrated contexts for the graded cap calibration with a
margin.  Over an occurrence `x` of the candidate, for a coface `D` of its type and `γ ≤ λ_ξ + K`:
uniformity gives reference cells for the blocks below `λ_ξ` of the labels of `D` in an occurrence
`y` (`Realization.IsModel.exists_extend_uniformity`), non-hollowness a marker in an occurrence `z₀`
(`Realization.exists_stableCandidate_label_eq_coe_add`), unbounded growth a cap of grade above
every finite part involved, `K`, the arity of `x` and the arities of `y` and `z₀`
(`Realization.exists_coe_add_grade_le_stableCandidate_label`), and covering one occurrence `w`
containing them; exact consistency of `R` and of the candidate carries the labels and the grades
to the stable type of `w`.  The marker keeps its offset and grade below the grade `N` of the cap,
and, since `|x| > 0`, the offset `R = K + 1` gives (M1). -/
theorem IsModel.acquiresCalibratedContexts_gradedCapMargin (hR : R.IsModel)
    (hnh : ¬ R.IsCoverHollow) (hgrow : R.topGradeSup = ⊤) :
    AcquiresCalibratedContexts ξ (StageType.GradedCapMarginCalibration ξ) R hR.isStablyLawful := by
  classical
  intro x hx D _ γ hγ
  have hlim := isSuccPrelimit_blockStage ξ
  have hpos : (0 : Ordinal.{u}) < blockStage ξ :=
    Ordinal.omega0_pos.trans_le (omega0_le_blockStage ξ)
  obtain ⟨K, hK⟩ := exists_le_blockStage_add_natCast hγ
  obtain ⟨t, ht, -⟩ := exists_eq_stableType_of_stableCandidate_eval x.eval_tuple
  -- the block of each label of `D`: below `λ_ξ` (a reference cell by uniformity) or `λ_ξ` itself
  have hblock (j : Fin D.card) : ∃ ν : Ordinal.{u}, (Order.IsSuccPrelimit ν ∧ ν < blockStage ξ) ∧
      ∃ B : ℕ, ∀ o : Ordinal.{u}, D.label j = o →
        ∃ n < B, o = ν + n ∨ o = blockStage ξ + n := by
    rcases atStage_iff.mp (D.atStage j) with h | ⟨o, ho, h⟩ | h
    · exact ⟨0, ⟨Ordinal.isSuccPrelimit_zero, hpos⟩, 0, fun o ho ↦ by simp [h] at ho⟩
    · rw [blockStage_add_one] at ho
      rcases lt_or_ge o (blockStage ξ) with hlt | hge
      · obtain ⟨n, hn⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0
          (Ordinal.mul_div_le o ω) (Ordinal.lt_mul_div_add o Ordinal.omega0_ne_zero)
        refine ⟨ω * (o / ω), ⟨Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _),
          (Ordinal.mul_div_le o ω).trans_lt hlt⟩, n + 1,
          fun o' ho' ↦ ⟨n, n.lt_succ_self, Or.inl ?_⟩⟩
        rw [← h] at ho'
        exact (WithTop.coe_injective (WithBot.coe_injective ho')).symm.trans hn
      · obtain ⟨n, hn⟩ := Ordinal.exists_eq_add_natCast_of_le_of_lt_add_omega0 hge ho
        refine ⟨0, ⟨Ordinal.isSuccPrelimit_zero, hpos⟩, n + 1,
          fun o' ho' ↦ ⟨n, n.lt_succ_self, Or.inr ?_⟩⟩
        rw [← h] at ho'
        exact (WithTop.coe_injective (WithBot.coe_injective ho')).symm.trans hn
    · exact ⟨0, ⟨Ordinal.isSuccPrelimit_zero, hpos⟩, 0, fun o ho ↦ by simp [h] at ho⟩
  choose ν hν B hB using hblock
  -- reference cells for the blocks below `λ_ξ`, in an occurrence `y` containing `x`
  obtain ⟨y, fy, K₁, B₁, hfy, -, -, hanc⟩ :=
    hR.exists_extend_uniformity ⟨x.arity, x.tuple, t, ht⟩ hpos (List.ofFn ν) fun μ hμ ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hμ
      exact hν j
  -- a marker, in an occurrence `z₀` of the candidate
  obtain ⟨z₀, a₀, i₀, ha₀⟩ := exists_stableCandidate_label_eq_coe_add hnh hR.isStablyLawful
  -- a cap, in an occurrence `z₁` of the candidate, of grade above everything involved
  obtain ⟨z₁, b₁, hgb₁, hb₁⟩ := exists_coe_add_grade_le_stableCandidate_label hgrow
    hR.isStablyLawful (K + x.arity + K₁ + i₀ + univ.sup B + y.arity + z₀.arity)
  -- one occurrence `w` containing `y`, `z₀` and `z₁`
  obtain ⟨w, hw⟩ := hR.isCovering.exists_subset_support
    (univ.map y.tuple ∪ univ.map z₀.tuple ∪ univ.map z₁.tuple)
  obtain ⟨g, hg⟩ := w.exists_trans_eq (subset_union_left.trans (subset_union_left.trans hw))
  obtain ⟨f₀, hf₀⟩ := w.exists_trans_eq (subset_union_right.trans (subset_union_left.trans hw))
  obtain ⟨f₁, hf₁⟩ := w.exists_trans_eq (subset_union_right.trans hw)
  -- the marker and the cap move to the stable type of `w` with their labels and grades
  have hcons := isConsistent_stableCandidate (hlaw := hR.isStablyLawful) hR.isConsistent
    hR.isCovering
  let W : (R.stableCandidate hR.isStablyLawful).Occurrence :=
    ⟨w.arity, w.tuple, _, stableCandidate_eval_of_eval w.eval_tuple⟩
  obtain ⟨a', ha'l, ha'g⟩ := Occurrence.exists_label_grade_eq_of_trans_eq hcons (y := W) hf₀ a₀
  obtain ⟨b', hb'l, hb'g⟩ := Occurrence.exists_label_grade_eq_of_trans_eq hcons (y := W) hf₁ b₁
  have hN : K + x.arity + K₁ + i₀ + univ.sup B + y.arity + z₀.arity <
      W.type.toCellScheme.grade b' :=
    hgb₁.trans_eq hb'g.symm
  -- the bounds on the grade of the cap, stated for `W.type`, the stable type of `w`
  have hkN : x.arity < W.type.toCellScheme.grade b' := by omega
  have hRN : K + 1 < W.type.toCellScheme.grade b' := by omega
  have hBN : univ.sup B < W.type.toCellScheme.grade b' := by omega
  have hiN : i₀ < W.type.toCellScheme.grade b' := by omega
  have hK₁N : K₁ < W.type.toCellScheme.grade b' := by omega
  have hyN : y.arity < W.type.toCellScheme.grade b' := by omega
  have ha'N : W.type.toCellScheme.grade a' ≤ W.type.toCellScheme.grade b' := by
    have := z₀.type.grade_le a₀
    omega
  refine ⟨w, fy.trans g, by rw [Function.Embedding.trans_assoc, hg, hfy], b', ?_, hkN,
    ⟨K + 1, hRN, hK.trans_lt (add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self K)) _)⟩,
    ⟨a', i₀, hiN, ha'N, ha'l.trans ha₀⟩, fun j o ho ↦ ?_⟩
  · -- the cap: its label in `W.type` is its label in `z₁.type`
    change _ ≤ W.type.label b'
    rw [hb'l, hb'g]
    exact hb₁
  · have hBj : B j ≤ univ.sup B := le_sup (mem_univ j)
    obtain ⟨n, hn, h | h⟩ := hB j o ho
    · -- a block below `λ_ξ`: the reference cell of `y`, moved to `w` with its label and grade
      obtain ⟨z, k, hk, hz, -⟩ := hanc (ν j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
      obtain ⟨z', hz', hz'g⟩ := Occurrence.exists_label_grade_eq_of_trans_eq hR.isConsistent hg z
      have hne : w.type.label z' ≠ ⊤ := by
        rw [hz', hz]
        exact (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)).ne
      refine ⟨ν j, n, k, z', (hν j).1, h, (hn.trans_le hBj).trans hBN,
        hk.trans hK₁N, hz'g.trans_le ((y.type.grade_le z).trans hyN.le), ?_⟩
      -- the label of the stable type at `z'` is the stable section there
      change R.stableSection w.tuple w.type z' = _
      rw [stableSection_of_ne_top hne, hz', hz]
    · -- the block `λ_ξ`: the marker
      exact ⟨blockStage ξ, n, i₀, a', hlim, h, (hn.trans_le hBj).trans hBN, hiN, ha'N,
        ha'l.trans ha₀⟩

/-- **Acquisition of the graded cap calibration**: a model `R` at `λ_ξ` that is not cover-hollow
and has top-grade supremum `⊤` acquires calibrated contexts for the graded cap calibration; it is
the acquisition of the margin calibration
(`Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin`), whose calibration is a graded
cap calibration (`StageType.GradedCapMarginCalibration.gradedCapCalibration`).  Over
an occurrence `x` of the candidate, for a coface `D` of its type and `γ ≤ λ_ξ + K`: uniformity
gives reference cells for the blocks below `λ_ξ` of the labels of `D` in an occurrence `y`
(`Realization.IsModel.exists_extend_uniformity`), non-hollowness a marker in an occurrence `z₀`
(`Realization.exists_stableCandidate_label_eq_coe_add`), unbounded growth a cap of grade above
every finite part involved, `K`, the arity of `x` and the arities of `y` and `z₀`
(`Realization.exists_coe_add_grade_le_stableCandidate_label`), and covering one occurrence `w`
containing them; exact consistency of `R` and of the candidate carries the labels and the grades
to the stable type of `w`.  The grades of the reference cells are at most the arities of `y` and
`z₀` (`StageType.grade_le`), hence at most that of the cap. -/
theorem IsModel.acquiresCalibratedContexts_gradedCap (hR : R.IsModel) (hnh : ¬ R.IsCoverHollow)
    (hgrow : R.topGradeSup = ⊤) :
    AcquiresCalibratedContexts ξ (StageType.GradedCapCalibration ξ) R hR.isStablyLawful :=
  fun x hx D hD γ hγ ↦
    let ⟨w, f, hf, hC⟩ := hR.acquiresCalibratedContexts_gradedCapMargin hnh hgrow x hx D hD γ hγ
    ⟨w, f, hf, hC.gradedCapCalibration⟩

end Realization

/-- **(R4) from stable recovery schemes for the graded cap calibration**: stable recovery schemes
for `StageType.GradedCapCalibration` at every `ξ < ω₁`, a finite statement about stage types
(open), give (R4); the acquisition is proved
(`Realization.IsModel.acquiresCalibratedContexts_gradedCap`). -/
theorem StableCappedReceiving.of_hasStableRecoverySchemes_gradedCap
    (h : ∀ ξ < ω₁,
      StageType.HasStableRecoverySchemes.{0} ξ (StageType.GradedCapCalibration.{0} ξ)) :
    StableCappedReceiving.{w} :=
  StableCappedReceiving.of_stableRecoveryContexts ⟨fun ξ hξ ↦ ⟨_, h ξ hξ,
    fun _ _ hR hnh hgrow ↦ Realization.IsModel.acquiresCalibratedContexts_gradedCap hR hnh hgrow⟩⟩

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthStableCarrier
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecovery
-- import VaughtConjecture.Realization.GrowthCarrier

/-!
# (R4) as the stable evaluation of a growth carrier

Roadmap, Layer 3 ((R4), the evaluation by stable labels).  The growth engine
(`GrowthCarrier.exists_recovered`, in `VaughtConjecture.Realization.GrowthCarrier`) is evaluated by
the **stable labels** of a model `R` at `λ_ξ`.  The carrier is a legal scheme realized in `R`
itself, at `λ_ξ`; its recovery quantifies over every lawful section of its rows, and the stable
section of the realized tuple is one of them.  The recovered relation is the **capped relation**
of a donor `D` at `γ` (`StageType.CappedRelation`): `Q d = D d` where `D d` is not the formal top,
and `γ < Q d` where it is.  This is the conclusion of (R4) at `(x, D, γ)`; modelhood of the stable
candidate is not used, and it is only afterwards that the cap-to-model theorem gives it (the main
theorem of `VaughtConjecture.MainTheorem.ReceivingRoute`).

The encoded template, the admitted state, and the realized carrier are three objects here: the
carrier and its display (`GrowthCarrier`, `GrowthCarrier.displayType`) are a scheme and a lawful
section at `λ_ξ` used only for legality and realization; the admitted state is the stable section
of the context (`Realization.stableSection`), which differs from the display at the cells
labelled the formal top; the realized carrier is the occurrence given by generalized saturation.

## Main definitions

* `Realization.stableLabelling`: the stable sections of a stably lawful realization, exactly
  consistent and covering, as an evaluator of actual occurrences.  No modelhood of the stable
  candidate is used.
* `StageType.CappedRelation D γ`: the relation of (R4) at a donor `D` and an ordinal `γ`.
* `StageType.HasStableGrowthCarriers ξ C`, a **finite** statement about stage types (open): every
  legal stage type `T⁺` at `λ_{ξ+1}` satisfying the calibration `C` for `f`, `D` and `γ` has a
  growth carrier recovering the capped relation from the labels
  of `T⁺`.

## Main statements

* `Realization.stablyReceivesAt_of_growthCarrier`, **the stable evaluation**: (R4) at `(x, D, γ)`
  from a growth carrier over an occurrence of `R` containing `x`, recovering the capped relation
  from the stable section of that occurrence.
* `GrowthCarrier.isStableRecoveryScheme`: a growth carrier recovering the capped relation is a
  stable recovery scheme (`StageType.IsStableRecoveryScheme`), since every stage type at
  `λ_{ξ+1}` on the carrier is a lawful section of its rows; so
  `StageType.HasStableGrowthCarriers.hasStableRecoverySchemes`.
* `StableCappedReceiving.of_hasStableGrowthCarriers_gradedCapMargin`: (R4) from stable growth
  carriers for the margin calibration (`StageType.GradedCapMarginCalibration`: a cap of grade `N`
  above the root arity, a marker offset `R < N` with `γ < λ_ξ + R`, and reference cells for the
  blocks of the proper labels of `D`), whose acquisition is compiled
  (`Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin`).  Its receiving form, the
  first hypothesis of the three-hypothesis main theorem, is in
  `VaughtConjecture.MainTheorem.GrowthRoute`.

## References

The stable labels are those of the continuation of a model at a limit stage, [Kni26, §4.3];
generalized saturation is [Kni26, Definition 3.2.1, clause 4(a)i].
-/

universe u v w

namespace VaughtConjecture

open Finset Ordinal Label StageType

/-! ### The capped relation -/

namespace StageType

variable {α : Ordinal.{u}} {k : ℕ}

/-- The **capped relation** of a donor `D` at `γ`: at a cell where `D` is not the formal top, the
label is that of `D`; at a cell where `D` is the formal top, the label exceeds `γ`. -/
def CappedRelation (D : StageType.{u} α (k + 1)) (γ : Ordinal.{u}) :
    Fin D.card → Label.{u} → Prop :=
  fun j ℓ ↦ (D.label j ≠ ⊤ → ℓ = D.label j) ∧ (D.label j = ⊤ → (γ : Label.{u}) < ℓ)

end StageType

/-! ### The stable labels as an evaluator -/

namespace Realization

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

/-- **The stable labels as an evaluator**: for a stably lawful realization that is exactly
consistent and covering, the stable sections are lawful (stable lawfulness) and compatible with
restriction (`stableOffset_comap`).  Modelhood of the stable candidate is not used. -/
noncomputable def stableLabelling (hR : R.IsConsistent) (hc : R.IsCovering)
    (hlaw : R.IsStablyLawful) : R.OccurrenceLabelling where
  label u t := R.stableSection u t
  isLawful _ u t h := hlaw u t h
  label_comap _ _ w q f hf i h := by
    by_cases ht : q.label (q.cellMap f i) = ⊤
    · rw [stableSection_of_eq_top (t := q.comap f hf) (d := i) ht, stableSection_of_eq_top ht]
      exact congrArg (Label.ofOffset _) (stableOffset_comap hR hc h f hf i)
    · rw [stableSection_of_ne_top (t := q.comap f hf) (d := i) ht, stableSection_of_ne_top ht]
      rfl

@[simp] theorem stableLabelling_label (hR : R.IsConsistent) (hc : R.IsCovering)
    (hlaw : R.IsStablyLawful) {n : ℕ} (u : Fin n ↪ M) (t : StageType.{u} (blockStage ξ) n) :
    (stableLabelling hR hc hlaw).label u t = R.stableSection u t :=
  rfl

/-- **The stable evaluation of a growth carrier**: in a model `R` at `λ_ξ`, let `w` be an
occurrence of `R` containing the tuple of `x` along `f`, and let a growth carrier over the type of
`w`, with donor scheme that of `D` along `f`,
recover the capped relation of `D` at `γ` from the stable section of `w`.  Then (R4) holds at
`(x, D, γ)`.  The carrier is realized in `R`; the stable labels are read on the realized tuple. -/
theorem stablyReceivesAt_of_growthCarrier (hR : R.IsModel)
    {x : (R.stableCandidate hR.isStablyLawful).Occurrence}
    {D : StageType.{u} (blockStage (ξ + 1)) (x.arity + 1)} {γ : Ordinal.{u}} (w : R.Occurrence)
    {f : Fin x.arity ↪ Fin w.arity} (hf : f.trans w.tuple = x.tuple)
    (G : GrowthCarrier w.type.toScheme D.toScheme f)
    (hrec : G.Recovers (R.stableSection w.tuple w.type) (CappedRelation D γ)) :
    R.StablyReceivesAt hR.isStablyLawful x D γ := by
  obtain ⟨u, hu, -, s, hs, hsD, hl⟩ := G.exists_recovered hR
    (stableLabelling hR.isConsistent hR.isCovering hR.isStablyLawful) w
    (G.nonempty_cofaces_inter_saturationFamily_of_isSuccPrelimit (isSuccPrelimit_blockStage ξ) rfl)
    hrec
  exact ⟨u, hu.trans hf, R.stableType hR.isStablyLawful u s hs, stableCandidate_eval_of_eval hs,
    hsD, hl⟩

end Realization

/-! ### Stable growth carriers are stable recovery schemes -/

namespace GrowthCarrier

variable {ξ : Ordinal.{u}} {m k : ℕ}

/-- **A growth carrier recovering the capped relation is a stable recovery scheme**: every stage
type at `λ_{ξ+1}` on the carrier with face `T⁺` along the first points is a lawful section of the
carrier's rows agreeing with `T⁺` on the context face, so its face along `f` followed by the new
point satisfies the capped relation. -/
theorem isStableRecoveryScheme {Tp : StageType.{u} (blockStage (ξ + 1)) m} {f : Fin k ↪ Fin m}
    {D : StageType.{u} (blockStage (ξ + 1)) (k + 1)} {γ : Ordinal.{u}}
    (G : GrowthCarrier Tp.toScheme D.toScheme f)
    (hrec : G.Recovers Tp.label (CappedRelation D γ)) :
    Tp.IsStableRecoveryScheme f D γ G.scheme := by
  obtain ⟨q, hq, hqE⟩ := G.nonempty_cofaces_inter_saturationFamily_of_isSuccPrelimit
    (isSuccPrelimit_blockStage ξ) (t := Tp.reduce (isSuccPrelimit_blockStage ξ)) rfl
  refine ⟨⟨q, hq, hqE⟩, fun Q' hQ' hface ↦ ?_⟩
  obtain ⟨S, lab, hwf, hcod, hlaw, hst⟩ := Q'
  change S = G.scheme at hQ'
  subst hQ'
  set Q' : StageType.{u} (blockStage (ξ + 1)) (m + 1) := ⟨G.scheme, lab, hwf, hcod, hlaw, hst⟩
  have hc : univ.map Fin.castSuccEmb ∈ Q'.toCellScheme.faces := G.context_mem
  have hctx : Q'.comap Fin.castSuccEmb hc = Tp := by
    rw [restrictFace_of_mem Q' _ hc] at hface
    exact Option.some_injective _ hface
  refine ⟨Q'.comap (extendByLast f) G.donor_mem, restrictFace_of_mem Q' _ G.donor_mem,
    G.comap_donor, fun i j hij ↦ hrec lab hlaw (fun i' j' hij' ↦ ?_) i j hij⟩
  exact StageType.label_congr hctx hij'

end GrowthCarrier

namespace StageType

variable {ξ : Ordinal.{u}}

variable (ξ) in
/-- **Stable growth carriers** for a calibration `C`, a finite statement about stage types (no
realization), open: every legal stage type `T⁺` at `λ_{ξ+1}` with `C T⁺ f D γ`, for a coface `D`
of its face along `f` (`0 < k`) and `γ < λ_{ξ+1}`, has a growth carrier over its scheme with donor
scheme that of `D` along `f` and recovery of the capped relation of
`D` at `γ` from the labels of `T⁺`.  The recovery quantifies over every lawful section of the
carrier's rows, with no stage bound. -/
def HasStableGrowthCarriers
    (C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop) : Prop :=
  ∀ ⦃m k : ℕ⦄ (Tp : StageType.{u} (blockStage (ξ + 1)) m) (f : Fin k ↪ Fin m)
    (P : StageType.{u} (blockStage (ξ + 1)) k), Tp.IsLegal → 0 < k →
    restrictFace f Tp = some P → ∀ D ∈ P.cofaces, ∀ γ : Ordinal.{u}, γ < blockStage (ξ + 1) →
      C Tp f D γ → ∃ G : GrowthCarrier Tp.toScheme D.toScheme f,
        G.Recovers Tp.label (CappedRelation D γ)

/-- **Stable growth carriers give stable recovery schemes** (`GrowthCarrier.isStableRecoveryScheme`)
for the same calibration. -/
theorem HasStableGrowthCarriers.hasStableRecoverySchemes
    {C : ∀ ⦃m k : ℕ⦄, StageType.{u} (blockStage (ξ + 1)) m → (Fin k ↪ Fin m) →
      StageType.{u} (blockStage (ξ + 1)) (k + 1) → Ordinal.{u} → Prop}
    (h : HasStableGrowthCarriers ξ C) : HasStableRecoverySchemes ξ C :=
  fun _ _ Tp f P hT hk hP D hD γ hγ hC ↦
    let ⟨G, hrec⟩ := h Tp f P hT hk hP D hD γ hγ hC
    ⟨G.scheme, G.isStableRecoveryScheme hrec⟩

end StageType

/-- **(R4) from stable growth carriers for the margin calibration**: stable growth carriers for
`StageType.GradedCapMarginCalibration` at every `ξ < ω₁`, a finite statement about stage types
(compiled from `StageType.hasLadderGrowthCarriersStableAtSeed_levels` through
`StageType.HasLadderGrowthCarriersStable.hasStableGrowthCarriers`), give (R4); the
acquisition of the calibration is compiled
(`Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin`). -/
theorem StableCappedReceiving.of_hasStableGrowthCarriers_gradedCapMargin
    (h : ∀ ξ < ω₁,
      StageType.HasStableGrowthCarriers.{0} ξ (StageType.GradedCapMarginCalibration.{0} ξ)) :
    StableCappedReceiving.{w} :=
  StableCappedReceiving.of_stableRecoveryContexts ⟨fun ξ hξ ↦ ⟨_,
    (h ξ hξ).hasStableRecoverySchemes, fun _ _ hR hnh hgrow ↦
      Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin hR hnh hgrow⟩⟩

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthRequests
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthReferenceCalibration
-- import VaughtConjecture.Continuation.GrowthStableCarrier

/-!
# Requests read through a cap: the calibration layer of the growth carrier

Roadmap, Layer 3 ((R3) and (R4), the recovered relation).  A growth carrier recovers, from a
section `s` of the context, a relation on the donor that is read through the **cap** `c` of the
context, of grade `N`: every donor cell is a **request** of one of three kinds.

* a **bottom request** `z`: `min (v z) (s c) = ⊥`;
* an **exact request** `f`, read through a **reference cell** `ρ f` of the context at an
  **offset** `off f`: `min (v f) (s c) = min (visibilityReplace N (off f) (s (ρ f))) (s c)`;
* a **high request** `y`, read through a **marker** `a` at the **marker offset** `R`:
  `min (visibilityReplace N R (s a)) (s c) ≤ min (v y) (s c)`.

This is the relation `StageType.GrowthRequests.CorrectAt s`.  It is the same for the two
evaluations; they differ only in the section `s`.

* **Actual labels** (`StageType.HollowReferenceCalibration'.exists_requests`): at the context of
  the hollow reference calibration the cap and the marker are labelled `⊤`, and the references
  `μ + r'` have `r' < N`; so the relation at the labels of the context is exactly
  `ℓ = d j`, the formal top included.
* **Stable labels** (`StageType.GrowthRequests.cappedRelation_of_correctAt`): when the cap's value
  exceeds `γ`, the exact reads are below the cap's value and equal the donor's ordinal labels, and
  the marker reads above `γ`, the relation gives the capped relation of (R4).

## Main statements

* `StageType.GrowthRequests.eq_bot_of_correctAt`, `eq_of_correctAt`, `lt_of_correctAt`: the three
  reads.
* `StageType.HollowReferenceCalibration'.exists_requests`: requests at the hollow reference
  calibration whose relation at the context's labels is exact recovery.
* `StageType.GrowthRequests.cappedRelation_of_correctAt`: the capped relation from the requests.

## References

Visibility replacement is [Kni26, Definition 2.2.3]; the reading through a cap is the growth step
of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- **Requests** of a donor scheme `D` on `n + 1` points at a context `t'` on `k` points: a cap
and a marker of the context, a marker offset, the bottom, exact and high donor cells, and for each
exact cell a reference cell of the context and an offset. -/
structure GrowthRequests (t' : StageType.{u} α k) (D : Scheme.{u} (n + 1)) where
  /-- The cap; its grade is the threshold of the reads. -/
  cap : Fin t'.card
  /-- The marker. -/
  marker : Fin t'.card
  /-- The marker offset. -/
  markerOffset : ℕ
  /-- The bottom requests. -/
  bottoms : Set (Fin D.card)
  /-- The exact requests. -/
  exacts : Set (Fin D.card)
  /-- The high requests. -/
  highs : Set (Fin D.card)
  /-- The reference cell of an exact request. -/
  ref : Fin D.card → Fin t'.card
  /-- The offset of an exact request. -/
  offset : Fin D.card → ℕ

namespace GrowthRequests

variable {t' : StageType.{u} α k} {D : Scheme.{u} (n + 1)} (Q : GrowthRequests t' D)

/-- The threshold of the reads: the grade of the cap. -/
def threshold : ℕ := t'.toCellScheme.grade Q.cap

/-- The **exact read** at a donor cell from a section `s` of the context: the reference value with
its finite part replaced by the offset at the threshold, capped by the cap's value. -/
noncomputable def readExact (s : Fin t'.card → Label.{u}) (j : Fin D.card) : Label.{u} :=
  min (visibilityReplace Q.threshold (Q.offset j) (s (Q.ref j))) (s Q.cap)

/-- The **marker read** from a section `s` of the context. -/
noncomputable def readMarker (s : Fin t'.card → Label.{u}) : Label.{u} :=
  min (visibilityReplace Q.threshold Q.markerOffset (s Q.marker)) (s Q.cap)

/-- The **relation of the requests** at a donor cell `j` and a label `ℓ`, from a section `s` of
the context. -/
def CorrectAt (s : Fin t'.card → Label.{u}) (j : Fin D.card) (ℓ : Label.{u}) : Prop :=
  (j ∈ Q.bottoms → min ℓ (s Q.cap) = ⊥) ∧ (j ∈ Q.exacts → min ℓ (s Q.cap) = Q.readExact s j) ∧
    (j ∈ Q.highs → Q.readMarker s ≤ min ℓ (s Q.cap))

variable {Q} {s : Fin t'.card → Label.{u}} {j : Fin D.card} {ℓ : Label.{u}}

/-- **The bottom read**: under a cap value other than `⊥`, a bottom request is read as `⊥`. -/
theorem eq_bot_of_correctAt (h : Q.CorrectAt s j ℓ) (hj : j ∈ Q.bottoms) (hc : s Q.cap ≠ ⊥) :
    ℓ = ⊥ := by
  have h0 := h.1 hj
  rcases min_choice ℓ (s Q.cap) with he | he <;> rw [he] at h0
  · exact h0
  · exact absurd h0 hc

/-- **The exact read**: an exact request whose read value `a` is below the cap's value is read as
`a`. -/
theorem eq_of_correctAt (h : Q.CorrectAt s j ℓ) (hj : j ∈ Q.exacts) {a : Label.{u}}
    (ha : Q.readExact s j = a) (hlt : a < s Q.cap) : ℓ = a := by
  have h0 := (h.2.1 hj).trans ha
  rcases le_total ℓ (s Q.cap) with hle | hle
  · rwa [min_eq_left hle] at h0
  · rw [min_eq_right hle] at h0
    exact absurd h0 hlt.ne'

/-- **The high read**: a high request is read above every label below the marker read. -/
theorem lt_of_correctAt (h : Q.CorrectAt s j ℓ) (hj : j ∈ Q.highs) {a : Label.{u}}
    (ha : a < Q.readMarker s) : a < ℓ :=
  ha.trans_le ((h.2.2 hj).trans (min_le_left _ _))

/-- **Visibility replacement in a block**: in the block of `μ`, zero or a limit, a label `μ + r`
with `r` below the threshold `N` is replaced by `μ + m`. -/
theorem visibilityReplace_add_natCast {μ : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ) {N r : ℕ}
    (hr : r < N) (m : ℕ) :
    visibilityReplace N m (((μ + r : Ordinal.{u})) : Label.{u}) =
      ((μ + m : Ordinal.{u}) : Label.{u}) := by
  rw [visibilityReplace_coe, Ordinal.visibilityReplace_add hμ, Ordinal.visibilityReplace_natCast]
  simp [hr]

end GrowthRequests

/-! ### The actual evaluation: exact recovery -/

/-- **Requests at the hollow reference calibration**: at a context `t'` calibrated along `h` for
`d`, some requests on the scheme of `d` have, at the labels of `t'`, exactly the relation
`ℓ = d j`, the formal top included: bottom cells are bottom requests, cells labelled `⊤` are high
requests read through the marker (labelled `⊤`), and every other cell `μ + m` is an exact request
read through its reference cell `μ + r'`, `r' < N`, at the offset `m`. -/
theorem HollowReferenceCalibration'.exists_requests {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)}
    (hC : HollowReferenceCalibration' t' h d) :
    ∃ Q : GrowthRequests t' d.toScheme, t'.label Q.cap = ⊤ ∧
      ∀ j ℓ, Q.CorrectAt t'.label j ℓ ↔ ℓ = d.label j := by
  classical
  obtain ⟨jj, g, h₀, c, r, -, hmc, hoff, -, href⟩ := hC
  have hcap : t'.label c = ⊤ := hmc.1.2.1
  have hmark : t'.label r = ⊤ := hmc.2.1.1
  -- references and offsets, for the ordinal labels
  have hsel : ∀ j : Fin d.card, ∃ (a : Fin t'.card) (m : ℕ), ∀ o : Ordinal.{u},
      d.label j = o → visibilityReplace (t'.toCellScheme.grade c) m (t'.label a) = o := by
    intro j
    by_cases hj : ∃ o : Ordinal.{u}, d.label j = o
    · obtain ⟨o, ho⟩ := hj
      obtain ⟨μ, m, r', a, hμ, hom, -, ha, hal⟩ := href j o ho
      have hr' : r' < t'.toCellScheme.grade c := hoff a ha μ r' hμ hal
      refine ⟨a, m, fun o' ho' ↦ ?_⟩
      have : o' = o := WithTop.coe_injective (WithBot.coe_injective (ho'.symm.trans ho))
      rw [this, hal, hom, GrowthRequests.visibilityReplace_add_natCast hμ hr']
    · exact ⟨c, 0, fun o ho ↦ absurd ⟨o, ho⟩ hj⟩
  choose a m ham using hsel
  let Q : GrowthRequests t' d.toScheme :=
    { cap := c, marker := r, markerOffset := jj + 1, bottoms := {j | d.label j = ⊥},
      exacts := {j | d.label j ≠ ⊥ ∧ d.label j ≠ ⊤}, highs := {j | d.label j = ⊤}, ref := a,
      offset := m }
  refine ⟨Q, hcap, fun j ℓ ↦ ?_⟩
  have hQc : t'.label Q.cap = ⊤ := hcap
  have hQm : t'.label Q.marker = ⊤ := hmark
  simp only [GrowthRequests.CorrectAt, hQc, min_top_right]
  induction hd : d.label j using Label.recBotCoeTop with
  | bot => simp [Q, hd]
  | top =>
    have hr : Q.readMarker t'.label = ⊤ := by
      simp [GrowthRequests.readMarker, hQc, hQm]
    simp [Q, hd, hr]
  | coe o =>
    have hr : Q.readExact t'.label j = o := by
      simp only [GrowthRequests.readExact, hQc, min_top_right]
      exact ham j o hd
    have hb : (o : Label.{u}) ≠ ⊥ := WithBot.coe_ne_bot
    have ht : (o : Label.{u}) ≠ ⊤ := by simp
    simp [Q, hd, hr, hb, ht]

/-! ### The stable evaluation: capped recovery -/

/-- **The capped relation from the requests**: if the cap's value of a section `s` exceeds `γ`,
the bottom cells of a donor `D` are bottom requests, each ordinal label `o` of `D` is an exact
request read as `o` below the cap's value, and each cell labelled `⊤` is a high request with a
marker read above `γ`, then the relation of the requests at `s` gives the capped relation of
`D` at `γ`. -/
theorem GrowthRequests.cappedRelation_of_correctAt {β : Ordinal.{u}} {D : StageType.{u} β (n + 1)}
    {t' : StageType.{u} α k} (Q : GrowthRequests t' D.toScheme) {s : Fin t'.card → Label.{u}}
    {γ : Ordinal.{u}} (hcap : (γ : Label.{u}) < s Q.cap)
    (hbot : ∀ j, D.label j = ⊥ → j ∈ Q.bottoms)
    (hex : ∀ j (o : Ordinal.{u}), D.label j = o →
      j ∈ Q.exacts ∧ Q.readExact s j = o ∧ (o : Label.{u}) < s Q.cap)
    (hhigh : ∀ j, D.label j = ⊤ → j ∈ Q.highs ∧ (γ : Label.{u}) < Q.readMarker s)
    {j : Fin D.card} {ℓ : Label.{u}} (h : Q.CorrectAt s j ℓ) : CappedRelation D γ j ℓ := by
  have hc : s Q.cap ≠ ⊥ := ne_bot_of_gt hcap
  refine ⟨fun hne ↦ ?_, fun htop ↦ ?_⟩
  · induction hd : D.label j using Label.recBotCoeTop with
    | bot => exact eq_bot_of_correctAt h (hbot j hd) hc
    | top => exact absurd hd hne
    | coe o =>
      obtain ⟨hj, hr, hlt⟩ := hex j o hd
      exact eq_of_correctAt h hj hr hlt
  · obtain ⟨hj, hlt⟩ := hhigh j htop
    exact lt_of_correctAt h hj hlt

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthAdmittedStep
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthRequests

/-!
# The admitted step of the growth construction: the reads below the cap

Roadmap, Layer 3 ((R3) and (R4), the controllers at the activation grade).  A profile of the
growth amalgam is a section `s` of the context with a labelling `v` of the donor; it is **admitted
by the requests** (`StageType.GrowthRequests.Admits`) when, if `s` has the bottom class of the
context below the cap and a cap value other than `⊥`, `v` reads the requests from `s`.  The
controllers at the activation grade are the admitted profiles; the capped lift from the context
face into them (the catalogue step of `VaughtConjecture.Extension.TowerCatalogueLayer` for this
predicate) asks: if `(s, v)` agrees with an admitted profile `(s', v')` capped at a cap `h > ⊥`,
some admitted profile extends `s`, agreeing with `(s', v')` capped at `h`.

**The reads one by one** (`StageType.GrowthRequests.admits_of_min_eq_of_lt`).  When the cap value
`c` of `s` is below `h`, capped agreement at `h` gives agreement capped at `c`; the bottom class
and `c` itself pass from `s` to `s'`; and every read of the requests is capped at `c`: the bottom
read trivially, the exact read and the marker read because visibility replacement at the threshold
commutes with capping at the cap value, self-visible at the threshold.  So every profile agreeing
with an admitted one capped above its cap value is admitted, with no condition on the donor
values above the cap value: **the admitted step holds below the cap value**.

**Invariance under the orbit code** (`StageType.GrowthRequests.Admits.map`,
`StageType.GrowthRequests.Admits.orbitMap`): the catalogue step asks admission of the orbit code
of the extension; the orbit map at a grade at least the threshold is monotone, bottom exactly at
bottom, and commutes with visibility replacement there, so it keeps admission.

**Above the cap value** (`h ≤ c`) the reads of `s` and of `s'` agree only capped at `h`, while the
requests read the donor below `c`: an exact read `visibilityReplace N i (s ρ)` with a value in
`[h, c)` is prescribed at the donor cell, and the donor values of the extension above `h` are not
determined by the capped agreement.  So the admitted step above the cap value asks for a lawful
donor completion of the context section with the request reads prescribed below the cap value: the
request lift of `GrowthCarrier.exists_requestLift_of_cappedLift` at the cap `h`.  This case is
open.

## References

Visibility replacement is [Kni26, Definition 2.2.3]; the controllers of the growth step are those
of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType.GrowthRequests

variable {α : Ordinal.{u}} {n k : ℕ} {t' : StageType.{u} α k} {D : Scheme.{u} (n + 1)}
  (Q : GrowthRequests t' D)

/-- A profile `(s, v)` is **admitted by the requests**: if `s` reads no cell of the context below
the cap as `⊥` unless the context does, and reads the cap above `⊥`, then `v` reads the requests
from `s`. -/
def Admits (s : Fin t'.card → Label.{u}) (v : Fin D.card → Label.{u}) : Prop :=
  (∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap), s x = ⊥ → t'.label x = ⊥) →
    s Q.cap ≠ ⊥ → ∀ j, Q.CorrectAt s j (v j)

variable {Q}

/-- Capped agreement at `h` gives capped agreement at every `c ≤ h`. -/
theorem min_eq_min_of_le {x y h c : Label.{u}} (hxy : min x h = min y h) (hc : c ≤ h) :
    min x c = min y c := by
  rw [← min_eq_right hc, ← min_assoc, hxy, min_assoc]

/-- **The admitted step below the cap value.**  If `(s, v)` agrees with an admitted profile
`(s', v')` capped at `h > ⊥`, and the cap value of `s` is below `h` and self-visible at the
threshold, with the offsets at most the threshold, then `(s, v)` is admitted. -/
theorem admits_of_min_eq_of_lt {s s' : Fin t'.card → Label.{u}} {v v' : Fin D.card → Label.{u}}
    (hadm : Q.Admits s' v') {h : Label.{u}} (hh : h ≠ ⊥)
    (hs : ∀ x, min (s x) h = min (s' x) h) (hv : ∀ j, min (v j) h = min (v' j) h)
    (hlt : s Q.cap < h) (hvis : IsSelfVisible Q.threshold (s Q.cap))
    (hoff : ∀ j ∈ Q.exacts, Q.offset j ≤ Q.threshold) (hR : Q.markerOffset ≤ Q.threshold) :
    Q.Admits s v := by
  intro hclass hcap j
  set c := s Q.cap with hc
  -- the cap values agree
  have hcc : s' Q.cap = c := by
    have h1 := hs Q.cap
    rw [min_eq_left hlt.le] at h1
    rcases le_total (s' Q.cap) h with hle | hle
    · rw [min_eq_left hle] at h1; exact h1.symm
    · rw [min_eq_right hle] at h1; exact absurd h1 hlt.ne
  -- capped agreement at `c`
  have hsc (x) : min (s x) c = min (s' x) c := min_eq_min_of_le (hs x) hlt.le
  have hvc (j) : min (v j) c = min (v' j) c := min_eq_min_of_le (hv j) hlt.le
  -- the bottom class passes to `s'`
  have hbot (x) : s x = ⊥ ↔ s' x = ⊥ := by
    have h1 := hs x
    constructor
    · intro hx
      rw [hx, min_eq_left bot_le] at h1
      rcases min_eq_bot.mp h1.symm with h' | h'
      · exact h'
      · exact absurd h' hh
    · intro hx
      rw [hx, min_eq_left bot_le] at h1
      rcases min_eq_bot.mp h1 with h' | h'
      · exact h'
      · exact absurd h' hh
  have hA := hadm (fun x hx hx' ↦ hclass x hx ((hbot x).mpr hx')) (by rw [hcc]; exact hcap) j
  -- the reads agree
  have hread (x : Fin t'.card) (i : ℕ) (hi : i ≤ Q.threshold) :
      min (visibilityReplace Q.threshold i (s x)) c =
        min (visibilityReplace Q.threshold i (s' x)) c := by
    rw [← visibilityReplace_min_of_isSelfVisible hi hvis, hsc,
      visibilityReplace_min_of_isSelfVisible hi hvis]
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · rw [hvc, ← hcc]
    exact hA.1 hz
  · rw [hvc, readExact, ← hc, hread _ _ (hoff j hf), ← hcc]
    exact hA.2.1 hf
  · rw [readMarker, ← hc, hread _ _ hR, hvc, ← hcc]
    exact hA.2.2 hy

/-- **The admitted step at or below the cap value of the new section**: if `(s, v)` agrees with an
admitted `(s', v')` capped at `h > ⊥`, and the cap value `c` of `s` is at most `h` and
self-visible at the threshold, then `(s, v)` is admitted: the cap value of `s'` is at least `c`,
and every read of the requests at `s'` capped at `c` is the read at `s`. -/
theorem admits_of_min_eq_of_le {s s' : Fin t'.card → Label.{u}} {v v' : Fin D.card → Label.{u}}
    (hadm : Q.Admits s' v') {h : Label.{u}} (hh : h ≠ ⊥)
    (hs : ∀ x, min (s x) h = min (s' x) h) (hv : ∀ j, min (v j) h = min (v' j) h)
    (hle : s Q.cap ≤ h) (hvis : IsSelfVisible Q.threshold (s Q.cap))
    (hoff : ∀ j ∈ Q.exacts, Q.offset j ≤ Q.threshold) (hR : Q.markerOffset ≤ Q.threshold) :
    Q.Admits s v := by
  intro hclass hcap j
  set c := s Q.cap with hc
  have hcc : c ≤ s' Q.cap := by
    have h1 := hs Q.cap
    rw [min_eq_left hle] at h1
    exact h1.trans_le (min_le_left _ _)
  have hsc (x) : min (s x) c = min (s' x) c := min_eq_min_of_le (hs x) hle
  have hvc (j) : min (v j) c = min (v' j) c := min_eq_min_of_le (hv j) hle
  have hbot (x) : s x = ⊥ ↔ s' x = ⊥ := by
    have h1 := hs x
    constructor
    · intro hx
      rw [hx, min_eq_left bot_le] at h1
      rcases min_eq_bot.mp h1.symm with h' | h'
      · exact h'
      · exact absurd h' hh
    · intro hx
      rw [hx, min_eq_left bot_le] at h1
      rcases min_eq_bot.mp h1 with h' | h'
      · exact h'
      · exact absurd h' hh
  have hA := hadm (fun x hx hx' ↦ hclass x hx ((hbot x).mpr hx'))
    (fun h0 ↦ hcap (le_bot_iff.mp (h0 ▸ hcc))) j
  have hread (x : Fin t'.card) (i : ℕ) (hi : i ≤ Q.threshold) :
      min (visibilityReplace Q.threshold i (s x)) c =
        min (visibilityReplace Q.threshold i (s' x)) c := by
    rw [← visibilityReplace_min_of_isSelfVisible hi hvis, hsc,
      visibilityReplace_min_of_isSelfVisible hi hvis]
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · rw [hvc, ← min_eq_right hcc, ← min_assoc, hA.1 hz, min_eq_left bot_le]
  · have h1 := hA.2.1 hf
    rw [readExact] at h1 ⊢
    rw [← hc, hvc, hread _ _ (hoff j hf), ← min_eq_right hcc, ← min_assoc, h1, min_assoc]
  · have h1 := hA.2.2 hy
    rw [readMarker] at h1 ⊢
    rw [← hc, hread _ _ hR, hvc]
    calc min (visibilityReplace Q.threshold Q.markerOffset (s' Q.marker)) c
        = min (min (visibilityReplace Q.threshold Q.markerOffset (s' Q.marker)) (s' Q.cap)) c := by
          rw [min_assoc, min_eq_right hcc]
      _ ≤ min (min (v' j) (s' Q.cap)) c := min_le_min_right _ h1
      _ = min (v' j) c := by rw [min_assoc, min_eq_right hcc]

/-- **Admission is invariant under a relabelling of the values** by a monotone map that is bottom
exactly at bottom and commutes with visibility replacement at the threshold with values at most the
threshold: the reads of the requests are minima and visibility replacements of the values. -/
theorem Admits.map {s : Fin t'.card → Label.{u}} {v : Fin D.card → Label.{u}}
    (hadm : Q.Admits s v) {Ψ : Label.{u} → Label.{u}} (hΨ : Monotone Ψ)
    (hΨb : ∀ x, Ψ x = ⊥ ↔ x = ⊥)
    (hΨv : ∀ i ≤ Q.threshold, ∀ x, Ψ (visibilityReplace Q.threshold i x) =
      visibilityReplace Q.threshold i (Ψ x))
    (hoff : ∀ j ∈ Q.exacts, Q.offset j ≤ Q.threshold) (hR : Q.markerOffset ≤ Q.threshold) :
    Q.Admits (Ψ ∘ s) (Ψ ∘ v) := by
  intro hclass hcap j
  have hA := hadm (fun x hx hx' ↦ hclass x hx ((hΨb _).mpr hx'))
    (fun h ↦ hcap ((hΨb _).mpr h)) j
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · change min (Ψ (v j)) (Ψ (s Q.cap)) = ⊥
    rw [← hΨ.map_min, hA.1 hz]
    exact (hΨb ⊥).mpr rfl
  · change min (Ψ (v j)) (Ψ (s Q.cap)) =
      min (visibilityReplace Q.threshold (Q.offset j) (Ψ (s (Q.ref j)))) (Ψ (s Q.cap))
    have h1 := hA.2.1 hf
    rw [readExact] at h1
    rw [← hΨ.map_min, h1, ← hΨv _ (hoff j hf), hΨ.map_min]
  · change min (visibilityReplace Q.threshold Q.markerOffset (Ψ (s Q.marker))) (Ψ (s Q.cap)) ≤
      min (Ψ (v j)) (Ψ (s Q.cap))
    have h1 := hA.2.2 hy
    rw [readMarker] at h1
    rw [← hΨv _ hR, ← hΨ.map_min, ← hΨ.map_min]
    exact hΨ h1

/-- **Admission is invariant under the orbit code** at a grade at least the threshold: the orbit
map of a labelling is a witness with the step suppressor (`Label.isWitness_orbitMap`), bottom
exactly at bottom. -/
theorem Admits.orbitMap {s : Fin t'.card → Label.{u}} {v : Fin D.card → Label.{u}}
    (hadm : Q.Admits s v) {K : ℕ} (hK : Q.threshold ≤ K) {ι : Type*} [Fintype ι]
    (w : ι → Label.{u}) (hoff : ∀ j ∈ Q.exacts, Q.offset j ≤ Q.threshold)
    (hR : Q.markerOffset ≤ Q.threshold) :
    Q.Admits (orbitMap K w ∘ s) (orbitMap K w ∘ v) :=
  hadm.map (monotone_orbitMap K w) (fun _ ↦ orbitMap_eq_bot_iff)
    (fun i hi x ↦ (isWitness_orbitMap K w).visibilityReplace_comm x _
      (by rw [stepSuppressor_of_le hK]; exact le_top) i hi) hoff hR

end StageType.GrowthRequests

end VaughtConjecture

end

-- VaughtConjecture.Extension.CappedDecoder
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CapTransport
-- import VaughtConjecture.Stage.Scheme
-- import VaughtConjecture.Label.StepWitness

/-!
# The capped decoder of a section at the cap

Roadmap, Layer 3 (the decoders of the constructions of 3.3: the LOW step of (R2) and the relative
lift of the growth construction of (R3) and (R4)).

Let `u` be a lawful section of a scheme and `c` a cell of grade `N`.  Locality at `c` gives a
witness `(g, σ)` with `min (u d) (u c) = min (σ (row_c d)) (g (grade d))` for every cell `d` below
`c`.  The **capped decoder** `θ x = min (min (σ x) (g N)) (u c)`
(`Scheme.exists_cappedDecoder`):

* sends the row of `c` to the section capped at `u c`: `θ (row_c d) = min (u d) (u c)` for every
  `d` below `c`;
* is bounded by `u c`, fixes `⊥`, is monotone;
* commutes with visibility replacement at **every** threshold `k ≤ N` with every value `i ≤ k`,
  unconditionally: below the suppressor at `N` the witness commutes since `g N ≤ g k`; above it
  the value `g N` is kept, by `Label.IsWitness.lt_apply_visibilityReplace`
  or by the crossing lemma `Label.IsSelfVisible.le_visibilityReplace_iff` at `k < N`, and by
  `Label.IsWitness.min_visibilityReplace` at `k = N`; capping at `u c`, self-visible at `N`,
  commutes with visibility replacement at `k ≤ N`.

So `θ` is a witness bounded by the grade `N` (`Label.IsWitness` with `Label.stepSuppressor N`),
the form in which lawfulness is transported (`CellScheme.Rows.IsLawful.map_of_bot_iff`).  The LOW
step reads the donor face at a cap through it (`VaughtConjecture.Continuation.LowStepTie`), and so
does the donor of the growth construction.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.

## References

Locality and witnesses are [Kni26, Definition 2.3.9 and Definition 2.5.12].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Label

/-- **The capped controller map commutes with visibility replacement**: for a witness `(g, σ)`,
`x ↦ min (σ x) (g N)` commutes with visibility replacement at `N` with every value `i ≤ N`. -/
theorem IsWitness.min_visibilityReplace {g : ℕ → Label.{u}}
    {σ : Label.{u} → Label.{u}} (hw : IsWitness g σ) {N i : ℕ} (hi : i ≤ N) (x : Label.{u}) :
    min (σ (visibilityReplace N i x)) (g N) = visibilityReplace N i (min (σ x) (g N)) := by
  by_cases hx : σ x ≤ g N
  · rw [hw.visibilityReplace_comm x N hx i hi, min_eq_left hx,
      min_eq_left (visibilityReplace_le_of_le hi (hw.isSelfVisible N) hx)]
  · have hlt := hw.lt_apply_visibilityReplace (not_le.mp hx) hi
    rw [min_eq_right hlt.le, min_eq_right (not_le.mp hx).le,
      (hw.isSelfVisible N).visibilityReplace_eq]

/-- **A capped witness commutes with visibility replacement below the cap's threshold**: for a
witness `(g, σ)` and `k ≤ N`, `x ↦ min (σ x) (g N)` commutes with visibility replacement at `k`
with every value `i ≤ k`. -/
theorem IsWitness.min_visibilityReplace_of_le {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hw : IsWitness g σ) {N k i : ℕ} (hk : k ≤ N) (hi : i ≤ k) (x : Label.{u}) :
    min (σ (visibilityReplace k i x)) (g N) = visibilityReplace k i (min (σ x) (g N)) := by
  rcases hk.lt_or_eq with hlt | rfl
  swap
  · exact hw.min_visibilityReplace hi x
  have hgk : g N ≤ g k := hw.antitone hk
  have hvN : IsSelfVisible N (g N) := hw.isSelfVisible N
  have hvk : IsSelfVisible k (g N) := hvN.mono hk
  by_cases hx : σ x ≤ g N
  · rw [hw.visibilityReplace_comm x k (hx.trans hgk) i hi, min_eq_left hx,
      min_eq_left (visibilityReplace_le_of_le hi hvk hx)]
  · have hx' : g N < σ x := not_le.mp hx
    rw [min_eq_right hx'.le, hvk.visibilityReplace_eq]
    apply min_eq_right
    by_cases hxk : σ x ≤ g k
    · rw [hw.visibilityReplace_comm x k hxk i hi]
      obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
      exact (IsSelfVisible.le_visibilityReplace_iff hvN (by omega) hi (σ x)).mpr hx'.le
    · exact hgk.trans (hw.lt_apply_visibilityReplace (not_le.mp hxk) hi).le

end Label

namespace Scheme

variable {m : ℕ} {S : Scheme.{u} m}

/-- **The capped decoder of a lawful section at a cell `c` of grade `N`**: a monotone map fixing
`⊥`, bounded by `v c`, commuting with visibility replacement at every threshold `k ≤ N` with every
value `i ≤ k`, and sending the row of `c` at each cell `d` below `c` to `min (v d) (v c)`. -/
theorem exists_cappedDecoder {v : Fin S.card → Label.{u}} (hv : S.rows.IsLawful v)
    {c : Fin S.card} {N : ℕ} (hcN : S.toCellScheme.grade c = N) :
    ∃ θ : Label.{u} → Label.{u}, Monotone θ ∧ θ ⊥ = ⊥ ∧ (∀ x, θ x ≤ v c) ∧
      (∀ k ≤ N, ∀ i ≤ k, ∀ x, θ (visibilityReplace k i x) = visibilityReplace k i (θ x)) ∧
      (∀ x, θ x = ⊥ → ∀ k i, i ≤ k → θ (visibilityReplace k i x) = ⊥) ∧
      ∀ d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex c),
        θ (S.rowAt c d) = min (v d) (v c) := by
  obtain ⟨g, σ, hw, hq⟩ := hv.locality c
  have hcb : c ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex c) :=
    CellScheme.mem_below_gradedIndex _ c
  have hvc : IsSelfVisible N (v c) := hcN ▸ hv.orderly c
  have hqc := hq ⟨c, hcb⟩
  simp only [min_self] at hqc
  rw [hcN] at hqc
  -- `v c = min (σ (row_c c)) (g N)`
  have hvcg : v c ≤ g N := hqc ▸ min_le_right _ _
  refine ⟨fun x ↦ min (min (σ x) (g N)) (v c), fun x y hxy ↦
    min_le_min_right _ (min_le_min_right _ (hw.monotone hxy)), by simp [hw.map_bot],
    fun x ↦ min_le_right _ _, fun k hk i hi x ↦ ?_, fun x hx k i hi ↦ ?_, fun d hd ↦ ?_⟩
  · beta_reduce
    rw [hw.min_visibilityReplace_of_le hk hi,
      visibilityReplace_min_of_isSelfVisible hi (hvc.mono hk)]
  · beta_reduce at hx ⊢
    rcases min_eq_bot.mp hx with h | h
    · rcases min_eq_bot.mp h with h' | h'
      · rw [hw.apply_visibilityReplace_eq_bot h' k hi]; simp
      · rw [h']; simp
    · rw [h]; simp
  · have hqd := hq ⟨d, hd⟩
    simp only at hqd
    rw [← rowAt_of_mem hd] at hqd
    have hgd : g N ≤ g (S.toCellScheme.grade d) := by
      apply hw.antitone
      have := hd.2
      simp only [CellScheme.gradedIndex_snd] at this
      rw [hcN] at this
      exact this
    -- `min (v d) (v c) = min (σ (row d)) (g (grade d))`, which is at most `v c ≤ g N`
    have hle : min (v d) (v c) ≤ g N := (min_le_right _ _).trans hvcg
    have h1 : min (σ (S.rowAt c d)) (g N) = min (v d) (v c) := by
      apply le_antisymm
      · rw [hqd]
        refine le_min (min_le_left _ _) ((min_le_right _ _).trans hgd)
      · rw [hqd] at hle ⊢
        exact le_min (min_le_left _ _) hle
    beta_reduce
    rw [h1, min_assoc, min_self]

/-- **The capped decoder is a witness bounded by the grade `N`**: commuting with visibility
replacement at the thresholds `≤ N`, and above them its zero set is closed under every visibility
replacement (`Label.IsWitness.apply_visibilityReplace_eq_bot`). -/
theorem exists_cappedDecoder_isWitness {v : Fin S.card → Label.{u}} (hv : S.rows.IsLawful v)
    {c : Fin S.card} {N : ℕ} (hcN : S.toCellScheme.grade c = N) :
    ∃ θ : Label.{u} → Label.{u}, IsWitness (stepSuppressor N) θ ∧ (∀ x, θ x ≤ v c) ∧
      ∀ d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex c),
        θ (S.rowAt c d) = min (v d) (v c) := by
  obtain ⟨θ, hθm, hθb, hθle, hθv, hθz, hθr⟩ := exists_cappedDecoder hv hcN
  refine ⟨θ, ⟨(IsWitness.id_step N).antitone, (IsWitness.id_step N).isSelfVisible, hθb, hθm,
    fun x k hx i hi ↦ ?_⟩, hθle, hθr⟩
  by_cases hk : k ≤ N
  · exact hθv k hk i hi x
  · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
    rw [hx, visibilityReplace_bot]
    exact hθz x hx k i hi

end Scheme

namespace Scheme

open Finset Label
variable {n : ℕ} {S : Scheme.{u} n}

/-- **The capped decoder of a section lawful below a pair**, at a cell `c` below the pair of grade
`N`: a witness bounded by `N`, bounded by the label of `c`, reading the row of `c` as the section
capped at `c` (`Scheme.exists_cappedDecoder_isWitness` for sections lawful below a pair). -/
theorem exists_cappedDecoder_below {Y : Finset (Fin n) × ℕ} {w : Fin S.card → Label.{u}}
    (hw : S.rows.IsLawfulBelow Y fun d ↦ w d) {c : Fin S.card}
    (hcY : c ∈ S.toCellScheme.below Y) {N : ℕ} (hcN : S.toCellScheme.grade c = N) :
    ∃ θ : Label.{u} → Label.{u}, IsWitness (stepSuppressor N) θ ∧ (∀ x, θ x ≤ w c) ∧
      ∀ d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex c),
        θ (S.rowAt c d) = min (w d) (w c) := by
  obtain ⟨hord, hloc, -⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hw
  obtain ⟨g, σ, hwit, hq⟩ := hloc c hcY
  have hcb : c ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex c) :=
    CellScheme.mem_below_gradedIndex _ c
  have hvc : IsSelfVisible N (w c) := hcN ▸ hord c hcY
  have hqc := hq ⟨c, hcb⟩
  simp only [min_self] at hqc
  rw [hcN] at hqc
  have hvcg : w c ≤ g N := hqc ▸ min_le_right _ _
  refine ⟨fun x ↦ min (min (σ x) (g N)) (w c),
    ⟨(IsWitness.id_step N).antitone, (IsWitness.id_step N).isSelfVisible, by simp [hwit.map_bot],
      fun x y hxy ↦ min_le_min_right _ (min_le_min_right _ (hwit.monotone hxy)),
      fun x k hx i hi ↦ ?_⟩, fun x ↦ min_le_right _ _, fun d hd ↦ ?_⟩
  · by_cases hk : k ≤ N
    · rw [hwit.min_visibilityReplace_of_le hk hi,
        visibilityReplace_min_of_isSelfVisible hi (hvc.mono hk)]
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
      rw [hx, visibilityReplace_bot]
      rcases min_eq_bot.mp hx with h | h
      · rcases min_eq_bot.mp h with h' | h'
        · rw [hwit.apply_visibilityReplace_eq_bot h' k hi]; simp
        · rw [h']; simp
      · rw [h]; simp
  · have hqd := hq ⟨d, hd⟩
    simp only at hqd
    rw [← rowAt_of_mem hd] at hqd
    have hgd : g N ≤ g (S.toCellScheme.grade d) := by
      apply hwit.antitone
      have := hd.2
      simp only [CellScheme.gradedIndex_snd] at this
      rw [hcN] at this
      exact this
    have hle : min (w d) (w c) ≤ g N := (min_le_right _ _).trans hvcg
    have h1 : min (σ (S.rowAt c d)) (g N) = min (w d) (w c) := by
      apply le_antisymm
      · rw [hqd]
        exact le_min (min_le_left _ _) ((min_le_right _ _).trans hgd)
      · rw [hqd] at hle ⊢
        exact le_min (min_le_left _ _) hle
    beta_reduce
    rw [h1, min_assoc, min_self]

end Scheme

namespace Scheme

open Finset Label
variable {n : ℕ} {S : Scheme.{u} n}

/-- **Equal readings give equal capped values**: in a section lawful below `Y`, two cells read
alike by a cell `u` below `Y` carry the same label capped at the label of `u`. -/
theorem min_eq_min_of_rowAt_eq {Y : Finset (Fin n) × ℕ} {w : Fin S.card → Label.{u}}
    (hw : S.rows.IsLawfulBelow Y fun d ↦ w d) {u t v : Fin S.card}
    (huY : u ∈ S.toCellScheme.below Y)
    (ht : t ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u))
    (hv : v ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u))
    (hrow : S.rowAt u t = S.rowAt u v) : min (w t) (w u) = min (w v) (w u) := by
  obtain ⟨θ, -, -, hθ⟩ := exists_cappedDecoder_below hw huY rfl
  rw [← hθ t ht, ← hθ v hv, hrow]

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthRelativeLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthAdmittedStep
-- import VaughtConjecture.Extension.CappedDecoder

/-!
# The relative lift on the donor

Roadmap, Layer 3 ((R3) and (R4), the controllers of the growth construction for the small donor).

The growth carrier attaches the donor `d`, on the root and one new point, to the whole context
`t'` along the root.  Its controllers are **allowed pairs** (`StageType.GrowthRequests.Allowed`):
a lawful section `u` of the context, a lawful section `v` of the donor, equal on the root, with
`(u, v)` admitted by the requests.  The lifts from the context face ask the **relative lift on the
donor** (`StageType.GrowthRequests.HasRelativeLift`): from an allowed pair `(u, v)` and a lawful
section `u'` of the context agreeing with `u` capped at `γ`, some `v'` makes `(u', v')` allowed and
agrees with `v` capped at `γ`.  It is a lift on the donor alone: the context enters through one map
applied to one template.

## Main statements

* `StageType.IsLegal.cappedLift_root_top`: **donor bountifulness from the root to the top** — a
  legal donor lifts capped from its root face to its full face, at every cap self-visible at its
  arity.  The root must have a point.
* `StageType.GrowthRequests.correctAt_map`: **the template image reads the requests** — if a
  donor labelling `V` reads the requests from the cleaned cap row `e`, and `θ` is monotone, fixes
  `⊥`, commutes with visibility replacement at the threshold, and sends `e` at the cap, the
  references and the marker to `u'` capped at its cap value, then `θ ∘ V` reads the requests from
  `u'`.  With the capped decoder of `u'` at the cap (`Scheme.exists_cappedDecoder`) this is case 3
  of the relative lift; lawfulness of `θ ∘ V` is the transport of lawfulness through a witness
  with the bottom pattern of a lawful companion (`CellScheme.Rows.IsLawful.map_of_bot_iff`).
* `StageType.GrowthRequests.HasTemplate`: a lawful donor template reading the requests from the
  cleaned cap row, equal to it on the root, `⊥` at the bottom requests, with the frame
  inequalities; `StageType.GrowthRequests.Calibrated`: the shape of the requests it is used with.
* `StageType.GrowthRequests.HasRelativeLift`: the relative lift (proved from the template in
  `Continuation/GrowthRelativeLiftCases.lean`).

## References

The relative lift is the growth step of [Kni26, §4]; bountifulness is [Kni26, Definition 2.5.14].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- **Donor bountifulness from the root to the top**: a legal stage type on `n + 1` points whose
first `n` points span a closed face, with `0 < n`, lifts capped from the root face at the grade `n`
to the full face at the grade `n + 1`. -/
theorem IsLegal.cappedLift_root_top {d : StageType.{u} α (n + 1)} (hd : d.IsLegal)
    (hface : univ.map Fin.castSuccEmb ∈ d.toCellScheme.faces) (hn : 0 < n) :
    d.rows.CappedLift (X := (univ.map Fin.castSuccEmb, n))
      (Y := ((univ : Finset (Fin (n + 1))), n + 1)) ⟨subset_univ _, Nat.le_succ n⟩ :=
  hd.isBountiful.cappedLift ⟨hface, hn, by simp⟩ ⟨d.univ_mem_faces, Nat.succ_pos n, by simp⟩ _

namespace GrowthRequests

variable {t' : StageType.{u} α k} {D : Scheme.{u} (n + 1)} (Q : GrowthRequests t' D)

/-- **The template image reads the requests.**  Let `ℓ` read the requests from `e` at `j`, and let
`θ` be monotone, fix `⊥`, commute with visibility replacement at the threshold with the values at
most the threshold, and send `e` at the cap, at the reference of `j` and at the marker to `s`
capped at `s Q.cap`, which is self-visible at the threshold.  Then `θ ℓ` reads the requests from
`s` at `j`. -/
theorem correctAt_map {e s : Fin t'.card → Label.{u}} {j : Fin D.card} {ℓ : Label.{u}}
    (h : Q.CorrectAt e j ℓ) {θ : Label.{u} → Label.{u}} (hθ : Monotone θ) (hθb : θ ⊥ = ⊥)
    (hθv : ∀ i ≤ Q.threshold, ∀ x, θ (visibilityReplace Q.threshold i x) =
      visibilityReplace Q.threshold i (θ x))
    (hcap : θ (e Q.cap) = s Q.cap)
    (href : j ∈ Q.exacts → θ (e (Q.ref j)) = min (s (Q.ref j)) (s Q.cap))
    (hmk : θ (e Q.marker) = min (s Q.marker) (s Q.cap))
    (hvis : IsSelfVisible Q.threshold (s Q.cap)) (hoff : j ∈ Q.exacts → Q.offset j ≤ Q.threshold)
    (hR : Q.markerOffset ≤ Q.threshold) : Q.CorrectAt s j (θ ℓ) := by
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hcap, ← hθ.map_min, h.1 hz, hθb]
  · rw [← hcap, ← hθ.map_min, h.2.1 hf, readExact, hθ.map_min, hθv _ (hoff hf), href hf, hcap,
      readExact, ← visibilityReplace_min_of_isSelfVisible (hoff hf) hvis, min_assoc, min_self,
      visibilityReplace_min_of_isSelfVisible (hoff hf) hvis]
  · have h1 := hθ (h.2.2 hy)
    rw [readMarker, hθ.map_min, hθv _ hR, hmk, hcap, hθ.map_min, hcap,
      ← visibilityReplace_min_of_isSelfVisible hR hvis, min_assoc, min_self,
      visibilityReplace_min_of_isSelfVisible hR hvis] at h1
    exact h1

/-- **The root lift on the donor**: a legal donor `d` with root face `p` (`0 < n`), a lawful
section `v` of `d`, a lawful section `ρ` of `p` agreeing with `v` on the root capped at a cap `γ`
self-visible at `n + 1`: some lawful section of `d` is `ρ` on the root and agrees with `v` capped
at `γ`.  Bountifulness of `d` from the root face to the full face
(`StageType.IsLegal.cappedLift_root_top`), with the root face read through the lower embedding of
the face. -/
theorem _root_.VaughtConjecture.StageType.IsLegal.exists_rootLift {d : StageType.{u} α (n + 1)}
    (hd : d.IsLegal) (hn : 0 < n)
    {p : StageType.{u} α n} (hdp : restrictFace Fin.castSuccEmb d = some p)
    {v : Fin d.card → Label.{u}} (hv : d.rows.IsLawful v) {ρ : Fin p.card → Label.{u}}
    (hρ : p.rows.IsLawful ρ) {γ : Label.{u}} (hγ : IsSelfVisible (n + 1) γ)
    (hag : ∀ i, min (ρ i) γ = min (v (d.faceCell hdp i)) γ) :
    ∃ v' : Fin d.card → Label.{u}, d.rows.IsLawful v' ∧ (∀ i, v' (d.faceCell hdp i) = ρ i) ∧
      ∀ j, min (v' j) γ = min (v j) γ := by
  classical
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff d _).mp hdp
  set X : Finset (Fin (n + 1)) × ℕ := (univ.map Fin.castSuccEmb, n)
  set Y : Finset (Fin (n + 1)) × ℕ := ((univ : Finset (Fin (n + 1))), n + 1)
  have hXY : X ≤ Y := ⟨subset_univ _, Nat.le_succ n⟩
  have hφ := d.toScheme.isLowerEmbedding_comap Fin.castSuccEmb
  have himg : d.toScheme.cellMap Fin.castSuccEmb ''
      (d.toScheme.comap Fin.castSuccEmb).toCellScheme.below
        ((univ : Finset (Fin n)), n) = d.toCellScheme.below X := by
    rw [Scheme.image_cellMap_below]
    rfl
  -- the root section, as a labelling of the cells below the root face
  let r : d.toCellScheme.below X → Label.{u} := fun x ↦ ρ ((hφ.belowEquiv himg).symm x).1
  have hr : d.rows.IsLawfulBelow X r := by
    rw [← CellScheme.Rows.isLawfulBelow_comap_iff hφ himg]
    have h1 : (d.rows.comap hφ).IsLawfulBelow ((univ : Finset (Fin n)), n) fun x ↦ ρ x.1 :=
      hρ.isLawfulBelow _
    convert h1 using 1
    funext x
    simp [r]
  -- the cell of the root at a cell of the face
  have hsymm (i : Fin (d.comap Fin.castSuccEmb hf).card)
      (hi : i ∈ (d.toScheme.comap Fin.castSuccEmb).toCellScheme.below ((univ : Finset (Fin n)), n))
      (hm : d.toScheme.cellMap Fin.castSuccEmb i ∈ d.toCellScheme.below X) :
      ((hφ.belowEquiv himg).symm ⟨_, hm⟩).1 = i := by
    have : (hφ.belowEquiv himg) ⟨i, hi⟩ = ⟨_, hm⟩ := Subtype.ext rfl
    rw [← this, Equiv.symm_apply_apply]
  have hfc (i : Fin (d.comap Fin.castSuccEmb hf).card) :
      d.faceCell hdp i = d.toScheme.cellMap Fin.castSuccEmb i := rfl
  have hface (i : Fin (d.comap Fin.castSuccEmb hf).card) :
      i ∈ (d.toScheme.comap Fin.castSuccEmb).toCellScheme.below ((univ : Finset (Fin n)), n) :=
    ⟨subset_univ _, (d.comap Fin.castSuccEmb hf).grade_le i⟩
  have hmem (i : Fin (d.comap Fin.castSuccEmb hf).card) :
      d.toScheme.cellMap Fin.castSuccEmb i ∈ d.toCellScheme.below X := by
    rw [← himg]
    exact ⟨i, hface i, rfl⟩
  have hlift := hd.cappedLift_root_top hf hn
  obtain ⟨q', hq', hq'cap, hq'r⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists hXY).mp
    hlift γ hγ r (fun x ↦ v x) hr (hv.isLawfulBelow _) (fun x ↦ by
      obtain ⟨x, hx⟩ := x
      rw [← himg] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [r]
      rw [hsymm i hi (hmem i), hag i]
      rfl)
  have hall (j : Fin d.card) : j ∈ d.toCellScheme.below Y := ⟨subset_univ _, d.grade_le j⟩
  set w : Fin d.card → Label.{u} := fun j ↦ q' ⟨j, hall j⟩ with hw
  have hwq : (fun j : d.toCellScheme.below Y ↦ w j) = q' := funext fun _ ↦ rfl
  have hwl : d.rows.IsLawfulBelow Y fun j ↦ w j := by rw [hwq]; exact hq'
  obtain ⟨hord, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hwl
  refine ⟨w, ⟨fun j ↦ hord j (hall j), fun s ↦ hloc s (hall s),
    fun s t hst hg ↦ havail s t (hall t) hst hg⟩, fun i ↦ ?_, fun j ↦ hq'cap ⟨j, hall j⟩⟩
  have h1 := hq'r ⟨_, hmem i⟩
  simp only [r] at h1
  rw [hsymm i (hface i) (hmem i)] at h1
  exact h1

/-! ### Allowed pairs, the template, and the relative lift -/

variable {p : StageType.{u} α n} {e : Fin n ↪ Fin k} {d : StageType.{u} α (n + 1)}
  (hte : restrictFace e t' = some p) (hdp : restrictFace Fin.castSuccEmb d = some p)

/-- The **cleaned cap row**: the row of the cap, `⊥` where the context is `⊥`. -/
noncomputable def cleanedCapRow (Q : GrowthRequests t' d.toScheme) : Fin t'.card → Label.{u} :=
  fun x ↦ if t'.label x = ⊥ then ⊥ else t'.rowAt Q.cap x

/-- An **allowed pair**: lawful sections of the context and of the donor, equal on the root, and
admitted by the requests. -/
def Allowed (Q : GrowthRequests t' d.toScheme) (u : Fin t'.card → Label.{u})
    (v : Fin d.card → Label.{u}) : Prop :=
  t'.rows.IsLawful u ∧ d.rows.IsLawful v ∧
    (∀ i, v (d.faceCell hdp i) = u (t'.faceCell hte i)) ∧ Q.Admits u v

/-- **The template**: a lawful donor labelling reading the requests from the cleaned cap row,
equal to it on the root, `⊥` at the bottom requests, with the frame inequalities when high values
are requested. -/
def HasTemplate (Q : GrowthRequests t' d.toScheme) : Prop :=
  ∃ V : Fin d.card → Label.{u}, d.rows.IsLawful V ∧
    (∀ i, V (d.faceCell hdp i) = Q.cleanedCapRow (t'.faceCell hte i)) ∧
    (∀ j, Q.CorrectAt Q.cleanedCapRow j (V j)) ∧
    (Q.highs.Nonempty → ∀ j ∈ Q.exacts,
      Q.readExact Q.cleanedCapRow j ≤ Q.readMarker Q.cleanedCapRow) ∧
    ∀ j ∈ Q.bottoms, V j = ⊥

/-- **Calibrated requests** for the relative lift: every donor cell is a request; the cap has full
scope and a label other than `⊥`; the references and the marker are labelled other than `⊥` and,
with their offsets, lie at most at the threshold; the root cells lie below the cap and the cap row
is already clean on them; and the threshold is at least the arity `n + 1` of the donor. -/
structure Calibrated (Q : GrowthRequests t' d.toScheme) : Prop where
  /-- Every donor cell is a bottom, an exact or a high request. -/
  cover : ∀ j, j ∈ Q.bottoms ∨ j ∈ Q.exacts ∨ j ∈ Q.highs
  /-- The cap has full scope. -/
  scope_cap : t'.toCellScheme.scope Q.cap = univ
  /-- The cap is not labelled `⊥`. -/
  label_cap : t'.label Q.cap ≠ ⊥
  /-- The references: grade and offset at most the threshold, label other than `⊥`. -/
  ref : ∀ j ∈ Q.exacts, t'.toCellScheme.grade (Q.ref j) ≤ Q.threshold ∧
    Q.offset j ≤ Q.threshold ∧ t'.label (Q.ref j) ≠ ⊥
  /-- The marker: grade and offset at most the threshold, label other than `⊥`. -/
  marker : t'.toCellScheme.grade Q.marker ≤ Q.threshold ∧ Q.markerOffset ≤ Q.threshold ∧
    t'.label Q.marker ≠ ⊥
  /-- The root cells lie below the cap, and the cleaning does not change the cap row on them. -/
  root : ∀ i, t'.toCellScheme.grade (t'.faceCell hte i) ≤ Q.threshold ∧
    Q.cleanedCapRow (t'.faceCell hte i) = t'.rowAt Q.cap (t'.faceCell hte i)
  /-- The threshold is at least the arity of the donor. -/
  arity : n + 1 ≤ Q.threshold

/-- **The relative lift on the donor**: from an allowed pair `(u, v)` and a lawful section
`u'` of the context agreeing with `u` capped at `γ`, self-visible at the threshold, some `v'` makes
`(u', v')` allowed and agrees with `v` capped at `γ`. -/
def HasRelativeLift (Q : GrowthRequests t' d.toScheme) : Prop :=
  ∀ (u u' : Fin t'.card → Label.{u}) (v : Fin d.card → Label.{u}) (γ : Label.{u}),
    Q.Allowed hte hdp u v → t'.rows.IsLawful u' → IsSelfVisible Q.threshold γ →
    (∀ x, min (u' x) γ = min (u x) γ) →
    ∃ v' : Fin d.card → Label.{u}, Q.Allowed hte hdp u' v' ∧ ∀ j, min (v' j) γ = min (v j) γ

/-- **The template image reads the requests from every section in the class**: for a lawful
context section `u'` with the bottom class of `t'` below the cap, the capped decoder `θ` of `u'` at
the cap sends the template's reads of the cleaned cap row to the reads of `u'`, so `θ ∘ V` reads
the requests from `u'`.  The cap has full scope, and the references and the marker have grade at
most the threshold. -/
theorem exists_templateImage_correctAt (Q : GrowthRequests t' d.toScheme)
    {V : Fin d.card → Label.{u}} (hV : ∀ j, Q.CorrectAt Q.cleanedCapRow j (V j))
    {u' : Fin t'.card → Label.{u}} (hu' : t'.rows.IsLawful u')
    (hcls : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ ↔ t'.label x = ⊥)
    (hscope : t'.toCellScheme.scope Q.cap = univ)
    (href : ∀ j ∈ Q.exacts, t'.toCellScheme.grade (Q.ref j) ≤ Q.threshold ∧
      Q.offset j ≤ Q.threshold)
    (hmk : t'.toCellScheme.grade Q.marker ≤ Q.threshold ∧ Q.markerOffset ≤ Q.threshold) :
    ∃ θ : Label.{u} → Label.{u}, IsWitness (stepSuppressor Q.threshold) θ ∧
      (∀ x, θ x ≤ u' Q.cap) ∧ ∀ j, Q.CorrectAt u' j (θ (V j)) := by
  obtain ⟨θ, hθm, hθb, hθle, hθv, hθz, hθr⟩ := Scheme.exists_cappedDecoder (S := t'.toScheme) hu'
    (rfl : t'.toCellScheme.grade Q.cap = Q.threshold)
  have hbelow (x : Fin t'.card) (hx : t'.toCellScheme.grade x ≤ Q.threshold) :
      x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap) := by
    rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff, CellScheme.gradedIndex_fst,
      CellScheme.gradedIndex_snd, hscope]
    exact ⟨subset_univ _, hx⟩
  -- the decoder on the cleaned cap row
  have hθe (x : Fin t'.card) (hx : x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap)) :
      θ (Q.cleanedCapRow x) = min (u' x) (u' Q.cap) := by
    unfold cleanedCapRow
    by_cases hb : t'.label x = ⊥
    · simp only [hb, ite_true, hθb, (hcls x hx).mpr hb, min_eq_left bot_le]
    · simp only [hb, ite_false]
      exact hθr x hx
  have hcb := hbelow Q.cap le_rfl
  have hcap : θ (Q.cleanedCapRow Q.cap) = u' Q.cap := by rw [hθe _ hcb, min_self]
  have hvis : IsSelfVisible Q.threshold (u' Q.cap) := hu'.orderly Q.cap
  have hW : IsWitness (stepSuppressor Q.threshold) θ :=
    ⟨(IsWitness.id_step _).antitone, (IsWitness.id_step _).isSelfVisible, hθb, hθm,
      fun x k hx i hi ↦ by
        by_cases hk : k ≤ Q.threshold
        · exact hθv k hk i hi x
        · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
          rw [hx, visibilityReplace_bot]
          exact hθz x hx k i hi⟩
  refine ⟨θ, hW, hθle, fun j ↦ ?_⟩
  exact Q.correctAt_map (hV j) hθm hθb (fun i hi x ↦ hθv _ le_rfl i hi x) hcap
    (fun hf ↦ hθe _ (hbelow _ (href j hf).1)) (hθe _ (hbelow _ hmk.1)) hvis
    (fun hf ↦ (href j hf).2) hmk.2

/-- **The template image is lawful on the donor** when the decoder keeps the bottom pattern of the
template: lawfulness passes through a witness bounded by the threshold, at least the arity of the
donor, with the template as lawful companion (`CellScheme.Rows.IsLawful.map_of_bot_iff`). -/
theorem templateImage_isLawful {V : Fin d.card → Label.{u}} (hV : d.rows.IsLawful V)
    {N : ℕ} (hN : n + 1 ≤ N) {θ : Label.{u} → Label.{u}} (hθ : IsWitness (stepSuppressor N) θ)
    (hpat : ∀ j, θ (V j) = ⊥ ↔ V j = ⊥) : d.rows.IsLawful (θ ∘ V) :=
  hV.map_of_bot_iff hV (fun j ↦ (d.grade_le j).trans hN) hθ hpat

/-- **The relative lift outside the class** (case 0): if the new section `u'` is not in the bottom
class of the context below the cap, or reads the cap as `⊥`, admission is vacuous and the root
lift of the donor at `γ` gives the lift.  The root has a point and `γ` is self-visible at the
arity of the donor. -/
theorem Allowed.exists_lift_of_not_class (Q : GrowthRequests t' d.toScheme) (hd : d.IsLegal)
    (hn : 0 < n) {u u' : Fin t'.card → Label.{u}} {v : Fin d.card → Label.{u}}
    (hall : Q.Allowed hte hdp u v) (hu' : t'.rows.IsLawful u') {γ : Label.{u}}
    (hγ : IsSelfVisible (n + 1) γ) (hag : ∀ x, min (u' x) γ = min (u x) γ)
    (hout : ¬ ((∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ → t'.label x = ⊥) ∧ u' Q.cap ≠ ⊥)) :
    ∃ v' : Fin d.card → Label.{u}, Q.Allowed hte hdp u' v' ∧ ∀ j, min (v' j) γ = min (v j) γ := by
  obtain ⟨-, hv, hroot, -⟩ := hall
  -- the root section of `u'`, lawful on the root face
  have hρ : p.rows.IsLawful fun i ↦ u' (t'.faceCell hte i) := by
    obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t' e).mp hte
    exact hu'.comap (t'.isLowerEmbedding_comap e)
  obtain ⟨v', hv', hv'r, hv'cap⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hv hρ hγ
    (fun i ↦ by rw [hroot i, hag])
  exact ⟨v', ⟨hu', hv', hv'r, fun hcls hcap ↦ absurd ⟨hcls, hcap⟩ hout⟩, hv'cap⟩

/-- **The relative lift at or below the cap value** (case 1): if the cap value of the new section
`u'` is at most `γ > ⊥`, the root lift of the donor at `γ` gives the lift, and admission passes by
capping at the cap value (`StageType.GrowthRequests.admits_of_min_eq_of_le`). -/
theorem Allowed.exists_lift_of_cap_le (Q : GrowthRequests t' d.toScheme) (hd : d.IsLegal)
    (hn : 0 < n) {u u' : Fin t'.card → Label.{u}} {v : Fin d.card → Label.{u}}
    (hall : Q.Allowed hte hdp u v) (hu' : t'.rows.IsLawful u') {γ : Label.{u}}
    (hγ : IsSelfVisible (n + 1) γ) (hγb : γ ≠ ⊥) (hag : ∀ x, min (u' x) γ = min (u x) γ)
    (hle : u' Q.cap ≤ γ) (hoff : ∀ j ∈ Q.exacts, Q.offset j ≤ Q.threshold)
    (hR : Q.markerOffset ≤ Q.threshold) :
    ∃ v' : Fin d.card → Label.{u}, Q.Allowed hte hdp u' v' ∧ ∀ j, min (v' j) γ = min (v j) γ := by
  obtain ⟨-, hv, hroot, hadm⟩ := hall
  have hρ : p.rows.IsLawful fun i ↦ u' (t'.faceCell hte i) := by
    obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t' e).mp hte
    exact hu'.comap (t'.isLowerEmbedding_comap e)
  obtain ⟨v', hv', hv'r, hv'cap⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hv hρ hγ
    (fun i ↦ by rw [hroot i, hag])
  exact ⟨v', ⟨hu', hv', hv'r, Q.admits_of_min_eq_of_le hadm hγb hag hv'cap hle
    (hu'.orderly Q.cap) hoff hR⟩, hv'cap⟩

/-! ### The template from an encoding -/

/-- **The template from an encoding of the donor.**  Let `enc` be a witness bounded by the arity
`n + 1` of the donor that reflects `⊥` on the donor's labels, `H` (nonbottom, self-visible at
`n + 1`) the marker read of the cleaned cap row `e`, and let `enc` send the donor's labels to the
reads of `e`: bottom requests are bottom, exact requests to their reference reads (below `H`),
high requests to `H`, and the root to `e` capped at `H`.  If the root section of `e` is lawful on
the root face, then some lawful donor labelling is `e` on the root, reads the requests from `e`
exactly, and satisfies the frame inequalities: the encoded donor (lawful by transport), with its
root restored literally by the root lift at `H`. -/
theorem exists_template_of_encoding (Q : GrowthRequests t' d.toScheme) (hd : d.IsLegal)
    (hn : 0 < n) {eC : Fin t'.card → Label.{u}}
    (heρ : p.rows.IsLawful fun i ↦ eC (t'.faceCell hte i))
    {enc : Label.{u} → Label.{u}} (henc : IsWitness (stepSuppressor (n + 1)) enc)
    (hbot : ∀ j, enc (d.label j) = ⊥ → d.label j = ⊥) {H : Label.{u}} (hH : H ≠ ⊥)
    (hHvis : IsSelfVisible (n + 1) H)
    (hroot : ∀ i, min (enc (d.label (d.faceCell hdp i))) H = min (eC (t'.faceCell hte i)) H)
    (hZ : ∀ j ∈ Q.bottoms, d.label j = ⊥)
    (hF : ∀ j ∈ Q.exacts, enc (d.label j) =
      visibilityReplace Q.threshold (Q.offset j) (eC (Q.ref j)))
    (hFlt : ∀ j ∈ Q.exacts, visibilityReplace Q.threshold (Q.offset j) (eC (Q.ref j)) < H)
    (hT : ∀ j ∈ Q.highs, enc (d.label j) = H)
    (hHm : min H (eC Q.cap) = Q.readMarker eC) :
    ∃ V : Fin d.card → Label.{u}, d.rows.IsLawful V ∧
      (∀ i, V (d.faceCell hdp i) = eC (t'.faceCell hte i)) ∧
      (∀ j, Q.CorrectAt eC j (V j)) ∧
      (Q.highs.Nonempty → ∀ j ∈ Q.exacts, Q.readExact eC j ≤ Q.readMarker eC) ∧
      ∀ j ∈ Q.bottoms, V j = ⊥ := by
  have hV0 : d.rows.IsLawful (enc ∘ d.label) :=
    d.isLawful.map_of_bot_iff d.isLawful (fun j ↦ d.grade_le j) henc
      (fun j ↦ ⟨hbot j, fun h ↦ by rw [h, henc.map_bot]⟩)
  obtain ⟨V, hV, hVr, hVcap⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hV0 heρ hHvis
    (fun i ↦ (hroot i).symm)
  have hVF (j) (hj : j ∈ Q.exacts) :
      V j = visibilityReplace Q.threshold (Q.offset j) (eC (Q.ref j)) := by
    have h1 := hVcap j
    simp only [Function.comp_apply] at h1
    rw [hF j hj, min_eq_left (hFlt j hj).le] at h1
    rcases le_total (V j) H with hle | hle
    · rwa [min_eq_left hle] at h1
    · rw [min_eq_right hle] at h1
      exact absurd h1.symm (hFlt j hj).ne
  have hVT (j) (hj : j ∈ Q.highs) : H ≤ V j := by
    have h1 := hVcap j
    simp only [Function.comp_apply] at h1
    rw [hT j hj, min_self] at h1
    exact min_eq_right_iff.mp h1
  have hVZ (j) (hj : j ∈ Q.bottoms) : V j = ⊥ := by
    have h1 := hVcap j
    simp only [Function.comp_apply] at h1
    rw [hZ j hj, henc.map_bot, min_eq_left bot_le] at h1
    rcases min_eq_bot.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 hH
  refine ⟨V, hV, hVr, fun j ↦ ⟨fun hz ↦ by rw [hVZ j hz, min_eq_left bot_le],
    fun hf ↦ by rw [hVF j hf]; rfl, fun hy ↦ ?_⟩, fun _ j hj ↦ ?_, hVZ⟩
  · rw [← hHm]
    exact min_le_min_right _ (hVT j hy)
  · rw [readExact, ← hHm]
    exact min_le_min_right _ (hFlt j hj).le

end GrowthRequests

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthRelativeLiftCases
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthRelativeLift

/-!
# The relative lift on the donor from a template

Roadmap, Layer 3 ((R3) and (R4), the controllers of the growth construction for the small donor).

From calibrated requests (`StageType.GrowthRequests.Calibrated`) with a template
(`StageType.GrowthRequests.HasTemplate`), a legal donor with a nonempty root has the relative lift
(`StageType.GrowthRequests.hasRelativeLift_of_template`).  Given an allowed pair `(u, v)` and a
lawful context section `u'` agreeing with `u` capped at `γ`, write `c'` for the cap value of `u'`.

* **Case 0** (`u'` outside the bottom class of the context, or `c' = ⊥`) and **case 1**
  (`c' ≤ γ`) are `StageType.GrowthRequests.Allowed.exists_lift_of_not_class` and
  `StageType.GrowthRequests.Allowed.exists_lift_of_cap_le`.
* **Case 2** (`γ < c'`, high requests, marker read of `u'` below `γ`,
  `StageType.GrowthRequests.Allowed.exists_lift_of_frame`): the frame inequalities of the template,
  carried to `u'` by the capped decoder of `u'` at the cap, put every exact read of `u'` below `γ`;
  the root lift of `v` at `γ` then reads every request correctly.
* **Case 3** (`γ < c'`, marker read of `u'` at least `γ` or no high requests,
  `StageType.GrowthRequests.Allowed.exists_lift_of_template`): the **template image** `θ ∘ V`,
  for the capped decoder `θ` of `u'`, is lawful (it has the bottom pattern of `V`: a request other
  than a bottom request is read from a value of `u'` other than `⊥`), reads the requests from `u'`,
  and is `u'` capped at `c'` on the root (the cap row is clean there); the root lift at `c'` makes
  the root literal.  Below `γ` it agrees with `v`, since both read the same requests from sections
  agreeing capped at `γ` (`StageType.GrowthRequests.min_eq_min_of_correctAt`).

## References

The relative lift is the growth step of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

namespace GrowthRequests

section Reads

variable {t' : StageType.{u} α k} {D : Scheme.{u} (n + 1)} {Q : GrowthRequests t' D}

/-- The relation of the requests at `s` depends on a label only through its value capped at the
cap value of `s`. -/
theorem correctAt_of_min_eq {s : Fin t'.card → Label.{u}} {j : Fin D.card} {ℓ ℓ' : Label.{u}}
    (h : Q.CorrectAt s j ℓ) (hm : min ℓ' (s Q.cap) = min ℓ (s Q.cap)) : Q.CorrectAt s j ℓ' :=
  ⟨fun hz ↦ hm.trans (h.1 hz), fun hf ↦ hm.trans (h.2.1 hf), fun hy ↦ hm ▸ h.2.2 hy⟩

/-- A label whose value capped at `γ` is some `a < γ` is `a`. -/
theorem eq_of_min_eq_of_lt {x a γ : Label.{u}} (h : min x γ = a) (ha : a < γ) : x = a := by
  rcases le_total x γ with hle | hle
  · rwa [min_eq_left hle] at h
  · rw [min_eq_right hle] at h
    exact absurd h ha.ne'

/-- Two sections agreeing capped at `γ > ⊥` have the same cells read as `⊥`. -/
theorem eq_bot_iff_of_min_eq {x y γ : Label.{u}} (h : min x γ = min y γ) (hγ : γ ≠ ⊥) :
    x = ⊥ ↔ y = ⊥ := by
  constructor
  · intro hx
    rw [hx, min_eq_left bot_le] at h
    rcases min_eq_bot.mp h.symm with h' | h'
    · exact h'
    · exact absurd h' hγ
  · intro hy
    rw [hy, min_eq_left bot_le] at h
    rcases min_eq_bot.mp h with h' | h'
    · exact h'
    · exact absurd h' hγ

/-- Capping at a label `γ` below the cap value forgets the cap. -/
theorem min_min_cap {s : Fin t'.card → Label.{u}} {x γ : Label.{u}} (hγ : γ ≤ s Q.cap) :
    min (min x (s Q.cap)) γ = min x γ := by
  rw [min_assoc, min_eq_right hγ]

/-- **The exact reads capped at `γ`**: for two sections agreeing capped at `γ`, self-visible at
the threshold and at most both cap values, the exact reads agree capped at `γ`. -/
theorem min_readExact_eq {s s' : Fin t'.card → Label.{u}} {γ : Label.{u}}
    (hvis : IsSelfVisible Q.threshold γ) (hs : ∀ x, min (s x) γ = min (s' x) γ)
    (hγ : γ ≤ s Q.cap) (hγ' : γ ≤ s' Q.cap) {j : Fin D.card} (hoff : Q.offset j ≤ Q.threshold) :
    min (Q.readExact s j) γ = min (Q.readExact s' j) γ := by
  rw [readExact, readExact, min_min_cap hγ, min_min_cap hγ',
    ← visibilityReplace_min_of_isSelfVisible hoff hvis, hs,
    visibilityReplace_min_of_isSelfVisible hoff hvis]

/-- **The marker reads capped at `γ`**, as `StageType.GrowthRequests.min_readExact_eq`. -/
theorem min_readMarker_eq {s s' : Fin t'.card → Label.{u}} {γ : Label.{u}}
    (hvis : IsSelfVisible Q.threshold γ) (hs : ∀ x, min (s x) γ = min (s' x) γ)
    (hγ : γ ≤ s Q.cap) (hγ' : γ ≤ s' Q.cap) (hR : Q.markerOffset ≤ Q.threshold) :
    min (Q.readMarker s) γ = min (Q.readMarker s') γ := by
  rw [readMarker, readMarker, min_min_cap hγ, min_min_cap hγ',
    ← visibilityReplace_min_of_isSelfVisible hR hvis, hs,
    visibilityReplace_min_of_isSelfVisible hR hvis]

/-- **The `γ`-reading**: labels reading a request from two sections agreeing capped at `γ`
(self-visible at the threshold, at most both cap values) agree capped at `γ`, if a high request's
marker reads are at least `γ`. -/
theorem min_eq_min_of_correctAt {s s' : Fin t'.card → Label.{u}} {j : Fin D.card}
    {ℓ ℓ' : Label.{u}} (h : Q.CorrectAt s j ℓ) (h' : Q.CorrectAt s' j ℓ') {γ : Label.{u}}
    (hvis : IsSelfVisible Q.threshold γ) (hs : ∀ x, min (s x) γ = min (s' x) γ)
    (hγ : γ ≤ s Q.cap) (hγ' : γ ≤ s' Q.cap)
    (hcov : j ∈ Q.bottoms ∨ j ∈ Q.exacts ∨ j ∈ Q.highs)
    (hoff : j ∈ Q.exacts → Q.offset j ≤ Q.threshold)
    (hmk : j ∈ Q.highs → γ ≤ Q.readMarker s ∧ γ ≤ Q.readMarker s') : min ℓ γ = min ℓ' γ := by
  rcases hcov with hz | hf | hy
  · rw [← min_min_cap (x := ℓ) hγ, h.1 hz, ← min_min_cap (x := ℓ') hγ', h'.1 hz]
  · rw [← min_min_cap (x := ℓ) hγ, h.2.1 hf, ← min_min_cap (x := ℓ') hγ', h'.2.1 hf]
    exact min_readExact_eq hvis hs hγ hγ' (hoff hf)
  · rw [min_eq_right ((hmk hy).1.trans ((h.2.2 hy).trans (min_le_left _ _))),
      min_eq_right ((hmk hy).2.trans ((h'.2.2 hy).trans (min_le_left _ _)))]

/-- **The decoder carries the exact reads**: a monotone map commuting with visibility replacement
at the threshold, sending the cap value of `e` to that of `s` and the reference value to the
reference value of `s` capped, sends the exact read of `e` to that of `s`. -/
theorem map_readExact {e s : Fin t'.card → Label.{u}} {θ : Label.{u} → Label.{u}}
    (hθ : Monotone θ) (hθv : ∀ i ≤ Q.threshold, ∀ x, θ (visibilityReplace Q.threshold i x) =
      visibilityReplace Q.threshold i (θ x))
    (hcap : θ (e Q.cap) = s Q.cap) {j : Fin D.card}
    (href : θ (e (Q.ref j)) = min (s (Q.ref j)) (s Q.cap))
    (hvis : IsSelfVisible Q.threshold (s Q.cap)) (hoff : Q.offset j ≤ Q.threshold) :
    θ (Q.readExact e j) = Q.readExact s j := by
  rw [readExact, hθ.map_min, hθv _ hoff, href, hcap,
    visibilityReplace_min_of_isSelfVisible hoff hvis, min_assoc, min_self]
  rfl

/-- **The decoder carries the marker read**, as `StageType.GrowthRequests.map_readExact`. -/
theorem map_readMarker {e s : Fin t'.card → Label.{u}} {θ : Label.{u} → Label.{u}}
    (hθ : Monotone θ) (hθv : ∀ i ≤ Q.threshold, ∀ x, θ (visibilityReplace Q.threshold i x) =
      visibilityReplace Q.threshold i (θ x))
    (hcap : θ (e Q.cap) = s Q.cap) (hmk : θ (e Q.marker) = min (s Q.marker) (s Q.cap))
    (hvis : IsSelfVisible Q.threshold (s Q.cap)) (hR : Q.markerOffset ≤ Q.threshold) :
    θ (Q.readMarker e) = Q.readMarker s := by
  rw [readMarker, hθ.map_min, hθv _ hR, hmk, hcap,
    visibilityReplace_min_of_isSelfVisible hR hvis, min_assoc, min_self]
  rfl

/-- **The capped decoder at the cap**: for a lawful context section `u'` and a cap of full scope,
a witness bounded by the threshold, commuting with visibility replacement at the threshold, that
sends the cap row at every cell of grade at most the threshold to `u'` capped at its cap value
(`Scheme.exists_cappedDecoder`). -/
theorem exists_capDecoder (Q : GrowthRequests t' D) {u' : Fin t'.card → Label.{u}}
    (hu' : t'.rows.IsLawful u') (hscope : t'.toCellScheme.scope Q.cap = univ) :
    ∃ θ : Label.{u} → Label.{u}, IsWitness (stepSuppressor Q.threshold) θ ∧
      (∀ i ≤ Q.threshold, ∀ x, θ (visibilityReplace Q.threshold i x) =
        visibilityReplace Q.threshold i (θ x)) ∧
      ∀ x, t'.toCellScheme.grade x ≤ Q.threshold →
        θ (t'.rowAt Q.cap x) = min (u' x) (u' Q.cap) := by
  obtain ⟨θ, hθm, hθb, -, hθv, hθz, hθr⟩ := Scheme.exists_cappedDecoder (S := t'.toScheme) hu'
    (rfl : t'.toCellScheme.grade Q.cap = Q.threshold)
  have hW : IsWitness (stepSuppressor Q.threshold) θ :=
    ⟨(IsWitness.id_step _).antitone, (IsWitness.id_step _).isSelfVisible, hθb, hθm,
      fun x k hx i hi ↦ by
        by_cases hk : k ≤ Q.threshold
        · exact hθv k hk i hi x
        · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff] at hx
          rw [hx, visibilityReplace_bot]
          exact hθz x hx k i hi⟩
  refine ⟨θ, hW, fun i hi x ↦ hθv _ le_rfl i hi x, fun x hx ↦ hθr x ?_⟩
  rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff, CellScheme.gradedIndex_fst,
    CellScheme.gradedIndex_snd, hscope]
  exact ⟨subset_univ _, hx⟩

end Reads

/-! ### The template image and the frame -/

variable {t' : StageType.{u} α k} {p : StageType.{u} α n} {e : Fin n ↪ Fin k}
  {d : StageType.{u} α (n + 1)}
  (hte : restrictFace e t' = some p) (hdp : restrictFace Fin.castSuccEmb d = some p)

/-- A cell of grade at most the threshold lies below the cap, for a cap of full scope. -/
theorem mem_below_cap (Q : GrowthRequests t' d.toScheme)
    (hscope : t'.toCellScheme.scope Q.cap = univ) {x : Fin t'.card}
    (hx : t'.toCellScheme.grade x ≤ Q.threshold) :
    x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap) := by
  rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff, CellScheme.gradedIndex_fst,
    CellScheme.gradedIndex_snd, hscope]
  exact ⟨subset_univ _, hx⟩

/-- The cleaned cap row is the cap row at a cell not labelled `⊥`. -/
theorem cleanedCapRow_of_ne_bot (Q : GrowthRequests t' d.toScheme) {x : Fin t'.card}
    (hx : t'.label x ≠ ⊥) : Q.cleanedCapRow x = t'.rowAt Q.cap x :=
  ite_eq_right hx

/-- **The decoder on the cleaned cap row** at calibrated requests: for the capped decoder `θ` of a
lawful section `u'`, `θ` sends the cleaned cap row at the cap, the references, the marker and the
root cells to `u'` capped at its cap value. -/
theorem Calibrated.decoder_cleanedCapRow {Q : GrowthRequests t' d.toScheme} (hQ : Q.Calibrated hte)
    {u' : Fin t'.card → Label.{u}} {θ : Label.{u} → Label.{u}}
    (hθr : ∀ x, t'.toCellScheme.grade x ≤ Q.threshold →
      θ (t'.rowAt Q.cap x) = min (u' x) (u' Q.cap)) :
    θ (Q.cleanedCapRow Q.cap) = u' Q.cap ∧
      (∀ j ∈ Q.exacts, θ (Q.cleanedCapRow (Q.ref j)) = min (u' (Q.ref j)) (u' Q.cap)) ∧
      θ (Q.cleanedCapRow Q.marker) = min (u' Q.marker) (u' Q.cap) ∧
      ∀ i, θ (Q.cleanedCapRow (t'.faceCell hte i)) =
        min (u' (t'.faceCell hte i)) (u' Q.cap) := by
  refine ⟨?_, fun j hj ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [Q.cleanedCapRow_of_ne_bot hQ.label_cap, hθr _ le_rfl, min_self]
  · rw [Q.cleanedCapRow_of_ne_bot (hQ.ref j hj).2.2, hθr _ (hQ.ref j hj).1]
  · rw [Q.cleanedCapRow_of_ne_bot hQ.marker.2.2, hθr _ hQ.marker.1]
  · rw [(hQ.root i).2, hθr _ (hQ.root i).1]

/-- The root section of a lawful context section is lawful on the root face. -/
theorem isLawful_root {u' : Fin t'.card → Label.{u}} (hu' : t'.rows.IsLawful u') :
    p.rows.IsLawful fun i ↦ u' (t'.faceCell hte i) := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t' e).mp hte
  exact hu'.comap (t'.isLowerEmbedding_comap e)

/-- **The relative lift by the template image** (case 3).  For calibrated requests with a
template, an allowed pair `(u, v)` and a lawful context section `u'` in the bottom class below the
cap, agreeing with `u` capped at `γ` (self-visible at the threshold) below its cap value `c'`, with
marker read at least `γ` when high values are requested: the template image `θ ∘ V` under the
capped decoder of `u'`, with its root made literal by the root lift at `c'`, is allowed with `u'`
and agrees with `v` capped at `γ`. -/
theorem Allowed.exists_lift_of_template {Q : GrowthRequests t' d.toScheme}
    (hQ : Q.Calibrated hte) (hT : Q.HasTemplate hte hdp) (hd : d.IsLegal) (hn : 0 < n)
    {u u' : Fin t'.card → Label.{u}} {v : Fin d.card → Label.{u}}
    (hall : Q.Allowed hte hdp u v) (hu' : t'.rows.IsLawful u') {γ : Label.{u}}
    (hγ : IsSelfVisible Q.threshold γ) (hag : ∀ x, min (u' x) γ = min (u x) γ)
    (hcls : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ → t'.label x = ⊥)
    (hlt : γ < u' Q.cap) (hmk : Q.highs.Nonempty → γ ≤ Q.readMarker u') :
    ∃ v' : Fin d.card → Label.{u}, Q.Allowed hte hdp u' v' ∧ ∀ j, min (v' j) γ = min (v j) γ := by
  obtain ⟨-, -, -, hadm⟩ := hall
  obtain ⟨V, hV, hVr, hVc, -, hVz⟩ := hT
  obtain ⟨θ, hW, hθv, hθr⟩ := Q.exists_capDecoder hu' hQ.scope_cap
  obtain ⟨hθc, hθref, hθmk, hθroot⟩ := hQ.decoder_cleanedCapRow hte hθr
  set c' := u' Q.cap with hc'
  have hc'b : c' ≠ ⊥ := ne_bot_of_gt hlt
  have hvis' : IsSelfVisible Q.threshold c' := hu'.orderly Q.cap
  -- the template image reads the requests from `u'`
  have hwc (j : Fin d.card) : Q.CorrectAt u' j (θ (V j)) :=
    Q.correctAt_map (hVc j) hW.monotone hW.map_bot hθv hθc (hθref j) hθmk hvis'
      (fun hf ↦ (hQ.ref j hf).2.1) hQ.marker.2.1
  -- the reads of `u'` are not `⊥`
  have hrefb (j : Fin d.card) (hj : j ∈ Q.exacts) : Q.readExact u' j ≠ ⊥ := by
    intro h0
    rcases min_eq_bot.mp h0 with h | h
    · exact (hQ.ref j hj).2.2 (hcls _ (Q.mem_below_cap hQ.scope_cap (hQ.ref j hj).1)
        (visibilityReplace_eq_bot_iff.mp h))
    · exact hc'b h
  have hmkb : Q.readMarker u' ≠ ⊥ := by
    intro h0
    rcases min_eq_bot.mp h0 with h | h
    · exact hQ.marker.2.2 (hcls _ (Q.mem_below_cap hQ.scope_cap hQ.marker.1)
        (visibilityReplace_eq_bot_iff.mp h))
    · exact hc'b h
  -- the template image has the bottom pattern of the template
  have hpat (j : Fin d.card) : θ (V j) = ⊥ ↔ V j = ⊥ := by
    by_cases hz : j ∈ Q.bottoms
    · rw [hVz j hz, hW.map_bot]
    refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, hW.map_bot]⟩
    rcases (hQ.cover j).resolve_left hz with hf | hy
    · have h1 := (hwc j).2.1 hf
      rw [h0, min_eq_left bot_le] at h1
      exact absurd h1.symm (hrefb j hf)
    · have h1 := (hwc j).2.2 hy
      rw [h0, min_eq_left bot_le, le_bot_iff] at h1
      exact absurd h1 hmkb
  have hw : d.rows.IsLawful (θ ∘ V) := templateImage_isLawful hV hQ.arity hW hpat
  -- the root lift at `c'`
  obtain ⟨v', hv', hv'r, hv'c⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hw
    (isLawful_root hte hu') (hvis'.mono hQ.arity)
    (fun i ↦ by rw [Function.comp_apply, hVr i, hθroot i, min_assoc, min_self])
  have hv'cor (j : Fin d.card) : Q.CorrectAt u' j (v' j) := correctAt_of_min_eq (hwc j) (hv'c j)
  refine ⟨v', ⟨hu', hv', hv'r, fun _ _ ↦ hv'cor⟩, fun j ↦ ?_⟩
  -- the `γ`-reading
  by_cases hγb : γ = ⊥
  · rw [hγb, min_bot_right, min_bot_right]
  have hγc : γ ≤ u Q.cap := by
    have h1 := hag Q.cap
    rw [← hc', min_eq_right hlt.le] at h1
    exact min_eq_right_iff.mp h1.symm
  have hA := hadm (fun x hx hux ↦ hcls x hx ((eq_bot_iff_of_min_eq (hag x) hγb).mpr hux))
    (fun h0 ↦ hγb (le_bot_iff.mp (h0 ▸ hγc))) j
  rw [min_eq_min_of_le (hv'c j) hlt.le]
  refine min_eq_min_of_correctAt (hwc j) hA hγ hag hlt.le hγc (hQ.cover j)
    (fun hf ↦ (hQ.ref j hf).2.1) fun hy ↦ ?_
  have hm := hmk ⟨j, hy⟩
  refine ⟨hm, ?_⟩
  have h1 := min_readMarker_eq hγ hag hlt.le hγc hQ.marker.2.1
  rw [min_eq_right hm] at h1
  exact min_eq_right_iff.mp h1.symm

/-- **The relative lift in the frame** (case 2).  For calibrated requests with a template, an
allowed pair `(u, v)` and a lawful context section `u'` in the bottom class below the cap, agreeing
with `u` capped at `γ` (self-visible at the threshold) below its cap value, with high requests and
a marker read below `γ`: the frame inequalities of the template, carried to `u'` by its capped
decoder, put every exact read of `u'` below `γ`, so the root lift of `v` at `γ` is allowed with
`u'`. -/
theorem Allowed.exists_lift_of_frame {Q : GrowthRequests t' d.toScheme}
    (hQ : Q.Calibrated hte) (hT : Q.HasTemplate hte hdp) (hd : d.IsLegal) (hn : 0 < n)
    {u u' : Fin t'.card → Label.{u}} {v : Fin d.card → Label.{u}}
    (hall : Q.Allowed hte hdp u v) (hu' : t'.rows.IsLawful u') {γ : Label.{u}}
    (hγ : IsSelfVisible Q.threshold γ) (hag : ∀ x, min (u' x) γ = min (u x) γ)
    (hcls : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ → t'.label x = ⊥)
    (hlt : γ < u' Q.cap) (hne : Q.highs.Nonempty) (hmk : Q.readMarker u' < γ) :
    ∃ v' : Fin d.card → Label.{u}, Q.Allowed hte hdp u' v' ∧ ∀ j, min (v' j) γ = min (v j) γ := by
  obtain ⟨-, hv, hroot, hadm⟩ := hall
  obtain ⟨-, -, -, -, hVf, -⟩ := hT
  obtain ⟨θ, hW, hθv, hθr⟩ := Q.exists_capDecoder hu' hQ.scope_cap
  obtain ⟨hθc, hθref, hθmk, -⟩ := hQ.decoder_cleanedCapRow hte hθr
  have hvis' : IsSelfVisible Q.threshold (u' Q.cap) := hu'.orderly Q.cap
  have hγb : γ ≠ ⊥ := ne_bot_of_gt hmk
  -- the frame at `u'`
  have hframe (j : Fin d.card) (hj : j ∈ Q.exacts) : Q.readExact u' j < γ := by
    have h1 := hW.monotone (hVf hne j hj)
    rw [map_readExact hW.monotone hθv hθc (hθref j hj) hvis' (hQ.ref j hj).2.1,
      map_readMarker hW.monotone hθv hθc hθmk hvis' hQ.marker.2.1] at h1
    exact h1.trans_lt hmk
  -- `u` is in the class, with cap value at least `γ`
  have hγc : γ ≤ u Q.cap := by
    have h1 := hag Q.cap
    rw [min_eq_right hlt.le] at h1
    exact min_eq_right_iff.mp h1.symm
  have hA := hadm (fun x hx hux ↦ hcls x hx ((eq_bot_iff_of_min_eq (hag x) hγb).mpr hux))
    (fun h0 ↦ hγb (le_bot_iff.mp (h0 ▸ hγc)))
  -- the root lift of `v` at `γ`
  obtain ⟨v', hv', hv'r, hv'c⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hv
    (isLawful_root hte hu') (hγ.mono hQ.arity) (fun i ↦ by rw [hroot i, hag])
  refine ⟨v', ⟨hu', hv', hv'r, fun _ _ j ↦ ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩⟩, hv'c⟩
  · -- a bottom request: `v` is `⊥` capped at `γ`, hence so is `v'`
    have h1 : min (v j) γ = ⊥ := by rw [← min_min_cap hγc, (hA j).1 hz, min_eq_left bot_le]
    rw [← hv'c j] at h1
    rcases min_eq_bot.mp h1 with h | h
    · rw [h, min_eq_left bot_le]
    · exact absurd h hγb
  · -- an exact request: the reads at `u` and `u'` are equal and below `γ`
    have ha := hframe j hf
    have h1 := min_readExact_eq hγ hag hlt.le hγc (hQ.ref j hf).2.1 (j := j)
    rw [min_eq_left ha.le] at h1
    have hu : Q.readExact u j = Q.readExact u' j := eq_of_min_eq_of_lt h1.symm ha
    have hvj : v j = Q.readExact u' j := eq_of_correctAt (hA j) hf hu (ha.trans_le hγc)
    have hv'j : v' j = Q.readExact u' j :=
      eq_of_min_eq_of_lt ((hv'c j).trans (by rw [hvj, min_eq_left ha.le])) ha
    rw [hv'j, min_eq_left (ha.trans hlt).le]
  · -- a high request: the marker reads at `u` and `u'` are equal and below `γ`
    have h1 := min_readMarker_eq hγ hag hlt.le hγc hQ.marker.2.1
    rw [min_eq_left hmk.le] at h1
    have hu : Q.readMarker u = Q.readMarker u' := eq_of_min_eq_of_lt h1.symm hmk
    have hb : Q.readMarker u' ≤ v j := by
      rw [← hu]
      exact ((hA j).2.2 hy).trans (min_le_left _ _)
    have hb' : Q.readMarker u' ≤ v' j := by
      have h2 : Q.readMarker u' ≤ min (v j) γ := le_min hb hmk.le
      rw [← hv'c j] at h2
      exact h2.trans (min_le_left _ _)
    exact le_min hb' (hmk.trans hlt).le

/-- **The relative lift from a template**: calibrated requests with a template on a legal donor
with a nonempty root have the relative lift.  The four cases: outside the class
(`StageType.GrowthRequests.Allowed.exists_lift_of_not_class`), cap value at most `γ`
(`StageType.GrowthRequests.Allowed.exists_lift_of_cap_le`), the frame
(`StageType.GrowthRequests.Allowed.exists_lift_of_frame`) and the template image
(`StageType.GrowthRequests.Allowed.exists_lift_of_template`). -/
theorem hasRelativeLift_of_template {Q : GrowthRequests t' d.toScheme} (hQ : Q.Calibrated hte)
    (hT : Q.HasTemplate hte hdp) (hd : d.IsLegal) (hn : 0 < n) : Q.HasRelativeLift hte hdp := by
  intro u u' v γ hall hu' hγ hag
  have hγ1 : IsSelfVisible (n + 1) γ := hγ.mono hQ.arity
  by_cases hin : (∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ → t'.label x = ⊥) ∧ u' Q.cap ≠ ⊥
  swap
  · exact Allowed.exists_lift_of_not_class hte hdp Q hd hn hall hu' hγ1 hag hin
  obtain ⟨hcls, hcb⟩ := hin
  rcases le_or_gt (u' Q.cap) γ with hle | hlt
  · exact Allowed.exists_lift_of_cap_le hte hdp Q hd hn hall hu' hγ1
      (fun h ↦ hcb (le_bot_iff.mp (h ▸ hle))) hag hle (fun j hj ↦ (hQ.ref j hj).2.1)
      hQ.marker.2.1
  by_cases h2 : Q.highs.Nonempty ∧ Q.readMarker u' < γ
  · exact Allowed.exists_lift_of_frame hte hdp hQ hT hd hn hall hu' hγ hag hcls hlt h2.1 h2.2
  · exact Allowed.exists_lift_of_template hte hdp hQ hT hd hn hall hu' hγ hag hcls hlt
      fun hne ↦ not_lt.mp fun h ↦ h2 ⟨hne, h⟩

end GrowthRequests

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthControllerRecovery
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthRequests
-- import VaughtConjecture.Extension.CappedDecoder

/-!
# Recovery through an admitted controller at the activation grade

Roadmap, Layer 3 ((R3) and (R4), the recovery of the growth carrier).  Let `u` be a cell of a
scheme with consistent rows, and `v` a lawful section with `v c ≤ v u` at a cell `c` of grade `N`
below `u`.  Locality at `u` gives a witness `(g, σ)` with `min (v d) (v u) = min (σ (row_u d))
(g (grade d))`; capping at `v c` gives, at every cell `d` below `u` of grade at most `N`,

  `min (v d) (v c) = Φ (min (row_u d) (row_u c))`,  `Φ x = min (σ x) (g N)`

(`Scheme.exists_controllerRead`), and `Φ` is monotone, fixes `⊥`, and commutes with visibility
replacement at the threshold `N` with every value `i ≤ N` (the commutation law of the witness
below the suppressor at `N`, and `Label.IsWitness.lt_apply_visibilityReplace` above it).  So
every relation of the form of the requests (`StageType.GrowthRequests.CorrectAt`) that the row of
`u` satisfies, the section `v` satisfies:
bottom requests, exact requests read through a reference at an offset `≤ N`, and high requests
read through a marker at an offset `≤ N` (`Scheme.min_eq_bot_of_controller`,
`Scheme.min_eq_readExact_of_controller`, `Scheme.readMarker_le_of_controller`).

**The admitted-controller recovery** (`GrowthCarrier.recovers_of_admittedControllers`).  If every
cell of a growth carrier at the **activation index** `(univ, N)`, `N` the grade of the cap, has a
row that satisfies the requests (an **admitted controller**), if some cell has that index, and if
the request cells (the donor cells, the references, the marker) have grade at most `N`, then the
carrier recovers the relation of the requests from **every** context section: availability at the
image of the cap gives an admitted controller `u` with `v c ≤ v u`.  This is the recovery of the
growth construction, compiled for native rows with no coding hypothesis; what it asks of the
carrier is structural (its cells at the activation index), and constructing a **bountiful**
carrier with only admitted controllers there is the open part of the construction.

## References

Locality and witnesses are [Kni26, Definition 2.3.9 and Definition 2.5.12]; the reading of a cell
through the row of a controller is the growth step of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Scheme

variable {m : ℕ} {S : Scheme.{u} m}

/-- The rows of a consistent scheme are self-visible at the grades of the cells they read. -/
theorem isSelfVisible_rowAt (hcons : S.rows.IsConsistent) {u x : Fin S.card}
    (hx : x ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u)) :
    IsSelfVisible (S.toCellScheme.grade x) (S.rowAt u x) := by
  rw [rowAt_of_mem hx]
  exact (hcons u).orderly ⟨x, hx⟩

/-- **The controller read**: under a section `v` local at `u` (as a lawful section is), with
`v c ≤ v u`, `c` of grade `N` below
`u`, some monotone map `Φ` fixing `⊥` and commuting with visibility replacement at `N` (values
`≤ N`) reads `min (v d) (v c)` off the row of `u` capped at `c`, at every cell `d` below `u` of
grade at most `N`. -/
theorem exists_controllerRead {v : Fin S.card → Label.{u}} {u c : Fin S.card}
    (hloc : TransformsTo (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex u) ↦
      S.toCellScheme.grade d) (S.rows.row u) fun d ↦ min (v d) (v u))
    {N : ℕ} (hc : c ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u))
    (hcN : S.toCellScheme.grade c = N) (hcu : v c ≤ v u) :
    ∃ Φ : Label.{u} → Label.{u}, Monotone Φ ∧ Φ ⊥ = ⊥ ∧
      (∀ i ≤ N, ∀ x, Φ (visibilityReplace N i x) = visibilityReplace N i (Φ x)) ∧
      ∀ d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u), S.toCellScheme.grade d ≤ N →
        min (v d) (v c) = Φ (min (S.rowAt u d) (S.rowAt u c)) := by
  obtain ⟨g, σ, hw, hq⟩ := hloc
  refine ⟨fun x ↦ min (σ x) (g N), fun x y hxy ↦ min_le_min_right _ (hw.monotone hxy),
    by simp [hw.map_bot], fun i hi x ↦ hw.min_visibilityReplace hi x, fun d hd hdN ↦ ?_⟩
  have hqd := hq ⟨d, hd⟩
  have hqc := hq ⟨c, hc⟩
  simp only at hqd hqc
  rw [← rowAt_of_mem hd] at hqd
  rw [← rowAt_of_mem hc, hcN] at hqc
  have hgd : g N ≤ g (S.toCellScheme.grade d) := hw.antitone hdN
  have hvc : v c = min (σ (S.rowAt u c)) (g N) := by rw [← hqc, min_eq_left hcu]
  calc min (v d) (v c) = min (min (v d) (v u)) (v c) := by
        rw [min_assoc, min_eq_right hcu]
    _ = min (min (σ (S.rowAt u d)) (g (S.toCellScheme.grade d)))
          (min (σ (S.rowAt u c)) (g N)) := by rw [hqd, ← hvc]
    _ = min (min (σ (S.rowAt u d)) (σ (S.rowAt u c))) (g N) := by
        rw [min_min_min_comm, min_eq_right hgd]
    _ = min (σ (min (S.rowAt u d) (S.rowAt u c))) (g N) := by
        rw [hw.monotone.map_min]

/-- A cell has grade at most `N` exactly when it lies below a controller of full scope and grade
`N`. -/
theorem mem_below_of_gradedIndex_eq {N : ℕ} {u d : Fin S.card}
    (hu : S.toCellScheme.gradedIndex u = (univ, N)) (hd : S.toCellScheme.grade d ≤ N) :
    d ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u) := by
  rw [CellScheme.mem_below, hu, CellScheme.gradedIndex_le_iff]
  exact ⟨subset_univ _, hd⟩

section Transfer

variable (hcons : S.rows.IsConsistent) {v : Fin S.card → Label.{u}} {u c : Fin S.card}
  (hloc : TransformsTo (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex u) ↦
    S.toCellScheme.grade d) (S.rows.row u) fun d ↦ min (v d) (v u))
  {N : ℕ} (hvc : IsSelfVisible N (v c)) (hcN : S.toCellScheme.grade c = N) (hcu : v c ≤ v u)
include hloc hcN hcu

variable (hu : S.toCellScheme.gradedIndex u = (univ, N))
include hu

/-- **A bottom request transfers** from the row of a controller to a lawful section. -/
theorem min_eq_bot_of_controller {z : Fin S.card} (hz : S.toCellScheme.grade z ≤ N)
    (h : min (S.rowAt u z) (S.rowAt u c) = ⊥) : min (v z) (v c) = ⊥ := by
  obtain ⟨Φ, -, hΦb, -, hΦ⟩ := exists_controllerRead hloc
    (mem_below_of_gradedIndex_eq hu hcN.le) hcN hcu
  rw [hΦ z (mem_below_of_gradedIndex_eq hu hz) hz, h, hΦb]

include hcons hvc in
/-- **An exact request transfers** from the row of a controller to a lawful section: a read
through a reference at an offset `i ≤ N`. -/
theorem min_eq_visibilityReplace_of_controller {x y : Fin S.card} {i : ℕ} (hi : i ≤ N)
    (hx : S.toCellScheme.grade x ≤ N) (hy : S.toCellScheme.grade y ≤ N)
    (h : min (S.rowAt u x) (S.rowAt u c) =
      min (visibilityReplace N i (S.rowAt u y)) (S.rowAt u c)) :
    min (v x) (v c) = min (visibilityReplace N i (v y)) (v c) := by
  have hcb := mem_below_of_gradedIndex_eq hu hcN.le
  obtain ⟨Φ, -, -, hΦv, hΦ⟩ := exists_controllerRead hloc hcb hcN hcu
  have hrc : IsSelfVisible N (S.rowAt u c) := hcN ▸ isSelfVisible_rowAt hcons hcb
  rw [hΦ x (mem_below_of_gradedIndex_eq hu hx) hx, h,
    ← visibilityReplace_min_of_isSelfVisible hi hrc, hΦv i hi,
    ← hΦ y (mem_below_of_gradedIndex_eq hu hy) hy, visibilityReplace_min_of_isSelfVisible hi hvc]

include hcons hvc in
/-- **A high request transfers** from the row of a controller to a lawful section: a read through
a marker at an offset `i ≤ N`. -/
theorem visibilityReplace_le_of_controller {a y : Fin S.card} {i : ℕ} (hi : i ≤ N)
    (ha : S.toCellScheme.grade a ≤ N) (hy : S.toCellScheme.grade y ≤ N)
    (h : min (visibilityReplace N i (S.rowAt u a)) (S.rowAt u c) ≤
      min (S.rowAt u y) (S.rowAt u c)) :
    min (visibilityReplace N i (v a)) (v c) ≤ min (v y) (v c) := by
  have hcb := mem_below_of_gradedIndex_eq hu hcN.le
  obtain ⟨Φ, hΦm, -, hΦv, hΦ⟩ := exists_controllerRead hloc hcb hcN hcu
  have hrc : IsSelfVisible N (S.rowAt u c) := hcN ▸ isSelfVisible_rowAt hcons hcb
  rw [hΦ y (mem_below_of_gradedIndex_eq hu hy) hy, ← visibilityReplace_min_of_isSelfVisible hi hvc,
    hΦ a (mem_below_of_gradedIndex_eq hu ha) ha, ← hΦv i hi]
  rw [← visibilityReplace_min_of_isSelfVisible hi hrc] at h
  exact hΦm h

end Transfer

end Scheme

/-! ### The admitted-controller recovery of a growth carrier -/

namespace GrowthCarrier

variable {α : Ordinal.{u}} {J n : ℕ} {t' : StageType.{u} α J} {D : Scheme.{u} (n + 1)}
  {e : Fin n ↪ Fin J} (G : GrowthCarrier t'.toScheme D e) (Q : StageType.GrowthRequests t' D)

/-- The cell of the carrier at a cell of the context, along the context face. -/
noncomputable def contextCell (x : Fin t'.card) : Fin G.scheme.card :=
  G.scheme.faceCell Fin.castSuccEmb G.comap_context x

/-- The cell of the carrier at a cell of the donor, along the donor face. -/
noncomputable def donorCell (j : Fin D.card) : Fin G.scheme.card :=
  G.scheme.faceCell (extendByLast e) G.comap_donor j

/-- An **admitted controller**: a cell of the carrier whose row, read on the context face and on
the donor face, satisfies the requests. -/
def IsAdmittedController (u : Fin G.scheme.card) : Prop :=
  ∀ j, Q.CorrectAt (fun x ↦ G.scheme.rowAt u (G.contextCell x)) j
    (G.scheme.rowAt u (G.donorCell j))

/-- **The admitted-controller recovery**: if the carrier has a cell of full scope at the grade `N`
of the cap, every such cell is an admitted controller, the donor cells have grade at most `N`, and
the references, the marker and their offsets are at most `N`, then the carrier recovers the
relation of the requests from every section of the context.  Availability at the cap gives an
admitted controller above it, and its row transfers to every lawful section
(`Scheme.min_eq_bot_of_controller`, `Scheme.min_eq_visibilityReplace_of_controller`,
`Scheme.visibilityReplace_le_of_controller`).  No coding hypothesis is used. -/
theorem recovers_of_admittedControllers
    (hfull : ∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold))
    (hadm : ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
      G.IsAdmittedController Q u)
    (hdon : ∀ j, G.scheme.toCellScheme.grade (G.donorCell j) ≤ Q.threshold)
    (href : ∀ j ∈ Q.exacts, t'.toCellScheme.grade (Q.ref j) ≤ Q.threshold ∧
      Q.offset j ≤ Q.threshold)
    (hmk : t'.toCellScheme.grade Q.marker ≤ Q.threshold ∧ Q.markerOffset ≤ Q.threshold)
    (σ : Fin t'.card → Label.{u}) : G.Recovers σ (Q.CorrectAt σ) := by
  intro v hv hctx i j hij
  have hcons : G.scheme.rows.IsConsistent := G.isLegal.isConsistent
  have hvσ (x : Fin t'.card) : v (G.contextCell x) = σ x := hctx _ x rfl
  have hgc (x : Fin t'.card) :
      G.scheme.toCellScheme.grade (G.contextCell x) = t'.toCellScheme.grade x :=
    G.scheme.grade_faceCell G.comap_context x
  have hdj : G.scheme.cellMap (extendByLast e) i = G.donorCell j :=
    congrArg (G.scheme.cellMap (extendByLast e)) (Fin.ext hij)
  rw [hdj]
  obtain ⟨w, hw⟩ := hfull
  have hcN : G.scheme.toCellScheme.grade (G.contextCell Q.cap) = Q.threshold := hgc Q.cap
  obtain ⟨u', hu'g, hle⟩ := hv.availability (G.contextCell Q.cap) w
    (by rw [show G.scheme.toCellScheme.scope w = univ from congrArg Prod.fst hw]
        exact subset_univ _)
    (hcN.trans (congrArg Prod.snd hw).symm)
  have hu' : G.scheme.toCellScheme.gradedIndex u' = (univ, Q.threshold) := hu'g.trans hw
  have hA := hadm u' hu' j
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hvσ]
    exact Scheme.min_eq_bot_of_controller (hv.locality u') hcN hle hu' (hdon j) (hA.1 hz)
  · rw [StageType.GrowthRequests.readExact, ← hvσ, ← hvσ]
    have hr := href j hf
    exact Scheme.min_eq_visibilityReplace_of_controller hcons (hv.locality u')
      (hcN ▸ hv.orderly _) hcN hle hu' hr.2 (hdon j)
      ((hgc _).trans_le hr.1) (hA.2.1 hf)
  · rw [StageType.GrowthRequests.readMarker, ← hvσ, ← hvσ]
    exact Scheme.visibilityReplace_le_of_controller hcons (hv.locality u')
      (hcN ▸ hv.orderly _) hcN hle hu' hmk.2
      ((hgc _).trans_le hmk.1) (hdon j) (hA.2.2 hy)

/-- A **controller admitted on the class** of `t'` below the cap: a cell whose row satisfies the
requests whenever its row reads no cell of `t'` below the cap as `⊥` unless `t'` does, and reads
the cap above `⊥`.  This asks correctness of fewer rows than `IsAdmittedController`. -/
def IsClassAdmittedController (u : Fin G.scheme.card) : Prop :=
  (∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      G.scheme.rowAt u (G.contextCell x) = ⊥ → t'.label x = ⊥) →
    G.scheme.rowAt u (G.contextCell Q.cap) ≠ ⊥ → G.IsAdmittedController Q u

/-- **The admitted-controller recovery on the class**: as `recovers_of_admittedControllers`, with
controllers admitted only on the class, for every context section `σ` with the bottom pattern of
`t'` below the cap and a cap value other than `⊥`.  The bottom pattern transfers from `σ` to the
row of the controller in one direction: a row value `⊥` is read as `⊥` (the map `Φ` of
`Scheme.exists_controllerRead` fixes `⊥`), while a positive row value may be read as `⊥`. -/
theorem recovers_of_classAdmittedControllers
    (hfull : ∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold))
    (hadm : ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
      G.IsClassAdmittedController Q u)
    (hdon : ∀ j, G.scheme.toCellScheme.grade (G.donorCell j) ≤ Q.threshold)
    (href : ∀ j ∈ Q.exacts, t'.toCellScheme.grade (Q.ref j) ≤ Q.threshold ∧
      Q.offset j ≤ Q.threshold)
    (hmk : t'.toCellScheme.grade Q.marker ≤ Q.threshold ∧ Q.markerOffset ≤ Q.threshold)
    {σ : Fin t'.card → Label.{u}}
    (hclass : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      σ x = ⊥ → t'.label x = ⊥)
    (hcap : σ Q.cap ≠ ⊥) : G.Recovers σ (Q.CorrectAt σ) := by
  intro v hv hctx i j hij
  have hcons : G.scheme.rows.IsConsistent := G.isLegal.isConsistent
  have hvσ (x : Fin t'.card) : v (G.contextCell x) = σ x := hctx _ x rfl
  have hgc (x : Fin t'.card) :
      G.scheme.toCellScheme.grade (G.contextCell x) = t'.toCellScheme.grade x :=
    G.scheme.grade_faceCell G.comap_context x
  have hdj : G.scheme.cellMap (extendByLast e) i = G.donorCell j :=
    congrArg (G.scheme.cellMap (extendByLast e)) (Fin.ext hij)
  rw [hdj]
  obtain ⟨w, hw⟩ := hfull
  have hcN : G.scheme.toCellScheme.grade (G.contextCell Q.cap) = Q.threshold := hgc Q.cap
  obtain ⟨u', hu'g, hle⟩ := hv.availability (G.contextCell Q.cap) w
    (by rw [show G.scheme.toCellScheme.scope w = univ from congrArg Prod.fst hw]
        exact subset_univ _)
    (hcN.trans (congrArg Prod.snd hw).symm)
  have hu' : G.scheme.toCellScheme.gradedIndex u' = (univ, Q.threshold) := hu'g.trans hw
  obtain ⟨Φ, -, hΦb, -, hΦ⟩ := Scheme.exists_controllerRead (hv.locality u')
    (Scheme.mem_below_of_gradedIndex_eq hu' hcN.le) hcN hle
  have hvc : v (G.contextCell Q.cap) ≠ ⊥ := by rw [hvσ]; exact hcap
  -- the row of the controller is in the class
  have hrow : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      G.scheme.rowAt u' (G.contextCell x) = ⊥ → t'.label x = ⊥ := by
    intro x hx hr
    have hxN : G.scheme.toCellScheme.grade (G.contextCell x) ≤ Q.threshold := by
      rw [hgc]
      exact hx.2
    have h := hΦ _ (Scheme.mem_below_of_gradedIndex_eq hu' hxN) hxN
    rw [hr, min_eq_left bot_le, hΦb] at h
    refine hclass x hx ?_
    rw [← hvσ]
    rcases min_eq_bot.mp h with h' | h'
    · exact h'
    · exact absurd h' hvc
  have hrc : G.scheme.rowAt u' (G.contextCell Q.cap) ≠ ⊥ := by
    intro hr
    have h := hΦ _ (Scheme.mem_below_of_gradedIndex_eq hu' hcN.le) hcN.le
    rw [min_self, hr, min_self, hΦb] at h
    exact hvc h
  have hA := hadm u' hu' hrow hrc j
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hvσ]
    exact Scheme.min_eq_bot_of_controller (hv.locality u') hcN hle hu' (hdon j) (hA.1 hz)
  · rw [StageType.GrowthRequests.readExact, ← hvσ, ← hvσ]
    have hr := href j hf
    exact Scheme.min_eq_visibilityReplace_of_controller hcons (hv.locality u')
      (hcN ▸ hv.orderly _) hcN hle hu' hr.2 (hdon j)
      ((hgc _).trans_le hr.1) (hA.2.1 hf)
  · rw [StageType.GrowthRequests.readMarker, ← hvσ, ← hvσ]
    exact Scheme.visibilityReplace_le_of_controller hcons (hv.locality u')
      (hcN ▸ hv.orderly _) hcN hle hu' hmk.2
      ((hgc _).trans_le hmk.1) (hdon j) (hA.2.2 hy)

/-! ### What bountifulness at the activation grade asks of the requests -/

/-- The **context face at the grade `N`**: the graded pair of the first points at `N`. -/
def contextIndex (N : ℕ) : Finset (Fin (J + 1)) × ℕ := (univ.map Fin.castSuccEmb, N)

theorem contextIndex_le (N : ℕ) :
    contextIndex (J := J) N ≤ ((univ : Finset (Fin (J + 1))), N) :=
  ⟨subset_univ _, le_rfl⟩

/-- A cell of the context of grade at most `N` lies below the context face at `N`. -/
theorem contextCell_mem_below {N : ℕ} {x : Fin t'.card} (hx : t'.toCellScheme.grade x ≤ N) :
    G.contextCell x ∈ G.scheme.toCellScheme.below (contextIndex N) := by
  rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff, contextCell,
    G.scheme.scope_faceCell, G.scheme.grade_faceCell]
  exact ⟨map_subset_map.mpr (subset_univ _), hx⟩

/-- **Bountifulness at the activation grade forces the capped request lift.**  Let the rows of
the carrier lift capped from the context face at `N` to `(univ, N)`, every cell at `(univ, N)` be
a controller admitted on the class, and the request cells have grade at most `N`.  Then for every
labelling `w` lawful below `(univ, N)`, every cap `γ` self-visible at `N`, and every labelling `s`
lawful below the context face that agrees with `w` capped at `γ`, has the bottom class of `t'`
below the cap, and a cap value other than `⊥`, some `w'` lawful below `(univ, N)` agrees with `w`
capped at `γ`, is `s` on the context face, and reads the requests from `s` on the donor face.

So every lawful section of the context in the cap ball of a lawful section below `(univ, N)`,
read through the requests, is the donor face of a lawful section; a context and a donor where
this fails obstruct every bountiful carrier with admitted controllers at the activation grade. -/
theorem exists_requestLift_of_cappedLift
    (hlift : G.scheme.rows.CappedLift (contextIndex_le (J := J) Q.threshold))
    (hfull : ∃ w₀, G.scheme.toCellScheme.gradedIndex w₀ = (univ, Q.threshold))
    (hadm : ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
      G.IsClassAdmittedController Q u)
    (hdon : ∀ j, G.scheme.toCellScheme.grade (G.donorCell j) ≤ Q.threshold)
    (href : ∀ j ∈ Q.exacts, t'.toCellScheme.grade (Q.ref j) ≤ Q.threshold ∧
      Q.offset j ≤ Q.threshold)
    (hmk : t'.toCellScheme.grade Q.marker ≤ Q.threshold ∧ Q.markerOffset ≤ Q.threshold)
    {w s : Fin G.scheme.card → Label.{u}}
    (hw : G.scheme.rows.IsLawfulBelow (univ, Q.threshold) fun d ↦ w d)
    (hs : G.scheme.rows.IsLawfulBelow (contextIndex Q.threshold) fun d ↦ s d)
    {γ : Label.{u}} (hγ : IsSelfVisible Q.threshold γ)
    (hag : ∀ d ∈ G.scheme.toCellScheme.below (contextIndex Q.threshold),
      min (s d) γ = min (w d) γ)
    (hclass : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      s (G.contextCell x) = ⊥ → t'.label x = ⊥)
    (hcap : s (G.contextCell Q.cap) ≠ ⊥) :
    ∃ w' : Fin G.scheme.card → Label.{u},
      G.scheme.rows.IsLawfulBelow (univ, Q.threshold) (fun d ↦ w' d) ∧
      (∀ d ∈ G.scheme.toCellScheme.below (univ, Q.threshold), min (w' d) γ = min (w d) γ) ∧
      (∀ d ∈ G.scheme.toCellScheme.below (contextIndex Q.threshold), w' d = s d) ∧
      ∀ j, Q.CorrectAt (fun x ↦ s (G.contextCell x)) j (w' (G.donorCell j)) := by
  classical
  set N := Q.threshold
  obtain ⟨q', ⟨hq', hq'cap⟩, hq'eq⟩ := hlift γ hγ (fun d ↦ w d) hw
    ⟨hs, fun d ↦ hag d.1 d.2⟩
  let w' : Fin G.scheme.card → Label.{u} := fun d ↦
    if h : d ∈ G.scheme.toCellScheme.below (univ, N) then q' ⟨d, h⟩ else ⊥
  have hw'q : (fun d : G.scheme.toCellScheme.below (univ, N) ↦ w' d) = q' := by
    funext d
    simp only [w']
    exact dite_eq_left_of_eq_true (eq_true d.2)
  have hbelow (d : Fin G.scheme.card) (hd : G.scheme.toCellScheme.grade d ≤ N) :
      d ∈ G.scheme.toCellScheme.below (univ, N) := by
    rw [CellScheme.mem_below, CellScheme.gradedIndex_le_iff]
    exact ⟨subset_univ _, hd⟩
  have hctxw (d) (hd : d ∈ G.scheme.toCellScheme.below (contextIndex N)) : w' d = s d := by
    have h1 := congrFun hq'eq ⟨d, hd⟩
    have hdN : d ∈ G.scheme.toCellScheme.below (univ, N) :=
      G.scheme.toCellScheme.below_mono (contextIndex_le N) hd
    simp only [Function.comp_apply, Set.inclusion] at h1
    simp only [w', hdN, dite_true]
    exact h1
  have hlaw : G.scheme.rows.IsLawfulBelow (univ, N) (fun d ↦ w' d) := by
    rw [hw'q]; exact hq'
  refine ⟨w', hlaw, fun d hd ↦ ?_, hctxw, ?_⟩
  · have h1 := hq'cap ⟨d, hd⟩
    simp only [w', hd, dite_true]
    exact h1
  -- the recovery, below `(univ, N)`
  obtain ⟨hord, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hlaw
  have hcons : G.scheme.rows.IsConsistent := G.isLegal.isConsistent
  have hgc (x : Fin t'.card) :
      G.scheme.toCellScheme.grade (G.contextCell x) = t'.toCellScheme.grade x :=
    G.scheme.grade_faceCell G.comap_context x
  have hcN : G.scheme.toCellScheme.grade (G.contextCell Q.cap) = N := hgc Q.cap
  have hsx (x : Fin t'.card) (hx : t'.toCellScheme.grade x ≤ N) :
      w' (G.contextCell x) = s (G.contextCell x) :=
    hctxw _ (G.contextCell_mem_below hx)
  obtain ⟨w₀, hw₀⟩ := hfull
  obtain ⟨u', hu'g, hle⟩ := havail (G.contextCell Q.cap) w₀ (hbelow w₀ (by
      rw [show G.scheme.toCellScheme.grade w₀ = N from congrArg Prod.snd hw₀]))
    (by rw [show G.scheme.toCellScheme.scope w₀ = univ from congrArg Prod.fst hw₀]
        exact subset_univ _)
    (hcN.trans (congrArg Prod.snd hw₀).symm)
  have hu' : G.scheme.toCellScheme.gradedIndex u' = (univ, N) := hu'g.trans hw₀
  have hu'b : u' ∈ G.scheme.toCellScheme.below (univ, N) := by
    rw [CellScheme.mem_below, hu']
  have hloc' := hloc u' hu'b
  have hvc : IsSelfVisible N (w' (G.contextCell Q.cap)) :=
    hcN ▸ hord _ (hbelow _ hcN.le)
  obtain ⟨Φ, -, hΦb, -, hΦ⟩ := Scheme.exists_controllerRead hloc'
    (Scheme.mem_below_of_gradedIndex_eq hu' hcN.le) hcN hle
  have hcap' : w' (G.contextCell Q.cap) ≠ ⊥ := by rw [hsx _ le_rfl]; exact hcap
  have hrow : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      G.scheme.rowAt u' (G.contextCell x) = ⊥ → t'.label x = ⊥ := by
    intro x hx hr
    have hxN : G.scheme.toCellScheme.grade (G.contextCell x) ≤ N := by
      rw [hgc]; exact hx.2
    have h := hΦ _ (Scheme.mem_below_of_gradedIndex_eq hu' hxN) hxN
    rw [hr, min_eq_left bot_le, hΦb] at h
    refine hclass x hx ?_
    rw [← hsx x (by rw [← hgc]; exact hxN)]
    rcases min_eq_bot.mp h with h' | h'
    · exact h'
    · exact absurd h' hcap'
  have hrc : G.scheme.rowAt u' (G.contextCell Q.cap) ≠ ⊥ := by
    intro hr
    have h := hΦ _ (Scheme.mem_below_of_gradedIndex_eq hu' hcN.le) hcN.le
    rw [min_self, hr, min_self, hΦb] at h
    exact hcap' h
  intro j
  have hA := hadm u' hu' hrow hrc j
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · beta_reduce
    rw [← hsx _ le_rfl]
    exact Scheme.min_eq_bot_of_controller hloc' hcN hle hu' (hdon j) (hA.1 hz)
  · beta_reduce
    rw [StageType.GrowthRequests.readExact, ← hsx _ le_rfl, ← hsx _ (href j hf).1]
    exact Scheme.min_eq_visibilityReplace_of_controller hcons hloc' hvc hcN hle hu'
      (href j hf).2 (hdon j) ((hgc _).trans_le (href j hf).1) (hA.2.1 hf)
  · beta_reduce
    rw [StageType.GrowthRequests.readMarker, ← hsx _ le_rfl, ← hsx _ hmk.1]
    exact Scheme.visibilityReplace_le_of_controller hcons hloc' hvc hcN hle hu' hmk.2
      ((hgc _).trans_le hmk.1) (hdon j) (hA.2.2 hy)

end GrowthCarrier

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthRecognition
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthRelativeLiftCases
-- import VaughtConjecture.Continuation.GrowthControllerRecovery

/-!
# Admission on the exact class, and recovery by recognition

Roadmap, Layer 3 ((R3) and (R4), the controllers of the growth construction).

A carrier whose cells of full scope at the threshold are all admitted cannot be continued by good
levels (`ProfileTower.Lvl.Good.not_forall_admitted`).  This file states the two notions that
replace it.

* **Admission on the exact class** (`StageType.GrowthRequests.AdmitsOnClass`): `(s, v)` reads the
  requests whenever `s` has exactly the bottom pattern of `t'` below the cap and a cap value other
  than `⊥`.  It is required of the catalogue states at the grades at least the threshold only (the
  activation grade is the threshold; no further cutoff).  One-way admission
  (`StageType.GrowthRequests.Admits`) implies it.  The relative lift on the exact class
  (`StageType.GrowthRequests.HasRelativeLiftOnClass`) follows from the relative lift
  (`StageType.GrowthRequests.hasRelativeLiftOnClass_of_hasRelativeLift`): on the class and at a
  positive cap the old pair reads the requests outright, and at the cap `⊥` the pair of labels
  serves as the old pair.
* **Recognition** (`GrowthCarrier.Recognizes`): every lawful section of the carrier, capped at a
  label `H` at least its cap value and self-visible at the threshold, is on the context cells below
  the cap and on the donor cells the image of a state admitted on the exact class under a monotone
  map fixing `⊥`, commuting with visibility replacement at the threshold, and reflecting `⊥` on the
  context values of the state below the cap.  It replaces "every cell of full scope at the
  threshold is admitted": the state is recognized in the section, not read off one row, and the
  reflection of `⊥` carries the bottom pattern from the section to the state in both directions.
* **Recovery by recognition** (`GrowthCarrier.recovers_of_recognizes`): a recognizing carrier
  recovers the relation of the requests from every context section with exactly the bottom pattern
  of `t'` below the cap and a cap value other than `⊥`; the labels of `t'` are such a section.

## References

The controllers and the growth step are those of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

namespace GrowthRequests

section Class

variable {t' : StageType.{u} α k} {D : Scheme.{u} (n + 1)} (Q : GrowthRequests t' D)

/-- **Admission on the exact class**: if `s` is `⊥` below the cap exactly where `t'` is labelled
`⊥`, and the cap value of `s` is not `⊥`, then `v` reads the requests from `s`. -/
def AdmitsOnClass (s : Fin t'.card → Label.{u}) (v : Fin D.card → Label.{u}) : Prop :=
  (∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap), s x = ⊥ ↔ t'.label x = ⊥) →
    s Q.cap ≠ ⊥ → ∀ j, Q.CorrectAt s j (v j)

variable {Q}

/-- One-way admission implies admission on the exact class. -/
theorem Admits.admitsOnClass {s : Fin t'.card → Label.{u}} {v : Fin D.card → Label.{u}}
    (h : Q.Admits s v) : Q.AdmitsOnClass s v :=
  fun hcls hcap ↦ h (fun x hx hb ↦ (hcls x hx).mp hb) hcap

/-- **The relation of the requests is carried by a monotone map** fixing `⊥` and commuting with
visibility replacement at the threshold. -/
theorem CorrectAt.map {s : Fin t'.card → Label.{u}} {j : Fin D.card} {ℓ : Label.{u}}
    (h : Q.CorrectAt s j ℓ) {θ : Label.{u} → Label.{u}} (hθ : Monotone θ) (hθb : θ ⊥ = ⊥)
    (hθv : ∀ i ≤ Q.threshold, ∀ x, θ (visibilityReplace Q.threshold i x) =
      visibilityReplace Q.threshold i (θ x))
    (hoff : j ∈ Q.exacts → Q.offset j ≤ Q.threshold) (hR : Q.markerOffset ≤ Q.threshold) :
    Q.CorrectAt (θ ∘ s) j (θ ℓ) := by
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · change min (θ ℓ) (θ (s Q.cap)) = ⊥
    rw [← hθ.map_min, h.1 hz, hθb]
  · change min (θ ℓ) (θ (s Q.cap)) =
      min (visibilityReplace Q.threshold (Q.offset j) (θ (s (Q.ref j)))) (θ (s Q.cap))
    rw [← hθ.map_min, h.2.1 hf, readExact, ← hθv _ (hoff hf), hθ.map_min]
  · change min (visibilityReplace Q.threshold Q.markerOffset (θ (s Q.marker))) (θ (s Q.cap)) ≤
      min (θ ℓ) (θ (s Q.cap))
    have h1 := h.2.2 hy
    rw [readMarker] at h1
    rw [← hθv _ hR, ← hθ.map_min, ← hθ.map_min]
    exact hθ h1

/-- The relation of the requests reads a section only at the cap, the references and the
marker. -/
theorem CorrectAt.congr {s s' : Fin t'.card → Label.{u}} {j : Fin D.card} {ℓ : Label.{u}}
    (h : Q.CorrectAt s j ℓ) (hc : s Q.cap = s' Q.cap)
    (hr : j ∈ Q.exacts → s (Q.ref j) = s' (Q.ref j)) (hm : s Q.marker = s' Q.marker) :
    Q.CorrectAt s' j ℓ := by
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hc]; exact h.1 hz
  · rw [← hc, readExact, ← hr hf, ← hc]; exact h.2.1 hf
  · rw [readMarker, ← hm, ← hc]; exact h.2.2 hy

/-- **Uncapping the relation of the requests**: a capping `H` at least the cap value and
self-visible at the threshold changes no read. -/
theorem CorrectAt.of_min {s : Fin t'.card → Label.{u}} {j : Fin D.card} {ℓ H : Label.{u}}
    (h : Q.CorrectAt (fun x ↦ min (s x) H) j (min ℓ H)) (hH : s Q.cap ≤ H)
    (hvis : IsSelfVisible Q.threshold H)
    (hoff : j ∈ Q.exacts → Q.offset j ≤ Q.threshold) (hR : Q.markerOffset ≤ Q.threshold) :
    Q.CorrectAt s j ℓ := by
  have hc : min (s Q.cap) H = s Q.cap := min_eq_left hH
  have key (a : Label.{u}) : min (min a H) (s Q.cap) = min a (s Q.cap) := by
    rw [min_assoc, min_eq_right hH]
  obtain ⟨h1, h2, h3⟩ := h
  simp only [hc] at h1 h2 h3
  refine ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩
  · rw [← key]; exact h1 hz
  · have := h2 hf
    rw [key, readExact, hc, visibilityReplace_min_of_isSelfVisible (hoff hf) hvis, key] at this
    rwa [readExact]
  · have := h3 hy
    rw [key, readMarker, hc, visibilityReplace_min_of_isSelfVisible hR hvis, key] at this
    rwa [readMarker]

end Class

/-! ### The relative lift on the exact class -/

variable {t' : StageType.{u} α k} {p : StageType.{u} α n} {e : Fin n ↪ Fin k}
  {d : StageType.{u} α (n + 1)}
  (hte : restrictFace e t' = some p) (hdp : restrictFace Fin.castSuccEmb d = some p)

/-- An **allowed pair on the exact class**: lawful sections of the context and of the donor,
equal on the root, admitted on the exact class. -/
def AllowedOnClass (Q : GrowthRequests t' d.toScheme) (u : Fin t'.card → Label.{u})
    (v : Fin d.card → Label.{u}) : Prop :=
  t'.rows.IsLawful u ∧ d.rows.IsLawful v ∧
    (∀ i, v (d.faceCell hdp i) = u (t'.faceCell hte i)) ∧ Q.AdmitsOnClass u v

/-- **The relative lift on the exact class.** -/
def HasRelativeLiftOnClass (Q : GrowthRequests t' d.toScheme) : Prop :=
  ∀ (u u' : Fin t'.card → Label.{u}) (v : Fin d.card → Label.{u}) (γ : Label.{u}),
    Q.AllowedOnClass hte hdp u v → t'.rows.IsLawful u' → IsSelfVisible Q.threshold γ →
    (∀ x, min (u' x) γ = min (u x) γ) →
    ∃ v' : Fin d.card → Label.{u}, Q.AllowedOnClass hte hdp u' v' ∧
      ∀ j, min (v' j) γ = min (v j) γ

/-- **The relative lift on the exact class from the relative lift**, for calibrated requests read
exactly at the labels of `t'` on a legal donor with a nonempty root.  Off the class (or at a cap
value `⊥`) the root lift suffices; on the class at a positive `γ` the old pair reads the requests
outright, so it is allowed; at `γ = ⊥` the labels of `t'` and `d` serve as the old pair. -/
theorem hasRelativeLiftOnClass_of_hasRelativeLift {Q : GrowthRequests t' d.toScheme}
    (hex : ∀ j ℓ, Q.CorrectAt t'.label j ℓ ↔ ℓ = d.label j) (hQ : Q.Calibrated hte)
    (hd : d.IsLegal) (hn : 0 < n) (hrel : Q.HasRelativeLift hte hdp) :
    Q.HasRelativeLiftOnClass hte hdp := by
  intro u u' v γ hall hu' hγ hag
  obtain ⟨hu, hv, hroot, hadm⟩ := hall
  by_cases hin : (∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ ↔ t'.label x = ⊥) ∧ u' Q.cap ≠ ⊥
  swap
  · obtain ⟨v', hv', hv'r, hv'c⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hv
      (isLawful_root hte hu') (hγ.mono hQ.arity) (fun i ↦ by rw [hroot i, hag])
    exact ⟨v', ⟨hu', hv', hv'r, fun h hc ↦ absurd ⟨h, hc⟩ hin⟩, hv'c⟩
  obtain ⟨hcls, hcb⟩ := hin
  by_cases hγb : γ = ⊥
  · -- the labels as the old pair
    have hlab : Q.Allowed hte hdp t'.label d.label :=
      ⟨t'.isLawful, d.isLawful, fun i ↦ by rw [StageType.label_faceCell, StageType.label_faceCell],
        fun _ _ j ↦ (hex j _).mpr rfl⟩
    obtain ⟨v', ⟨h1, h2, h3, h4⟩, -⟩ := hrel t'.label u' d.label ⊥ hlab hu'
      (isSelfVisible_bot _) (fun x ↦ by rw [min_bot_right, min_bot_right])
    exact ⟨v', ⟨h1, h2, h3, h4.admitsOnClass⟩, fun j ↦ by
      rw [hγb, min_bot_right, min_bot_right]⟩
  · -- the old pair reads the requests outright
    have hcls' : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
        u x = ⊥ ↔ t'.label x = ⊥ := fun x hx ↦
      (eq_bot_iff_of_min_eq (hag x) hγb).symm.trans (hcls x hx)
    have hcb' : u Q.cap ≠ ⊥ := fun h0 ↦ hcb ((eq_bot_iff_of_min_eq (hag Q.cap) hγb).mpr h0)
    have hcor := hadm hcls' hcb'
    obtain ⟨v', ⟨h1, h2, h3, h4⟩, hv'c⟩ :=
      hrel u u' v γ ⟨hu, hv, hroot, fun _ _ ↦ hcor⟩ hu' hγ hag
    exact ⟨v', ⟨h1, h2, h3, h4.admitsOnClass⟩, hv'c⟩

end GrowthRequests

end StageType

/-! ### Recovery by recognition -/

namespace GrowthCarrier

variable {α : Ordinal.{u}} {J n : ℕ} {t' : StageType.{u} α J} {D : Scheme.{u} (n + 1)}
  {e : Fin n ↪ Fin J} (G : GrowthCarrier t'.toScheme D e) (Q : StageType.GrowthRequests t' D)

/-- **Recognition** at a growth carrier: every lawful section `v` of the carrier, capped at some
`H` at least its cap value and self-visible at the threshold, is the image of a state `(s, w)`
admitted on the exact class under a monotone map `θ` fixing `⊥`, commuting with visibility
replacement at the threshold, and reflecting `⊥` on the values of `s` below the cap: at the
context cells below the cap and at the donor cells. -/
def Recognizes : Prop :=
  ∀ v : Fin G.scheme.card → Label.{u}, G.scheme.rows.IsLawful v →
    ∃ (s : Fin t'.card → Label.{u}) (w : Fin D.card → Label.{u}) (θ : Label.{u} → Label.{u})
      (H : Label.{u}), Q.AdmitsOnClass s w ∧ Monotone θ ∧ θ ⊥ = ⊥ ∧
      (∀ i ≤ Q.threshold, ∀ x, θ (visibilityReplace Q.threshold i x) =
        visibilityReplace Q.threshold i (θ x)) ∧
      IsSelfVisible Q.threshold H ∧ v (G.contextCell Q.cap) ≤ H ∧
      (∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
        θ (s x) = ⊥ → s x = ⊥) ∧
      (∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
        θ (s x) = min (v (G.contextCell x)) H) ∧
      ∀ j, θ (w j) = min (v (G.donorCell j)) H

/-- **Recovery by recognition**: a recognizing carrier recovers the relation of the requests from
every context section `σ` with exactly the bottom pattern of `t'` below the cap and a cap value
other than `⊥`.  The recognized state carries the bottom pattern of `σ` (reflection of `⊥`), so it
reads the requests; the map carries the reads to `σ` capped at `H`, and the capping at `H`, at
least the cap value, changes no read.  The references and the marker lie below the cap. -/
theorem recovers_of_recognizes (hrec : G.Recognizes Q)
    (href : ∀ j ∈ Q.exacts, Q.ref j ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap) ∧
      Q.offset j ≤ Q.threshold)
    (hmk : Q.marker ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap) ∧
      Q.markerOffset ≤ Q.threshold)
    {σ : Fin t'.card → Label.{u}}
    (hclass : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      σ x = ⊥ ↔ t'.label x = ⊥)
    (hcap : σ Q.cap ≠ ⊥) : G.Recovers σ (Q.CorrectAt σ) := by
  intro v hv hctx i j hij
  have hvσ (x : Fin t'.card) : v (G.contextCell x) = σ x := hctx _ x rfl
  have hdj : G.scheme.cellMap (extendByLast e) i = G.donorCell j :=
    congrArg (G.scheme.cellMap (extendByLast e)) (Fin.ext hij)
  rw [hdj]
  obtain ⟨s, w, θ, H, hadm, hθm, hθb, hθv, hHv, hHc, hrefl, hs, hw⟩ := hrec v hv
  rw [hvσ] at hHc
  have hHb : H ≠ ⊥ := fun h0 ↦ hcap (le_bot_iff.mp (h0 ▸ hHc))
  have hcb : Q.cap ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap) :=
    CellScheme.mem_below_gradedIndex _ _
  -- the bottom pattern passes to the state
  have hbot (x : Fin t'.card) (hx : x ∈ t'.toCellScheme.below
      (t'.toCellScheme.gradedIndex Q.cap)) : s x = ⊥ ↔ σ x = ⊥ := by
    rw [← hvσ]
    constructor
    · intro h0
      have h1 := hs x hx
      rw [h0, hθb] at h1
      rcases min_eq_bot.mp h1.symm with h | h
      · exact h
      · exact absurd h hHb
    · intro h0
      refine hrefl x hx ?_
      rw [hs x hx, h0, min_eq_left bot_le]
  have hcor := hadm (fun x hx ↦ (hbot x hx).trans (hclass x hx))
    (fun h0 ↦ hcap ((hbot _ hcb).mp h0)) j
  have h1 := hcor.map hθm hθb hθv (fun hf ↦ (href j hf).2) hmk.2
  rw [hw j] at h1
  have h2 : Q.CorrectAt (fun x ↦ min (σ x) H) j (min (v (G.donorCell j)) H) :=
    h1.congr (by simp only [Function.comp_apply]; rw [hs _ hcb, hvσ])
      (fun hf ↦ by simp only [Function.comp_apply]; rw [hs _ (href j hf).1, hvσ])
      (by simp only [Function.comp_apply]; rw [hs _ hmk.1, hvσ])
  exact h2.of_min hHc hHv (fun hf ↦ (href j hf).2) hmk.2

end GrowthCarrier

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthStableRelativeLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthRecognition

/-!
# The relative lift on the exact class at requests calibrated on the class

Roadmap, Layer 3 ((R4), the stable evaluation of the growth carrier).

Calibrated requests (`StageType.GrowthRequests.Calibrated`) ask the cap row to be clean on the
root: a root cell labelled `⊥` in the context is read as `⊥` by the cap's row.  At the actual
context of (R3) this is part of the calibration; at the stable context of (R4) it fails in general
(the cap's row may code a cell labelled `⊥` by a value that the reading witness suppresses).  On
the **exact class** (sections with exactly the bottom pattern of the context below the cap) the
clause is not needed: a root cell labelled `⊥` is read as `⊥` by every section of the class, and
the cleaned cap row is `⊥` there by definition.

* `StageType.GrowthRequests.ClassCalibrated`: the fields of `Calibrated` with the root clause
  reduced to the grade bound.  Calibrated requests are calibrated on the class
  (`StageType.GrowthRequests.Calibrated.classCalibrated`).
* `StageType.GrowthRequests.ClassCalibrated.hasRelativeLiftOnClass`: requests calibrated on the
  class with a template (`StageType.GrowthRequests.HasTemplate`) have the relative lift on the
  exact class, for a legal donor with a nonempty root.  The four cases are those of
  `StageType.GrowthRequests.hasRelativeLift_of_template`; outside the class and at a cap value at
  most `γ` they are the cases already compiled, and the frame and the template image are re-proved
  here with the class in place of the root clause.

No relation between the requests and the labels of the context is used: the old pair of the lift
reads the requests outright whenever `γ ≠ ⊥`, since it lies in the class with the new section.

## References

The relative lift is the growth step of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

namespace GrowthRequests

variable {t' : StageType.{u} α k} {p : StageType.{u} α n} {e : Fin n ↪ Fin k}
  {d : StageType.{u} α (n + 1)}
  (hte : restrictFace e t' = some p) (hdp : restrictFace Fin.castSuccEmb d = some p)

/-- **Requests calibrated on the exact class**: every donor cell is a request; the cap has full
scope and a label other than `⊥`; the references and the marker are labelled other than `⊥` and,
with their offsets, lie at most at the threshold; the root cells have grade at most the threshold;
and the threshold is at least the arity `n + 1` of the donor.  This is `Calibrated` without the
cleanness of the cap row on the root. -/
structure ClassCalibrated (Q : GrowthRequests t' d.toScheme) : Prop where
  /-- Every donor cell is a bottom, an exact or a high request. -/
  cover : ∀ j, j ∈ Q.bottoms ∨ j ∈ Q.exacts ∨ j ∈ Q.highs
  /-- The cap has full scope. -/
  scope_cap : t'.toCellScheme.scope Q.cap = univ
  /-- The cap is not labelled `⊥`. -/
  label_cap : t'.label Q.cap ≠ ⊥
  /-- The references: grade and offset at most the threshold, label other than `⊥`. -/
  ref : ∀ j ∈ Q.exacts, t'.toCellScheme.grade (Q.ref j) ≤ Q.threshold ∧
    Q.offset j ≤ Q.threshold ∧ t'.label (Q.ref j) ≠ ⊥
  /-- The marker: grade and offset at most the threshold, label other than `⊥`. -/
  marker : t'.toCellScheme.grade Q.marker ≤ Q.threshold ∧ Q.markerOffset ≤ Q.threshold ∧
    t'.label Q.marker ≠ ⊥
  /-- The root cells lie below the cap. -/
  root : ∀ i, t'.toCellScheme.grade (t'.faceCell hte i) ≤ Q.threshold
  /-- The threshold is at least the arity of the donor. -/
  arity : n + 1 ≤ Q.threshold

/-- Calibrated requests are calibrated on the class. -/
theorem Calibrated.classCalibrated {Q : GrowthRequests t' d.toScheme} (hQ : Q.Calibrated hte) :
    Q.ClassCalibrated hte :=
  ⟨hQ.cover, hQ.scope_cap, hQ.label_cap, hQ.ref, hQ.marker, fun i ↦ (hQ.root i).1, hQ.arity⟩

/-- **The decoder on the cleaned cap row, on the exact class**: for a section `u'` with exactly
the bottom pattern of the context below the cap and a map `θ` fixing `⊥` and sending the cap row
at the cells of grade at most the threshold to `u'` capped at its cap value, `θ` sends the cleaned
cap row at the cap, the references, the marker and the root cells to `u'` capped at its cap value.
At a root cell labelled `⊥` both sides are `⊥`. -/
theorem ClassCalibrated.decoder_cleanedCapRow {Q : GrowthRequests t' d.toScheme}
    (hQ : Q.ClassCalibrated hte) {u' : Fin t'.card → Label.{u}} {θ : Label.{u} → Label.{u}}
    (hθb : θ ⊥ = ⊥)
    (hθr : ∀ x, t'.toCellScheme.grade x ≤ Q.threshold →
      θ (t'.rowAt Q.cap x) = min (u' x) (u' Q.cap))
    (hcls : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ ↔ t'.label x = ⊥) :
    θ (Q.cleanedCapRow Q.cap) = u' Q.cap ∧
      (∀ j ∈ Q.exacts, θ (Q.cleanedCapRow (Q.ref j)) = min (u' (Q.ref j)) (u' Q.cap)) ∧
      θ (Q.cleanedCapRow Q.marker) = min (u' Q.marker) (u' Q.cap) ∧
      ∀ i, θ (Q.cleanedCapRow (t'.faceCell hte i)) =
        min (u' (t'.faceCell hte i)) (u' Q.cap) := by
  refine ⟨?_, fun j hj ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [Q.cleanedCapRow_of_ne_bot hQ.label_cap, hθr _ le_rfl, min_self]
  · rw [Q.cleanedCapRow_of_ne_bot (hQ.ref j hj).2.2, hθr _ (hQ.ref j hj).1]
  · rw [Q.cleanedCapRow_of_ne_bot hQ.marker.2.2, hθr _ hQ.marker.1]
  · by_cases hb : t'.label (t'.faceCell hte i) = ⊥
    · have hu : u' (t'.faceCell hte i) = ⊥ :=
        (hcls _ (Q.mem_below_cap hQ.scope_cap (hQ.root i))).mpr hb
      rw [hu, min_eq_left bot_le]
      simp only [cleanedCapRow, hb, ite_true, hθb]
    · rw [Q.cleanedCapRow_of_ne_bot hb, hθr _ (hQ.root i)]

/-- **The relative lift by the template image on the exact class** (case 3): as
`StageType.GrowthRequests.Allowed.exists_lift_of_template`, for requests calibrated on the class
and a new section `u'` with exactly the bottom pattern of the context below the cap; the old pair
need only be admitted on the class. -/
theorem ClassCalibrated.exists_lift_of_template {Q : GrowthRequests t' d.toScheme}
    (hQ : Q.ClassCalibrated hte) (hT : Q.HasTemplate hte hdp) (hd : d.IsLegal) (hn : 0 < n)
    {u u' : Fin t'.card → Label.{u}} {v : Fin d.card → Label.{u}}
    (hadm : Q.AdmitsOnClass u v) (hu' : t'.rows.IsLawful u') {γ : Label.{u}}
    (hγ : IsSelfVisible Q.threshold γ) (hag : ∀ x, min (u' x) γ = min (u x) γ)
    (hcls : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ ↔ t'.label x = ⊥)
    (hlt : γ < u' Q.cap) (hmk : Q.highs.Nonempty → γ ≤ Q.readMarker u') :
    ∃ v' : Fin d.card → Label.{u}, Q.AllowedOnClass hte hdp u' v' ∧
      ∀ j, min (v' j) γ = min (v j) γ := by
  obtain ⟨V, hV, hVr, hVc, -, hVz⟩ := hT
  obtain ⟨θ, hW, hθv, hθr⟩ := Q.exists_capDecoder hu' hQ.scope_cap
  obtain ⟨hθc, hθref, hθmk, hθroot⟩ := hQ.decoder_cleanedCapRow hte hW.map_bot hθr hcls
  set c' := u' Q.cap with hc'
  have hc'b : c' ≠ ⊥ := ne_bot_of_gt hlt
  have hvis' : IsSelfVisible Q.threshold c' := hu'.orderly Q.cap
  -- the template image reads the requests from `u'`
  have hwc (j : Fin d.card) : Q.CorrectAt u' j (θ (V j)) :=
    Q.correctAt_map (hVc j) hW.monotone hW.map_bot hθv hθc (hθref j) hθmk hvis'
      (fun hf ↦ (hQ.ref j hf).2.1) hQ.marker.2.1
  -- the reads of `u'` are not `⊥`
  have hrefb (j : Fin d.card) (hj : j ∈ Q.exacts) : Q.readExact u' j ≠ ⊥ := by
    intro h0
    rcases min_eq_bot.mp h0 with h | h
    · exact (hQ.ref j hj).2.2 ((hcls _ (Q.mem_below_cap hQ.scope_cap (hQ.ref j hj).1)).mp
        (visibilityReplace_eq_bot_iff.mp h))
    · exact hc'b h
  have hmkb : Q.readMarker u' ≠ ⊥ := by
    intro h0
    rcases min_eq_bot.mp h0 with h | h
    · exact hQ.marker.2.2 ((hcls _ (Q.mem_below_cap hQ.scope_cap hQ.marker.1)).mp
        (visibilityReplace_eq_bot_iff.mp h))
    · exact hc'b h
  -- the template image has the bottom pattern of the template
  have hpat (j : Fin d.card) : θ (V j) = ⊥ ↔ V j = ⊥ := by
    by_cases hz : j ∈ Q.bottoms
    · rw [hVz j hz, hW.map_bot]
    refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, hW.map_bot]⟩
    rcases (hQ.cover j).resolve_left hz with hf | hy
    · have h1 := (hwc j).2.1 hf
      rw [h0, min_eq_left bot_le] at h1
      exact absurd h1.symm (hrefb j hf)
    · have h1 := (hwc j).2.2 hy
      rw [h0, min_eq_left bot_le, le_bot_iff] at h1
      exact absurd h1 hmkb
  have hw : d.rows.IsLawful (θ ∘ V) := templateImage_isLawful hV hQ.arity hW hpat
  -- the root lift at `c'`
  obtain ⟨v', hv', hv'r, hv'c⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hw
    (isLawful_root hte hu') (hvis'.mono hQ.arity)
    (fun i ↦ by rw [Function.comp_apply, hVr i, hθroot i, min_assoc, min_self])
  have hv'cor (j : Fin d.card) : Q.CorrectAt u' j (v' j) := correctAt_of_min_eq (hwc j) (hv'c j)
  refine ⟨v', ⟨hu', hv', hv'r, fun _ _ ↦ hv'cor⟩, fun j ↦ ?_⟩
  -- the `γ`-reading
  by_cases hγb : γ = ⊥
  · rw [hγb, min_bot_right, min_bot_right]
  have hγc : γ ≤ u Q.cap := by
    have h1 := hag Q.cap
    rw [← hc', min_eq_right hlt.le] at h1
    exact min_eq_right_iff.mp h1.symm
  have hA := hadm (fun x hx ↦ (eq_bot_iff_of_min_eq (hag x) hγb).symm.trans (hcls x hx))
    (fun h0 ↦ hγb (le_bot_iff.mp (h0 ▸ hγc))) j
  rw [min_eq_min_of_le (hv'c j) hlt.le]
  refine min_eq_min_of_correctAt (hwc j) hA hγ hag hlt.le hγc (hQ.cover j)
    (fun hf ↦ (hQ.ref j hf).2.1) fun hy ↦ ?_
  have hm := hmk ⟨j, hy⟩
  refine ⟨hm, ?_⟩
  have h1 := min_readMarker_eq hγ hag hlt.le hγc hQ.marker.2.1
  rw [min_eq_right hm] at h1
  exact min_eq_right_iff.mp h1.symm

/-- **The relative lift in the frame on the exact class** (case 2): as
`StageType.GrowthRequests.Allowed.exists_lift_of_frame`, for requests calibrated on the class, a
new section `u'` with exactly the bottom pattern of the context below the cap, and an old pair
admitted on the class. -/
theorem ClassCalibrated.exists_lift_of_frame {Q : GrowthRequests t' d.toScheme}
    (hQ : Q.ClassCalibrated hte) (hT : Q.HasTemplate hte hdp) (hd : d.IsLegal) (hn : 0 < n)
    {u u' : Fin t'.card → Label.{u}} {v : Fin d.card → Label.{u}}
    (hall : Q.AllowedOnClass hte hdp u v) (hu' : t'.rows.IsLawful u') {γ : Label.{u}}
    (hγ : IsSelfVisible Q.threshold γ) (hag : ∀ x, min (u' x) γ = min (u x) γ)
    (hcls : ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ ↔ t'.label x = ⊥)
    (hlt : γ < u' Q.cap) (hne : Q.highs.Nonempty) (hmk : Q.readMarker u' < γ) :
    ∃ v' : Fin d.card → Label.{u}, Q.AllowedOnClass hte hdp u' v' ∧
      ∀ j, min (v' j) γ = min (v j) γ := by
  obtain ⟨-, hv, hroot, hadm⟩ := hall
  obtain ⟨-, -, -, -, hVf, -⟩ := hT
  obtain ⟨θ, hW, hθv, hθr⟩ := Q.exists_capDecoder hu' hQ.scope_cap
  obtain ⟨hθc, hθref, hθmk, -⟩ := hQ.decoder_cleanedCapRow hte hW.map_bot hθr hcls
  have hvis' : IsSelfVisible Q.threshold (u' Q.cap) := hu'.orderly Q.cap
  have hγb : γ ≠ ⊥ := ne_bot_of_gt hmk
  -- the frame at `u'`
  have hframe (j : Fin d.card) (hj : j ∈ Q.exacts) : Q.readExact u' j < γ := by
    have h1 := hW.monotone (hVf hne j hj)
    rw [map_readExact hW.monotone hθv hθc (hθref j hj) hvis' (hQ.ref j hj).2.1,
      map_readMarker hW.monotone hθv hθc hθmk hvis' hQ.marker.2.1] at h1
    exact h1.trans_lt hmk
  -- `u` is in the class, with cap value at least `γ`
  have hγc : γ ≤ u Q.cap := by
    have h1 := hag Q.cap
    rw [min_eq_right hlt.le] at h1
    exact min_eq_right_iff.mp h1.symm
  have hA := hadm (fun x hx ↦ (eq_bot_iff_of_min_eq (hag x) hγb).symm.trans (hcls x hx))
    (fun h0 ↦ hγb (le_bot_iff.mp (h0 ▸ hγc)))
  -- the root lift of `v` at `γ`
  obtain ⟨v', hv', hv'r, hv'c⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hv
    (isLawful_root hte hu') (hγ.mono hQ.arity) (fun i ↦ by rw [hroot i, hag])
  refine ⟨v', ⟨hu', hv', hv'r, fun _ _ j ↦ ⟨fun hz ↦ ?_, fun hf ↦ ?_, fun hy ↦ ?_⟩⟩, hv'c⟩
  · -- a bottom request: `v` is `⊥` capped at `γ`, hence so is `v'`
    have h1 : min (v j) γ = ⊥ := by rw [← min_min_cap hγc, (hA j).1 hz, min_eq_left bot_le]
    rw [← hv'c j] at h1
    rcases min_eq_bot.mp h1 with h | h
    · rw [h, min_eq_left bot_le]
    · exact absurd h hγb
  · -- an exact request: the reads at `u` and `u'` are equal and below `γ`
    have ha := hframe j hf
    have h1 := min_readExact_eq hγ hag hlt.le hγc (hQ.ref j hf).2.1 (j := j)
    rw [min_eq_left ha.le] at h1
    have hu : Q.readExact u j = Q.readExact u' j := eq_of_min_eq_of_lt h1.symm ha
    have hvj : v j = Q.readExact u' j := eq_of_correctAt (hA j) hf hu (ha.trans_le hγc)
    have hv'j : v' j = Q.readExact u' j :=
      eq_of_min_eq_of_lt ((hv'c j).trans (by rw [hvj, min_eq_left ha.le])) ha
    rw [hv'j, min_eq_left (ha.trans hlt).le]
  · -- a high request: the marker reads at `u` and `u'` are equal and below `γ`
    have h1 := min_readMarker_eq hγ hag hlt.le hγc hQ.marker.2.1
    rw [min_eq_left hmk.le] at h1
    have hu : Q.readMarker u = Q.readMarker u' := eq_of_min_eq_of_lt h1.symm hmk
    have hb : Q.readMarker u' ≤ v j := by
      rw [← hu]
      exact ((hA j).2.2 hy).trans (min_le_left _ _)
    have hb' : Q.readMarker u' ≤ v' j := by
      have h2 : Q.readMarker u' ≤ min (v j) γ := le_min hb hmk.le
      rw [← hv'c j] at h2
      exact h2.trans (min_le_left _ _)
    exact le_min hb' (hmk.trans hlt).le

/-- **The relative lift on the exact class from a template**, for requests calibrated on the
class on a legal donor with a nonempty root.  Outside the class (or at a cap value `⊥`) the root
lift suffices and admission is vacuous; at a cap value at most `γ` the old pair, in the class with
the new section, reads the requests outright and
`StageType.GrowthRequests.Allowed.exists_lift_of_cap_le` applies; above `γ` the frame
(`StageType.GrowthRequests.ClassCalibrated.exists_lift_of_frame`) or the template image
(`StageType.GrowthRequests.ClassCalibrated.exists_lift_of_template`). -/
theorem ClassCalibrated.hasRelativeLiftOnClass {Q : GrowthRequests t' d.toScheme}
    (hQ : Q.ClassCalibrated hte) (hT : Q.HasTemplate hte hdp) (hd : d.IsLegal) (hn : 0 < n) :
    Q.HasRelativeLiftOnClass hte hdp := by
  intro u u' v γ hall hu' hγ hag
  obtain ⟨hu, hv, hroot, hadm⟩ := hall
  have hγ1 : IsSelfVisible (n + 1) γ := hγ.mono hQ.arity
  by_cases hin : (∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      u' x = ⊥ ↔ t'.label x = ⊥) ∧ u' Q.cap ≠ ⊥
  swap
  · obtain ⟨v', hv', hv'r, hv'c⟩ := StageType.IsLegal.exists_rootLift hd hn hdp hv
      (isLawful_root hte hu') hγ1 (fun i ↦ by rw [hroot i, hag])
    exact ⟨v', ⟨hu', hv', hv'r, fun h hc ↦ absurd ⟨h, hc⟩ hin⟩, hv'c⟩
  obtain ⟨hcls, hcb⟩ := hin
  rcases le_or_gt (u' Q.cap) γ with hle | hlt
  · have hγb : γ ≠ ⊥ := fun h ↦ hcb (le_bot_iff.mp (h ▸ hle))
    have hcor := hadm (fun x hx ↦ (eq_bot_iff_of_min_eq (hag x) hγb).symm.trans (hcls x hx))
      (fun h0 ↦ hcb ((eq_bot_iff_of_min_eq (hag Q.cap) hγb).mpr h0))
    obtain ⟨v', ⟨h1, h2, h3, h4⟩, hv'c⟩ := Allowed.exists_lift_of_cap_le hte hdp Q hd hn
      ⟨hu, hv, hroot, fun _ _ ↦ hcor⟩ hu' hγ1 hγb hag hle (fun j hj ↦ (hQ.ref j hj).2.1)
      hQ.marker.2.1
    exact ⟨v', ⟨h1, h2, h3, h4.admitsOnClass⟩, hv'c⟩
  by_cases h2 : Q.highs.Nonempty ∧ Q.readMarker u' < γ
  · exact hQ.exists_lift_of_frame hte hdp hT hd hn ⟨hu, hv, hroot, hadm⟩ hu' hγ hag hcls hlt
      h2.1 h2.2
  · exact hQ.exists_lift_of_template hte hdp hT hd hn hadm hu' hγ hag hcls hlt
      fun hne ↦ not_lt.mp fun h ↦ h2 ⟨hne, h⟩

end GrowthRequests

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReplicatedCompletion
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.AttachmentMirror
-- import VaughtConjecture.Continuation.GrowthStableRelativeLift

/-!
# The completion of the replicated scheme

Roadmap, Layer 3 ((R3) and (R4), the assembly of the recognizing growth carrier).

The replicated scheme over the attachment (`Seed.replicated`) has cells of proper scope that are
not cells of the amalgam (the copies at the mixed faces), so it is not a completion below the full
grade of the seed; it is completed directly by adding the apex (`StageType.addApex`).

* **The admission predicate through the attachment** (`Seed.attachAdmits`): from the threshold
  on, the truncation of a state of the attachment at the threshold, read on the context and donor
  cells of the attachment (`Seed.attachCtxCell`, `Seed.attachDonCell`), is admitted on the exact
  class.
* **Bountifulness from the lifts** (`Seed.isBountiful_replicated_of_lifts`): below a pair whose
  face lies in the context face or the donor face the replicated scheme is the attachment, hence
  the amalgam (bountiful); the remaining lifts are those into the mixed faces and from the two
  coatoms into the full faces (open inputs).
* **The completion** (`Seed.replicatedCompletion`): the replicated scheme with a lawful labelling
  extending the labels of the attachment, reduced to the stage, with the apex added.  It is legal
  (`Seed.isLegal_replicatedCompletion`), its context face is the first coatom type and its donor
  face the donor, literally, labels included (`Seed.restrictFace_left_replicatedCompletion`,
  `Seed.restrictFace_donor_replicatedCompletion`).

## References

The completion of [Kni26, Definition 4.3.14]; the amalgam is [Kni26, Definition 4.3.1].
-/

universe u

namespace VaughtConjecture

open Finset Label StageType

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} (I : Seed.{u} α m) (g : Fin n ↪ Fin m)
  {d : StageType.{u} α (n + 1)}
  (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)

/-! ### The admission predicate through the attachment -/

/-- The context face of the attachment is the first coatom type, as schemes. -/
theorem comap_left_attachment_scheme :
    (I.attachment g).comap Fin.castSuccEmb = I.left.toScheme :=
  (I.comap_left_attachment g).trans
    (congrArg StageType.toScheme ((restrictFace_eq_some_iff _ _).mp I.restrictFace_left).2)

include hd in
/-- The donor face of the attachment is the donor, as schemes. -/
theorem comap_donor_attachment_scheme :
    (I.attachment g).comap (extendByLast (g.trans Fin.castSuccEmb)) = d.toScheme :=
  (I.comap_donor_attachment g).trans
    (congrArg StageType.toScheme ((restrictFace_eq_some_iff _ _).mp hd).2)

/-- The cell of the attachment at a cell of the context. -/
noncomputable def attachCtxCell (x : Fin I.left.card) : Fin (I.attachment g).card :=
  (I.attachment g).faceCell Fin.castSuccEmb (I.comap_left_attachment_scheme g) x

/-- The cell of the attachment at a cell of the donor. -/
noncomputable def attachDonCell (j : Fin d.card) : Fin (I.attachment g).card :=
  (I.attachment g).faceCell (extendByLast (g.trans Fin.castSuccEmb))
    (I.comap_donor_attachment_scheme g hd) j

/-- The cell of the attachment at a cell of the context is its face cell. -/
theorem attachCtxCell_eq (x : Fin I.left.card) :
    I.attachCtxCell g x = (I.attachmentType g).faceCell (I.restrictFace_left_attachmentType g) x :=
  rfl

/-- The cell of the attachment at a cell of the donor is its face cell. -/
theorem attachDonCell_eq (j : Fin d.card) :
    I.attachDonCell g hd j =
      (I.attachmentType g).faceCell (I.restrictFace_donor_attachmentType g hd) j :=
  rfl

/-- The **truncation at the grade `N`** of a state of the attachment: its values at the cells of
grade at most `N`, `⊥` above. -/
noncomputable def attachHatAt (N : ℕ) (R : Fin (I.attachment g).card → Label.{u})
    (c : Fin (I.attachment g).card) : Label.{u} :=
  if (I.attachment g).toCellScheme.grade c ≤ N then R c else ⊥

/-- The **admission predicate of the ladder tower over the attachment** for requests `Q`: from
the threshold on, the truncation of the state at the threshold, read on the context and donor
cells of the attachment, is admitted on the exact class. -/
def attachAdmits (Q : GrowthRequests I.left d.toScheme) (k : ℕ)
    (R : Fin (I.attachment g).card → Label.{u}) : Prop :=
  Q.threshold ≤ k → Q.AdmitsOnClass (fun x ↦ I.attachHatAt g Q.threshold R (I.attachCtxCell g x))
    (fun j ↦ I.attachHatAt g Q.threshold R (I.attachDonCell g hd j))

theorem attachAdmits_succ (Q : GrowthRequests I.left d.toScheme) (k : ℕ)
    (R : Fin (I.attachment g).card → Label.{u}) (h : I.attachAdmits g hd Q (k + 3) R) :
    I.attachAdmits g hd Q (k + 2) R :=
  fun hk ↦ h (by omega)

/-- The bottom state is admitted: its cap value is `⊥`. -/
theorem attachAdmits_bot (Q : GrowthRequests I.left d.toScheme) (k : ℕ) :
    I.attachAdmits g hd Q k fun _ ↦ ⊥ := fun _ _ hcap ↦
  absurd (by simp only [attachHatAt, ite_self]) hcap

/-! ### Bountifulness from the lifts -/

variable {I g} {H : ℕ} {Γ : Finset Label.{u}}
  {A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop} {B' : ℕ}

/-- **Below a pair whose face lies in the context face or the donor face, the replicated scheme
lifts capped**: there it is the attachment, which is the amalgam. -/
theorem cappedLift_replicated_of_subset {X Y : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ (I.replicated g H Γ A B').toCellScheme.gradedFaces)
    (hY : Y ∈ (I.replicated g H Γ A B').toCellScheme.gradedFaces) (h : X ≤ Y)
    (hYc : Y.1 ⊆ univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∨
      Y.1 ⊆ univ.map (extendByLast (g.trans Fin.castSuccEmb))) :
    (I.replicated g H Γ A B').rows.CappedLift h := by
  -- the attachment is a source prefix of the replicated scheme at `Y`
  have hpre : (I.attachment g).toCellScheme.IsSourcePrefix
      (I.replicated g H Γ A B').toCellScheme (I.attachEmb g H Γ A B') Y :=
    ⟨isLowerEmbedding_attachEmb, scope_attachEmb, fun z hz ↦ mem_range_attachEmb z
      (hYc.imp (fun h' ↦ hz.1.trans h') fun h' ↦ hz.1.trans h')⟩
  -- the attachment is a source prefix of the amalgam at `Y`
  have hpreA : (I.attachment g).toCellScheme.IsSourcePrefix I.amalgam.toCellScheme
      (I.amalgam.toScheme.lowerEmb (I.attachmentCells g)) Y :=
    ⟨Scheme.isLowerEmbedding_lowerEmb _ _ (I.attachmentCells_lower g), fun _ ↦ rfl,
      fun c hc ↦ by
        have hcL : c ∈ I.attachmentCells g := (I.mem_attachmentCells g).mpr
          (hYc.imp (fun h' ↦ hc.1.trans h') fun h' ↦ hc.1.trans h')
        have h' := ((I.attachmentCells g).range_orderEmbOfFin rfl).symm ▸ (mem_coe.mpr hcL)
        exact h'⟩
  have hgf {Z : Finset (Fin (m + 2)) × ℕ}
      (hZ : Z ∈ (I.replicated g H Γ A B').toCellScheme.gradedFaces) :
      Z ∈ I.amalgam.toCellScheme.gradedFaces := ⟨faces_replicated ▸ hZ.1, hZ.2⟩
  rw [← hpre.cappedLift_iff h le_rfl, comap_rows_attachEmb]
  exact (hpreA.cappedLift_iff (R := I.amalgam.rows) h le_rfl).mpr
    (I.isBountiful (hgf hX) (hgf hY) h)

/-- **The replicated scheme is bountiful** given the lifts into the mixed faces and the lifts from
the two coatoms into the full faces of the grades `1, …, m + 1`. -/
theorem isBountiful_replicated_of_lifts
    (hmixed : ∀ ⦃X Y : Finset (Fin (m + 2)) × ℕ⦄,
      X ∈ (I.replicated g H Γ A B').toCellScheme.gradedFaces →
      Y ∈ (I.replicated g H Γ A B').toCellScheme.gradedFaces → ∀ h : X ≤ Y,
      Y.1 ∈ I.mixedFaces g → (I.replicated g H Γ A B').rows.CappedLift h)
    (hlift : ∀ x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))),
      ∀ j, 1 ≤ j → j ≤ m + 1 →
        (I.replicated g H Γ A B').rows.CappedLift (X := (univ.erase x, j))
          (Y := ((univ : Finset (Fin (m + 2))), j)) ⟨erase_subset _ _, le_rfl⟩) :
    (I.replicated g H Γ A B').rows.IsBountiful := by
  classical
  have hproper : ∀ ⦃X Y : Finset (Fin (m + 2)) × ℕ⦄,
      X ∈ (I.replicated g H Γ A B').toCellScheme.gradedFaces →
      Y ∈ (I.replicated g H Γ A B').toCellScheme.gradedFaces → ∀ h : X ≤ Y, Y.1 ≠ univ →
      (I.replicated g H Γ A B').rows.CappedLift h := by
    intro X Y hX hY h hYu
    by_cases hYc : Y.1 ⊆ univ.map (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) ∨
        Y.1 ⊆ univ.map (extendByLast (g.trans Fin.castSuccEmb))
    · exact cappedLift_replicated_of_subset hX hY h hYc
    · push Not at hYc
      exact hmixed hX hY h ((I.mem_mixedFaces g).mpr
        ⟨faces_replicated ▸ hY.1, hYu, hYc.1, hYc.2⟩)
  have hfull (x : Fin (m + 2)) (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} :
      Finset (Fin (m + 2)))) :
      ∀ j ≤ #(univ.erase x), (I.replicated g H Γ A B').rows.CappedLift (X := (univ.erase x, j))
        (Y := ((univ : Finset (Fin (m + 2))), j)) ⟨erase_subset _ _, le_rfl⟩ := by
    intro j hj
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hj
    rcases Nat.lt_or_ge j 1 with hj1 | hj1
    · have hj0 : j = 0 := by omega
      subst hj0
      refine CellScheme.Rows.cappedLift_of_below_eq_empty ?_ _
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have h1 : (I.replicated g H Γ A B').toCellScheme.grade z ≤ 0 := hz.2
      have h2 := (isWellFormed_replicated (I := I) (g := g) (H := H) (Γ := Γ) (A := A)
        (B' := B')).isWellFormed.grade_pos z
      omega
    · exact hlift x hx j hj1 (by omega)
  have hleftF : univ.erase (Fin.last (m + 1)) ∈ (I.replicated g H Γ A B').toCellScheme.faces := by
    rw [faces_replicated, ← Coatom.univ_map_left]
    exact ((StageType.restrictFace_eq_some_iff _ _).mp I.restrictFace_left).1
  have hrightF :
      univ.erase (Fin.castSucc (Fin.last m)) ∈ (I.replicated g H Γ A B').toCellScheme.faces := by
    rw [faces_replicated, ← Coatom.univ_map_right]
    exact ((StageType.restrictFace_eq_some_iff _ _).mp I.restrictFace_right).1
  refine CellScheme.Rows.isBountiful_of_coatoms (A := univ) (mem_univ (Fin.last (m + 1)))
    (mem_univ (Fin.castSucc (Fin.last m))) (fun B hB hBu ↦ ?_) hleftF hrightF hproper
    (hfull _ (by simp)) (hfull _ (by simp))
  exact I.subset_or_subset B (faces_replicated ▸ hB) hBu

/-! ### The completion -/

/-- **The replicated scheme is legal below the full grade**, given its bountifulness. -/
theorem isLegalBelowFullGrade_replicated (hH : 0 < H) (hcard : (I.attachmentBase g).S.card ≤ H)
    (hΓ0 : ⊥ ∈ Γ) (hΓ : ∀ x ∈ Γ, x ≤ gridPoint 2 B')
    (hΓω : ∀ x ∈ Γ, x < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hA : ∀ k R, A (k + 3) R → A (k + 2) R) (hA0 : ∀ k, A k fun _ ↦ ⊥)
    (hbount : (I.replicated g H Γ A B').rows.IsBountiful) :
    (I.replicated g H Γ A B').IsLegalBelowFullGrade where
  isWellFormed := isWellFormed_replicated
  isCoded := isCoded_replicated hcard hΓω hA
  isConsistent := isConsistent_replicated hH hcard hΓ hA
  isBountiful := hbount
  grade_lt := grade_lt_replicated
  exists_gradedIndex_eq _ hX hX2 := exists_gradedIndex_replicated hH
    (fun _ ↦ ⟨fun _ ↦ ⊥, Scheme.LadderBaseData.mem_towerCat.mpr
      ⟨fun _ ↦ hΓ0, CellScheme.Rows.isLawful_const_bot, hA0 _⟩⟩) hX hX2

variable (hα : Order.IsSuccPrelimit α)

/-- The replicated scheme with a lawful labelling, reduced to the stage, as a stage type. -/
noncomputable def replicatedType (hL : (I.replicated g H Γ A B').IsLegalBelowFullGrade)
    {q : Fin (I.replicated g H Γ A B').card → Label.{u}}
    (hq : (I.replicated g H Γ A B').rows.IsLawful q) : StageType.{u} α (m + 2) where
  toScheme := I.replicated g H Γ A B'
  label z := Label.reduce α (q z)
  isWellFormed := hL.isWellFormed
  isCoded := hL.isCoded
  isLawful := hq.reduce hα
  atStage _ := atStage_reduce α _

theorem isLegalBelowFullGrade_replicatedType
    (hL : (I.replicated g H Γ A B').IsLegalBelowFullGrade)
    {q : Fin (I.replicated g H Γ A B').card → Label.{u}}
    (hq : (I.replicated g H Γ A B').rows.IsLawful q) :
    (replicatedType hα hL hq).IsLegalBelowFullGrade := hL

/-- **The completion of the replicated scheme**: the replicated scheme with a lawful labelling
reduced to the stage, and the apex added. -/
noncomputable def replicatedCompletion (hL : (I.replicated g H Γ A B').IsLegalBelowFullGrade)
    {q : Fin (I.replicated g H Γ A B').card → Label.{u}}
    (hq : (I.replicated g H Γ A B').rows.IsLawful q) : StageType.{u} α (m + 2) :=
  (replicatedType hα hL hq).addApex hL (Nat.succ_pos _)

theorem isLegal_replicatedCompletion (hL : (I.replicated g H Γ A B').IsLegalBelowFullGrade)
    {q : Fin (I.replicated g H Γ A B').card → Label.{u}}
    (hq : (I.replicated g H Γ A B').rows.IsLawful q) :
    (replicatedCompletion hα hL hq).IsLegal :=
  StageType.isLegal_addApex _ _

/-- The faces of the completion along a proper face whose visible cells are cells of the
attachment are those of the attachment, labels included, for a labelling extending the labels of
the attachment. -/
theorem restrictFace_replicatedCompletion (hL : (I.replicated g H Γ A B').IsLegalBelowFullGrade)
    {q : Fin (I.replicated g H Γ A B').card → Label.{u}}
    (hq : (I.replicated g H Γ A B').rows.IsLawful q)
    (hqe : ∀ c, q (I.attachEmb g H Γ A B' c) = (I.attachmentType g).label c) {k : ℕ}
    (f : Fin k ↪ Fin (m + 2)) (hf : univ.map f ≠ univ)
    (hvis : ∀ z : Fin (I.replicated g H Γ A B').card,
      ((I.replicated g H Γ A B').toCellScheme.scope z : Set (Fin (m + 2))) ⊆ Set.range f →
        z ∈ Set.range (I.attachEmb g H Γ A B')) :
    restrictFace f (replicatedCompletion hα hL hq) = restrictFace f (I.attachmentType g) :=
  (StageType.restrictFace_addApex _ _ _ hf).trans
    (StageType.restrictFace_eq_of_strictMono (t := replicatedType hα hL hq)
      (s := I.attachmentType g) f strictMono_attachEmb isLowerEmbedding_attachEmb
      scope_attachEmb comap_rows_attachEmb ground_replicated faces_replicated
      (fun c ↦ by
        change Label.reduce α (q _) = _
        rw [hqe c]
        exact ((I.attachmentType g).atStage c).reduce_eq) hvis)

/-- **The context face of the completion is the first coatom type**, literally. -/
theorem restrictFace_left_replicatedCompletion
    (hL : (I.replicated g H Γ A B').IsLegalBelowFullGrade)
    {q : Fin (I.replicated g H Γ A B').card → Label.{u}}
    (hq : (I.replicated g H Γ A B').rows.IsLawful q)
    (hqe : ∀ c, q (I.attachEmb g H Γ A B' c) = (I.attachmentType g).label c) :
    restrictFace Fin.castSuccEmb (replicatedCompletion hα hL hq) = some I.left :=
  (restrictFace_replicatedCompletion hα hL hq hqe _ Coatom.univ_map_left_ne
    mem_range_attachEmb_left).trans (I.restrictFace_left_attachmentType g)

include hd in
/-- **The donor face of the completion is the donor**, literally. -/
theorem restrictFace_donor_replicatedCompletion
    (hL : (I.replicated g H Γ A B').IsLegalBelowFullGrade)
    {q : Fin (I.replicated g H Γ A B').card → Label.{u}}
    (hq : (I.replicated g H Γ A B').rows.IsLawful q)
    (hqe : ∀ c, q (I.attachEmb g H Γ A B' c) = (I.attachmentType g).label c) :
    restrictFace (extendByLast (g.trans Fin.castSuccEmb)) (replicatedCompletion hα hL hq) =
      some d :=
  (restrictFace_replicatedCompletion hα hL hq hqe _ (map_extendByLast_ne_univ g)
    mem_range_attachEmb_donor).trans (I.restrictFace_donor_attachmentType g hd)

end Seed

namespace Seed

open Finset Label StageType
variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m}
variable {d : StageType.{u} α (n + 1)}
  (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)

/-- The truncation at the threshold of a mapped state is the mapped truncation. -/
theorem attachHatAt_comp {ν : Label.{u} → Label.{u}} (hν : ν ⊥ = ⊥) (N : ℕ)
    (P : Fin (I.attachment g).card → Label.{u}) (a : Fin (I.attachment g).card) :
    I.attachHatAt g N (ν ∘ P) a = ν (I.attachHatAt g N P a) := by
  unfold attachHatAt
  split_ifs
  · rfl
  · exact hν.symm

end Seed

namespace Seed

open Finset Label CellScheme StageType
variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H : ℕ}
  {Γ : Finset Label.{u}} {A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop} {B' : ℕ}

/-- All cells of the attachment lie below the full face at the grade `m + 2`. -/
theorem attachment_mem_below_top (a : Fin (I.attachment g).card) :
    a ∈ (I.attachment g).toCellScheme.below ((univ : Finset (Fin (m + 2))), m + 2) :=
  ⟨subset_univ _, ((I.isWellFormed_attachment g).isWellFormed.grade_le_card a).trans
    ((card_le_univ _).trans (by simp))⟩

end Seed

namespace Seed

open Finset Label CellScheme StageType
variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H : ℕ}
  {Γ : Finset Label.{u}} {A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop} {B' : ℕ}

theorem grade_attachCtxCell (x : Fin I.left.card) :
    (I.attachment g).toCellScheme.grade (I.attachCtxCell g x) = I.left.toCellScheme.grade x :=
  Scheme.grade_faceCell (I.comap_left_attachment_scheme g) x

end Seed

namespace Seed

open Finset Label CellScheme StageType
variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H : ℕ}
  {Γ : Finset Label.{u}} {A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop} {B' : ℕ}

/-- The cell of the attachment at a context cell lies in the context coatom. -/
theorem scope_attachCtxCell_subset (x : Fin I.left.card) :
    (I.attachment g).toCellScheme.scope (I.attachCtxCell g x) ⊆ ctxCoatom m := by
  rw [← map_castSuccEmb_eq_ctxCoatom, attachCtxCell, Scheme.scope_faceCell]
  exact map_subset_map.mpr (subset_univ _)

end Seed

namespace Seed

open Finset Label CellScheme StageType
variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H : ℕ}
  {Γ : Finset Label.{u}} {A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop} {B' : ℕ}
variable {p₀ : StageType.{u} α n} {d : StageType.{u} α (n + 1)}

/-- **The truncation at the threshold of a state admitted on its context and donor cells is
admitted**: the requests read the context only at cells of grade at most the threshold (the cap,
the references, the marker, the cells below the cap), and the donor cells have grade at most the
threshold. -/
theorem attachAdmits_of_admitsOnClass
    {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀}
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    {Q : GrowthRequests I.left d.toScheme} (hQ : Q.ClassCalibrated hte) (k : ℕ)
    {R : Fin (I.attachment g).card → Label.{u}}
    (hadm : Q.AdmitsOnClass (fun x ↦ R (I.attachCtxCell g x)) fun y ↦ R (I.attachDonCell g hd y)) :
    I.attachAdmits g hd Q k R := by
  intro _ hcls hcap y
  have hctx (x : Fin I.left.card) (hx : I.left.toCellScheme.grade x ≤ Q.threshold) :
      I.attachHatAt g Q.threshold R (I.attachCtxCell g x) = R (I.attachCtxCell g x) := by
    unfold attachHatAt
    rw [grade_attachCtxCell, ite_eq_left hx]
  have hdon (y : Fin d.card) :
      I.attachHatAt g Q.threshold R (I.attachDonCell g hd y) = R (I.attachDonCell g hd y) := by
    unfold attachHatAt
    have hg : (I.attachment g).toCellScheme.grade (I.attachDonCell g hd y) =
        d.toCellScheme.grade y :=
      Scheme.grade_faceCell (comap_toScheme_of_restrictFace
        (I.restrictFace_donor_attachmentType g hd)) y
    rw [hg, ite_eq_left ((d.grade_le y).trans hQ.arity)]
  have hbelow (x : Fin I.left.card)
      (hx : x ∈ I.left.toCellScheme.below (I.left.toCellScheme.gradedIndex Q.cap)) :
      I.left.toCellScheme.grade x ≤ Q.threshold := hx.2
  have hcls' : ∀ x ∈ I.left.toCellScheme.below (I.left.toCellScheme.gradedIndex Q.cap),
      R (I.attachCtxCell g x) = ⊥ ↔ I.left.label x = ⊥ := fun x hx ↦ by
    rw [← hctx x (hbelow x hx)]
    exact hcls x hx
  have hcap' : R (I.attachCtxCell g Q.cap) ≠ ⊥ := by
    rw [← hctx Q.cap le_rfl]
    exact hcap
  have h := hadm hcls' hcap' y
  change Q.CorrectAt _ y (I.attachHatAt g Q.threshold R (I.attachDonCell g hd y))
  rw [hdon]
  refine h.congr (hctx Q.cap le_rfl).symm (fun hy ↦ (hctx _ (hQ.ref y hy).1).symm)
    (hctx _ hQ.marker.1).symm

end Seed

namespace Seed

open Finset Label CellScheme StageType
variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H : ℕ}
  {Γ : Finset Label.{u}} {A : ℕ → (Fin (I.attachmentBase g).S.card → Label.{u}) → Prop} {B' : ℕ}
variable {p₀ : StageType.{u} α n} {d : StageType.{u} α (n + 1)}

/-- **The donor step**: from a lawful context section `u'` vanishing above the grade `j`, agreeing
capped at `c` (self-visible at `j`) with a lawful ambient context section `u` on the cells of grade
at most `j`, and an ambient donor section `v` reading `u` on the root, some lawful donor section
reads `u'` on the root, has the observation of `v` at `c` at the donor cells of grade at most `j`,
and is admitted with `u'`.  Below the threshold: the root lift of the donor at the grade
(`StageType.IsLegal.exists_rootLift_le`), admission being vacuous since the cap value of `u'` is
`⊥`; from the threshold on: the relative lift on the exact class at `c`, from the ambient pair at a
positive cap (admitted by hypothesis) and from the labels pair at the cap `⊥`. -/
theorem _root_.VaughtConjecture.StageType.exists_donorStep {k : ℕ} {t' : StageType.{u} α k}
    {e : Fin n ↪ Fin k} {p₀ : StageType.{u} α n} (hte : restrictFace e t' = some p₀)
    {d : StageType.{u} α (n + 1)} (hdp : restrictFace Fin.castSuccEmb d = some p₀)
    (hdL : d.IsLegal) (hn : 0 < n) {Q : GrowthRequests t' d.toScheme}
    (hpair : ∀ y, Q.CorrectAt t'.label y (d.label y)) (hrel : Q.HasRelativeLiftOnClass hte hdp)
    {j : ℕ} (hj : 1 ≤ j) {c : Label.{u}} (hc : IsSelfVisible j c)
    {u' u : Fin t'.card → Label.{u}} {v : Fin d.card → Label.{u}} (hu' : t'.rows.IsLawful u')
    (hu : t'.rows.IsLawful u) (hv : d.rows.IsLawful v)
    (huv : ∀ i, v (d.faceCell hdp i) = u (t'.faceCell hte i))
    (hpu : ∀ x, t'.toCellScheme.grade x ≤ j → min (u' x) c = min (u x) c)
    (hu'0 : ∀ x, j < t'.toCellScheme.grade x → u' x = ⊥)
    (hu0 : ∀ x, j < t'.toCellScheme.grade x → u x = ⊥)
    (hamb : Q.threshold ≤ j → c ≠ ⊥ → Q.AdmitsOnClass u v) :
    ∃ w : Fin d.card → Label.{u}, d.rows.IsLawful w ∧
      (∀ i, w (d.faceCell hdp i) = u' (t'.faceCell hte i)) ∧
      (∀ y, d.toCellScheme.grade y ≤ j → min (w y) c = min (v y) c) ∧ Q.AdmitsOnClass u' w := by
  by_cases hN : Q.threshold ≤ j
  · have hcN : IsSelfVisible Q.threshold c := hc.mono hN
    by_cases hc0 : c = ⊥
    · subst hc0
      have hlab : Q.AllowedOnClass hte hdp t'.label d.label :=
        ⟨t'.isLawful, d.isLawful,
          fun i ↦ by rw [StageType.label_faceCell, StageType.label_faceCell],
          fun _ _ y ↦ hpair y⟩
      obtain ⟨v', ⟨-, hv', hroot', hadm'⟩, -⟩ := hrel t'.label u' d.label ⊥ hlab hu'
        (isSelfVisible_bot _) fun x ↦ by rw [min_bot_right, min_bot_right]
      exact ⟨v', hv', hroot', fun y _ ↦ by rw [min_bot_right, min_bot_right], hadm'⟩
    · have hall : Q.AllowedOnClass hte hdp u v := ⟨hu, hv, huv, hamb hN hc0⟩
      have hagree (x : Fin t'.card) : min (u' x) c = min (u x) c := by
        by_cases hx : t'.toCellScheme.grade x ≤ j
        · exact hpu x hx
        · rw [hu'0 x (not_le.mp hx), hu0 x (not_le.mp hx)]
      obtain ⟨v', ⟨-, hv', hroot', hadm'⟩, hcap⟩ := hrel u u' v c hall hu' hcN hagree
      exact ⟨v', hv', hroot', fun y _ ↦ hcap y, hadm'⟩
  · have hjN : j < Q.threshold := not_le.mp hN
    have hgr (i : Fin p₀.card) :
        t'.toCellScheme.grade (t'.faceCell hte i) = p₀.toCellScheme.grade i :=
      Scheme.grade_faceCell (comap_toScheme_of_restrictFace hte) i
    have hρ : p₀.rows.IsLawful fun i ↦ u' (t'.faceCell hte i) := isLawful_comp_faceCell hte hu'
    obtain ⟨w, hw, hwr, -, hwc⟩ := hdL.exists_rootLift_le hn hdp hv hρ
      (K := min j (n + 1)) (le_min hj (by omega)) (min_le_right _ _)
      (fun i hi ↦ by
        have h1 := p₀.grade_le i
        have h2 : min j (n + 1) = j := by
          rcases le_total j (n + 1) with h | h
          · exact min_eq_left h
          · exfalso; rw [min_eq_right h] at hi; omega
        rw [h2] at hi
        exact hu'0 _ ((hgr i).symm ▸ hi))
      (hc.mono (min_le_left _ _))
      (fun i hi ↦ by
        rw [huv]
        exact hpu _ ((hgr i).symm ▸ (hi.trans (min_le_left _ _))))
    refine ⟨w, hw, hwr, fun y hy ↦ hwc y (le_min hy (d.grade_le y)), fun _ hcap ↦ ?_⟩
    exact absurd (hu'0 Q.cap hjN) hcap

end Seed

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReplicatedGradeLevel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.ReplicatedGradeRankMember
-- import VaughtConjecture.Extension.HeightSetTie
-- import VaughtConjecture.MainTheorem.ReplicatedCompletion

/-!
# One level of the values per grade

Roadmap, Layer 3 ((R3) and (R4), one level of the ladder tower with the values per grade), in the
native interfaces: the states of the level, their writing on the base and on one layer, their
capped agreement, and the recoding from the next grade.

* **The states of the level at the grade `k`** are orbit codes `orbitCode k W` of lawful states:
  every field of the attachment is coded, the fields of grade above `k` included, and the state is
  lawful below `(univ, k)` (`CellScheme.Rows.IsLawfulBelow.orbitCode`), with values self-visible at
  `1` (`Label.isSelfVisible_witness_of_le`).
* **The base writing** is `Scheme.LadderBaseData.stateExtOf` with the rank member from the grade
  one: lawful below `(univ, k)` (`Scheme.LadderBaseData.isLawfulBelow_stateExtOf`), equal to
  `stateExt` on lawful states (`Scheme.LadderBaseData.stateExtOf_eq_stateExt`).  Tested at both
  inputs (`TieInstance` at its top grade `2`, `ApexInstance` at `2 < 3`):
  `Seed.isLawfulBelow_stateExtOf_orbitCode`.
* **The rendering of one level** (`Scheme.LadderBaseData.min_stateExtOf_eq`,
  `Scheme.LadderBaseData.min_layerRow_stateExtOf_eq`): two states lawful below `(univ, 1)` agreeing
  capped at `y ≠ ⊥` self-visible at `1` have base writings agreeing capped at `y` at the cells of
  the attachment and the ladder (the rank members agree in rank below the low count), and, at a
  height `y` of the layer, layer rows agreeing capped at `y` at the old and the new cells.
* **The recoding from the grade `k + 3` to `k + 2`** (`Seed.recode_mem`): a state lawful below
  `(univ, k + 3)` and admitted has its orbit code at `k + 2` in the code grid at `k + 2`,
  orbit-canonical, lawful below `(univ, k + 2)`, admitted
  (`Seed.attachAdmits_comp_of_le`, a witness bounded by any grade at least the threshold), and read
  back literally by the orbit decoder at the cut `k + 2` (`Label.min_orbitCode_gridPoint_zero`).

## References

Lawful sections are [Kni26, Definition 2.5.4]; agreement heights are those of the coatom extension
construction [Kni26, §4.4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType

namespace Label

/-- **A witness bounded by `k` keeps self-visibility at every grade `j ≤ k`.** -/
theorem isSelfVisible_witness_of_le {k j : ℕ} (hjk : j ≤ k) {θ : Label.{u} → Label.{u}}
    (hθ : IsWitness (stepSuppressor k) θ) {y : Label.{u}} (hy : IsSelfVisible j y) :
    IsSelfVisible j (θ y) := by
  have h := hθ.visibilityReplace_comm y j (by rw [stepSuppressor_of_le hjk]; exact le_top) j
    le_rfl
  unfold IsSelfVisible at hy ⊢
  rw [hy] at h
  exact h.symm

end Label

namespace Scheme.LadderBaseData

variable {n : ℕ} {B : LadderBaseData.{u} n} {H : ℕ}

/-- **The rendering of one level on the base**: two states lawful below `(univ, 1)` agreeing
capped at `y ≠ ⊥` self-visible at `1` have extensions with their rank members agreeing capped at
`y`: on the cells of the attachment they are the states; on the ladder the indices of the members
agree up to the low count (`Label.rankAgree_of_min_eq`, `Scheme.baseIndex_agree`) and the positive
tables agree capped at `y` there (`Label.min_posTable_eq`). -/
theorem min_stateExtOf_eq (hcard : B.S.card ≤ H) {y : Label.{u}} (hy0 : y ≠ ⊥)
    (hy1 : IsSelfVisible 1 y) {R R' : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ R d)
    (hR' : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ R' d)
    (hag : ∀ d, min (R' d) y = min (R d) y) (t : Fin (B.ladderBase H).card) :
    min (B.stateExtOf R' (RankMember.ofLawfulBelowOne B.wf hcard hR') t) y =
      min (B.stateExtOf R (RankMember.ofLawfulBelowOne B.wf hcard hR) t) y := by
  induction t using Fin.addCases with
  | left d =>
    change min (Fin.append R' _ (Fin.castAdd _ d)) y = min (Fin.append R _ (Fin.castAdd _ d)) y
    rw [Fin.append_left, Fin.append_left]
    exact hag d
  | right j =>
    change min (Fin.append R' _ (Fin.natAdd _ j)) y = min (Fin.append R _ (Fin.natAdd _ j)) y
    rw [Fin.append_right, Fin.append_right]
    set a := RankMember.ofLawfulBelowOne B.wf hcard hR with ha
    set a' := RankMember.ofLawfulBelowOne B.wf hcard hR' with ha'
    set L := lowCount R y with hL
    have hag' : RankAgree (rankProf B.S H a') (rankProf B.S H a) (L + 1) :=
      rankAgree_of_min_eq hag hy0
    have hcut := baseIndex_agree (H := H) (prof := rankProf B.S H) a' a (Fin.natAdd _ j)
    have hle (b : RankMember B.S H) : baseIndex H (rankProf B.S H) b (Fin.natAdd _ j) ≤ H :=
      baseIndex_le (rankProf_le _ H) b _
    refine min_posTable_eq hag (one_le_of_isSelfVisible hy1 hy0) ?_
    rcases le_or_gt (L + 1) H with hLH | hLH
    · have hc : L + 1 ≤ rankCut H (rankProf B.S H a') (rankProf B.S H a) := le_rankCut hLH hag'
      have e := congrArg (min · (L + 1)) hcut
      simp only [min_assoc, min_eq_right hc] at e
      exact e
    · have hc : H ≤ rankCut H (rankProf B.S H a') (rankProf B.S H a) :=
        le_rankCut le_rfl (hag'.mono hLH.le)
      rw [min_eq_left ((hle a').trans hc), min_eq_left ((hle a).trans hc)] at hcut
      rw [hcut]

/-- **The rendering of one level on one layer**: over the base writings of two states as in
`Scheme.LadderBaseData.min_stateExtOf_eq`, the layer rows of any catalogue of entries with
agreement heights in a set `G` containing `⊥` and `y` agree capped at `y` at every cell, old and
new (`Scheme.min_layerRow_eq`). -/
theorem min_layerRow_stateExtOf_eq (hcard : B.S.card ≤ H) {y : Label.{u}} (hy0 : y ≠ ⊥)
    (hy1 : IsSelfVisible 1 y) {R R' : Fin B.S.card → Label.{u}}
    (hR : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ R d)
    (hR' : B.S.rows.IsLawfulBelow ((univ : Finset (Fin n)), 1) fun d ↦ R' d)
    (hag : ∀ d, min (R' d) y = min (R d) y) {G : Finset Label.{u}} (hG0 : ⊥ ∈ G) (hyG : y ∈ G)
    {E : Finset (Fin (B.ladderBase H).card → Label.{u})}
    (x : Fin ((B.ladderBase H).card + E.card)) :
    min (layerRow (B.ladderBase H) (fun d ↦ d) G E
      (B.stateExtOf R' (RankMember.ofLawfulBelowOne B.wf hcard hR')) x) y =
      min (layerRow (B.ladderBase H) (fun d ↦ d) G E
        (B.stateExtOf R (RankMember.ofLawfulBelowOne B.wf hcard hR)) x) y :=
  Scheme.min_layerRow_eq hG0 hyG (min_stateExtOf_eq hcard hy0 hy1 hR hR' hag) x

end Scheme.LadderBaseData

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m}

/-- **The states of a level are written lawfully below their grade**: the orbit code at a grade
`k ≥ 1` of a lawful state of the attachment has values self-visible at `1`, is lawful below
`(univ, k)`, and its extension with the rank member from the grade one is lawful below
`(univ, k)`. -/
theorem isLawfulBelow_stateExtOf_orbitCode {H : ℕ} (hH : 0 < H)
    (hcard : (I.attachmentBase g).S.card ≤ H) {k : ℕ} (hk : 1 ≤ k)
    {W : Fin (I.attachment g).card → Label.{u}} (hW : (I.attachment g).rows.IsLawful W) :
    ∃ hP : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), k)
        (fun d ↦ orbitCode k W d),
      (I.attachmentBase g).ladderBase H |>.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), k)
        fun t ↦ (I.attachmentBase g).stateExtOf (orbitCode k W)
          (Scheme.RankMember.ofLawfulBelowOne (I.attachmentBase g).wf hcard
            (hP.mono (show ((univ : Finset (Fin (m + 2))), 1) ≤
              ((univ : Finset (Fin (m + 2))), k) from ⟨subset_rfl, hk⟩))) t := by
  have hP : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), k)
      (fun d ↦ orbitCode k W d) := (hW.isLawfulBelow _).orbitCode fun d ↦ d.2.2
  have hv1 (e : Fin (I.attachment g).card) : IsSelfVisible 1 (orbitCode k W e) :=
    Label.isSelfVisible_witness_of_le hk (isWitness_orbitMap k W)
      ((I.attachmentBase g).isSelfVisible_one_of_isLawful hW e)
  exact ⟨hP, Scheme.LadderBaseData.isLawfulBelow_stateExtOf hH hcard hk hP hv1⟩

variable {p₀ : StageType.{u} α n} {d : StageType.{u} α (n + 1)}

/-- **Admission is carried by a witness bounded by any grade at least the threshold**, sending
only `⊥` to `⊥` on the values of the state. -/
theorem attachAdmits_comp_of_le
    {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀}
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    {Q : GrowthRequests I.left d.toScheme} (hQ : Q.ClassCalibrated hte) {K₀ K : ℕ}
    (hK₀ : Q.threshold ≤ K₀) (hK : Q.threshold ≤ K)
    {P : Fin (I.attachment g).card → Label.{u}} (hPA : I.attachAdmits g hd Q K₀ P)
    {ν : Label.{u} → Label.{u}} (hν : IsWitness (stepSuppressor K) ν)
    (hbot : ∀ a, ν (P a) = ⊥ ↔ P a = ⊥) (K' : ℕ) : I.attachAdmits g hd Q K' (ν ∘ P) := by
  intro _ hcls hcap j
  have hhat (a : Fin (I.attachment g).card) :
      I.attachHatAt g Q.threshold (ν ∘ P) a = ν (I.attachHatAt g Q.threshold P a) :=
    attachHatAt_comp hν.map_bot _ P a
  have hhbot (a : Fin (I.attachment g).card) :
      ν (I.attachHatAt g Q.threshold P a) = ⊥ ↔ I.attachHatAt g Q.threshold P a = ⊥ := by
    unfold attachHatAt
    split_ifs
    · exact hbot a
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hν.map_bot⟩
  have hP := hPA hK₀ (fun x hx ↦ by
      have h := hcls x hx
      simp only [hhat] at h
      exact (hhbot _).symm.trans h)
    (fun h0 ↦ hcap (by
      simp only [hhat]
      exact (hhbot _).mpr h0)) j
  have hθv : ∀ i ≤ Q.threshold, ∀ x, ν (visibilityReplace Q.threshold i x) =
      visibilityReplace Q.threshold i (ν x) := fun i hi x ↦
    hν.visibilityReplace_comm x _ (by rw [stepSuppressor_of_le hK]; exact le_top) i hi
  have hmap := hP.map hν.monotone hν.map_bot hθv (fun hf ↦ (hQ.ref j hf).2.1) hQ.marker.2.1
  have e1 : (fun x ↦ I.attachHatAt g Q.threshold (ν ∘ P) (I.attachCtxCell g x)) =
      ν ∘ fun x ↦ I.attachHatAt g Q.threshold P (I.attachCtxCell g x) := funext fun x ↦ hhat _
  change Q.CorrectAt (fun x ↦ I.attachHatAt g Q.threshold (ν ∘ P) (I.attachCtxCell g x)) j
    (I.attachHatAt g Q.threshold (ν ∘ P) (I.attachDonCell g hd j))
  rw [e1, hhat]
  exact hmap

/-- **The recoding from the grade `k + 3` to the grade `k + 2`**: a state of the attachment lawful
below `(univ, k + 3)` and admitted at `k + 3` has its orbit code at `k + 2` in the code grid at
`k + 2` (bound `B ≥ 2 * #F`), orbit-canonical, lawful below `(univ, k + 2)`, admitted at every
grade, and read back literally by the orbit decoder at the cut `k + 2`, a witness bounded by
`k + 2`.  When the threshold exceeds `k + 2` the admission at `k + 2` is vacuous; the admission at
the higher grades is carried by the orbit map when the threshold is at most `k + 2`. -/
theorem recode_mem {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀}
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    {Q : GrowthRequests I.left d.toScheme} (hQ : Q.ClassCalibrated hte) {k B : ℕ}
    (hB : 2 * (I.attachment g).card ≤ B) {P : Fin (I.attachment g).card → Label.{u}}
    (hPl : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), k + 3)
      fun d ↦ P d)
    (hPA : I.attachAdmits g hd Q (k + 3) P) :
    (∀ a, orbitCode (k + 2) P a ∈ codeGrid (k + 2) B) ∧
      orbitCode (k + 2) (orbitCode (k + 2) P) = orbitCode (k + 2) P ∧
      (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), k + 2)
        (fun d ↦ orbitCode (k + 2) P d) ∧
      I.attachAdmits g hd Q (k + 2) (orbitCode (k + 2) P) ∧
      IsWitness (stepSuppressor (k + 2)) (orbitDecoder (k + 2) P (gridPoint (k + 2) 0)) ∧
      ∀ a, orbitDecoder (k + 2) P (gridPoint (k + 2) 0) (orbitCode (k + 2) P a) = P a := by
  have hX : ((univ : Finset (Fin (m + 2))), k + 2) ≤ ((univ : Finset (Fin (m + 2))), k + 3) :=
    ⟨subset_rfl, by omega⟩
  have hgv : IsSelfVisible (k + 2) (gridPoint.{u} (k + 2) 0) :=
    isSelfVisible_coe_add (Label.isSuccPrelimit_omega0_mul _) le_rfl
  have hg0 : gridPoint.{u} (k + 2) 0 ≠ ⊥ := WithBot.coe_ne_bot
  refine ⟨fun a ↦ orbitMap_mem_codeGrid (by simpa using hB) _, orbitCode_orbitCode,
    (hPl.mono hX).orbitCode fun d ↦ d.2.2, fun hk ↦ ?_, isWitness_orbitDecoder hgv hg0,
    orbitDecoder_orbitCode fun a ↦ min_orbitCode_gridPoint_zero a⟩
  exact attachAdmits_comp_of_le hd hQ (by omega) hk hPA (isWitness_orbitMap (k + 2) P)
    (fun _ ↦ orbitMap_eq_bot_iff) (k + 2) hk

end Seed

end VaughtConjecture

end

-- VaughtConjecture.Extension.FaceGluing
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.PinnedExtension

/-!
# Gluing lawful sections over two faces covering the cells

Roadmap, Layer 3 ((R3) and (R4), admitted completions over the attachment).

* **Lawfulness from two lower embeddings covering the cells**
  (`CellScheme.Rows.isLawful_of_cover`): a labelling whose pullbacks along two lower embeddings are
  lawful, every cell lying in the image of one of them, is lawful.  Locality at a cell is that of
  its preimage (every cell below it is in the same image), and availability is witnessed in the
  face of the target cell.
* **The joint extension over a one-point extension covered by its two faces**
  (`StageType.exists_joint_extension`): if every cell of `D` lies in the context face (along
  `Fin.castSuccEmb`) or in the donor face (along `extendByLast e`), then lawful sections of the
  context and of the donor agreeing on the root glue to a lawful section of `D`.  The root cells are
  reached through both faces (`StageType.faceCell_faceCell`).

The intended instance is the attachment of a donor to a context: its mixed faces carry no cell,
so it is covered by the context and donor faces, and the joint extension holds outright.

## References

Lawful sections are [Kni26, Definition 2.5.4].
-/

universe u

namespace VaughtConjecture

open Finset Label

/-- Lawfulness passes to an equal scheme, along the cast of the cells. -/
theorem Scheme.isLawful_of_eq {n : ℕ} {S T : Scheme.{u} n} (h : S = T)
    {v : Fin T.card → Label.{u}} (hv : T.rows.IsLawful v) :
    S.rows.IsLawful fun i ↦ v (Fin.cast (congrArg Scheme.card h) i) := by
  subst h
  exact hv

namespace CellScheme.Rows

variable {ι κ₁ κ₂ α β₁ β₂ : Type*} {D : CellScheme ι α} {E₁ : CellScheme κ₁ β₁}
  {E₂ : CellScheme κ₂ β₂}
  {φ₁ : κ₁ → ι} {φ₂ : κ₂ → ι}

/-- Lawfulness at the cells in the image of one lower embedding, from the pullback. -/
private theorem lawful_parts {κ β : Type*} {E : CellScheme κ β} {φ : κ → ι} {R : D.Rows.{u}}
    (hφ : E.IsLowerEmbedding D φ) {w : ι → Label.{u}} (hw : (R.comap hφ).IsLawful (w ∘ φ))
    (e : κ) :
    IsSelfVisible (D.grade (φ e)) (w (φ e)) ∧
      TransformsTo (fun t : D.below (D.gradedIndex (φ e)) ↦ D.grade t) (R.row (φ e))
        (fun t ↦ min (w t) (w (φ e))) ∧
      ∀ s, D.scope s ⊆ D.scope (φ e) → D.grade s = D.grade (φ e) →
        ∃ u, D.gradedIndex u = D.gradedIndex (φ e) ∧ w s ≤ w u := by
  classical
  refine ⟨(hφ.grade_eq e).symm ▸ hw.orderly e, ?_, fun s hst hg ↦ ?_⟩
  · -- every cell below the image is in the image
    have hpre (t : D.below (D.gradedIndex (φ e))) : ∃ t' : κ, φ t' = t.1 :=
      hφ.mem_range e t.1 t.2
    let ψ : D.below (D.gradedIndex (φ e)) → E.below (E.gradedIndex e) := fun t ↦
      ⟨(hpre t).choose, (hφ.le_iff _ e).mp (by rw [(hpre t).choose_spec]; exact t.2)⟩
    have hψ (t : D.below (D.gradedIndex (φ e))) : φ (ψ t).1 = t.1 := (hpre t).choose_spec
    have h := (hw.locality e).reindex ψ
    convert h using 1
    · funext t
      simp only [Function.comp_apply]
      rw [← hφ.grade_eq, hψ]
    · funext t
      simp only [Function.comp_apply, comap_row]
      exact R.row_congr rfl (hψ t).symm
    · funext t
      simp only [Function.comp_apply]
      rw [hψ]
  · obtain ⟨s', rfl⟩ := hφ.mem_range e s ⟨hst, hg.le⟩
    have hle : E.gradedIndex s' ≤ E.gradedIndex e := (hφ.le_iff s' e).mp ⟨hst, hg.le⟩
    obtain ⟨u', hu', hle'⟩ := hw.availability s' e hle.1
      (by rw [← hφ.grade_eq, ← hφ.grade_eq]; exact hg)
    refine ⟨φ u', le_antisymm ((hφ.le_iff u' e).mpr hu'.le) ((hφ.le_iff e u').mpr hu'.ge), hle'⟩

/-- **Lawfulness from two lower embeddings covering the cells.** -/
theorem isLawful_of_cover {R : D.Rows.{u}} (hφ₁ : E₁.IsLowerEmbedding D φ₁)
    (hφ₂ : E₂.IsLowerEmbedding D φ₂) (hcover : ∀ c, c ∈ Set.range φ₁ ∨ c ∈ Set.range φ₂)
    {w : ι → Label.{u}} (hw₁ : (R.comap hφ₁).IsLawful (w ∘ φ₁))
    (hw₂ : (R.comap hφ₂).IsLawful (w ∘ φ₂)) : R.IsLawful w := by
  have hpart (c : ι) :
      IsSelfVisible (D.grade c) (w c) ∧
        TransformsTo (fun t : D.below (D.gradedIndex c) ↦ D.grade t) (R.row c)
          (fun t ↦ min (w t) (w c)) ∧
        ∀ s, D.scope s ⊆ D.scope c → D.grade s = D.grade c →
          ∃ u, D.gradedIndex u = D.gradedIndex c ∧ w s ≤ w u := by
    rcases hcover c with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact lawful_parts hφ₁ hw₁ e
    · exact lawful_parts hφ₂ hw₂ e
  exact ⟨fun c ↦ (hpart c).1, fun c ↦ (hpart c).2.1, fun s t hst hg ↦ (hpart t).2.2 s hst hg⟩

end CellScheme.Rows

namespace StageType

variable {α : Ordinal.{u}} {k n : ℕ} {D : StageType.{u} α (k + 1)} {t' : StageType.{u} α k}
  {e : Fin n ↪ Fin k} {p : StageType.{u} α n} {d : StageType.{u} α (n + 1)}
  (h₁ : restrictFace Fin.castSuccEmb D = some t') (h₂ : restrictFace (extendByLast e) D = some d)
  (ht : restrictFace e t' = some p) (hd : restrictFace Fin.castSuccEmb d = some p)

/-- A set of points of `Fin (k + 1)` without the last point lies in the range of
`Fin.castSuccEmb`. -/
theorem subset_range_castSucc_iff {k : ℕ} (s : Finset (Fin (k + 1))) :
    (s : Set (Fin (k + 1))) ⊆ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)) ↔
      Fin.last k ∉ s := by
  constructor
  · intro h hl
    obtain ⟨y, hy⟩ := h (mem_coe.mpr hl)
    simp at hy
  · intro h x hx
    have hx' : x ≠ Fin.last k := fun he ↦ h (he ▸ mem_coe.mp hx)
    obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hx'
    exact ⟨y, rfl⟩

include h₁ h₂ ht hd in
/-- **The joint extension over a one-point extension covered by its two faces**: if every cell of
`D` lies in the context face or in the donor face, lawful sections of the context and of the donor
agreeing on the root glue to a lawful section of `D`. -/
theorem exists_joint_extension
    (hcover : ∀ c, c ∈ D.toScheme.visibleCells Fin.castSuccEmb ∨
      c ∈ D.toScheme.visibleCells (extendByLast e))
    {u : Fin t'.card → Label.{u}} {w : Fin d.card → Label.{u}} (hu : t'.rows.IsLawful u)
    (hw : d.rows.IsLawful w) (hroot : ∀ i, w (d.faceCell hd i) = u (t'.faceCell ht i)) :
    ∃ R : Fin D.card → Label.{u}, D.rows.IsLawful R ∧ (∀ x, R (D.faceCell h₁ x) = u x) ∧
      ∀ j, R (D.faceCell h₂ j) = w j := by
  classical
  have hC₁ := comap_toScheme_of_restrictFace h₁
  have hC₂ := comap_toScheme_of_restrictFace h₂
  -- the index of a cell in each face
  have hidx₁ (c : Fin D.card) (hc : c ∈ D.toScheme.visibleCells Fin.castSuccEmb) :
      ∃ x, D.faceCell h₁ x = c := D.toScheme.exists_faceCell_eq hC₁ hc
  have hidx₂ (c : Fin D.card) (hc : c ∈ D.toScheme.visibleCells (extendByLast e)) :
      ∃ j, D.faceCell h₂ j = c := D.toScheme.exists_faceCell_eq hC₂ hc
  have hinj₁ : Function.Injective (D.faceCell h₁) := fun x y hxy ↦ by
    have h := (D.toScheme.cellMap Fin.castSuccEmb).injective hxy
    exact Fin.cast_injective _ h
  have hinj₂ : Function.Injective (D.faceCell h₂) := fun x y hxy ↦ by
    have h := (D.toScheme.cellMap (extendByLast e)).injective hxy
    exact Fin.cast_injective _ h
  let R : Fin D.card → Label.{u} := fun c ↦
    if hc : c ∈ D.toScheme.visibleCells Fin.castSuccEmb then u (hidx₁ c hc).choose
    else w (hidx₂ c ((hcover c).resolve_left hc)).choose
  have hR₁ (x : Fin t'.card) : R (D.faceCell h₁ x) = u x := by
    have hv : D.faceCell h₁ x ∈ D.toScheme.visibleCells Fin.castSuccEmb :=
      D.toScheme.faceCell_mem_visibleCells hC₁ x
    simp only [R]
    rw [dite_eq_left hv]
    exact congrArg u (hinj₁ (hidx₁ _ hv).choose_spec)
  have hR₂ (j : Fin d.card) : R (D.faceCell h₂ j) = w j := by
    by_cases hv : D.faceCell h₂ j ∈ D.toScheme.visibleCells Fin.castSuccEmb
    · -- a root cell
      have hl : Fin.last k ∉ D.toCellScheme.scope (D.faceCell h₂ j) :=
        (subset_range_castSucc_iff _).mp (Scheme.mem_visibleCells.mp hv)
      rw [last_mem_scope_faceCell_iff h₂] at hl
      have hjv : j ∈ d.toScheme.visibleCells Fin.castSuccEmb :=
        Scheme.mem_visibleCells.mpr ((subset_range_castSucc_iff _).mpr hl)
      obtain ⟨i, rfl⟩ := d.toScheme.exists_faceCell_eq (comap_toScheme_of_restrictFace hd) hjv
      have hfc := faceCell_faceCell h₁ h₂ ht hd i
      change R (D.faceCell h₂ (d.faceCell hd i)) = w (d.faceCell hd i)
      rw [← hfc, hR₁, hroot]
    · simp only [R]
      rw [dite_eq_right hv]
      exact congrArg w (hinj₂ (hidx₂ _ ((hcover _).resolve_left hv)).choose_spec)
  clear_value R
  refine ⟨R, ?_, hR₁, hR₂⟩
  refine CellScheme.Rows.isLawful_of_cover (D.toScheme.isLowerEmbedding_comap Fin.castSuccEmb)
    (D.toScheme.isLowerEmbedding_comap (extendByLast e)) (fun c ↦ ?_) ?_ ?_
  · rcases hcover c with hc | hc
    · left; rw [Scheme.range_cellMap]; exact mem_coe.mpr hc
    · right; rw [Scheme.range_cellMap]; exact mem_coe.mpr hc
  · have h := Scheme.isLawful_of_eq hC₁ hu
    have h' : (D.toScheme.comap Fin.castSuccEmb).rows.IsLawful
        (R ∘ D.toScheme.cellMap Fin.castSuccEmb) := by
      have hfun : (R ∘ D.toScheme.cellMap Fin.castSuccEmb) =
          fun i ↦ u (Fin.cast (congrArg Scheme.card hC₁) i) :=
        funext fun i ↦ hR₁ (Fin.cast (congrArg Scheme.card hC₁) i)
      rw [hfun]
      exact h
    exact h'
  · have h := Scheme.isLawful_of_eq hC₂ hw
    have h' : (D.toScheme.comap (extendByLast e)).rows.IsLawful
        (R ∘ D.toScheme.cellMap (extendByLast e)) := by
      have hfun : (R ∘ D.toScheme.cellMap (extendByLast e)) =
          fun i ↦ w (Fin.cast (congrArg Scheme.card hC₂) i) :=
        funext fun i ↦ hR₂ (Fin.cast (congrArg Scheme.card hC₂) i)
      rw [hfun]
      exact h
    exact h'

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReplicatedGradeStateStep
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FaceGluing
-- import VaughtConjecture.MainTheorem.ReplicatedCompletion
-- import VaughtConjecture.MainTheorem.ReplicatedGradeRankMember

/-!
# The state step at a grade

Roadmap, Layer 3 ((R3) and (R4), one level of the values per grade): from an anchor state of the
attachment and a context prescription agreeing with it capped at a cut `h`, a state of the
attachment literal on the context, lawful below the grade, admitted, and agreeing with the anchor
capped at `h` (`Seed.exists_stateStep`).

**The construction.**  The prescription, the anchor's context section and the anchor's donor
section are truncated at the grade `k` (`Scheme.isLawful_truncate`: lawful).  The donor step
(`StageType.exists_donorStep`) gives a lawful donor section reading the prescription on the root,
agreeing with the anchor's donor section capped at `h` at the donor cells of grade at most `k`,
and admitted with the prescription; the two sections glue over the attachment
(`StageType.exists_joint_extension`) to a lawful state.  Above the grade `k` the state is replaced
by the anchor: the lawfulness below `(univ, k)` and the admission (read at the threshold) are
unchanged, and the capped agreement holds at every cell.

**The premise on the anchor.**  From the threshold on, the donor step asks the admission of the
anchor's **truncation at `k`** (`hamb`).  The admission of the anchor (`Seed.attachAdmits`) is
that of its truncation at the threshold; the two coincide at `k = threshold`
(`Seed.exists_stateStep_threshold`), as at the top grade `2` of the tie input
(`TieInstance.exists_stateStep_two`) and at the grade `2` of the apex input, below its top grade
(`ApexInstance.exists_stateStep_two`).  Above the threshold they coincide as well: the donor
cells have grade at most the arity `n + 1 ≤ threshold`, and the admission reads the context at the
grades up to the threshold only, so `hamb` is the admission of the anchor at `k`
(`Seed.attachAdmits_truncate`, `Seed.exists_stateStep_admitted`).  For an anchor in the catalogue
it is also the ambient admission of the anchor's writing (`Seed.ambientAdmitted`,
`Seed.exists_stateStep_of_mem_towerCat`; at the apex input at the grade `3`,
`ApexInstance.exists_stateStep_three`).  **Status**: unconditional at every grade for an anchor
admitted at `k`; `hamb` remains an assumption only for an anchor not admitted at `k`
(`Seed.exists_stateStep`).

**Toward the serving-row short lift** (not proved here).  The lift of a serving row from the state
`W` would be `orbitDecoder k W h ∘ w_P`, with `P` the orbit code of `W`: it reads `P` literally as
`W` at the cells of the attachment, and is the identity below `h` off the strip of `h`
(`Label.orbitDecoder_of_visibilityReplace_lt`).  A code at the cut (forced when the anchor takes the
value `h`, as at the cut of `Seed.not_gap_of_context_cell`) makes it jump on the strip of `h`
(`Label.le_orbitDecoder_of_code_at_cut`): a row value on the strip of `h` below `h` that is not a
code value is read at least at `h`, against the capped agreement with the row.  At the grade `2`
the row values of the strip below a cut `ω * b + 2` are values `ω * b + 1` of the state, read
literally.  At a grade `k ≥ 3` the heights `ω * b + j`, `2 ≤ j < k`, of the lower layers lie on the
strip (`Label.lowerHeight_strip_jump`: a height of the layer `j` in `Scheme.heightSet Γ B' j`, on
the strip of `ω * b + k` and below it, read at least at `ω * b + k`; the hypotheses are met,
`Label.exists_strip_jump`, e.g. at `k = 3` the height `ω + 2` under the cut `ω + 3`).

**The invariant at a grade `k ≥ 3`** (stated, `Scheme.IsStripFree`; not implemented).  A lift of
a serving row at the grade `k` with the cut `h` (a cut of the grade `k`: a value of `Γ`, a height
of the layer `k`, `Seed.reachableCut_mem`) asks three things of the heights `G j` of the layers
`2 ≤ j ≤ m + 1`:
* (N2) **separation**: `h ∈ G k` (`Scheme.LadderBaseData.exists_cell_le_v_of_capAgree`; without
  it, the pin of `Seed.not_exists_lift_of_tie_of_pin`);
* (N3) **the cut is a height of every lower layer**, for the lift by a decoded writing:
  `h ∈ G j` for `2 ≤ j ≤ k` (the capped agreement of two writings,
  `Scheme.LadderBaseData.min_v_eq_of_mem_heightSet`, asks it at every layer; otherwise two states
  agreeing capped at `h` can have agreement heights differing below `h` at a cell of the layer
  `j`);
* (N4) **strip freedom**: no height of a layer `j < k` lies on the strip of `h` strictly below it
  (`Scheme.IsStripFree`).  The current heights violate (N4) (`Scheme.not_isStripFree_heightSet`;
  with the values `codeGrid (m + 1) B`, `m ≥ 2`, `Scheme.not_isStripFree_codeGrid`).
So heights of the layer `j` only at points `ω * b_j + j` of blocks of their own grade fail (N3):
a cut of the grade `k` must also be a height of every layer below `k`.

**Proposed heights and lemma** (exact statement; not implemented).  Choose from the seed block sets
`D k ⊆ {1, …, B' - 1}`, `2 ≤ k ≤ m + 1`, pairwise disjoint (for instance
`D k = {b | 1 ≤ b < B', b % (m + 2) = k}`); place the codes of the grade `k` in the blocks of
`D k` (finite parts at most `k`, so the cuts of the grade `k` are the points `ω * b + k`,
`b ∈ D k`); and take
```
G j = {⊥, ω * B' + j} ∪ {ω * b + k ∈ Γ | j ≤ k ≤ m + 1, b ∈ D k}.
```
Proposed lemma: `IsStripFree G Γ (m + 1)` (with the block `0` added below:
`IsStripFreeOffNatural G Γ (m + 1)`), that is, for all `2 ≤ j < k ≤ m + 1`, `x ∈ G j` and
`c ∈ G k ∩ Γ`, not (`visibilityReplace k k x = c` and `x < c`).  Proof: `c ≤ ω * B' + 2`, so
`c = ω * b + k` with `b ∈ D k`; a label on the strip of `c` lies in the block `b`; the only height
of `G j` in a block of `D k` is `ω * b + k = c` (the `D` are disjoint, `⊥` and `ω * B' + j` lie in
other blocks); so `x = c`.  (N2) and (N3): `ω * b + k ∈ G j` for every `j ≤ k`.  `G` keeps the
contract `Scheme.IsHeights` (bottom, self-visible at `j`, the top `ω * B' + j`, below it).

**What it changes.**  `Scheme.heightSet Γ B' j` (`Extension/BaseLadderTower.lean`: the grid
`grid j B'` of every block is replaced by the top point and the per-grade cut blocks, and `Γ` is
filtered by block and grade); the default heights `G` of `Scheme.LadderBaseData.ladderTower`,
`Seed.attachTower` and `Seed.replicated` (the argument `G (k + 2)` of `Scheme.layerTower`); the
orbit code's blocks (`Label.codeBlock`: `2 r` and `2 r - 1`) composed with an enumeration of
`D k`, and the code grid `codeGrid` accordingly.  The laws generic in `G` under `Scheme.IsHeights`
are unchanged (`Scheme.LadderBaseData.ladderTower_lawful_of_isHeights`,
`Seed.isLawful_replicatedWriting_of_isHeights`); the lemmas stated for `Scheme.heightSet` are to be
restated (`Scheme.LadderBaseData.min_v_eq_of_mem_heightSet`,
`Seed.replicatedWriting_castAdd_mem_heightSet`, `TieInstance.tieValue_mem_heightSet`).
**The natural strip (block `0`): settled, no block sets needed there.**  A cut in the block `0`
at a grade `k`, self-visible and short at `k`, is the natural cut `ω * 0 + k`; a code at it is an
orbit key, and the orbit decoder reads every label of its strip below it literally, lower-layer
heights `ω * 0 + j` included (`Label.natural_cut_no_jump`, `Label.orbitDecoder_of_natural`,
`Label.min_orbitDecoder_eq_of_natural`).  So the invariant to ask is strip freedom off the natural
strip (`Scheme.IsStripFreeOffNatural`, implied by `Scheme.IsStripFree`), which the current heights
still fail in every block `b ≥ 1` (`Scheme.not_isStripFreeOffNatural_heightSet`).  In the proposal
the block `0` keeps its heights as now: `G j` also contains `ω * 0 + j` and the finite values of
`Γ` self-visible at `j`, so (N2) and (N3) hold for a finite cut `f` (a height of every layer
`j ≤ f`).

## References

Lawful sections are [Kni26, Definition 2.5.4]; the growth construction is that of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open scoped Ordinal

namespace Label

/-- **A code at the cut makes the orbit decoder jump on the strip of the cut**: if a cell `e` has
its orbit code at the cut `h` (self-visible at `k`), the key of `W e` is not an orbit key, and
`h ≤ W e`, then every label `x` of the strip of `h` (`visibilityReplace k k x = h`) is read by
`orbitDecoder k W h` at least at `h`, through the reading `visibilityReplace k k (W e)` of `e`.
So a lift `orbitDecoder k W h ∘ w` agrees with a row capped at `h` at a cell whose row value is
such an `x < h` only if that value is a code value read literally. -/
theorem le_orbitDecoder_of_code_at_cut {k : ℕ} {ι : Type*} [Fintype ι] {W : ι → Label.{u}}
    {h x : Label.{u}} (hh : IsSelfVisible k h) {e : ι} (he : orbitCode k W e = h)
    (hno : ¬ IsOrbitKey k W (W e)) (hWe : h ≤ W e) (hxh : visibilityReplace k k x = h) :
    h ≤ orbitDecoder k W h x := by
  classical
  unfold orbitDecoder
  refine le_max_of_le_right ?_
  have hmem : e ∈ ({d | h ≤ visibilityReplace k k (orbitCode k W d)} : Finset ι) := by
    rw [Finset.mem_filter, he]
    exact ⟨Finset.mem_univ _, hh.symm.le⟩
  refine le_trans ?_ (Finset.le_sup (f := fun d ↦ cellReading k W d x) hmem)
  have hkey : visibilityReplace k k x = visibilityReplace k k (orbitCode k W e) := by
    rw [he, hxh]; exact hh.symm
  unfold cellReading
  rw [ite_eq_right (not_lt.mpr hkey.ge), ite_eq_right (fun hc ↦ hno hc.2)]
  calc h = visibilityReplace k k h := hh.symm
    _ ≤ visibilityReplace k k (W e) := monotone_visibilityReplace le_rfl hWe

/-- A grid point of a lower grade lies on the strip of the grid point of the same block. -/
theorem visibilityReplace_gridPoint_of_lt {j k : ℕ} (hj : j < k) (b : ℕ) :
    visibilityReplace k k (gridPoint.{u} j b) = gridPoint k b := by
  rw [gridPoint, visibilityReplace_block, ite_eq_left hj, gridPoint]

/-- **The strip jump at a lower-layer height** (the failing step at a grade `k ≥ 3`): for grades
`j < k` and a block `b ≤ B'`, the grid point `ω * b + j` is a height of the layer `j`
(`Scheme.heightSet Γ B' j`, for every `Γ`), lies on the strip of the cut `ω * b + k` strictly
below it, and, when a cell `e` has its orbit code at that cut (its value at least the cut, its key
not an orbit key), `orbitDecoder k W (ω * b + k)` reads it at least at the cut
(`le_orbitDecoder_of_code_at_cut`): its reading capped at the cut differs from the height itself
capped at the cut.  At the grade `2` no layer lies below, so no lower-layer height meets the
strip. -/
theorem lowerHeight_strip_jump {j k b B' : ℕ} (hj : j < k) (hb : b ≤ B') (Γ : Finset Label.{u})
    {ι : Type*} [Fintype ι] {W : ι → Label.{u}} {e : ι} (he : orbitCode k W e = gridPoint k b)
    (hno : ¬ IsOrbitKey k W (W e)) (hWe : gridPoint k b ≤ W e) :
    gridPoint j b ∈ Scheme.heightSet Γ B' j ∧
      visibilityReplace k k (gridPoint.{u} j b) = gridPoint k b ∧
      gridPoint.{u} j b < gridPoint k b ∧
      gridPoint k b ≤ orbitDecoder k W (gridPoint k b) (gridPoint j b) ∧
      min (orbitDecoder k W (gridPoint k b) (gridPoint j b)) (gridPoint k b) ≠
        min (gridPoint j b) (gridPoint k b) := by
  have hlt : gridPoint.{u} j b < gridPoint k b :=
    gridPoint_lt_gridPoint_iff_lex.mpr (.inr ⟨rfl, hj⟩)
  have hjump := le_orbitDecoder_of_code_at_cut (isSelfVisible_gridPoint k b) he hno hWe
    (visibilityReplace_gridPoint_of_lt hj b)
  refine ⟨Scheme.mem_heightSet.mpr (.inl (gridPoint_mem_grid hb)),
    visibilityReplace_gridPoint_of_lt hj b, hlt, hjump, ?_⟩
  rw [min_eq_right hjump, min_eq_left hlt.le]
  exact hlt.ne'

/-- **The hypotheses of the strip jump are met**: on one cell with the value `ω * 2 + k`, the
orbit code is the cut `ω + k` (the value is self-visible, so its key is a key and not an orbit
key, of key rank `1` and code block `1`), and the value is above the cut.  So at the grade `3`
the layer-`2` height `ω + 2` is read by `orbitDecoder 3 W (ω + 3)` at least at `ω + 3`. -/
theorem exists_strip_jump (k : ℕ) :
    ∃ W : Fin 1 → Label.{u}, orbitCode k W 0 = gridPoint k 1 ∧ ¬ IsOrbitKey k W (W 0) ∧
      gridPoint k 1 ≤ W 0 := by
  classical
  refine ⟨fun _ ↦ gridPoint k 2, ?_, ?_, gridPoint_le_gridPoint.mpr (by omega)⟩
  · have hno : ¬ IsOrbitKey k (fun _ : Fin 1 ↦ gridPoint.{u} k 2) (gridPoint k 2) :=
      fun ⟨_, _, hs⟩ ↦ hs (isSelfVisible_gridPoint k 2)
    have hkey : IsKey k (fun _ : Fin 1 ↦ gridPoint.{u} k 2) (gridPoint k 2) :=
      isKey_apply_iff (d := 0).mpr (gridPoint_ne_bot k 2)
    have hr : keyRank k (fun _ : Fin 1 ↦ gridPoint.{u} k 2) (gridPoint k 2) = 1 :=
      le_antisymm ((keyRank_le_card _ _ _).trans (by simp)) (one_le_keyRank hkey)
    rw [orbitCode_apply, orbitMap_of_not_isOrbitKey (gridPoint_ne_bot k 2) hno, codeBlock,
      ite_eq_right (fun h ↦ hno h.1), hr, ite_eq_left ⟨hkey, hno⟩]
  · exact fun ⟨_, _, hs⟩ ↦ hs (isSelfVisible_gridPoint k 2)

end Label

namespace Scheme

/-- **Strip freedom of heights** (the invariant asked at a grade `k ≥ 3`, stated here): for grades
`2 ≤ j < k ≤ M`, no height of the layer `j` lies on the strip of a cut of the grade `k` (a height
of the layer `k` that is a value of `Γ`) strictly below the cut. -/
def IsStripFree (G : ℕ → Finset Label.{u}) (Γ : Finset Label.{u}) (M : ℕ) : Prop :=
  ∀ j k, 2 ≤ j → j < k → k ≤ M → ∀ x ∈ G j, ∀ c ∈ G k, c ∈ Γ →
    ¬ (visibilityReplace k k x = c ∧ x < c)

/-- **The current heights are not strip free**: a cut `ω * b + k` of `Γ`, `k ≥ 3`, `b ≤ B'`, has
the grid height `ω * b + 2` of the layer `2` on its strip below it. -/
theorem not_isStripFree_heightSet {Γ : Finset Label.{u}} {B' k b M : ℕ} (hk : 3 ≤ k)
    (hkM : k ≤ M) (hb : b ≤ B') (hc : gridPoint k b ∈ Γ) :
    ¬ IsStripFree (fun j ↦ heightSet Γ B' j) Γ M := fun h ↦
  h 2 k le_rfl (by omega) hkM (gridPoint 2 b) (mem_heightSet.mpr (.inl (gridPoint_mem_grid hb)))
    (gridPoint k b) (mem_heightSet.mpr (.inr ⟨hc, isSelfVisible_gridPoint k b⟩)) hc
    ⟨Label.visibilityReplace_gridPoint_of_lt (by omega) b,
      gridPoint_lt_gridPoint_iff_lex.mpr (.inr ⟨rfl, by omega⟩)⟩

/-- **With the code grid as values the heights are not strip free** above the grade `2`: for
`m ≥ 2` the cut `ω * b + 3` of `codeGrid (m + 1) B` has `ω * b + 2` on its strip. -/
theorem not_isStripFree_codeGrid {m B B' b : ℕ} (hm : 2 ≤ m) (hb : b ≤ B) (hbB' : b ≤ B') :
    ¬ IsStripFree (fun j ↦ heightSet (codeGrid.{u} (m + 1) B) B' j) (codeGrid (m + 1) B)
      (m + 1) :=
  not_isStripFree_heightSet (k := 3) le_rfl (by omega) hbB'
    (Label.mem_codeGrid.mpr (.inr ⟨b, hb, 3, by omega, rfl⟩))

end Scheme

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m}
  {p₀ : StageType.{u} α n} {d : StageType.{u} α (n + 1)}

/-- **The admission reads the truncation at the threshold only**: states agreeing at the cells of
grade at most the threshold are admitted together, at every grade. -/
theorem attachAdmits_congr
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    {Q : GrowthRequests I.left d.toScheme} {K : ℕ} {R R' : Fin (I.attachment g).card → Label.{u}}
    (he : ∀ a, (I.attachment g).toCellScheme.grade a ≤ Q.threshold → R' a = R a)
    (hR : I.attachAdmits g hd Q K R) : I.attachAdmits g hd Q K R' := by
  have hhat (a : Fin (I.attachment g).card) :
      I.attachHatAt g Q.threshold R' a = I.attachHatAt g Q.threshold R a := by
    unfold attachHatAt
    split_ifs with h
    · exact he a h
    · rfl
  intro hk
  have := hR hk
  simp only [hhat]
  exact this

/-- **The state step at the grade `k`**.  Inputs: an anchor `R₀`, a lawful state of the attachment;
a cut `h` self-visible at `k`; a context prescription `w`, lawful below `(univ, k)` on the first
coatom type and agreeing with the anchor capped at `h` at the context cells of grade at most `k`;
and, from the threshold on, the admission of the anchor's truncation at `k` (`hamb`).  Output: a
state `W` of the attachment with four properties:
(a) `W` is `w` at the context cells of grade at most `k`;
(b) `W` is lawful below `(univ, k)`;
(c) `W` is admitted at `k` (`Seed.attachAdmits`, vacuous below the threshold);
(d) `W` agrees with `R₀` capped at `h` at every cell.
**Status of `hamb`**: vacuous below the threshold; at `k = threshold` it is derived from the
anchor's admission (`Seed.exists_stateStep_threshold`, unconditional there); for `k > threshold`
it is derived from the admission of the anchor at `k` (`Seed.attachAdmits_truncate`: the donor
cells have grade at most `n + 1 ≤ threshold`), and for an anchor in the catalogue also from the
ambient admission (`Seed.exists_stateStep_of_mem_towerCat`). -/
theorem exists_stateStep (hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀)
    (hdp : restrictFace Fin.castSuccEmb d = some p₀) (hdL : d.IsLegal) (hn : 0 < n)
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    {Q : GrowthRequests I.left d.toScheme} (hQ : Q.ClassCalibrated hte)
    (hpair : ∀ y, Q.CorrectAt I.left.label y (d.label y)) (hrel : Q.HasRelativeLiftOnClass hte hdp)
    {k : ℕ} (hk : 1 ≤ k) {R₀ : Fin (I.attachment g).card → Label.{u}}
    (hR₀ : (I.attachment g).rows.IsLawful R₀) {h : Label.{u}} (hh : IsSelfVisible k h)
    {w : Fin I.left.card → Label.{u}}
    (hw : I.left.rows.IsLawfulBelow ((univ : Finset (Fin (m + 1))), k) fun x ↦ w x)
    (hwR : ∀ x, I.left.toCellScheme.grade x ≤ k →
      min (w x) h = min (R₀ (I.attachCtxCell g x)) h)
    (hamb : Q.threshold ≤ k → h ≠ ⊥ →
      Q.AdmitsOnClass
        (fun x ↦ if I.left.toCellScheme.grade x ≤ k then R₀ (I.attachCtxCell g x) else ⊥)
        fun y ↦ if d.toCellScheme.grade y ≤ k then R₀ (I.attachDonCell g hd y) else ⊥) :
    ∃ W : Fin (I.attachment g).card → Label.{u},
      (∀ x, I.left.toCellScheme.grade x ≤ k → W (I.attachCtxCell g x) = w x) ∧
      (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), k) (fun a ↦ W a) ∧
      I.attachAdmits g hd Q k W ∧
      ∀ a, min (W a) h = min (R₀ a) h := by
  classical
  have h₁ := I.restrictFace_left_attachmentType g
  have h₂ := I.restrictFace_donor_attachmentType g hd
  set u' : Fin I.left.card → Label.{u} :=
    fun x ↦ if I.left.toCellScheme.grade x ≤ k then w x else ⊥ with hu'def
  set u : Fin I.left.card → Label.{u} :=
    fun x ↦ if I.left.toCellScheme.grade x ≤ k then R₀ (I.attachCtxCell g x) else ⊥ with hudef
  set v : Fin d.card → Label.{u} :=
    fun y ↦ if d.toCellScheme.grade y ≤ k then R₀ (I.attachDonCell g hd y) else ⊥ with hvdef
  have hu' : I.left.rows.IsLawful u' := Scheme.isLawful_truncate hw
  have hctx : I.left.rows.IsLawful fun x ↦ R₀ (I.attachCtxCell g x) :=
    isLawful_comp_faceCell h₁ hR₀
  have hdon : d.rows.IsLawful fun y ↦ R₀ (I.attachDonCell g hd y) :=
    isLawful_comp_faceCell h₂ hR₀
  have hu : I.left.rows.IsLawful u := Scheme.isLawful_truncate (hctx.isLawfulBelow _)
  have hv : d.rows.IsLawful v := Scheme.isLawful_truncate (hdon.isLawfulBelow _)
  have hgr₁ (i : Fin p₀.card) :
      I.left.toCellScheme.grade (I.left.faceCell hte i) = p₀.toCellScheme.grade i :=
    Scheme.grade_faceCell (comap_toScheme_of_restrictFace hte) i
  have hgr₂ (i : Fin p₀.card) :
      d.toCellScheme.grade (d.faceCell hdp i) = p₀.toCellScheme.grade i :=
    Scheme.grade_faceCell (comap_toScheme_of_restrictFace hdp) i
  obtain ⟨w', hw', hw'r, hw'c, hadm⟩ := StageType.exists_donorStep hte hdp hdL hn hpair hrel hk hh
    hu' hu hv
    (fun i ↦ by
      change (if d.toCellScheme.grade (d.faceCell hdp i) ≤ k then
          R₀ ((I.attachmentType g).faceCell h₂ (d.faceCell hdp i)) else ⊥) =
        (if I.left.toCellScheme.grade (I.left.faceCell hte i) ≤ k then
          R₀ ((I.attachmentType g).faceCell h₁ (I.left.faceCell hte i)) else ⊥)
      rw [hgr₁, hgr₂, StageType.faceCell_faceCell h₁ h₂ hte hdp i])
    (fun x hx ↦ by
      change min (if I.left.toCellScheme.grade x ≤ k then w x else ⊥) h =
        min (if I.left.toCellScheme.grade x ≤ k then R₀ (I.attachCtxCell g x) else ⊥) h
      rw [ite_eq_left hx, ite_eq_left hx]
      exact hwR x hx)
    (fun x hx ↦ ite_eq_right (not_le.mpr hx)) (fun x hx ↦ ite_eq_right (not_le.mpr hx))
    (fun hN h0 ↦ hamb hN h0)
  obtain ⟨R, hR, hR₁, hR₂⟩ := StageType.exists_joint_extension h₁ h₂ hte hdp
    (I.attachment_cover g) hu' hw' hw'r
  have hRc (x : Fin I.left.card) : R (I.attachCtxCell g x) = u' x := hR₁ x
  have hRd (y : Fin d.card) : R (I.attachDonCell g hd y) = w' y := hR₂ y
  set W : Fin (I.attachment g).card → Label.{u} :=
    fun a ↦ if (I.attachment g).toCellScheme.grade a ≤ k then R a else R₀ a with hWdef
  have hRA : ∀ K, I.attachAdmits g hd Q K R := fun K ↦
    attachAdmits_of_admitsOnClass hd hQ K (by
      rw [show (fun x ↦ R (I.attachCtxCell g x)) = u' from funext hRc,
        show (fun y ↦ R (I.attachDonCell g hd y)) = w' from funext hRd]
      exact hadm)
  refine ⟨W, fun x hx ↦ ?_, ?_, ?_, fun a ↦ ?_⟩
  · -- (a) literal on the context below the grade
    have hgx : (I.attachment g).toCellScheme.grade (I.attachCtxCell g x) ≤ k :=
      (grade_attachCtxCell x).trans_le hx
    change (if _ then R _ else R₀ _) = _
    rw [ite_eq_left hgx, hRc]
    exact ite_eq_left hx
  · -- (b) lawful below the grade
    have e : (fun a : (I.attachment g).toCellScheme.below ((univ : Finset (Fin (m + 2))), k) ↦
        W a) =
        fun a : (I.attachment g).toCellScheme.below ((univ : Finset (Fin (m + 2))), k) ↦ R a.1 := by
      funext a
      exact ite_eq_left (a.2.2 : (I.attachment g).toCellScheme.grade a ≤ k)
    rw [e]
    exact hR.isLawfulBelow _
  · -- (c) admitted at `k`: the admission reads the truncation at the threshold
    by_cases hN : Q.threshold ≤ k
    · exact attachAdmits_congr hd (fun a ha ↦ ite_eq_left (ha.trans hN)) (hRA k)
    · exact fun hk' ↦ absurd hk' hN
  · -- (d) capped agreement with the anchor
    by_cases hak : (I.attachment g).toCellScheme.grade a ≤ k
    · change min (if _ then R a else R₀ a) h = _
      rw [ite_eq_left hak]
      rcases I.attachment_cover g a with hvis | hvis
      · obtain ⟨x, rfl⟩ := StageType.exists_faceCell_eq h₁ hvis
        have hx : I.left.toCellScheme.grade x ≤ k := (grade_attachCtxCell x).symm.trans_le hak
        change min (R (I.attachCtxCell g x)) h = min (R₀ (I.attachCtxCell g x)) h
        rw [hRc]
        change min (if _ then w x else ⊥) h = _
        rw [ite_eq_left hx]
        exact hwR x hx
      · obtain ⟨y, rfl⟩ := StageType.exists_faceCell_eq h₂ hvis
        have hy : d.toCellScheme.grade y ≤ k :=
          (Scheme.grade_faceCell (comap_toScheme_of_restrictFace h₂) y).symm.trans_le hak
        change min (R (I.attachDonCell g hd y)) h = min (R₀ (I.attachDonCell g hd y)) h
        rw [hRd, hw'c y hy]
        change min (if _ then R₀ _ else ⊥) h = _
        rw [ite_eq_left hy]
    · change min (if _ then R a else R₀ a) h = _
      rw [ite_eq_right hak]

/-- **The state step at the threshold** (unconditional at `k = threshold`): at the grade `k` of the
threshold the admission of the anchor's truncation at `k` is the admission of the anchor, so the
premise `hamb` of `Seed.exists_stateStep` holds. -/
theorem exists_stateStep_threshold
    (hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀)
    (hdp : restrictFace Fin.castSuccEmb d = some p₀) (hdL : d.IsLegal) (hn : 0 < n)
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    {Q : GrowthRequests I.left d.toScheme} (hQ : Q.ClassCalibrated hte)
    (hpair : ∀ y, Q.CorrectAt I.left.label y (d.label y)) (hrel : Q.HasRelativeLiftOnClass hte hdp)
    {k : ℕ} (hkQ : Q.threshold = k) (hk : 1 ≤ k) {R₀ : Fin (I.attachment g).card → Label.{u}}
    (hR₀ : (I.attachment g).rows.IsLawful R₀) (hR₀A : I.attachAdmits g hd Q k R₀)
    {h : Label.{u}} (hh : IsSelfVisible k h) {w : Fin I.left.card → Label.{u}}
    (hw : I.left.rows.IsLawfulBelow ((univ : Finset (Fin (m + 1))), k) fun x ↦ w x)
    (hwR : ∀ x, I.left.toCellScheme.grade x ≤ k →
      min (w x) h = min (R₀ (I.attachCtxCell g x)) h) :
    ∃ W : Fin (I.attachment g).card → Label.{u},
      (∀ x, I.left.toCellScheme.grade x ≤ k → W (I.attachCtxCell g x) = w x) ∧
      (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), k) (fun a ↦ W a) ∧
      I.attachAdmits g hd Q k W ∧
      ∀ a, min (W a) h = min (R₀ a) h := by
  refine exists_stateStep hte hdp hdL hn hd hQ hpair hrel hk hR₀ hh hw hwR fun hN _ ↦ ?_
  have hA := hR₀A hN
  subst hkQ
  have e1 : (fun x ↦ I.attachHatAt g Q.threshold R₀ (I.attachCtxCell g x)) =
      fun x ↦ if I.left.toCellScheme.grade x ≤ Q.threshold then R₀ (I.attachCtxCell g x)
        else ⊥ := by
    funext x; unfold attachHatAt; rw [grade_attachCtxCell]
  have e2 : (fun y ↦ I.attachHatAt g Q.threshold R₀ (I.attachDonCell g hd y)) =
      fun y ↦ if d.toCellScheme.grade y ≤ Q.threshold then R₀ (I.attachDonCell g hd y)
        else ⊥ := by
    funext y; unfold attachHatAt
    rw [show (I.attachment g).toCellScheme.grade (I.attachDonCell g hd y) =
      d.toCellScheme.grade y from Scheme.grade_faceCell (I.comap_donor_attachment_scheme g hd) y]
  rw [← e1, ← e2]
  exact hA

end Seed

namespace Label

open Finset Label CellScheme StageType
open scoped Ordinal

/-- The key of `1` at a grade `k ≥ 2` is the least grid point `k`. -/
theorem visibilityReplace_one_eq_gridPoint {k : ℕ} (hk : 2 ≤ k) :
    visibilityReplace k k (1 : Label.{u}) = gridPoint k 0 := by
  have h : (1 : Label.{u}) = gridPoint 1 0 := by simp [gridPoint]
  rw [h]
  exact visibilityReplace_gridPoint_of_lt (by omega) 0

end Label

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReplicatedLevel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.ReplicatedLevelRecovery
-- import VaughtConjecture.MainTheorem.ReplicatedGradeLevel
-- import VaughtConjecture.MainTheorem.ReplicatedGradeStateStep

/-!
# Levels over the attachment, re-rendered per grade

Roadmap, Layer 3 ((R3) and (R4), the levels of the replicated carrier re-rendered per grade).

A **level** at the grade `j` over the attachment of a seed (`Seed.ALvl`) is a scheme over the
ladder base of the attachment (`Seed.lvBase`: the cells of the attachment and the ladder points),
a **section** for every state of the attachment, and the embedding of the ladder base; every cell
has grade at most `j` or scope other than the ground set.

* **The first level** (`Seed.lvLevel1`): the ladder base, the section of a state the extension of
  the state with the rank member read from its grade one (`Seed.lvBaseSec`).
* **The next level** (`Seed.ALvl.next`) on a finite set `C` of states, at the grade `j + 1`: one
  cell of full scope and grade `j + 1` for each state of `C`, its row the **row labelling**
  (`Seed.ALvl.Φ`) of the state: the section of the level at the state, and the agreement heights
  of the state with the states of `C` in the grid `grid (j + 1) B`.  The section of a state `P` at
  the next level is the upper decoder of `P` applied to the row labelling of its orbit code at
  `j + 1`: a state is never asked to be a member of a lower catalogue; each level renders it
  through its own code (**re-rendering**, not nesting).
* **The catalogue** at the grade `j` (`Seed.lvCat`): the states in the code grid `codeGrid j B`,
  lawful below `(univ, j)`, with values self-visible at `1`, canonical for the orbit code at `j`,
  and admitted at `j` (`Seed.attachAdmits`).  The catalogues of different grades are separate:
  none is asked to contain another.

## References

The growth construction is that of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open scoped Ordinal

namespace Scheme.LadderBaseData

variable {n' : ℕ} {B' : LadderBaseData.{u} n'} {H' : ℕ}

/-- The extension of a state with a rank member reads the state on the base cells. -/
theorem stateExtOf_castAdd' (R : Fin B'.S.card → Label.{u}) (a : RankMember B'.S H')
    (d : Fin B'.S.card) : B'.stateExtOf R a (Fin.castAdd _ d) = R d :=
  Fin.append_left _ _ d

/-- The values of the extension of a state with a rank member are `⊥`, `1`, or values of the
state. -/
theorem stateExtOf_cases (R : Fin B'.S.card → Label.{u}) (a : RankMember B'.S H')
    (t : Fin (B'.ladderBase H').card) :
    B'.stateExtOf R a t = ⊥ ∨ B'.stateExtOf R a t = 1 ∨ ∃ e, B'.stateExtOf R a t = R e := by
  induction t using Fin.addCases with
  | left d => exact .inr (.inr ⟨d, Fin.append_left _ _ d⟩)
  | right j =>
    change Fin.append R _ (Fin.natAdd _ j) = ⊥ ∨ Fin.append R _ (Fin.natAdd _ j) = 1 ∨
      ∃ e, Fin.append R _ (Fin.natAdd _ j) = R e
    rw [Fin.append_right]
    exact posTable_eq _

end Scheme.LadderBaseData

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ}

section Defs

variable (I : Seed.{u} α m) (g : Fin n ↪ Fin m) (H : ℕ)

/-- **The ladder base of the levels**: the attachment with its ladder points. -/
noncomputable abbrev lvBase : Scheme.{u} (m + 2) := (I.attachmentBase g).ladderBase H

open Classical in
/-- **The section of the first level**: the extension of a state with the rank member read from
its grade one, for a state lawful below `(univ, 1)` (with at most `H` cells); `⊥` otherwise. -/
noncomputable def lvBaseSec (R : Fin (I.attachment g).card → Label.{u}) :
    Fin (I.lvBase g H).card → Label.{u} :=
  if h : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ R d) ∧
      (I.attachmentBase g).S.card ≤ H then
    (I.attachmentBase g).stateExtOf R
      (Scheme.RankMember.ofLawfulBelowOne (I.attachmentBase g).wf h.2 h.1)
  else fun _ ↦ ⊥

/-- **A level** at the grade `j` over the attachment: a scheme, a section for every state, the
embedding of the ladder base; every cell has grade at most `j` or scope other than the ground
set. -/
structure ALvl (j : ℕ) where
  /-- The scheme. -/
  S : Scheme.{u} (m + 2)
  /-- The section of a state. -/
  σ : (Fin (I.attachment g).card → Label.{u}) → Fin S.card → Label.{u}
  /-- The cells of the ladder base. -/
  embed : Fin (I.lvBase g H).card → Fin S.card
  /-- Every cell has grade at most `j` or scope other than the ground set. -/
  inv : ∀ z, S.toCellScheme.grade z ≤ j ∨ S.toCellScheme.scope z ≠ univ

variable (B : ℕ)

open Classical in
/-- **The catalogue at the grade `j`**: the states in the code grid `codeGrid j B`, lawful below
`(univ, j)`, with values self-visible at `1`, canonical for the orbit code at `j`, admitted at
`j`. -/
noncomputable def lvCat {d : StageType.{u} α (n + 1)}
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    (Q : GrowthRequests I.left d.toScheme) (j : ℕ) :
    Finset (Fin (I.attachment g).card → Label.{u}) :=
  (Fintype.piFinset fun _ ↦ codeGrid j B).filter fun R ↦
    (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j) (fun d ↦ R d) ∧
      (∀ e, IsSelfVisible 1 (R e)) ∧ orbitCode j R = R ∧ I.attachAdmits g hd Q j R

variable {I g} in
/-- The admission predicate of the levels. -/
def lvAdm {d : StageType.{u} α (n + 1)}
    (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
    (Q : GrowthRequests I.left d.toScheme) (k : ℕ) (R : Fin (I.attachment g).card → Label.{u}) :
    Prop :=
  I.attachAdmits g hd Q k R

end Defs

variable {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H B : ℕ}

theorem mem_lvCat {d : StageType.{u} α (n + 1)}
    {hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d}
    {Q : GrowthRequests I.left d.toScheme} {j : ℕ} {R : Fin (I.attachment g).card → Label.{u}} :
    R ∈ I.lvCat g B hd Q j ↔ (∀ e, R e ∈ codeGrid j B) ∧
      (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j) (fun d ↦ R d) ∧
      (∀ e, IsSelfVisible 1 (R e)) ∧ orbitCode j R = R ∧ I.attachAdmits g hd Q j R := by
  classical
  simp only [lvCat, mem_filter, Fintype.mem_piFinset]

/-- The section of the first level at a state lawful below `(univ, 1)`. -/
theorem lvBaseSec_of_isLawfulBelow (hcard : (I.attachmentBase g).S.card ≤ H)
    {R : Fin (I.attachment g).card → Label.{u}}
    (hR : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ R d)) :
    I.lvBaseSec g H R = (I.attachmentBase g).stateExtOf R
      (Scheme.RankMember.ofLawfulBelowOne (I.attachmentBase g).wf hcard hR) := by
  simp only [lvBaseSec, hR, hcard, and_self, dite_true]

/-! ### The first level and the next level -/

namespace ALvl

variable {j : ℕ} (N : I.ALvl g H j)

/-- No cell of a level at the grade `j` lies above `(univ, j + 1)`. -/
theorem not_le (z : Fin N.S.card) :
    ¬ ((univ : Finset (Fin (m + 2))), j + 1) ≤ N.S.toCellScheme.gradedIndex z := fun h ↦ by
  rcases N.inv z with hz | hz
  · have := h.2; change j + 1 ≤ N.S.toCellScheme.grade z at this; omega
  · exact hz (univ_subset_iff.mp h.1)

/-- The cells of the attachment in a level. -/
noncomputable def attEmb (d : Fin (I.attachment g).card) : Fin N.S.card :=
  N.embed (Fin.castAdd _ d)

variable (B) in
/-- **The row labelling of a state** over a level: the section of the level at the state, and the
agreement heights of the state with the states of `C` in the grid `grid (j + 1) B`. -/
noncomputable def Φ (C : Finset (Fin (I.attachment g).card → Label.{u}))
    (R : Fin (I.attachment g).card → Label.{u}) : Fin (N.S.card + C.card) → Label.{u} :=
  Fin.append (N.σ R) fun i ↦ agreementHeight (grid (j + 1) B) R (C.equivFin.symm i).1

variable (B) in
/-- The scheme of the next level: one cell at `(univ, j + 1)` per state of `C`, its row the row
labelling of the state. -/
noncomputable abbrev nS (C : Finset (Fin (I.attachment g).card → Label.{u})) : Scheme.{u} (m + 2) :=
  N.S.appendFullCells (j + 1) C.card (fun i ↦ N.Φ B C (C.equivFin.symm i).1) N.not_le

variable (B) in
/-- **The next level** on `C`, at the grade `j + 1`: the section of a state `P` is the upper
decoder of `P` applied to the row labelling of the orbit code of `P` at `j + 1`. -/
noncomputable def next (C : Finset (Fin (I.attachment g).card → Label.{u})) :
    I.ALvl g H (j + 1) where
  S := N.nS B C
  σ P z := upperDecoderAt (j + 1) (j + 2) B P (N.Φ B C (orbitCode (j + 1) P) z)
  embed t := Fin.castAdd _ (N.embed t)
  inv z := by
    induction z using Fin.addCases with
    | left z =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd, Scheme.appendFullCellsScheme_scope_castAdd]
      exact (N.inv z).imp_left fun h ↦ h.trans (Nat.le_succ j)
    | right i => exact .inl (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

variable {N}

@[simp] theorem Φ_castAdd (C : Finset (Fin (I.attachment g).card → Label.{u}))
    (R : Fin (I.attachment g).card → Label.{u}) (e : Fin N.S.card) :
    N.Φ B C R (Fin.castAdd _ e) = N.σ R e := Fin.append_left _ _ e

@[simp] theorem Φ_natAdd (C : Finset (Fin (I.attachment g).card → Label.{u}))
    (R : Fin (I.attachment g).card → Label.{u}) (i : Fin C.card) :
    N.Φ B C R (Fin.natAdd _ i) = agreementHeight (grid (j + 1) B) R (C.equivFin.symm i).1 :=
  Fin.append_right _ _ i

theorem next_σ (C : Finset (Fin (I.attachment g).card → Label.{u}))
    (P : Fin (I.attachment g).card → Label.{u}) (z : Fin (N.next B C).S.card) :
    (N.next B C).σ P z = upperDecoderAt (j + 1) (j + 2) B P (N.Φ B C (orbitCode (j + 1) P) z) :=
  rfl

theorem next_attEmb (C : Finset (Fin (I.attachment g).card → Label.{u}))
    (d : Fin (I.attachment g).card) :
    (N.next B C).attEmb d = Fin.castAdd _ (N.attEmb d) := rfl

end ALvl

variable (I g H) in
/-- **The first level**: the ladder base, the section the extension with the rank member read
from the grade one. -/
noncomputable def lvLevel1 : I.ALvl g H 1 where
  S := I.lvBase g H
  σ := I.lvBaseSec g H
  embed t := t
  inv z := by
    induction z using Fin.addCases with
    | left d =>
      refine .inr ?_
      rw [Scheme.appendFullCellsScheme_scope_castAdd]
      exact (I.attachmentBase g).scope_ne_univ d
    | right i => exact .inl (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

/-! ### Good levels -/

variable (B) in
/-- **A good level** at the grade `j`, for a predicate `A` on states (the admission): the scheme is
well formed and consistent, the attachment embeds as a lower embedding keeping scopes and rows,
every cell of scope other than the ground set is a cell of the attachment, and the section is
lawful below `(univ, j)` at the lawful admitted states, takes values in the code grid at `j + 1`,
is literal on the attachment, keeps capped agreement at the caps self-visible and short at `j + 1`,
and is readable at the canonical states. -/
structure ALvl.Good {j : ℕ} (N : I.ALvl g H j)
    (A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop) : Prop where
  wf : N.S.IsWellFormed
  consistent : N.S.rows.IsConsistent
  lowerEmb : (I.attachment g).toCellScheme.IsLowerEmbedding N.S.toCellScheme N.attEmb
  scope_attEmb : ∀ d, N.S.toCellScheme.scope (N.attEmb d) = (I.attachment g).toCellScheme.scope d
  comap_rows : N.S.rows.comap lowerEmb = (I.attachment g).rows
  mem_range : ∀ z, N.S.toCellScheme.scope z ≠ univ → z ∈ Set.range N.attEmb
  lawful : ∀ P : Fin (I.attachment g).card → Label.{u},
    (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j) (fun d ↦ P d) →
    (∀ e, IsSelfVisible 1 (P e)) → A j P →
    N.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j) fun z ↦ N.σ P z
  mem : ∀ P : Fin (I.attachment g).card → Label.{u}, (∀ d, P d ∈ codeGrid (j + 1) B) →
    (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ P d) →
    ∀ z, N.σ P z ∈ codeGrid (j + 1) B
  literal : ∀ P : Fin (I.attachment g).card → Label.{u},
    (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ P d) →
    ∀ d, N.σ P (N.attEmb d) = P d
  capAgree : ∀ P P' : Fin (I.attachment g).card → Label.{u},
    (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ P d) →
    (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ P' d) →
    (∀ d, P d ∈ codeGrid (j + 1) B) → ∀ h : Label.{u}, IsSelfVisible (j + 1) h → IsShort (j + 1) h →
    (∀ d, min (P d) h = min (P' d) h) → ∀ z, min (N.σ P z) h = min (N.σ P' z) h
  readable : ∀ Q : Fin (I.attachment g).card → Label.{u}, orbitCode (j + 1) Q = Q →
    (∀ d, Q d ∈ codeGrid (j + 1) B) →
    (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ Q d) →
    ∀ z, IsReadableAt (j + 1) Q (N.σ Q z)

/-- `1` is in the code grid of every grade `k ≥ 1`. -/
theorem one_mem_codeGrid {k B' : ℕ} (hk : 1 ≤ k) : (1 : Label.{u}) ∈ codeGrid k B' := by
  refine mem_codeGrid.mpr (.inr ⟨0, Nat.zero_le _, 1, hk, ?_⟩)
  simp

/-- A canonical state with a value of the natural key has an orbit key there. -/
theorem isOrbitKey_of_natural {K : ℕ} {Q : Fin (I.attachment g).card → Label.{u}}
    (hQ : orbitCode K Q = Q) {d : Fin (I.attachment g).card} (hd : Q d ≠ ⊥)
    (hk : visibilityReplace K K (Q d) = gridPoint K 0) : IsOrbitKey K Q (Q d) := by
  by_contra ho
  have hne := orbitCode_ne_even_of_not_isOrbitKey hd ho 0
  have hP : orbitCode K Q d = gridPoint K (codeBlock K Q (Q d)) := by
    rw [orbitCode_apply]; exact orbitMap_of_not_isOrbitKey hd ho
  have hsv : IsSelfVisible K (orbitCode K Q d) := hP ▸ isSelfVisible_gridPoint K _
  rw [show orbitCode K Q d = Q d from congrFun hQ d] at hsv hne
  exact hne (hsv.symm.trans hk)

/-- **The first level is good**, for `0 < H` and the attachment with at most `H` cells, at every
predicate. -/
theorem lvLevel1_good (hH : 0 < H) (hcard : (I.attachmentBase g).S.card ≤ H)
    (A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop) :
    (I.lvLevel1 g H).Good B A := by
  have hemb := Scheme.isLowerEmbedding_castAdd (S := (I.attachmentBase g).S) 1
    (Scheme.ladderCard (I.attachmentBase g).S (Scheme.RankMember (I.attachmentBase g).S H) H)
    (Scheme.baseRow H (Scheme.rankProf (I.attachmentBase g).S H)) (I.attachmentBase g).noFull
  refine
    { wf := (I.attachmentBase g).isWellFormed_ladderBase H (by omega)
      consistent := (I.attachmentBase g).isConsistent_ladderBase H hH
      lowerEmb := hemb
      scope_attEmb := fun d ↦ Scheme.appendFullCellsScheme_scope_castAdd _ _ _ d
      comap_rows := Scheme.comap_rows_castAdd (h := (I.attachmentBase g).noFull)
      mem_range := fun z hz ↦ ?_
      lawful := fun P hP hv _ ↦ ?_
      mem := fun P hP hP1 z ↦ ?_
      literal := fun P hP d ↦ ?_
      capAgree := fun P P' hP hP' _ h hh _ hag z ↦ ?_
      readable := fun Q hQ _ hQ1 z ↦ ?_ }
  · induction z using Fin.addCases with
    | left d => exact ⟨d, rfl⟩
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
  · change (I.lvBase g H).rows.IsLawfulBelow _ fun z ↦ I.lvBaseSec g H P z
    rw [lvBaseSec_of_isLawfulBelow hcard hP]
    exact (I.attachmentBase g).isLawfulBelow_stateExtOf hH hcard le_rfl hP hv
  · change I.lvBaseSec g H P z ∈ _
    rw [lvBaseSec_of_isLawfulBelow hcard hP1]
    rcases Scheme.LadderBaseData.stateExtOf_cases P _ z with h | h | ⟨e, h⟩ <;> rw [h]
    · exact mem_insert_self _ _
    · exact one_mem_codeGrid (by omega)
    · exact hP e
  · change I.lvBaseSec g H P (Fin.castAdd _ d) = P d
    rw [lvBaseSec_of_isLawfulBelow hcard hP]
    exact Scheme.LadderBaseData.stateExtOf_castAdd' (B' := I.attachmentBase g) P _ d
  · change min (I.lvBaseSec g H P z) h = min (I.lvBaseSec g H P' z) h
    rw [lvBaseSec_of_isLawfulBelow hcard hP, lvBaseSec_of_isLawfulBelow hcard hP']
    by_cases h0 : h = ⊥
    · rw [h0, min_bot_right, min_bot_right]
    exact ((I.attachmentBase g).min_stateExtOf_eq hcard h0 (hh.mono (by omega)) hP hP'
      (fun d ↦ (hag d).symm) z).symm
  · change IsReadableAt 2 Q (I.lvBaseSec g H Q z)
    rw [lvBaseSec_of_isLawfulBelow hcard hQ1]
    rcases Scheme.LadderBaseData.stateExtOf_cases Q _ z with h | h | ⟨e, h⟩ <;> rw [h]
    · exact .inl rfl
    · refine .inr (.inr (by_cases (fun hkey ↦ .inl ?_) fun hkey ↦ .inr hkey))
      obtain ⟨e, he0, hek⟩ := hkey
      have h1 : visibilityReplace 2 2 (1 : Label.{u}) = gridPoint 2 0 :=
        visibilityReplace_one_eq_gridPoint le_rfl
      exact (isOrbitKey_congr hek).mp (isOrbitKey_of_natural hQ he0 (hek.trans h1))
    · exact isReadableAt_apply Q e

/-! ### The next level of a good level -/

/-- **The attachment lies in the two coatoms**: every cell of the attachment has its scope in the
context face `univ.erase (m + 1)` or in `univ.erase m`, which contains the donor face. -/
theorem scope_attachment_subset_coat (d : Fin (I.attachment g).card) :
    (I.attachment g).toCellScheme.scope d ⊆ ProfileTower.coatC ∨
      (I.attachment g).toCellScheme.scope d ⊆ ProfileTower.coatD := by
  rcases I.scope_attachment g d with h | h
  · exact .inl (h.trans (map_castSuccEmb_eq_ctxCoatom).le)
  · refine .inr (h.trans fun x hx ↦ mem_erase.mpr ⟨?_, mem_univ _⟩)
    rw [univ_map_extendByLast, mem_insert] at hx
    rcases hx with rfl | hx
    · exact last_ne_castSucc
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hy
      intro h'
      have := congrArg Fin.val h'
      simp only [Function.Embedding.trans_apply, Fin.castSuccEmb_apply, Fin.val_castSucc,
        Fin.val_last] at this
      exact absurd this (g i).2.ne

/-- The attachment admission passes down one grade. -/
theorem attachAdmits_pred {d : StageType.{u} α (n + 1)}
    {hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d}
    {Q : GrowthRequests I.left d.toScheme} {k : ℕ} {R : Fin (I.attachment g).card → Label.{u}}
    (h : I.attachAdmits g hd Q (k + 1) R) : I.attachAdmits g hd Q k R :=
  fun hk ↦ h (by omega)

/-- **The orbit code at a grade `k` of an admitted state is admitted at `k`.** -/
theorem attachAdmits_orbitCode {p₀ : StageType.{u} α n} {d : StageType.{u} α (n + 1)}
    {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀}
    {hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d}
    {Q : GrowthRequests I.left d.toScheme} (hQ : Q.ClassCalibrated hte) {k : ℕ}
    {P : Fin (I.attachment g).card → Label.{u}} (hP : I.attachAdmits g hd Q k P) :
    I.attachAdmits g hd Q k (orbitCode k P) := fun hk ↦
  attachAdmits_comp_of_le hd hQ hk hk hP (isWitness_orbitMap k P) (fun _ ↦ orbitMap_eq_bot_iff)
    k hk

namespace ALvl.Good

variable {j : ℕ} {N : I.ALvl g H j} {d : StageType.{u} α (n + 1)}
  {hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d}
  {Q : GrowthRequests I.left d.toScheme}

variable (hN : N.Good B (lvAdm hd Q))
include hN

theorem gradedIndex_attEmb (e : Fin (I.attachment g).card) :
    N.S.toCellScheme.gradedIndex (N.attEmb e) = (I.attachment g).toCellScheme.gradedIndex e :=
  Prod.ext (hN.scope_attEmb e) (hN.lowerEmb.grade_eq e)

/-- The attachment is a source prefix of a good level at every pair off the full face. -/
theorem isSourcePrefix {X : Finset (Fin (m + 2)) × ℕ} (hX : X.1 ≠ univ) :
    (I.attachment g).toCellScheme.IsSourcePrefix N.S.toCellScheme N.attEmb X :=
  ⟨hN.lowerEmb, hN.scope_attEmb, fun z hz ↦ hN.mem_range z fun he ↦
    hX (univ_subset_iff.mp (he ▸ hz.1))⟩

/-- Lawfulness below a pair off the full face is lawfulness on the attachment. -/
theorem isLawfulBelow_old_iff {X : Finset (Fin (m + 2)) × ℕ} (hX : X.1 ≠ univ)
    {w : Fin N.S.card → Label.{u}} :
    N.S.rows.IsLawfulBelow X (fun z ↦ w z) ↔
      (I.attachment g).rows.IsLawfulBelow X (fun e ↦ w (N.attEmb e)) := by
  have h := hN.isSourcePrefix hX
  rw [← h.isLawfulBelow_iff le_rfl, hN.comap_rows]
  rfl

/-- **The cover of `(univ, j + 1)`**: a cell of a good level below `(univ, j + 1)` lies below
`(univ, j)` or below one of the two coatoms at `j + 1`. -/
theorem mem_below_cover (z : Fin N.S.card)
    (hz : z ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), j + 1)) :
    z ∈ N.S.toCellScheme.below (ProfileTower.coatC, j + 1) ∨
      z ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), j) ∨
        z ∈ N.S.toCellScheme.below (ProfileTower.coatD, j + 1) := by
  by_cases hzg : N.S.toCellScheme.grade z ≤ j
  · exact .inr (.inl ⟨subset_univ _, hzg⟩)
  obtain ⟨e, rfl⟩ := hN.mem_range z ((N.inv z).resolve_left hzg)
  have he : (I.attachment g).toCellScheme.grade e ≤ j + 1 := by
    have := hz.2
    rwa [hN.gradedIndex_attEmb] at this
  rcases scope_attachment_subset_coat e with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, hN.gradedIndex_attEmb]; exact ⟨h, he⟩
  · refine .inr (.inr ?_)
    rw [CellScheme.mem_below, hN.gradedIndex_attEmb]; exact ⟨h, he⟩

theorem Φ_mem_codeGrid (C : Finset (Fin (I.attachment g).card → Label.{u}))
    {R : Fin (I.attachment g).card → Label.{u}} (hR : ∀ e, R e ∈ codeGrid (j + 1) B)
    (hR1 : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun e ↦ R e))
    (z : Fin (N.S.card + C.card)) : N.Φ B C R z ∈ codeGrid (j + 1) B := by
  induction z using Fin.addCases with
  | left e => rw [ALvl.Φ_castAdd]; exact hN.mem R hR hR1 e
  | right i =>
    rw [ALvl.Φ_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- **The row labelling of a state of the catalogue at `j + 1` is lawful below `(univ, j + 1)`**
in the scheme of the next level: below `(univ, j)` it is the section of the level
(`ALvl.Good.lawful`); below each coatom it reads the state on the attachment
(`ALvl.Good.literal`); at the new cells it reads agreement heights, kept by the capped agreement
of the section (`ALvl.Good.capAgree`), and is available at the cell of the state itself. -/
theorem isLawfulBelow_Φ {R : Fin (I.attachment g).card → Label.{u}}
    (hR : R ∈ I.lvCat g B hd Q (j + 1)) :
    (N.nS B (I.lvCat g B hd Q (j + 1))).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j + 1)
      fun z ↦ N.Φ B (I.lvCat g B hd Q (j + 1)) R z := by
  classical
  set C := I.lvCat g B hd Q (j + 1) with hC
  obtain ⟨hRB, hRl, hRv, -, hRA⟩ := mem_lvCat.mp hR
  have hR1 : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1)
      (fun e ↦ R e) := hRl.mono (X := ((univ : Finset (Fin (m + 2))), 1)) ⟨subset_rfl, by omega⟩
  have hlow : (N.nS B C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j)
      fun z ↦ N.Φ B C R z := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff (by rintro ⟨-, h⟩; simp only at h; omega)).mpr
      ?_
    simpa only [ALvl.Φ_castAdd] using hN.lawful R
      (hRl.mono (X := ((univ : Finset (Fin (m + 2))), j)) ⟨subset_rfl, by omega⟩) hRv
      (attachAdmits_pred hRA)
  have hcoat (x : Fin (m + 2)) :
      (N.nS B C).rows.IsLawfulBelow (univ.erase x, j + 1) fun z ↦ N.Φ B C R z := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff fun h ↦ ne_univ_erase x
      (univ_subset_iff.mp h.1)).mpr ?_
    simp only [ALvl.Φ_castAdd]
    rw [hN.isLawfulBelow_old_iff (ne_univ_erase x)]
    exact (Rows.isLawfulBelow_congr (w' := fun e ↦ N.σ R (N.attEmb e))
      fun e _ ↦ (hN.literal R hR1 e).symm).mp
        (hRl.mono (X := (univ.erase x, j + 1)) ⟨erase_subset _ _, le_rfl⟩)
  obtain ⟨ho2, hl2, ha2⟩ := Rows.isLawfulBelow_iff_forall.mp hlow
  obtain ⟨hoC, hlC, haC⟩ := Rows.isLawfulBelow_iff_forall.mp (hcoat (Fin.last (m + 1)))
  obtain ⟨hoD, hlD, haD⟩ := Rows.isLawfulBelow_iff_forall.mp (hcoat (Fin.castSucc (Fin.last m)))
  have hcases {e : Fin N.S.card}
      (he : Fin.castAdd C.card e ∈
        (N.nS B C).toCellScheme.below ((univ : Finset (Fin (m + 2))), j + 1)) :
      Fin.castAdd C.card e ∈ (N.nS B C).toCellScheme.below (ProfileTower.coatC, j + 1) ∨
        Fin.castAdd C.card e ∈
          (N.nS B C).toCellScheme.below ((univ : Finset (Fin (m + 2))), j) ∨
        Fin.castAdd C.card e ∈ (N.nS B C).toCellScheme.below (ProfileTower.coatD, j + 1) := by
    have he' : e ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), j + 1) := by
      have := he
      rwa [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd] at this
    simp only [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact hN.mem_below_cover e he'
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (C.equivFin.symm i₀).1 = R :=
    ⟨C.equivFin ⟨R, hR⟩, by simp⟩
  refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · induction z using Fin.addCases with
    | left e =>
      rcases hcases hz with h | h | h
      exacts [hoC _ h, ho2 _ h, hoD _ h]
    | right i =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd, ALvl.Φ_natAdd]
      exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · induction s using Fin.addCases with
    | left e =>
      rcases hcases hs with h | h | h
      exacts [hlC _ h, hl2 _ h, hlD _ h]
    | right i =>
      set κ := agreementHeight (grid (j + 1) B) R (C.equivFin.symm i).1 with hκ
      have hκm : κ ∈ grid (j + 1) B := (agreementHeight_spec (bot_mem_grid _ _) _ _).1
      have hκv : IsSelfVisible (j + 1) κ := isSelfVisible_of_mem_grid hκm
      have hE := mem_lvCat.mp (C.equivFin.symm i).2
      refine ⟨constStepSuppressor (j + 1) κ, id, ⟨antitone_constStepSuppressor _ _,
        isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
        fun t ↦ ?_⟩
      have htk : (N.nS B C).toCellScheme.grade t ≤ j + 1 := t.2.2.trans_eq
        (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd N.S (j + 1) _ i))
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id, ALvl.Φ_natAdd]
      obtain ⟨t, -⟩ := t
      dsimp only
      induction t using Fin.addCases with
      | left e =>
        rw [ALvl.Φ_castAdd, ALvl.Φ_castAdd]
        exact hN.capAgree R (C.equivFin.symm i).1 hR1
          (hE.2.1.mono (X := ((univ : Finset (Fin (m + 2))), 1)) ⟨subset_rfl, by omega⟩) hRB κ
          hκv (isShort_of_mem_grid hκm)
          (agreementHeight_spec (bot_mem_grid _ _) R (C.equivFin.symm i).1).2 e
      | right i' =>
        rw [ALvl.Φ_natAdd, ALvl.Φ_natAdd]
        exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · induction t using Fin.addCases with
    | left e =>
      rcases hcases ht with h | h | h
      exacts [haC s _ h hst hg, ha2 s _ h hst hg, haD s _ h hst hg]
    | right i =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [ALvl.Φ_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
        (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
      exact le_gridPoint_of_mem_codeGrid (hN.Φ_mem_codeGrid C hRB hR1 s)

/-- **The next level of a good level on the catalogue is good**: the scheme facts are those of the
layer appended to a good scheme; the section of a lawful admitted state is the upper decoder (a
witness bounded by `j + 1` sending only `⊥` to `⊥`) of the row labelling of its orbit code, a
state of the catalogue (`ALvl.Good.isLawfulBelow_Φ`); it is literal on the attachment (the upper
decoder reads the code back); it keeps capped agreement at the caps self-visible and short at
`j + 2` (`Label.min_upperDecoderAt_comp_eq_of_codes`, through the capped agreement of the level and
of the agreement heights at the caps short at `j + 1`); and it is readable at the canonical states
(`Label.isReadableAt_upperDecoderAt_of_mem`). -/
theorem next {p₀ : StageType.{u} α n}
    {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀} (hQ : Q.ClassCalibrated hte)
    (hj : j + 1 ≤ m + 2) (hB : 2 * (I.attachment g).card ≤ B) :
    (N.next B (I.lvCat g B hd Q (j + 1))).Good B (lvAdm hd Q) := by
  classical
  set C := I.lvCat g B hd Q (j + 1) with hC
  have hemb := Scheme.isLowerEmbedding_castAdd (S := N.S) (j + 1) C.card
    (fun i ↦ N.Φ B C (C.equivFin.symm i).1) N.not_le
  have hcB : 2 * Fintype.card (Fin (I.attachment g).card) ≤ B := by simpa using hB
  have hcode1 {P : Fin (I.attachment g).card → Label.{u}}
      (hP1 : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1)
        (fun e ↦ P e)) :
      (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1)
        (fun e ↦ orbitCode (j + 1) P e) :=
    hP1.orbitCode fun e ↦ e.2.2.trans (by omega)
  have hcodeB (P : Fin (I.attachment g).card → Label.{u}) (e : Fin (I.attachment g).card) :
      orbitCode (j + 1) P e ∈ codeGrid (j + 1) B := orbitMap_mem_codeGrid hcB _
  refine
    { wf := Scheme.isWellFormed_appendFullCells (M := C.card)
        (r := fun i ↦ N.Φ B C (C.equivFin.symm i).1) (h := N.not_le) hN.wf (by omega) hj
      consistent := ?_
      lowerEmb := hemb.comp hN.lowerEmb
      scope_attEmb := fun e ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (hN.scope_attEmb e)
      comap_rows := ?_
      mem_range := fun z hz ↦ ?_
      lawful := fun P hP hv hA ↦ ?_
      mem := fun P hP hP1 z ↦ ?_
      literal := fun P hP1 e ↦ ?_
      capAgree := fun P P' hP hP' hPB h hh hs hag z ↦ ?_
      readable := fun Q' hQ' hQB hQ1 z ↦ ?_ }
  · -- consistency
    change (N.nS B C).rows.IsConsistent
    intro s
    induction s using Fin.addCases with
    | right i =>
      have hu := Scheme.appendFullCellsScheme_gradedIndex_natAdd N.S (j + 1) C.card i
      have h := hN.isLawfulBelow_Φ (C.equivFin.symm i).2
      change (N.nS B C).rows.IsLawfulBelow ((N.nS B C).toCellScheme.gradedIndex (Fin.natAdd _ i))
        ((N.nS B C).rows.row (Fin.natAdd _ i))
      rw [Scheme.appendFullCells_row_natAdd_eq]
      rw [show (N.nS B C).toCellScheme.gradedIndex (Fin.natAdd _ i) =
        ((univ : Finset (Fin (m + 2))), j + 1) from hu]
      exact h
    | left s =>
      refine (CellScheme.Rows.isLawfulBelow_comap_iff hemb (hemb.image_below_gradedIndex s)).mp ?_
      rw [Scheme.comap_rows_castAdd]
      convert hN.consistent s using 1
      funext t
      exact congrArg (fun R : N.S.toCellScheme.Rows ↦ R.row s t) Scheme.comap_rows_castAdd
  · -- the rows on the attachment
    have h := Rows.comap_comap (N.nS B C).rows hemb hN.lowerEmb
    rw [Scheme.comap_rows_castAdd, hN.comap_rows] at h
    exact h.symm
  · -- the cells of proper scope
    induction z using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
    | left e =>
      have hz' : N.S.toCellScheme.scope e ≠ univ := by
        have := (Scheme.appendFullCellsScheme_scope_castAdd N.S (j + 1) C.card e)
        exact fun h ↦ hz (this.trans h)
      obtain ⟨e', rfl⟩ := hN.mem_range e hz'
      exact ⟨e', rfl⟩
  · -- lawful
    have hQC : orbitCode (j + 1) P ∈ C := mem_lvCat.mpr ⟨hcodeB P, hP.orbitCode fun e ↦ e.2.2,
      fun e ↦ isSelfVisible_one_orbitCode (by omega) (hv e), orbitCode_orbitCode,
      attachAdmits_orbitCode hQ hA⟩
    exact (hN.isLawfulBelow_Φ hQC).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_upperDecoderAt (w := P) (B := B) (K := j + 2) (by omega))
      (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
  · -- mem
    exact upperDecoderAt_mem_codeGrid_of_mem (by omega) hP
      (hN.Φ_mem_codeGrid C (hcodeB P) (hcode1 hP1) z)
  · -- literal
    change upperDecoderAt (j + 1) (j + 2) B P
      (N.Φ B C (orbitCode (j + 1) P) (Fin.castAdd _ (N.attEmb e))) = P e
    rw [ALvl.Φ_castAdd, hN.literal _ (hcode1 hP1)]
    exact upperDecoderAt_orbitCode e
  · -- capped agreement
    refine min_upperDecoderAt_comp_eq_of_codes (k := j + 1) (K := j + 2) (by omega) hh hs
      (fun e ↦ le_gridPoint_of_mem_codeGrid (hPB e)) hag (N.Φ B C)
      (fun Γ hΓ hΓs hcc z ↦ ?_) z
    induction z using Fin.addCases with
    | left e =>
      rw [ALvl.Φ_castAdd, ALvl.Φ_castAdd]
      exact hN.capAgree _ _ (hcode1 hP) (hcode1 hP') (hcodeB P) Γ hΓ hΓs hcc e
    | right i =>
      rw [ALvl.Φ_natAdd, ALvl.Φ_natAdd]
      exact min_agreementHeight_eq_of_isShort hΓ hΓs (fun e ↦ ⟨hcodeB P e, hcodeB P' e⟩) hcc _
  · -- readable
    exact isReadableAt_upperDecoderAt_of_mem hQ' (by omega) hQB (fun e ↦ isReadableAt_apply Q' e)
      (hN.Φ_mem_codeGrid C (hcodeB Q') (hcode1 hQ1) z)

end ALvl.Good

end Seed

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReplicatedLevelGrades
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.ReplicatedLevel

/-!
# The levels of every grade, and their ladder base

Roadmap, Layer 3 ((R3) and (R4), the levels of the replicated carrier re-rendered per grade).

**The levels** (`Seed.lvLevel`): the first level, then the next level on the catalogue of each
grade (`Seed.ALvl.next`, `Seed.lvCat`).  Each is good (`Seed.lvLevel_good`, from
`Seed.lvLevel1_good` and `Seed.ALvl.Good.next`).

**The ladder base is recovered at every level** (`Seed.lvLevel_σ_embed`): at a state lawful below
`(univ, 1)`, with values self-visible at `1` and some value other than `⊥`, the section of every
level reads the cells of the ladder base as the first level does, ranks included: each level
decodes the ladder base of the code of the state as the ladder base of the state
(`Scheme.LadderBaseData.upperDecoderAt_stateExtOf_orbitCode_ofLawfulBelowOne`).

**The bottom-state exception** (`Seed.lvLevel_σ_embed_bot`, `Label.upperDecoderAt_const_bot`): at
the bottom state the levels above the first read the ladder base as `⊥` where the first level does
and as the gap value `ω * B + (j + 3)` elsewhere, so the recovery asks a value other than `⊥`.  The
lift treats the cap `⊥` separately (`Seed.ALvl.Good.hasOwnerCappedLifts_next_bot`).  Recognition
needs no separate treatment: the cell of the bottom state stores `⊥` on the cells of the attachment,
and its controller clauses hold (`Seed.lvLevel_ladderController`).

## References

The growth construction is that of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open scoped Ordinal

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ}

variable (I : Seed.{u} α m) (g : Fin n ↪ Fin m) (H B : ℕ) {d : StageType.{u} α (n + 1)}
  (hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d)
  (Q : GrowthRequests I.left d.toScheme)

/-- **The level at the grade `j + 1`**: the first level, then the next level on the catalogue of
each grade. -/
noncomputable def lvLevel : (j : ℕ) → I.ALvl g H (j + 1)
  | 0 => I.lvLevel1 g H
  | j + 1 => (lvLevel j).next B (I.lvCat g B hd Q (j + 2))

variable {I g H B hd Q}

theorem lvLevel_zero : I.lvLevel g H B hd Q 0 = I.lvLevel1 g H := rfl

theorem lvLevel_succ (j : ℕ) :
    I.lvLevel g H B hd Q (j + 1) = (I.lvLevel g H B hd Q j).next B (I.lvCat g B hd Q (j + 2)) :=
  rfl

/-- **Every level up to the number of points is good.** -/
theorem lvLevel_good (hH : 0 < H) (hcard : (I.attachmentBase g).S.card ≤ H)
    {p₀ : StageType.{u} α n} {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀}
    (hQ : Q.ClassCalibrated hte) (hB : 2 * (I.attachment g).card ≤ B) :
    ∀ j, j + 1 ≤ m + 2 → (I.lvLevel g H B hd Q j).Good B (lvAdm hd Q)
  | 0, _ => lvLevel1_good hH hcard _
  | j + 1, hj => (lvLevel_good hH hcard hQ hB j (by omega)).next hQ hj hB

/-- **The ladder base is recovered at every level**: at a state lawful below `(univ, 1)` with
values self-visible at `1` and some value other than `⊥`, the section of every level reads the
cells of the ladder base as the first level does. -/
theorem lvLevel_σ_embed (hcard : (I.attachmentBase g).S.card ≤ H) :
    ∀ (j : ℕ) (P : Fin (I.attachment g).card → Label.{u}),
      (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun e ↦ P e) →
      (∀ e, IsSelfVisible 1 (P e)) → (∃ e, P e ≠ ⊥) →
      ∀ t, (I.lvLevel g H B hd Q j).σ P ((I.lvLevel g H B hd Q j).embed t) = I.lvBaseSec g H P t
  | 0, _, _, _, _, _ => rfl
  | j + 1, P, hP1, hv, hpos, t => by
    have hC1 : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1)
        (fun e ↦ orbitCode (j + 2) P e) := hP1.orbitCode fun e ↦ e.2.2.trans (by omega)
    have hCv (e : Fin (I.attachment g).card) : IsSelfVisible 1 (orbitCode (j + 2) P e) :=
      isSelfVisible_one_orbitCode (by omega) (hv e)
    have hCpos : ∃ e, orbitCode (j + 2) P e ≠ ⊥ := by
      obtain ⟨e, he⟩ := hpos
      exact ⟨e, fun h ↦ he (orbitCode_eq_bot_iff.mp h)⟩
    change upperDecoderAt (j + 2) (j + 3) B P
      ((I.lvLevel g H B hd Q j).Φ B (I.lvCat g B hd Q (j + 2)) (orbitCode (j + 2) P)
        (Fin.castAdd _ ((I.lvLevel g H B hd Q j).embed t))) = I.lvBaseSec g H P t
    rw [ALvl.Φ_castAdd, lvLevel_σ_embed hcard j _ hC1 hCv hCpos t,
      lvBaseSec_of_isLawfulBelow hcard hC1, lvBaseSec_of_isLawfulBelow hcard hP1]
    exact Scheme.LadderBaseData.upperDecoderAt_stateExtOf_orbitCode_ofLawfulBelowOne hcard
      (by omega) hP1 hC1 hv hpos t

/-- **The upper decoder at the bottom state**: no cell has a positive code, so a label other than
`⊥` is read as the gap value `ω * B + K` (for `k ≤ K`). -/
theorem _root_.VaughtConjecture.Label.upperDecoderAt_const_bot {ι : Type*} [Fintype ι]
    {k K B' : ℕ} (hkK : k ≤ K) {x : Label.{u}} (hx : x ≠ ⊥) :
    upperDecoderAt k K B' (fun _ : ι ↦ ⊥) x = gridPoint K B' := by
  classical
  have hc : orbitCode k (fun _ : ι ↦ (⊥ : Label.{u})) = fun _ ↦ ⊥ :=
    funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl
  have hgap : gapValueAt k K B' (fun _ : ι ↦ ⊥) x = gridPoint K B' := by
    rw [gapValueAt_of_ne_bot hx, hc]
    have he : ({d | visibilityReplace k k x ≤ visibilityReplace k k ((fun _ : ι ↦ ⊥) d)} :
        Finset ι) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, visibilityReplace_bot, le_bot_iff,
        visibilityReplace_eq_bot_iff, Finset.notMem_empty, iff_false]
      exact hx
    rw [he, Finset.inf_empty]
    exact min_eq_left le_top
  have hle : orbitDecoder k (fun _ : ι ↦ ⊥) (gridPoint k 0) x ≤ gridPoint K B' := by
    unfold orbitDecoder
    refine max_le ((min_le_right _ _).trans (gridPoint_le_gridPoint_iff_lex.mpr ?_))
      (Finset.sup_le fun d hd ↦ ?_)
    · rcases Nat.eq_zero_or_pos B' with rfl | hB
      · exact .inr ⟨rfl, hkK⟩
      · exact .inl hB
    · exfalso
      rw [Finset.mem_filter, hc, visibilityReplace_bot, le_bot_iff] at hd
      exact gridPoint_ne_bot k 0 hd.2
  unfold upperDecoderAt
  rw [hgap]
  exact max_eq_right hle

/-- **The bottom-state exception of the ladder recovery**: at the bottom state the ladder base of
the level at the grade `j + 2` is read as `⊥` where the first level reads `⊥`, and as the gap value
`ω * B + (j + 3)` elsewhere, not as the first level reads it.  So `Seed.lvLevel_σ_embed` asks a
value other than `⊥`; the lift treats the cap `⊥` separately
(`Seed.ALvl.Good.hasOwnerCappedLifts_next_bot`).  Recognition needs no separate treatment: the cell
of the bottom state stores `⊥` on the cells of the attachment, so its controller clauses hold
(`Seed.lvLevel_ladderController`). -/
theorem lvLevel_σ_embed_bot : ∀ (j : ℕ) (t : Fin (I.lvBase g H).card),
    (I.lvLevel g H B hd Q (j + 1)).σ (fun _ ↦ ⊥) ((I.lvLevel g H B hd Q (j + 1)).embed t) =
      if I.lvBaseSec g H (fun _ ↦ ⊥) t = ⊥ then ⊥ else gridPoint (j + 3) B
  | j, t => by
    have hc : orbitCode (j + 2) (fun _ : Fin (I.attachment g).card ↦ (⊥ : Label.{u})) =
        fun _ ↦ ⊥ := funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl
    change upperDecoderAt (j + 2) (j + 3) B (fun _ ↦ ⊥)
      ((I.lvLevel g H B hd Q j).Φ B (I.lvCat g B hd Q (j + 2)) (orbitCode (j + 2) fun _ ↦ ⊥)
        (Fin.castAdd _ ((I.lvLevel g H B hd Q j).embed t))) = _
    rw [ALvl.Φ_castAdd, hc]
    have hprev : (I.lvLevel g H B hd Q j).σ (fun _ ↦ ⊥) ((I.lvLevel g H B hd Q j).embed t) = ⊥ ↔
        I.lvBaseSec g H (fun _ ↦ ⊥) t = ⊥ := by
      cases j with
      | zero => exact Iff.rfl
      | succ j =>
        rw [lvLevel_σ_embed_bot j t]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false (gridPoint_ne_bot _ _) h
    split_ifs with h
    · rw [hprev.mpr h, upperDecoderAt_bot]
    · exact upperDecoderAt_const_bot (by omega) fun h' ↦ h (hprev.mp h')

end Seed

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReplicatedLevelControl
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.ReplicatedLevelGrades

/-!
# The controllers of a re-rendered level

Roadmap, Layer 3 ((R3) and (R4), recognition on the rows of the levels re-rendered per grade).

**The controllers** (`Seed.lvLevel_controller`): a cell of full scope at the grade `k + 2` of the
level at the grade `j + 1` is the cell of a state `R` of the catalogue `lvCat (k + 2)`; it reads a
cell `t` of the ladder base as the section of the level at the grade `k + 1` at `R`, below its
grade, and `⊥` above.  On the attachment this is the truncation of `R` at `k + 2`
(`Seed.lvLevel_controller_attach`, the section being literal on the attachment).

**The ladder-controller clauses** (`Seed.lvLevel_ladderController`), at the threshold `N ≥ 2` of
the requests: a cell of full scope at `(univ, N)` stores, on the context and donor cells, a state
admitted on the exact class; its reading of the top rung of a member is at least its reading of the
cap; and every positive value it stores below the cap is the reading of a rung.  These are the
clauses of `GrowthCarrier.IsLadderController` read on the level, with the rungs the ladder points
of the ladder base (`Seed.lvRung`).

**The bottom-state exception.**  For a state with a value other than `⊥` the rungs read the
positive table of the state (`Seed.lvLevel_σ_embed`), and the clauses are those of the ladder
recovery.  For the bottom state the rungs read the gap values (`Seed.lvLevel_σ_embed_bot`), not the
positive table; the clauses still hold there, the stored state being `⊥` (its cap value is `⊥`, and
no positive value is stored).  The table `F` of the controller is the reading of the rungs, so
recognition handles `⊥` without the ladder recovery.

## References

The controllers of the growth step are those of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open scoped Ordinal

/-- The extension of a state with a rank member reads the positive table on the ladder. -/
theorem Scheme.LadderBaseData.stateExtOf_natAdd' {n' : ℕ} {B' : Scheme.LadderBaseData.{u} n'}
    {H' : ℕ} (R : Fin B'.S.card → Label.{u}) (a : Scheme.RankMember B'.S H')
    (j : Fin (Scheme.ladderCard B'.S (Scheme.RankMember B'.S H') H')) :
    B'.stateExtOf R a (Fin.natAdd _ j) =
      posTable R (Scheme.baseIndex H' (Scheme.rankProf B'.S H') a (Fin.natAdd _ j)) :=
  Fin.append_right _ _ j

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H B : ℕ}
  {d : StageType.{u} α (n + 1)}
  {hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d}
  {Q : GrowthRequests I.left d.toScheme}

/-- The cells of the ladder base keep their graded indices in every level. -/
theorem lvLevel_gradedIndex_embed : ∀ (j : ℕ) (t : Fin (I.lvBase g H).card),
    (I.lvLevel g H B hd Q j).S.toCellScheme.gradedIndex ((I.lvLevel g H B hd Q j).embed t) =
      (I.lvBase g H).toCellScheme.gradedIndex t
  | 0, _ => rfl
  | j + 1, t => (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
      (lvLevel_gradedIndex_embed j t)

/-- **The controllers of the levels**: a cell of full scope at the grade `k + 2` of a level is the
cell of a state `R` of the catalogue at `k + 2`, reading a cell of the ladder base as the section
of the level at the grade `k + 1` at `R` below its grade, and `⊥` above. -/
theorem lvLevel_controller : ∀ (j : ℕ) (u : Fin (I.lvLevel g H B hd Q j).S.card) (k : ℕ),
    (I.lvLevel g H B hd Q j).S.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), k + 2) →
    ∃ R ∈ I.lvCat g B hd Q (k + 2), ∀ t : Fin (I.lvBase g H).card,
      (I.lvLevel g H B hd Q j).S.rowAt u ((I.lvLevel g H B hd Q j).embed t) =
        if (I.lvBase g H).toCellScheme.grade t ≤ k + 2 then
          (I.lvLevel g H B hd Q k).σ R ((I.lvLevel g H B hd Q k).embed t) else ⊥
  | 0, u, k, hu => by
    exfalso
    rcases (I.lvLevel g H B hd Q 0).inv u with h | h
    · have := congrArg Prod.snd hu
      change (I.lvLevel g H B hd Q 0).S.toCellScheme.grade u = k + 2 at this
      omega
    · exact h (congrArg Prod.fst hu)
  | j + 1, u, k, hu => by
    classical
    set N := I.lvLevel g H B hd Q j with hN
    set C := I.lvCat g B hd Q (j + 2) with hC
    change Fin (N.S.card + C.card) at u
    induction u using Fin.addCases with
    | left u' =>
      have hu' : N.S.toCellScheme.gradedIndex u' = ((univ : Finset (Fin (m + 2))), k + 2) :=
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).symm.trans hu
      obtain ⟨R, hR, hrow⟩ := lvLevel_controller j u' k hu'
      refine ⟨R, hR, fun t ↦ ?_⟩
      change (N.nS B C).rowAt (Fin.castAdd _ u') (Fin.castAdd _ (N.embed t)) = _
      rw [Scheme.rowAt_appendFullCells_castAdd]
      exact hrow t
    | right i =>
      have hk : k = j := by
        have := congrArg Prod.snd
          ((Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i).symm.trans hu)
        simp only at this
        omega
      subst hk
      refine ⟨(C.equivFin.symm i).1, (C.equivFin.symm i).2, fun t ↦ ?_⟩
      change (N.nS B C).rowAt (Fin.natAdd _ i) (Fin.castAdd _ (N.embed t)) = _
      have hiff : (Fin.castAdd C.card (N.embed t) : Fin (N.S.card + C.card)) ∈
          (N.nS B C).toCellScheme.below
            ((N.nS B C).toCellScheme.gradedIndex (Fin.natAdd _ i)) ↔
          (I.lvBase g H).toCellScheme.grade t ≤ k + 2 := by
        rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_castAdd, lvLevel_gradedIndex_embed]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨subset_univ _, h⟩⟩
      split_ifs with ht
      · rw [Scheme.rowAt_of_mem (hiff.mpr ht), Scheme.appendFullCells_row_natAdd]
        exact ALvl.Φ_castAdd _ _ _
      · exact Scheme.rowAt_of_notMem (mt hiff.mp ht)

/-- The rung `i` of a member: the ladder point of the member at the place `min i (H - 1)`. -/
noncomputable def lvRung (hH : 0 < H) (a : Scheme.RankMember (I.attachmentBase g).S H) (i : ℕ) :
    Fin (I.lvBase g H).card :=
  Fin.natAdd _ (Scheme.ladderEquiv _ _ H (a, Sum.inl ⟨min i (H - 1), by omega⟩))

theorem grade_lvRung (hH : 0 < H) (a : Scheme.RankMember (I.attachmentBase g).S H) (i : ℕ) :
    (I.lvBase g H).toCellScheme.grade (lvRung hH a i) = 1 :=
  Scheme.appendFullCellsScheme_grade_natAdd _ _ _ _

/-- **A controller reads the attachment as the truncation of its state**: for a good level at the
grade `k + 1` and a state `R` lawful below `(univ, 1)`, the reading of a cell of the attachment is
`R` truncated at `k + 2`. -/
theorem lvLevel_controller_attach {k : ℕ} {A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop}
    (hN : (I.lvLevel g H B hd Q k).Good B A) {R : Fin (I.attachment g).card → Label.{u}}
    (hR1 : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) fun e ↦ R e)
    (c : Fin (I.attachment g).card) :
    (if (I.lvBase g H).toCellScheme.grade (Fin.castAdd _ c) ≤ k + 2 then
      (I.lvLevel g H B hd Q k).σ R ((I.lvLevel g H B hd Q k).embed (Fin.castAdd _ c)) else ⊥) =
      I.attachHatAt g (k + 2) R c := by
  unfold attachHatAt
  have hg : (I.lvBase g H).toCellScheme.grade (Fin.castAdd _ c) =
      (I.attachment g).toCellScheme.grade c :=
    Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _
  rw [hg]
  split_ifs
  · exact hN.literal R hR1 c
  · rfl

/-- **The ladder-controller clauses on a level**, at the threshold `N ≥ 2` of the requests: a
cell of full scope at `(univ, N)` stores on the context and donor cells a state admitted on the
exact class; for some member `a` and the table `F` of its readings of the rungs, its reading of
the top rung is at least its reading of the cap, and every positive value it stores below the cap
is the reading of a rung.  The bottom state is covered: it stores `⊥` (cap value `⊥`, no positive
value), while its rungs read the gap values (`Seed.lvLevel_σ_embed_bot`). -/
theorem lvLevel_ladderController (hH : 0 < H) (hcard : (I.attachmentBase g).S.card ≤ H)
    {p₀ : StageType.{u} α n} {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀}
    (hQ : Q.ClassCalibrated hte) (hB : 2 * (I.attachment g).card ≤ B) (hN2 : 2 ≤ Q.threshold)
    {j : ℕ} (u : Fin (I.lvLevel g H B hd Q j).S.card)
    (hu : (I.lvLevel g H B hd Q j).S.toCellScheme.gradedIndex u =
      ((univ : Finset (Fin (m + 2))), Q.threshold)) :
    ∃ (a : Scheme.RankMember (I.attachmentBase g).S H) (F : ℕ → Label.{u}),
      Q.AdmitsOnClass
          (fun x ↦ (I.lvLevel g H B hd Q j).S.rowAt u
            ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g x)))
          (fun y ↦ (I.lvLevel g H B hd Q j).S.rowAt u
            ((I.lvLevel g H B hd Q j).attEmb (I.attachDonCell g hd y))) ∧
        (I.lvLevel g H B hd Q j).S.rowAt u
            ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g Q.cap)) ≤
          (I.lvLevel g H B hd Q j).S.rowAt u
            ((I.lvLevel g H B hd Q j).embed (lvRung hH a (H - 1))) ∧
        (∀ i < H, (I.lvLevel g H B hd Q j).S.rowAt u
            ((I.lvLevel g H B hd Q j).embed (lvRung hH a i)) = F (i + 1)) ∧
        ∀ x ∈ I.left.toCellScheme.below (I.left.toCellScheme.gradedIndex Q.cap),
          (I.lvLevel g H B hd Q j).S.rowAt u
              ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g x)) ≠ ⊥ →
            ∃ i < H, (I.lvLevel g H B hd Q j).S.rowAt u
              ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g x)) = F (i + 1) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Q.threshold = k + 2 := ⟨Q.threshold - 2, by omega⟩
  have hkm : k + 2 ≤ m + 1 := by
    have h1 := I.left.isWellFormed.isWellFormed.grade_le_card Q.cap
    have h2 : #(I.left.toCellScheme.scope Q.cap) ≤ m + 1 :=
      (card_le_univ _).trans (by simp)
    have h3 : Q.threshold ≤ m + 1 := h1.trans h2
    omega
  rw [hk] at hu
  obtain ⟨R, hR, hrow⟩ := lvLevel_controller j u k hu
  obtain ⟨-, hRl, hRv, -, hRA⟩ := mem_lvCat.mp hR
  have hR1 : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1)
      fun e ↦ R e := hRl.mono (X := ((univ : Finset (Fin (m + 2))), 1)) ⟨subset_rfl, by omega⟩
  have hgood := lvLevel_good (B := B) (hd := hd) hH hcard hQ hB k (by omega)
  have hatt (c : Fin (I.attachment g).card) :
      (I.lvLevel g H B hd Q j).S.rowAt u ((I.lvLevel g H B hd Q j).attEmb c) =
        I.attachHatAt g (k + 2) R c :=
    (hrow (Fin.castAdd _ c)).trans (lvLevel_controller_attach hgood hR1 c)
  set a := Scheme.RankMember.ofLawfulBelowOne (I.attachmentBase g).wf hcard hR1 with ha
  set F : ℕ → Label.{u} := fun i ↦ (I.lvLevel g H B hd Q j).S.rowAt u
    ((I.lvLevel g H B hd Q j).embed (lvRung hH a (i - 1))) with hF
  -- the rungs read the positive table of a positive state
  have hrung (hpos : ∃ e, R e ≠ ⊥) (i : ℕ) (hi : i < H) :
      (I.lvLevel g H B hd Q j).S.rowAt u ((I.lvLevel g H B hd Q j).embed (lvRung hH a i)) =
        posTable R (i + 1) := by
    rw [hrow, grade_lvRung, ite_eq_left (by omega),
      lvLevel_σ_embed hcard k R hR1 hRv hpos, lvBaseSec_of_isLawfulBelow hcard hR1, ← ha]
    have h := Scheme.baseIndex_self (Scheme.rankProf_le _ H)
      ((a, Sum.inl ⟨min i (H - 1), by omega⟩) :
        Scheme.LadderPt (I.attachmentBase g).S (Scheme.RankMember (I.attachmentBase g).S H) H)
    simp only [Scheme.ladderCeil, Sum.elim_inl] at h
    refine (Scheme.LadderBaseData.stateExtOf_natAdd' (B' := I.attachmentBase g) R a _).trans ?_
    rw [h]
    congr 1
    omega
  have hrk (e : Fin (I.attachment g).card) : rankVector R e ≤ H :=
    (rankVector_le e).trans (le_of_eq_of_le (Fintype.card_fin _) hcard)
  refine ⟨a, F, ?_, ?_, fun i hi ↦ ?_, fun x _ hx ↦ ?_⟩
  · -- the stored state is admitted
    have hadm := hRA (by omega)
    have e1 : (fun x ↦ (I.lvLevel g H B hd Q j).S.rowAt u
        ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g x))) =
        fun x ↦ I.attachHatAt g Q.threshold R (I.attachCtxCell g x) :=
      funext fun x ↦ by rw [hatt, hk]
    have e2 : (fun y ↦ (I.lvLevel g H B hd Q j).S.rowAt u
        ((I.lvLevel g H B hd Q j).attEmb (I.attachDonCell g hd y))) =
        fun y ↦ I.attachHatAt g Q.threshold R (I.attachDonCell g hd y) :=
      funext fun y ↦ by rw [hatt, hk]
    rw [e1, e2]
    exact hadm
  · -- the top rung
    rw [hatt]
    by_cases hpos : ∃ e, R e ≠ ⊥
    · rw [hrung hpos (H - 1) (by omega), show H - 1 + 1 = H by omega]
      unfold attachHatAt
      split_ifs
      · exact le_posTable hRv (hrk _)
      · exact bot_le
    · push Not at hpos
      unfold attachHatAt
      split_ifs
      · rw [hpos]; exact bot_le
      · exact bot_le
  · simp only [hF, Nat.add_sub_cancel]
  · -- a positive stored value is the reading of a rung
    rw [hatt] at hx ⊢
    have hRx : R (I.attachCtxCell g x) ≠ ⊥ := by
      intro h0
      apply hx
      unfold attachHatAt
      split_ifs
      exacts [h0, rfl]
    have hpos : ∃ e, R e ≠ ⊥ := ⟨_, hRx⟩
    have h0 : rankVector R (I.attachCtxCell g x) ≠ 0 :=
      fun h ↦ hRx ((rankVector_eq_zero_iff _).mp h)
    refine ⟨rankVector R (I.attachCtxCell g x) - 1, by have := hrk (I.attachCtxCell g x); omega,
      ?_⟩
    have hF1 : F (rankVector R (I.attachCtxCell g x) - 1 + 1) =
        posTable R (rankVector R (I.attachCtxCell g x)) := by
      simp only [hF, Nat.add_sub_cancel]
      rw [hrung hpos _ (by have := hrk (I.attachCtxCell g x); omega)]
      congr 1
      omega
    rw [hF1, posTable_rankVector hRv]
    unfold attachHatAt at hx ⊢
    by_cases hc : (I.attachment g).toCellScheme.grade (I.attachCtxCell g x) ≤ k + 2
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc] at hx
      exact absurd rfl hx

end Seed

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ReplicatedLevelMirror
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.ReplicatedLevelGrades

/-!
# The copies of a re-rendered level

Roadmap, Layer 3 ((R3) and (R4), the levels of the replicated carrier re-rendered per grade).

**Lifts into a full face pass to the mirroring** (`Scheme.cappedLift_mirror_of`): for any scheme
`T`, a family `𝒰` of faces other than the ground set no member of which lies inside the scope of
a cell of proper scope, and a pair `X` whose face contains no member of `𝒰`, a capped lift of `T`
from `X` into a pair of full scope is a capped lift of its mirroring (`Scheme.mirror`: the cells of
`T` followed by their copies at the faces of `𝒰`, every cell reading the row of its original).
The ambient read on `T` is lawful (`Scheme.isLawfulBelow_castAdd_mirror`); the lift of `T` read
through the originals is lawful (the mirroring is saturated), reads the prescription (below `X`
every cell is a cell of `T`), and keeps the observation of the ambient (a copy carries the label
of its original).

**The replicated level** (`Seed.ALvl.Good.rep`): a good level mirrored at the mixed faces of the
seed.  It is well formed when the level has the faces of the amalgam, which every level has
(`Seed.faces_lvLevel`), and consistent (`Seed.ALvl.Good.isConsistent_rep`).  Its section
(`Seed.ALvl.Good.repσ`, a copy carrying the section of its original) is lawful below `(univ, j)` at
the lawful admitted states, takes values in the code grid at `j + 1`, is readable at a canonical
state, and keeps capped agreement, the copied cells included.  It lifts from the context coatom
wherever the level does (`Seed.ALvl.Good.cappedLift_rep`).

**At the apex input** (`ApexInstance.lvRep_cappedLift_three`), for the requests with the cap at
the apex (threshold `3`, the top grade), the replicated level at every grade `j + 1 ≤ 3` is well
formed, consistent, and lifts capped from the context coatom into `(univ, j + 1)`.

## References

Bountifulness is [Kni26, Definition 2.5.14]; the growth construction is that of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType

namespace Scheme

variable {n : ℕ} {T : Scheme.{u} n} {𝒰 : Finset (Finset (Fin n))}
  {hmix : ∀ c, T.toCellScheme.scope c ≠ univ → ∀ U ∈ 𝒰, ¬ U ⊆ T.toCellScheme.scope c}

/-- **Sections of `T` from sections of its mirroring**: a labelling of the mirroring lawful below a
pair, read on the cells of `T`, is lawful below that pair (a copy has a scope in `𝒰`, neither the
ground set nor inside the scope of a cell of proper scope). -/
theorem isLawfulBelow_castAdd_mirror (h𝒰 : ∀ U ∈ 𝒰, U ≠ univ) {Y : Finset (Fin n) × ℕ}
    {w : Fin (T.card + T.copyCount 𝒰) → Label.{u}}
    (hw : (mirror hmix).rows.IsLawfulBelow Y fun d ↦ w d) :
    T.rows.IsLawfulBelow Y fun x ↦ w (Fin.castAdd _ x) := by
  obtain ⟨ho, hl, ha⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hw
  have hmem (x : Fin T.card) (Z : Finset (Fin n) × ℕ) :
      (Fin.castAdd _ x : Fin (T.card + T.copyCount 𝒰)) ∈ (mirror hmix).toCellScheme.below Z ↔
        x ∈ T.toCellScheme.below Z := by
    rw [CellScheme.mem_below, CellScheme.mem_below, gradedIndex_mirror_castAdd (hmix := hmix)]
  have hgr (x : Fin T.card) :
      (mirror hmix).toCellScheme.grade (Fin.castAdd _ x) = T.toCellScheme.grade x :=
    congrArg Prod.snd (gradedIndex_mirror_castAdd (hmix := hmix) x)
  have hsc (x : Fin T.card) :
      (mirror hmix).toCellScheme.scope (Fin.castAdd _ x) = T.toCellScheme.scope x :=
    congrArg Prod.fst (gradedIndex_mirror_castAdd (hmix := hmix) x)
  refine (CellScheme.Rows.isLawfulBelow_iff_forall
    (w := fun x ↦ w (Fin.castAdd _ x))).mpr ⟨fun d hd ↦ ?_, fun s hs ↦ ?_,
    fun s t ht hst hg ↦ ?_⟩
  · rw [← hgr]
    exact ho _ ((hmem d Y).mpr hd)
  · have hφ (d : T.toCellScheme.below (T.toCellScheme.gradedIndex s)) :
        (Fin.castAdd _ d.1 : Fin (T.card + T.copyCount 𝒰)) ∈
          (mirror hmix).toCellScheme.below
            ((mirror hmix).toCellScheme.gradedIndex (Fin.castAdd _ s)) := by
      rw [gradedIndex_mirror_castAdd (hmix := hmix)]
      exact (hmem _ _).mpr d.2
    have h := (hl _ ((hmem s Y).mpr hs)).reindex
      fun d : T.toCellScheme.below (T.toCellScheme.gradedIndex s) ↦
        (⟨Fin.castAdd _ d.1, hφ d⟩ : (mirror hmix).toCellScheme.below
          ((mirror hmix).toCellScheme.gradedIndex (Fin.castAdd _ s)))
    convert h using 1
    · funext d
      exact (hgr d.1).symm
    · funext d
      change T.rows.row s d = (mirror hmix).rows.row (Fin.castAdd _ s) ⟨Fin.castAdd _ d.1, hφ d⟩
      rw [← Scheme.rowAt_of_mem d.2, ← Scheme.rowAt_of_mem (hφ d), Scheme.rowAt_mirror_castAdd]
    · rfl
  · obtain ⟨u', hu', hle⟩ := ha (Fin.castAdd _ s) (Fin.castAdd _ t) ((hmem t Y).mpr ht)
      (by rw [hsc, hsc]; exact hst) (by rw [hgr, hgr]; exact hg)
    induction u' using Fin.addCases with
    | left x =>
      refine ⟨x, ?_, hle⟩
      rw [← gradedIndex_mirror_castAdd (hmix := hmix), hu',
        gradedIndex_mirror_castAdd (hmix := hmix)]
    | right j =>
      exfalso
      have hj : (mirror hmix).toCellScheme.scope (Fin.natAdd _ j) = T.toCellScheme.scope t :=
        (congrArg Prod.fst hu').trans (hsc t)
      have hm : (mirror hmix).toCellScheme.scope (Fin.natAdd _ j) ∈ 𝒰 := by
        rw [scope_mirror_natAdd]; exact ((T.copyEquiv 𝒰).symm j).2.1
      by_cases htu : T.toCellScheme.scope t = univ
      · exact h𝒰 _ hm (hj.trans htu)
      · exact hmix t htu _ hm (le_of_eq hj)

/-- **Lifts into a full face pass to the mirroring**, from a pair whose face contains no member of
`𝒰`. -/
theorem cappedLift_mirror_of (h𝒰 : ∀ U ∈ 𝒰, U ≠ univ) {X Y : Finset (Fin n) × ℕ} (h : X ≤ Y)
    (hY : Y.1 = univ) (hX : ∀ U ∈ 𝒰, ¬ U ⊆ X.1) (hT : T.rows.CappedLift h) :
    (mirror hmix).rows.CappedLift h := by
  refine CellScheme.Rows.cappedLift_of_forall_full h fun c hc w v hw hv hwv ↦ ?_
  obtain ⟨q, hq, hqc, hqw⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists h).mp hT c hc
    (fun x ↦ w (Fin.castAdd _ x.1)) (fun x ↦ v (Fin.castAdd _ x.1))
    (isLawfulBelow_castAdd_mirror h𝒰 hw) (isLawfulBelow_castAdd_mirror h𝒰 hv) fun d ↦
      hwv _ (by rw [CellScheme.mem_below, gradedIndex_mirror_castAdd (hmix := hmix)]; exact d.2)
  set r : Fin T.card → Label.{u} := CellScheme.Rows.extendBot Y q with hr
  have hrl : T.rows.IsLawfulBelow Y fun x ↦ r x :=
    CellScheme.Rows.isLawfulBelow_extendBot.mpr hq
  have horig (t : Fin (T.card + T.copyCount 𝒰)) (ht : t ∈ (mirror hmix).toCellScheme.below Y) :
      T.mirrorOrig 𝒰 t ∈ T.toCellScheme.below Y :=
    ⟨hY ▸ subset_univ _, ht.2⟩
  refine ⟨fun t ↦ r (T.mirrorOrig 𝒰 t),
    (mirrorData hmix).isLawfulBelow_comp hrl horig (saturated_mirrorData _ Y),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · -- the observation of the ambient
    have hcY : (Fin.castAdd _ (T.mirrorOrig 𝒰 t) : Fin (T.card + T.copyCount 𝒰)) ∈
        (mirror hmix).toCellScheme.below Y := by
      rw [CellScheme.mem_below, gradedIndex_mirror_castAdd (hmix := hmix)]; exact horig t ht
    have hvt : v t = v (Fin.castAdd _ (T.mirrorOrig 𝒰 t)) :=
      eq_of_mirrorOrig_eq hv (mirrorOrig_castAdd _ _ _).symm
        (((mirrorData hmix).scope_subset t).trans
          (le_of_eq (congrArg Prod.fst (gradedIndex_mirror_castAdd (hmix := hmix) _)).symm)) hcY
    beta_reduce
    rw [hvt, hr, CellScheme.Rows.extendBot_of_mem q (horig t ht)]
    exact hqc ⟨_, horig t ht⟩
  · -- the prescription below `X`
    induction t using Fin.addCases with
    | right j =>
      exfalso
      have hm : (mirror hmix).toCellScheme.scope (Fin.natAdd _ j) ∈ 𝒰 := by
        rw [scope_mirror_natAdd]; exact ((T.copyEquiv 𝒰).symm j).2.1
      exact hX _ hm ht.1
    | left x =>
      have hx : x ∈ T.toCellScheme.below X := by
        rw [CellScheme.mem_below, ← gradedIndex_mirror_castAdd (hmix := hmix)]
        exact ht
      beta_reduce
      rw [mirrorOrig_castAdd, hr, CellScheme.Rows.extendBot_of_mem q (CellScheme.below_mono _ h hx)]
      exact hqw ⟨_, hx⟩

end Scheme

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H B j : ℕ}
  {A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop} {N : I.ALvl g H j}

/-- A mixed face is a proper face whose points are neither all context points nor all donor
points. -/
theorem ne_univ_of_mem_mixedFaces {U : Finset (Fin (m + 2))} (hU : U ∈ I.mixedFaces g) :
    U ≠ univ :=
  ((I.mem_mixedFaces g).mp hU).2.1

/-- No mixed face lies inside the context coatom. -/
theorem not_subset_ctxCoatom_of_mem_mixedFaces {U : Finset (Fin (m + 2))}
    (hU : U ∈ I.mixedFaces g) : ¬ U ⊆ univ.erase (Fin.last (m + 1)) := by
  rw [← Coatom.univ_map_left]
  exact ((I.mem_mixedFaces g).mp hU).2.2.1

namespace ALvl.Good

/-- **No mixed face lies inside the scope of a cell of proper scope** of a good level: such a cell
is a cell of the attachment, whose scope lies in the context face or the donor face. -/
theorem not_subset_scope (hN : N.Good B A) (z : Fin N.S.card)
    (hz : N.S.toCellScheme.scope z ≠ univ) (U : Finset (Fin (m + 2)))
    (hU : U ∈ I.mixedFaces g) : ¬ U ⊆ N.S.toCellScheme.scope z := by
  obtain ⟨d, rfl⟩ := hN.mem_range z hz
  rw [hN.scope_attEmb]
  obtain ⟨-, -, hc, hdn⟩ := (I.mem_mixedFaces g).mp hU
  intro hUd
  rcases I.scope_attachment g d with h | h
  · exact hc (hUd.trans h)
  · exact hdn (hUd.trans h)

/-- **The replicated level**: a good level with a copy of each cell of full scope at each mixed
face of size at least its grade, every copy reading the row of its original. -/
noncomputable abbrev rep (hN : N.Good B A) : Scheme.{u} (m + 2) :=
  Scheme.mirror hN.not_subset_scope

/-- **The replicated level is consistent.** -/
theorem isConsistent_rep (hN : N.Good B A) : hN.rep.rows.IsConsistent :=
  Scheme.isConsistent_mirror hN.consistent

/-- **The replicated level is well formed** when the level has the faces of the amalgam. -/
theorem isWellFormed_rep (hN : N.Good B A)
    (hf : N.S.toCellScheme.faces = I.amalgam.toCellScheme.faces) : hN.rep.IsWellFormed :=
  Scheme.isWellFormed_mirror hN.wf fun _ hU ↦ hf ▸ ((I.mem_mixedFaces g).mp hU).1

/-- **The section of the replicated level**: a copy carries the section of its original. -/
noncomputable def repσ (_hN : N.Good B A) (P : Fin (I.attachment g).card → Label.{u})
    (t : Fin (N.S.card + N.S.copyCount (I.mixedFaces g))) : Label.{u} :=
  N.σ P (N.S.mirrorOrig (I.mixedFaces g) t)

/-- **The section of the replicated level is lawful below `(univ, j)`** at the lawful admitted
states with values self-visible at `1`, the copied cells included. -/
theorem isLawfulBelow_repσ (hN : N.Good B A) {P : Fin (I.attachment g).card → Label.{u}}
    (hP : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j) (fun d ↦ P d))
    (hv : ∀ e, IsSelfVisible 1 (P e)) (hA : A j P) :
    hN.rep.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), j) fun t ↦ hN.repσ P t :=
  (Scheme.mirrorData hN.not_subset_scope).isLawfulBelow_comp (hN.lawful P hP hv hA)
    (fun _ ht ↦ ⟨subset_univ _, ht.2⟩) (Scheme.saturated_mirrorData _ _)

/-- **The copied cells are short and readable**: the section of the replicated level takes values
in the code grid at `j + 1`, and at a canonical state in that grid it is readable at `j + 1`. -/
theorem repσ_mem_codeGrid (hN : N.Good B A) {P : Fin (I.attachment g).card → Label.{u}}
    (hP : ∀ d, P d ∈ codeGrid (j + 1) B)
    (hP1 : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ P d))
    (t : Fin (N.S.card + N.S.copyCount (I.mixedFaces g))) :
    hN.repσ P t ∈ codeGrid (j + 1) B :=
  hN.mem P hP hP1 _

theorem isReadableAt_repσ (hN : N.Good B A) {Q : Fin (I.attachment g).card → Label.{u}}
    (hQ : orbitCode (j + 1) Q = Q) (hQB : ∀ d, Q d ∈ codeGrid (j + 1) B)
    (hQ1 : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ Q d))
    (t : Fin (N.S.card + N.S.copyCount (I.mixedFaces g))) :
    IsReadableAt (j + 1) Q (hN.repσ Q t) :=
  hN.readable Q hQ hQB hQ1 _

/-- **The section of the replicated level keeps capped agreement**, the copied cells included. -/
theorem min_repσ_eq (hN : N.Good B A) {P P' : Fin (I.attachment g).card → Label.{u}}
    (hP : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ P d))
    (hP' : (I.attachment g).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), 1) (fun d ↦ P' d))
    (hPB : ∀ d, P d ∈ codeGrid (j + 1) B) {h : Label.{u}} (hh : IsSelfVisible (j + 1) h)
    (hs : IsShort (j + 1) h) (hag : ∀ d, min (P d) h = min (P' d) h)
    (t : Fin (N.S.card + N.S.copyCount (I.mixedFaces g))) :
    min (hN.repσ P t) h = min (hN.repσ P' t) h :=
  hN.capAgree P P' hP hP' hPB h hh hs hag _

/-- **The replicated level lifts from the context coatom** into a pair of full scope wherever the
level does: the copies have mixed scope, never inside the context coatom. -/
theorem cappedLift_rep (hN : N.Good B A) {X Y : Finset (Fin (m + 2)) × ℕ} (h : X ≤ Y)
    (hY : Y.1 = univ) (hX : X.1 ⊆ univ.erase (Fin.last (m + 1)))
    (hT : N.S.rows.CappedLift h) : hN.rep.rows.CappedLift h :=
  Scheme.cappedLift_mirror_of (fun _ hU ↦ ne_univ_of_mem_mixedFaces hU) h hY
    (fun _ hU hsub ↦ not_subset_ctxCoatom_of_mem_mixedFaces hU (hsub.trans hX)) hT

end ALvl.Good

variable {d : StageType.{u} α (n + 1)}
  {hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d}
  {Q : GrowthRequests I.left d.toScheme}

/-- **Every level has the faces of the amalgam.** -/
theorem faces_lvLevel : ∀ j,
    (I.lvLevel g H B hd Q j).S.toCellScheme.faces = I.amalgam.toCellScheme.faces
  | 0 => rfl
  | j + 1 => faces_lvLevel j

end Seed

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.ApexCompletionReading
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.ReplicatedLevelControl
-- import VaughtConjecture.MainTheorem.ReplicatedLevelMirror

/-!
# Reading a level after adding the apex

Roadmap, Layer 3 ((R3) and (R4), recognition on the completion of the levels re-rendered per
grade).

Recognition on a level (`Seed.lvLevel_ladderController`) is a statement about rows of the level;
the carrier is a completion of a scheme carrying the level, with the apex added
(`StageType.addApex`).  This file checks that the completion step is a verbatim transport of
that recognition data, for **every** completion by the apex of **every** stage type carrying a
level in the following sense (the shape of a level): a map `κ` from the cells of the level into
the cells of the stage type keeping rows and graded indices, whose range contains every cell of
full scope.  The replicated level (`Seed.ALvl.Good.rep`, copies at the mixed faces) has this shape
along `Fin.castAdd`, at every grade and for every admission predicate
(`Seed.ALvl.Good.rep_rowAt_castAdd`, `Seed.ALvl.Good.rep_gradedIndex_castAdd`,
`Seed.ALvl.Good.rep_mem_range_castAdd_of_scope_univ`).

* **Old rows survive** (`StageType.rowAt_addApex_castSucc`, `Seed.rowAt_addApex_of_levelShape`):
  after adding the apex, an old cell reads an old cell as before; through `κ`, a cell of the level
  reads every cell of the level (rungs `Seed.lvRung` and cells of the attachment included) as in
  the level.
* **The apex is never at the activation grade** (`StageType.GrowthRequests.threshold_le`,
  `StageType.gradedIndex_addApex_last_ne_threshold`): the threshold of requests on a context on
  `J` points is at most `J` (the cap is a cell of the context, its grade at most the size of its
  scope), while the apex of a completion on `J + 1` points has the full grade `J + 1`.
* **Every cell at the activation grade is old** (`StageType.exists_castSucc_of_gradedIndex_addApex`,
  `Seed.exists_level_of_gradedIndex_addApex`): a cell of the completion at `(univ, threshold)` is
  `κ u'` for a cell `u'` of full scope of the level at the threshold.  So no new controller
  appears, and the copies are never controllers.
* **The controller clauses survive** (`Seed.addApex_ladderController_of_levelShape`): every cell
  of the completion at the threshold `≥ 2` satisfies the four clauses of
  `Seed.lvLevel_ladderController`, read through `κ`, at every level `j`.  The bottom state is
  covered as in the level: it stores `⊥`.
* **The labels survive** (`StageType.label_addApex_castSucc_of_reduce`,
  `Seed.label_addApex_attEmb_of_levelShape`): for a labelling reduced to the stage from a lawful
  labelling extending the labels of the attachment, the completion carries at the cell of a cell
  of the attachment its actual label, `⊤` included; at a cell of the context, the label of the
  context.

The completion of the replicated top level used by the carrier (`Seed.lvRepCompletion`, in
`VaughtConjecture.MainTheorem.LevelCarrier`) is an instance
(`Seed.lvRepCompletion_ladderController`), and so are the three test inputs of
`VaughtConjecture.MainTheorem.LevelCompletionInstances`.

## References

The completion of [Kni26, Definition 4.3.14]; the controllers of the growth step are those of
[Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType

/-! ### Adding the apex keeps the old cells -/

namespace StageType

variable {α : Ordinal.{u}} {k : ℕ} {t : StageType.{u} α k} (ht : t.IsLegalBelowFullGrade)
  (hn : 0 < k)

/-- **After adding the apex, an old cell reads an old cell as before.** -/
theorem rowAt_addApex_castSucc (z x : Fin t.card) :
    (t.addApex ht hn).toScheme.rowAt z.castSucc x.castSucc = t.toScheme.rowAt z x :=
  Scheme.rowAt_appendFullCell_castSucc (h := ht.not_le) z x

/-- After adding the apex, an old cell keeps its graded index. -/
theorem gradedIndex_addApex_castSucc (z : Fin t.card) :
    (t.addApex ht hn).toCellScheme.gradedIndex z.castSucc = t.toCellScheme.gradedIndex z :=
  Scheme.appendFullCellScheme_gradedIndex_castSucc _ _ z

/-- The apex has full scope and the full grade. -/
theorem gradedIndex_addApex_last :
    (t.addApex ht hn).toCellScheme.gradedIndex (Fin.last _) = ((univ : Finset (Fin k)), k) :=
  Scheme.appendFullCellScheme_gradedIndex_last _ _

/-- **A cell of the completion below the full grade is old**, with its graded index. -/
theorem exists_castSucc_of_gradedIndex_addApex {X : Finset (Fin k)} {i : ℕ} (hi : i < k)
    (z : Fin (t.addApex ht hn).card)
    (hz : (t.addApex ht hn).toCellScheme.gradedIndex z = (X, i)) :
    ∃ z' : Fin t.card, z = z'.castSucc ∧ t.toCellScheme.gradedIndex z' = (X, i) := by
  -- a cell of the completion is an old cell or the apex
  change Fin (t.card + 1) at z
  induction z using Fin.lastCases with
  | last =>
    exfalso
    have h := congrArg Prod.snd (hz.symm.trans (gradedIndex_addApex_last ht hn))
    simp only at h
    omega
  | cast z => exact ⟨z, rfl, (gradedIndex_addApex_castSucc ht hn z).symm.trans hz⟩

/-- **The threshold of requests on a context on `J` points is at most `J`**: the cap is a cell of
the context, and the grade of a cell is at most the size of its scope. -/
theorem GrowthRequests.threshold_le {J n' : ℕ} {t' : StageType.{u} α J}
    {D : Scheme.{u} (n' + 1)} (Q : GrowthRequests t' D) : Q.threshold ≤ J :=
  (t'.isWellFormed.isWellFormed.grade_le_card Q.cap).trans
    ((card_le_univ _).trans (by simp))

/-- **The apex is never at the activation grade**: for requests on a context on `J` points, the
apex of a completion on `J + 1` points has the full grade `J + 1`, above the threshold. -/
theorem gradedIndex_addApex_last_ne_threshold {J n' : ℕ} {t' : StageType.{u} α J}
    {D : Scheme.{u} (n' + 1)} (Q : GrowthRequests t' D) {t : StageType.{u} α (J + 1)}
    (ht : t.IsLegalBelowFullGrade) (hn : 0 < J + 1) :
    (t.addApex ht hn).toCellScheme.gradedIndex (Fin.last _) ≠
      ((univ : Finset (Fin (J + 1))), Q.threshold) := fun h ↦ by
  have h1 := congrArg Prod.snd ((gradedIndex_addApex_last ht hn).symm.trans h)
  have h2 := Q.threshold_le
  simp only at h1
  omega

/-- **Every cell of the completion at the activation grade is old**: for requests on a context on
`J` points, a cell of a completion on `J + 1` points at `(univ, threshold)` is an old cell at
`(univ, threshold)`. -/
theorem exists_castSucc_of_gradedIndex_threshold {J n' : ℕ} {t' : StageType.{u} α J}
    {D : Scheme.{u} (n' + 1)} (Q : GrowthRequests t' D) {t : StageType.{u} α (J + 1)}
    (ht : t.IsLegalBelowFullGrade) (hn : 0 < J + 1) (z : Fin (t.addApex ht hn).card)
    (hz : (t.addApex ht hn).toCellScheme.gradedIndex z =
      ((univ : Finset (Fin (J + 1))), Q.threshold)) :
    ∃ z' : Fin t.card, z = z'.castSucc ∧
      t.toCellScheme.gradedIndex z' = ((univ : Finset (Fin (J + 1))), Q.threshold) :=
  exists_castSucc_of_gradedIndex_addApex ht hn (by have := Q.threshold_le; omega) z hz

/-- **The completion keeps the labels of a labelling reduced to the stage** where they already lie
at the stage: if the label of an old cell is the reduction of a label at the stage, the completion
carries that label there. -/
theorem label_addApex_castSucc_of_reduce {z : Fin t.card} {y : Label.{u}}
    (hz : t.label z = Label.reduce α y) (hy : Label.AtStage α y) :
    (t.addApex ht hn).label z.castSucc = y :=
  (addApex_label_castSucc ht hn z).trans (hz.trans hy.reduce_eq)

end StageType

/-! ### The shape of a level -/

namespace Seed

variable {α : Ordinal.{u}} {m n : ℕ} {I : Seed.{u} α m} {g : Fin n ↪ Fin m} {H B : ℕ}

namespace ALvl.Good

variable {j : ℕ} {N : I.ALvl g H j} {A : ℕ → (Fin (I.attachment g).card → Label.{u}) → Prop}
  (hN : N.Good B A)

/-- The replicated level reads the cells of the level as the level does. -/
theorem rep_rowAt_castAdd (u x : Fin N.S.card) :
    hN.rep.rowAt (Fin.castAdd _ u) (Fin.castAdd _ x) = N.S.rowAt u x :=
  Scheme.rowAt_mirror_castAdd _ _

/-- The cells of the level keep their graded indices in the replicated level. -/
theorem rep_gradedIndex_castAdd (u : Fin N.S.card) :
    hN.rep.toCellScheme.gradedIndex (Fin.castAdd _ u) = N.S.toCellScheme.gradedIndex u :=
  Scheme.gradedIndex_mirror_castAdd (hmix := hN.not_subset_scope) u

/-- **A cell of full scope of the replicated level is a cell of the level**, at every grade and for
every admission predicate: the copies have mixed scope. -/
theorem rep_mem_range_castAdd_of_scope_univ (z : Fin hN.rep.card)
    (hz : hN.rep.toCellScheme.scope z = univ) :
    z ∈ Set.range (Fin.castAdd (N.S.copyCount (I.mixedFaces g)) : Fin N.S.card → _) := by
  -- a cell of the replicated level is a cell of the level or a copy
  change Fin (N.S.card + N.S.copyCount (I.mixedFaces g)) at z
  induction z using Fin.addCases with
  | right i =>
    exfalso
    have hU := (I.mem_mixedFaces g).mp
      (show hN.rep.toCellScheme.scope (Fin.natAdd _ i) ∈ I.mixedFaces g by
        rw [Scheme.scope_mirror_natAdd]; exact ((N.S.copyEquiv _).symm i).2.1)
    exact hU.2.1 hz
  | left u => exact ⟨u, rfl⟩

end ALvl.Good

/-! ### Reading a level through the completion -/

variable {d : StageType.{u} α (n + 1)}
  {hd : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) I.amalgam = some d}
  {Q : GrowthRequests I.left d.toScheme}

section Shape

variable {j : ℕ} {N : I.ALvl g H j} {t : StageType.{u} α (m + 2)}
  (ht : t.IsLegalBelowFullGrade) (hn : 0 < m + 2) {κ : Fin N.S.card → Fin t.card}

/-- **Through the completion, a cell of the level reads the cells of the level as the level
does** (the shape of the level: `κ` keeps rows). -/
theorem rowAt_addApex_of_levelShape
    (hrow : ∀ u x, t.toScheme.rowAt (κ u) (κ x) = N.S.rowAt u x) (u x : Fin N.S.card) :
    (t.addApex ht hn).toScheme.rowAt (κ u).castSucc (κ x).castSucc = N.S.rowAt u x :=
  (StageType.rowAt_addApex_castSucc ht hn _ _).trans (hrow u x)

/-- **Every cell of the completion of full scope below the full grade is a cell of the level**,
with its graded index (the shape of a level: `κ` keeps graded indices and reaches every cell of
full scope). -/
theorem exists_level_of_gradedIndex_addApex
    (hgi : ∀ u, t.toCellScheme.gradedIndex (κ u) = N.S.toCellScheme.gradedIndex u)
    (hfull : ∀ z, t.toCellScheme.scope z = univ → z ∈ Set.range κ) {i : ℕ} (hi : i < m + 2)
    (z : Fin (t.addApex ht hn).card)
    (hz : (t.addApex ht hn).toCellScheme.gradedIndex z = ((univ : Finset (Fin (m + 2))), i)) :
    ∃ u' : Fin N.S.card, z = (κ u').castSucc ∧
      N.S.toCellScheme.gradedIndex u' = ((univ : Finset (Fin (m + 2))), i) := by
  obtain ⟨z', rfl, hz'⟩ := StageType.exists_castSucc_of_gradedIndex_addApex ht hn hi z hz
  obtain ⟨u', rfl⟩ := hfull z' (congrArg Prod.fst hz')
  exact ⟨u', rfl, (hgi u').symm.trans hz'⟩

/-- **The labels of the attachment survive the completion**: for a stage type labelled by the
reduction to the stage of a labelling `q` extending the labels of the attachment through the
shape map, the completion carries at the cell of a cell `c` of the attachment its actual label,
`⊤` included. -/
theorem label_addApex_attEmb_of_levelShape {q : Fin t.card → Label.{u}}
    (hlab : ∀ z, t.label z = Label.reduce α (q z))
    (hqe : ∀ c, q (κ (N.attEmb c)) = (I.attachmentType g).label c)
    (c : Fin (I.attachment g).card) :
    (t.addApex ht hn).label (κ (N.attEmb c)).castSucc = (I.attachmentType g).label c :=
  StageType.label_addApex_castSucc_of_reduce ht hn ((hlab _).trans (by rw [hqe]))
    ((I.attachmentType g).atStage c)

/-- **At a cell of the context**, the completion carries the label of the context. -/
theorem label_addApex_attachCtxCell_of_levelShape {q : Fin t.card → Label.{u}}
    (hlab : ∀ z, t.label z = Label.reduce α (q z))
    (hqe : ∀ c, q (κ (N.attEmb c)) = (I.attachmentType g).label c) (x : Fin I.left.card) :
    (t.addApex ht hn).label (κ (N.attEmb (I.attachCtxCell g x))).castSucc = I.left.label x := by
  rw [label_addApex_attEmb_of_levelShape ht hn hlab hqe, attachCtxCell_eq,
    StageType.label_faceCell]

end Shape

/-- **The controller clauses survive every completion by the apex** of a stage type carrying the
level at the grade `j + 1` (any `j`): every cell of the completion at `(univ, threshold)`, for
requests calibrated on the class with threshold `≥ 2`, is the cell of a cell `u'` of the level,
and for some member `a` and table `F` it stores on the context and donor cells (the cells of the
attachment) an admitted state, reads the top rung at least as high as the cap, the rungs as `F`,
and every positive stored value below the cap as a rung.  The apex is not among these cells
(`StageType.gradedIndex_addApex_last_ne_threshold`); the bottom state stores `⊥`. -/
theorem addApex_ladderController_of_levelShape (hH : 0 < H)
    (hcard : (I.attachmentBase g).S.card ≤ H) {p₀ : StageType.{u} α n}
    {hte : restrictFace (g.trans Fin.castSuccEmb) I.left = some p₀} (hQ : Q.ClassCalibrated hte)
    (hB : 2 * (I.attachment g).card ≤ B) (hN2 : 2 ≤ Q.threshold) {j : ℕ}
    {t : StageType.{u} α (m + 2)} (ht : t.IsLegalBelowFullGrade) (hn : 0 < m + 2)
    {κ : Fin (I.lvLevel g H B hd Q j).S.card → Fin t.card}
    (hrow : ∀ u x, t.toScheme.rowAt (κ u) (κ x) = (I.lvLevel g H B hd Q j).S.rowAt u x)
    (hgi : ∀ u, t.toCellScheme.gradedIndex (κ u) =
      (I.lvLevel g H B hd Q j).S.toCellScheme.gradedIndex u)
    (hfull : ∀ z, t.toCellScheme.scope z = univ → z ∈ Set.range κ)
    (u : Fin (t.addApex ht hn).card)
    (hu : (t.addApex ht hn).toCellScheme.gradedIndex u =
      ((univ : Finset (Fin (m + 2))), Q.threshold)) :
    ∃ u' : Fin (I.lvLevel g H B hd Q j).S.card, u = (κ u').castSucc ∧
      ∃ (a : Scheme.RankMember (I.attachmentBase g).S H) (F : ℕ → Label.{u}),
        Q.AdmitsOnClass
          (fun x ↦ (t.addApex ht hn).toScheme.rowAt u
            (κ ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g x))).castSucc)
          (fun y ↦ (t.addApex ht hn).toScheme.rowAt u
            (κ ((I.lvLevel g H B hd Q j).attEmb (I.attachDonCell g hd y))).castSucc) ∧
        (t.addApex ht hn).toScheme.rowAt u
            (κ ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g Q.cap))).castSucc ≤
          (t.addApex ht hn).toScheme.rowAt u
            (κ ((I.lvLevel g H B hd Q j).embed (lvRung hH a (H - 1)))).castSucc ∧
        (∀ i < H, (t.addApex ht hn).toScheme.rowAt u
            (κ ((I.lvLevel g H B hd Q j).embed (lvRung hH a i))).castSucc = F (i + 1)) ∧
        ∀ x ∈ I.left.toCellScheme.below (I.left.toCellScheme.gradedIndex Q.cap),
          (t.addApex ht hn).toScheme.rowAt u
              (κ ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g x))).castSucc ≠ ⊥ →
            ∃ i < H, (t.addApex ht hn).toScheme.rowAt u
              (κ ((I.lvLevel g H B hd Q j).attEmb (I.attachCtxCell g x))).castSucc =
                F (i + 1) := by
  have hNm : Q.threshold < m + 2 := by have := Q.threshold_le; omega
  obtain ⟨u', rfl, hu'⟩ := exists_level_of_gradedIndex_addApex ht hn hgi hfull hNm u hu
  obtain ⟨a, F, hadm, htop, hrung, hval⟩ := lvLevel_ladderController hH hcard hQ hB hN2 u' hu'
  refine ⟨u', rfl, a, F, ?_, ?_, fun i hi ↦ ?_, fun x hx hx0 ↦ ?_⟩
  · simp only [rowAt_addApex_of_levelShape ht hn hrow]
    exact hadm
  · rw [rowAt_addApex_of_levelShape ht hn hrow, rowAt_addApex_of_levelShape ht hn hrow]
    exact htop
  · rw [rowAt_addApex_of_levelShape ht hn hrow]
    exact hrung i hi
  · rw [rowAt_addApex_of_levelShape ht hn hrow] at hx0 ⊢
    exact hval x hx hx0

end Seed

end VaughtConjecture

end

-- VaughtConjecture.Continuation.GrowthLadderRecognition
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.GrowthRecognition
-- import VaughtConjecture.Label.FieldLadder

/-!
# Recognition from the field ladder

Roadmap, Layer 3 ((R3) and (R4), the recognition of admitted states in a growth carrier).

A growth carrier **carries a field ladder** when it has, for each member `a` of a finite family,
rungs `r a i` (`i < H`) of scope the ground set and grade `1`, whose rows read the diagonal code at
the rung itself and the code of the preceding rank at the preceding rung
(`Label.ladderSource`, `Label.ladderSource_diag`).  Its controllers at the threshold are **ladder
controllers** (`GrowthCarrier.IsLadderController`) when the row of each stores, on the context and
donor cells, a state admitted on the exact class, reads the rungs of its member `a` as a table
`F (i + 1)`, reads the top rung of `a` at least as high as the stored cap value, and every positive
context value it stores below the cap is a value of the table.

**Recognition from the ladder** (`GrowthCarrier.recognizes_of_ladder`).  Let `v` be a lawful
section with a positive cap value and `u` a controller above the cap (availability).  The chart of
the locality of `v` at `u`, capped at the cap, reads the stored state as `v` capped at its cap value
(the controller read).  The top rung of the member of `u` is read at least as high as the stored
cap value, so `v` there is at least the cap value of `v`, positive; the predecessor steps of the
ladder (`Label.eq_bot_of_ladder_predecessor`) make
every rung positive, so the chart is positive at every value of the table, hence at every positive
stored context value: it reflects `⊥`.  So the carrier recognizes admitted states
(`GrowthCarrier.Recognizes`), and recovers by recognition (`GrowthCarrier.recovers_of_recognizes`).

What remains of the construction is to install such a ladder and such controllers: the field
ladder as cells of grade one, and the controllers' rows reading it as their members' tables.  The
controller's own diagonal (`agreementHeight R R` in a catalogue layer) is never compared with the
ladder: the top rung need only dominate the stored cap value, which a table of the values of the
stored state does (its top entry is the largest stored value).

## References

The controllers and the growth step are those of [Kni26, §4].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace GrowthCarrier

variable {α : Ordinal.{u}} {J n : ℕ} {t' : StageType.{u} α J} {D : Scheme.{u} (n + 1)}
  {e : Fin n ↪ Fin J} (G : GrowthCarrier t'.toScheme D e) (Q : StageType.GrowthRequests t' D)

/-- A **ladder controller** for the member `a` with the table `F`: a cell whose row stores, on the
context and donor cells, a state admitted on the exact class, reads the rung `r a i` as `F (i + 1)`
and the top rung `r a (H - 1)` at least as high as the stored cap value, and stores below the cap
only positive context values that are values of the table.  The controller's own diagonal is not
read. -/
def IsLadderController {Mb : Type*} {H : ℕ} (r : Mb → ℕ → Fin G.scheme.card)
    (u : Fin G.scheme.card) (a : Mb) (F : ℕ → Label.{u}) : Prop :=
  Q.AdmitsOnClass (fun x ↦ G.scheme.rowAt u (G.contextCell x))
      (fun j ↦ G.scheme.rowAt u (G.donorCell j)) ∧
    G.scheme.rowAt u (G.contextCell Q.cap) ≤ G.scheme.rowAt u (r a (H - 1)) ∧
    (∀ i < H, G.scheme.rowAt u (r a i) = F (i + 1)) ∧
    ∀ x ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap),
      G.scheme.rowAt u (G.contextCell x) ≠ ⊥ →
        ∃ i < H, G.scheme.rowAt u (G.contextCell x) = F (i + 1)

/-- **Recognition from the field ladder**: a carrier with a ladder of height `H ≥ 1` (rungs of
graded index `(univ, 1)` whose rows read the diagonal and the preceding rank), a cell of full scope
at the threshold `≥ 1`, every such cell a ladder controller, and donor cells of grade at most the
threshold, recognizes admitted states. -/
theorem recognizes_of_ladder (hthr : 1 ≤ Q.threshold)
    (hfull : ∃ w, G.scheme.toCellScheme.gradedIndex w = (univ, Q.threshold))
    (hdon : ∀ j, G.scheme.toCellScheme.grade (G.donorCell j) ≤ Q.threshold)
    {Mb : Type*} {H : ℕ} (hH : 0 < H) (r : Mb → ℕ → Fin G.scheme.card)
    (hr : ∀ a, ∀ i < H, G.scheme.toCellScheme.gradedIndex (r a i) = (univ, 1))
    (hrd : ∀ a, ∀ i < H, G.scheme.rowAt (r a i) (r a i) = ladderSource (i + 1) (i + 1))
    (hrp : ∀ a, ∀ i < H, 0 < i → G.scheme.rowAt (r a i) (r a (i - 1)) = ladderSource (i + 1) i)
    (hctrl : ∀ u, G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) →
      ∃ (a : Mb) (F : ℕ → Label.{u}), G.IsLadderController Q (H := H) r u a F) :
    G.Recognizes Q := by
  intro v hv
  have hcons : G.scheme.rows.IsConsistent := G.isLegal.isConsistent
  have hgc (x : Fin t'.card) :
      G.scheme.toCellScheme.grade (G.contextCell x) = t'.toCellScheme.grade x :=
    G.scheme.grade_faceCell G.comap_context x
  have hcN : G.scheme.toCellScheme.grade (G.contextCell Q.cap) = Q.threshold := hgc Q.cap
  by_cases hc0 : v (G.contextCell Q.cap) = ⊥
  · -- the zero state
    refine ⟨fun _ ↦ ⊥, fun _ ↦ ⊥, id, ⊥, fun _ hcap ↦ absurd rfl hcap, monotone_id, rfl,
      fun _ _ _ ↦ by simp, isSelfVisible_bot _, le_of_eq hc0, fun _ _ h ↦ h,
      fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  -- a controller above the cap
  obtain ⟨w, hw⟩ := hfull
  obtain ⟨u, hug, hle⟩ := hv.availability (G.contextCell Q.cap) w
    (by rw [show G.scheme.toCellScheme.scope w = univ from congrArg Prod.fst hw]
        exact subset_univ _)
    (hcN.trans (congrArg Prod.snd hw).symm)
  have hu : G.scheme.toCellScheme.gradedIndex u = (univ, Q.threshold) := hug.trans hw
  obtain ⟨a, F, hadm, htop, hrung, hval⟩ := hctrl u hu
  have hub (z : Fin G.scheme.card) (hz : G.scheme.toCellScheme.grade z ≤ Q.threshold) :
      z ∈ G.scheme.toCellScheme.below (G.scheme.toCellScheme.gradedIndex u) :=
    Scheme.mem_below_of_gradedIndex_eq hu hz
  -- the witness of the locality at `u`
  obtain ⟨g, σ, hwit, hq⟩ := hv.locality u
  have hq' (z : Fin G.scheme.card) (hz : G.scheme.toCellScheme.grade z ≤ Q.threshold) :
      min (v z) (v u) = min (σ (G.scheme.rowAt u z)) (g (G.scheme.toCellScheme.grade z)) := by
    have h := hq ⟨z, hub z hz⟩
    simp only at h
    rw [← Scheme.rowAt_of_mem (hub z hz)] at h
    exact h
  set c := G.contextCell Q.cap with hcdef
  set sc := G.scheme.rowAt u c with hsc
  have hgN : g Q.threshold ≤ g 1 := hwit.antitone hthr
  -- the read at the cap
  have hvc : v c = min (σ sc) (g Q.threshold) := by
    have h := hq' c hcN.le
    rw [hcN, min_eq_left hle] at h
    exact h
  have hread (z : Fin G.scheme.card) (hz : G.scheme.toCellScheme.grade z ≤ Q.threshold) :
      min (v z) (v c) = min (σ (min (G.scheme.rowAt u z) sc)) (g Q.threshold) := by
    have hgz : g Q.threshold ≤ g (G.scheme.toCellScheme.grade z) := hwit.antitone hz
    calc min (v z) (v c) = min (min (v z) (v u)) (v c) := by rw [min_assoc, min_eq_right hle]
      _ = min (min (σ (G.scheme.rowAt u z)) (g (G.scheme.toCellScheme.grade z)))
            (min (σ sc) (g Q.threshold)) := by rw [hq' z hz, ← hvc]
      _ = min (min (σ (G.scheme.rowAt u z)) (σ sc)) (g Q.threshold) := by
          rw [min_min_min_comm, min_eq_right hgz]
      _ = min (σ (min (G.scheme.rowAt u z) sc)) (g Q.threshold) := by
          rw [hwit.monotone.map_min]
  -- the value at `u` is positive, so is the suppressor at the threshold
  have huN : G.scheme.toCellScheme.grade u = Q.threshold := congrArg Prod.snd hu
  have hvu : v u = min (σ (G.scheme.rowAt u u)) (g Q.threshold) := by
    have h := hq' u huN.le
    rw [min_self, huN] at h
    exact h
  have hvu0 : v u ≠ ⊥ := fun h0 ↦ hc0 (le_bot_iff.mp (h0 ▸ hle))
  have hg0 : g Q.threshold ≠ ⊥ := fun h0 ↦ hvu0 (by rw [hvu, h0, min_bot_right])
  -- the ladder: the top rung of `a` is positive
  have hrg (i : ℕ) (hi : i < H) : G.scheme.toCellScheme.grade (r a i) = 1 :=
    congrArg Prod.snd (hr a i hi)
  have htop0 : v (r a (H - 1)) ≠ ⊥ := by
    have h := hq' (r a (H - 1)) ((hrg _ (by omega)).trans_le hthr)
    rw [hrg _ (by omega)] at h
    have h1 : v c ≤ min (v (r a (H - 1))) (v u) := by
      rw [h, hvc]
      exact min_le_min (hwit.monotone htop) hgN
    intro h0
    rw [h0, min_eq_left bot_le, le_bot_iff] at h1
    exact hc0 h1
  -- every rung of `a` is positive
  have hall1 (z : Fin G.scheme.card) (i : ℕ) (hi : i < H)
      (hz : z ∈ G.scheme.toCellScheme.below (G.scheme.toCellScheme.gradedIndex (r a i))) :
      G.scheme.toCellScheme.grade z = 1 := by
    have h1 : G.scheme.toCellScheme.grade z ≤ 1 := by
      have := hz.2
      rw [hr a i hi] at this
      exact this
    have h2 := G.isLegal.isWellFormed.isWellFormed.grade_pos z
    omega
  have hrungs : ∀ i < H, v (r a i) ≠ ⊥ := by
    intro i hi h0
    have key : ∀ k, i + k < H → v (r a (i + k)) = ⊥ := by
      intro k
      induction k with
      | zero => intro _; simpa using h0
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        set c' := r a (i + (k + 1))
        have hmem (z : Fin G.scheme.card) (hz : G.scheme.toCellScheme.grade z ≤ 1)
            (hzs : G.scheme.toCellScheme.scope z ⊆ univ) :
            z ∈ G.scheme.toCellScheme.below (G.scheme.toCellScheme.gradedIndex c') := by
          rw [CellScheme.mem_below, hr a _ hk, CellScheme.gradedIndex_le_iff]
          exact ⟨hzs, hz⟩
        have hloc := hv.locality c'
        have hloc' : TransformsTo (fun _ : G.scheme.toCellScheme.below
            (G.scheme.toCellScheme.gradedIndex c') ↦ 1) (G.scheme.rows.row c')
            (fun z ↦ min (v z) (v c')) := by
          convert hloc using 2 with z
          exact (hall1 z.1 _ hk z.2).symm
        have hcm := hmem c' (hrg _ hk).le (subset_univ _)
        have hdm := hmem (r a (i + k)) (hrg _ (by omega)).le (subset_univ _)
        have := eq_bot_of_ladder_predecessor
          (D := G.scheme.toCellScheme.below (G.scheme.toCellScheme.gradedIndex c'))
          (t := i + (k + 1) + 1) (by omega) hloc'
          (c := ⟨c', hcm⟩) (d := ⟨r a (i + k), hdm⟩)
          (by rw [← Scheme.rowAt_of_mem hcm]; exact hrd a _ hk)
          (by
            rw [← Scheme.rowAt_of_mem hdm]
            have h2 := hrp a _ hk (by omega)
            rw [show i + (k + 1) - 1 = i + k by omega] at h2
            rw [h2]
            congr 1)
          hprev
        exact this
    apply htop0
    have := key (H - 1 - i) (by omega)
    rwa [show i + (H - 1 - i) = H - 1 by omega] at this
  -- the chart is positive at the table
  have hσF (i : ℕ) (hi : i < H) : σ (F (i + 1)) ≠ ⊥ := by
    intro h0
    have h := hq' (r a i) ((hrg i hi).trans_le hthr)
    rw [hrung i hi, h0, min_eq_left bot_le] at h
    rcases min_eq_bot.mp h with h' | h'
    · exact hrungs i hi h'
    · exact hvu0 h'
  -- the recognized state and map
  have hscvis : IsSelfVisible Q.threshold sc :=
    hcN ▸ Scheme.isSelfVisible_rowAt hcons (hub c hcN.le)
  refine ⟨fun x ↦ G.scheme.rowAt u (G.contextCell x), fun j ↦ G.scheme.rowAt u (G.donorCell j),
    fun y ↦ min (σ (min y sc)) (g Q.threshold), v c, hadm,
    fun x y hxy ↦ min_le_min_right _ (hwit.monotone (min_le_min_right _ hxy)),
    by simp [hwit.map_bot], fun i hi y ↦ ?_, hcN ▸ hv.orderly c, le_rfl, fun x hx h0 ↦ ?_,
    fun x hx ↦ (hread _ ((hgc x).trans_le hx.2)).symm, fun j ↦ (hread _ (hdon j)).symm⟩
  · beta_reduce
    rw [← visibilityReplace_min_of_isSelfVisible hi hscvis, hwit.min_visibilityReplace hi]
  · -- reflection of `⊥` on the stored context values below the cap
    by_contra hx0
    have hsc0 : sc ≠ ⊥ := by
      intro h1
      apply hc0
      have h := hread c hcN.le
      rw [min_self] at h
      rw [h, h1, min_bot_right, hwit.map_bot, min_eq_left bot_le]
    have hcb : Q.cap ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex Q.cap) :=
      CellScheme.mem_below_gradedIndex _ _
    obtain ⟨i, hi, hiF⟩ : ∃ i < H, min (G.scheme.rowAt u (G.contextCell x)) sc = F (i + 1) := by
      rcases min_choice (G.scheme.rowAt u (G.contextCell x)) sc with h | h <;> rw [h]
      · exact hval x hx hx0
      · exact hval Q.cap hcb hsc0
    beta_reduce at h0
    rw [hiF] at h0
    rcases min_eq_bot.mp h0 with h | h
    · exact hσF i hi h
    · exact hg0 h

end GrowthCarrier

end VaughtConjecture

end

-- VaughtConjecture.Stage.CapGrade
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Stage.Cap

/-!
# Capping the cells above a grade

**Capping above a grade.**  For a grade `K`, the cells of grade above `K` form an upper set
(`StageType.lt_grade_upper`), and availability relates cells of equal grades only, so no cell
outside the set is carried into it.  So capping them at `c` (`StageType.capAbove`, the instance of
`StageType.capOn`, in `VaughtConjecture.Stage.Cap`) needs no availability condition: the
availability hypothesis of `StageType.capOn` is vacuous, since it concerns cells of equal grade;
the cap premises `c < α` and self-visibility of `c` at the arity remain.  When `c` lies above every
label of `t` other than `⊤`, the capped type
* has the scheme of `t`, so it is legal exactly when `t` is (`StageType.isLegal_capAbove`);
* keeps every label other than `⊤` (`StageType.capAbove_label_of_ne_top`);
* is labelled `⊤` exactly at the cells of `t` labelled `⊤` of grade at most `K`
  (`StageType.capAbove_label_eq_top_iff`);
* has every face of `t` whose cells labelled `⊤` have grade at most `K` as a face, literally,
  labels above `K` included (`StageType.restrictFace_capAbove`).
At a limit stage such a cap exists, self-visible at every arity
(`StageType.exists_cap_ne_top`).  The faces are kept through
`StageType.restrictFace_capOn_of_label_le`: the visible cells of grade above `K` of such a face are
not labelled `⊤`, so they are already below the cap.

Capping above a grade truncates a pinned extension to a top grade at most `K` while keeping its
two faces (`VaughtConjecture.MainTheorem.BoundedCoatomDetermination`).

## Placement

This file belongs to Layer 1 of `roadmap/README.md`.

## References

Capping a lawful section is [Kni26, Lemma 2.5.8].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n m : ℕ}

/-! ### Capping above a grade -/

/-- The cells of grade above `K` form an upper set of the graded order. -/
theorem lt_grade_upper (t : StageType.{u} α n) (K : ℕ) (d s : Fin t.card)
    (hd : K < t.toCellScheme.grade d)
    (hds : t.toCellScheme.gradedIndex d ≤ t.toCellScheme.gradedIndex s) :
    K < t.toCellScheme.grade s :=
  hd.trans_le hds.2

/-- The **stage type capped above the grade** `K`: the scheme of `t` with the cells of grade above
`K` capped at `c` and the other labels kept (`StageType.capOn`).  Availability relates cells of
equal grades, so the availability hypothesis of `StageType.capOn` is vacuous. -/
noncomputable def capAbove (t : StageType.{u} α n) (K : ℕ) (c : Ordinal.{u})
    (hc : IsSelfVisible n (c : Label)) (hcα : c < α) : StageType.{u} α n :=
  t.capOn (fun d ↦ K < t.toCellScheme.grade d) c hc hcα (t.lt_grade_upper K)
    fun _ _ _ hg hs hs' ↦ absurd (hg ▸ hs') hs

variable {t : StageType.{u} α n} {K : ℕ} {c : Ordinal.{u}} {hc : IsSelfVisible n (c : Label)}
  {hcα : c < α}

/-- The scheme of a type capped above a grade is the scheme of the type. -/
@[simp] theorem capAbove_toScheme : (t.capAbove K c hc hcα).toScheme = t.toScheme :=
  rfl

/-- A type capped above a grade is legal exactly when the type is: legality concerns the
scheme. -/
@[simp] theorem isLegal_capAbove : (t.capAbove K c hc hcα).IsLegal ↔ t.IsLegal :=
  Iff.rfl

/-- The labels of a type capped above `K`: capped at the cells of grade above `K`, kept
elsewhere. -/
theorem capAbove_label (d : Fin t.card) : (t.capAbove K c hc hcα).label d =
    if K < t.toCellScheme.grade d then min (t.label d) c else t.label d :=
  rfl

/-- The labels of grade at most `K` are kept. -/
theorem capAbove_label_of_le {d : Fin t.card} (hd : t.toCellScheme.grade d ≤ K) :
    (t.capAbove K c hc hcα).label d = t.label d := by
  rw [capAbove_label]
  split_ifs with hK
  · omega
  · rfl

/-- The labels other than `⊤` are kept when the cap lies above them. -/
theorem capAbove_label_of_ne_top (hct : ∀ d, t.label d ≠ ⊤ → t.label d ≤ c) {d : Fin t.card}
    (hd : t.label d ≠ ⊤) : (t.capAbove K c hc hcα).label d = t.label d := by
  rw [capAbove_label]
  split_ifs
  · exact min_eq_left (hct d hd)
  · rfl

/-- **The top labels of a type capped above `K`** are the top labels of the type of grade at
most `K`. -/
theorem capAbove_label_eq_top_iff {d : Fin t.card} :
    (t.capAbove K c hc hcα).label d = ⊤ ↔ t.label d = ⊤ ∧ t.toCellScheme.grade d ≤ K := by
  rw [capAbove_label]
  split_ifs with hK
  · refine iff_of_false (fun h ↦ ?_) fun h ↦ absurd h.2 (not_le.mpr hK)
    have hle : min (t.label d) (c : Label) ≤ c := min_le_right _ _
    rw [h, top_le_iff] at hle
    exact WithBot.coe_injective.ne WithTop.coe_ne_top hle
  · exact ⟨fun h ↦ ⟨h, not_lt.mp hK⟩, And.left⟩

/-- **Faces of top grade at most `K` are kept literally**: when the cap lies above every label of
`t` other than `⊤`, every face `p` of `t` whose cells labelled `⊤` have grade at most `K` is the
face of the type capped above `K` along the same embedding, labels above `K` included. -/
theorem restrictFace_capAbove (hct : ∀ d, t.label d ≠ ⊤ → t.label d ≤ c) {f : Fin m ↪ Fin n}
    {p : StageType.{u} α m} (hp : restrictFace f t = some p)
    (hpK : ∀ i, p.label i = ⊤ → p.toCellScheme.grade i ≤ K) :
    restrictFace f (t.capAbove K c hc hcα) = some p := by
  refine (restrictFace_capOn_of_label_le fun d hd hdK ↦ ?_).trans hp
  by_cases htop : t.label d = ⊤
  · obtain ⟨i, rfl⟩ := exists_faceCell_eq hp hd
    rw [label_faceCell] at htop
    have := hpK i htop
    rw [grade_faceCell] at hdK
    omega
  · exact hct d htop

/-- **A cap above the labels other than `⊤`**: at a limit stage `α`, for every stage type and
every arity `k` there is an ordinal below `α`, self-visible at `k`, above every label of the
stage type other than `⊤`. -/
theorem exists_cap_ne_top (hα : Order.IsSuccLimit α) (t : StageType.{u} α n) (k : ℕ) :
    ∃ c : Ordinal.{u}, c < α ∧ IsSelfVisible k (c : Label) ∧
      ∀ d, t.label d ≠ ⊤ → t.label d ≤ c := by
  obtain ⟨o, ho, hle⟩ := t.exists_label_le hα.bot_lt
  obtain ⟨c, hoc, hcα, hc⟩ := exists_lt_lt_isSelfVisible hα.isSuccPrelimit ho k
  exact ⟨c, hcα, hc, fun d hd ↦ (hle d hd).trans
    (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hoc.le))⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.TopGradeTruncation
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Terminal
-- import VaughtConjecture.Stage.CapGrade

/-!
# Truncation above a top grade

**Truncation above a grade** (`StageType.exists_truncation_topGrade_le`).  At a limit stage, every
stage type `Q₀` and every grade `K` give a stage type `Q` with the scheme of `Q₀` (so legal exactly
when `Q₀` is), of top grade at most `K` (`StageType.topGrade`), and with every face of `Q₀` of top
grade at most `K` as a face along the same embedding, literally.  It is `Q₀` capped above `K`
(`StageType.capAbove`, in `VaughtConjecture.Stage.CapGrade`; its top grade is at most `K`,
`StageType.topGrade_capAbove_le`) at a cap above every label of `Q₀` other than `⊤`
(`StageType.exists_cap_ne_top`), a lawful section by [Kni26, Lemma 2.5.8], which keeps every face
whose cells labelled `⊤` have grade at most `K` (`StageType.restrictFace_capAbove`).

Truncating the exact pinned extension gives the bounded pinned extension
(`StageType.exists_pinned_extension_topGrade_le`, in
`VaughtConjecture.MainTheorem.CoatomExtensionTheorem`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`, beside the top grade
(`VaughtConjecture.Continuation.Terminal`).

## References

Capping a lawful section is [Kni26, Lemma 2.5.8].
-/

universe u

namespace VaughtConjecture

open Label

namespace StageType

variable {α : Ordinal.{u}} {n : ℕ}

/-- **A type capped above `K` has top grade at most `K`.** -/
theorem topGrade_capAbove_le {t : StageType.{u} α n} {K : ℕ} {c : Ordinal.{u}}
    {hc : IsSelfVisible n (c : Label)} {hcα : c < α} :
    (t.capAbove K c hc hcα).topGrade ≤ K :=
  -- the cells of the capped type are those of `t` (same scheme), so `d` is passed as a cell of `t`
  topGrade_le_iff.mpr fun d hd ↦ (capAbove_label_eq_top_iff (t := t) (d := d)).mp hd |>.2

/-- **Truncation above a grade**: at a limit stage, a stage type `t` and a grade `K` give a stage
type with the scheme of `t`, legal exactly when `t` is, of top grade at most `K`, and with every
face of `t` of top grade at most `K` as a face along the same embedding, labels included. -/
theorem exists_truncation_topGrade_le (hα : Order.IsSuccLimit α) (t : StageType.{u} α n) (K : ℕ) :
    ∃ q : StageType.{u} α n, q.toScheme = t.toScheme ∧ (q.IsLegal ↔ t.IsLegal) ∧
      q.topGrade ≤ K ∧ ∀ ⦃m : ℕ⦄ (f : Fin m ↪ Fin n) (p : StageType.{u} α m),
        restrictFace f t = some p → p.topGrade ≤ K → restrictFace f q = some p := by
  obtain ⟨c, hcα, hc, hct⟩ := exists_cap_ne_top hα t n
  exact ⟨t.capAbove K c hc hcα, rfl, Iff.rfl, topGrade_capAbove_le,
    fun _ _ _ hp hpK ↦ restrictFace_capAbove hct hp fun _ hi ↦ (grade_le_topGrade hi).trans hpK⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Extension.TiedApex
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Apex
-- import VaughtConjecture.Stage.Threshold

/-!
# The tied apex: a full cell whose row ties it to a chosen cell

Roadmap, Layer 3 (finite extension constructions), for Layer 4, output 2 (forcing donors,
`ForcingDonors`); semantic contract, items 3–4.

**The tied apex** (`StageType.addTiedApex`).  Let `t` be a stage type on `n` points, `0 < n`,
whose scheme is legal below the full grade, and `e` a cell of `t` whose label is self-visible at
`n`.  Append one cell `C` of full scope and full grade `n` (`Scheme.appendFullCell`), with

* the row of `C`: the coded copy of the labels of `t` on the old cells (as for the apex,
  `StageType.apexRow`), and at `C` itself the code of the label of `e`
  (`StageType.tiedApexRow`), so that the row of `C` takes the same value at `C` and at `e`: a
  **tie**;
* the label of `C`: the label of `e` (`StageType.tiedApexLabel`).

The construction differs from adding the apex (`StageType.addApex`) only in the value of the row
at the new cell and in its label.  The apex row has the code of the formal top at the apex, which
exceeds every other code, so the apex ties exactly the cells labelled the formal top; for a cell
with an ordinal label the tied apex is needed.

**Laws.**  Appending a full cell accepts any row at the new cell; its laws need only:

* consistency: the old rows are those of `t`, and the tie row is lawful (`isLawful_tiedApexRow`):
  the coded copy is lawful, its value at `C` is self-visible at `n`, and locality at `C` is the
  coded copy capped at that value (`Label.TransformsTo.min_const`);
* lawfulness of the labels (`isLawful_tiedApexLabel`): the block decoding transforms the tie row
  to the labels with the label of `e` at `C`, and capping at the label of `e`, self-visible at
  `n`, gives the locality target at `C`;
* bountifulness, which at the full grade is trivial (a lift to `(univ, n)` starts at `(univ, n)`),
  and completeness, which comes from `t` below the full grade.

So the tied apex is legal (`StageType.isLegal_addTiedApex`), and its faces along embeddings onto
proper subsets are those of `t` (`StageType.restrictFace_addTiedApex`).  Its only hypothesis
beyond those of the apex is that the label of `e` is self-visible at `n`.

**Forcing** (`StageType.forcesThreshold_addTiedApex`).  If `t` restricts to `p` along a proper
face `f`, the cell `d` of `p` is carried to `e`, and the label of `e` is at least a stage `β` that
is zero or a limit, then the reduction of the tied apex to `β` forces `n` at `d`, with `f`: `C` is
labelled the formal top in the reduction, `e` lies below `C`, and the tie is literal, so the tie
lemma `StageType.forcesThreshold_of_row_le` applies.

**A donor from a type legal below the full grade**
(`StageType.exists_donor_of_isLegalBelowFullGrade`): if `t` is the face of `T` along a proper face
`g`, `T` is legal below the full grade on `N` points, and the label of `d` is at least `β` and
self-visible at `N`, then some legal `D` on `N` points has `t` as its face along `g` and its
reduction to `β` forces `N` at `d`.  When `β` is zero or a limit and the label lies at the stage
`β + ω`, self-visibility at `N` is the bound `β + N ≤` label
(`Label.isSelfVisible_of_coe_add_le`).

**The tie is an upper bound only.**  A tie asks that the label of `C` be at most that of `e` in
every lawful labelling, and that `C` be the formal top after reduction; nothing is prescribed at
the other cells of the graded index of `C`.  In a capped lift, lowering `C` to the cap keeps
locality at `C` and the inequality (`Label.TransformsTo.cap_tied`), so locality at a tied cell, and
the tie, never need a value above the cap.  Availability at the graded index of `C` and the rows
of the cells that read `C` are not covered.

The construction uses no realization, no uniqueness of expansions, and no receiving: it is a
statement about stage types.

## Placement

Layer 3 of `roadmap/README.md` (the finite construction for forcing donors, Layer 4, output 2).

## References

The apex is the cell `Ξ` of [Kni26, Corollary 4.3.22]; the tied apex is a variant of it, with a
row that is not the row of that corollary.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n : ℕ} {t : StageType.{u} α n}

section TiedApex

variable (ht : t.IsLegalBelowFullGrade) (e : Fin t.card)

/-- The **row of the tied apex**: the coded copy of the labels of `t`, and the code of the label of
`e` at the new cell. -/
noncomputable def tiedApexRow : Fin (t.card + 1) → Label.{u} :=
  Fin.snoc (α := fun _ ↦ Label.{u}) (blockEncode (apexCodes ht) n ∘ t.label)
    (blockEncode (apexCodes ht) n (t.label e))

/-- The labels with the tied apex: the labels of `t`, and the label of `e` at the new cell. -/
def tiedApexLabel : Fin (t.card + 1) → Label.{u} :=
  Fin.snoc (α := fun _ ↦ Label.{u}) t.label (t.label e)

/-- The tied apex row at an old cell. -/
@[simp] theorem tiedApexRow_castSucc (d : Fin t.card) :
    tiedApexRow ht e d.castSucc = blockEncode (apexCodes ht) n (t.label d) :=
  Fin.snoc_castSucc (α := fun _ ↦ Label.{u}) ..

/-- The tied apex row at the new cell. -/
@[simp] theorem tiedApexRow_last :
    tiedApexRow ht e (Fin.last _) = blockEncode (apexCodes ht) n (t.label e) :=
  Fin.snoc_last (α := fun _ ↦ Label.{u}) ..

/-- The label of an old cell with the tied apex. -/
@[simp] theorem tiedApexLabel_castSucc (d : Fin t.card) : tiedApexLabel e d.castSucc = t.label d :=
  Fin.snoc_castSucc (α := fun _ ↦ Label.{u}) ..

/-- The label of the tied apex is the label of `e`. -/
@[simp] theorem tiedApexLabel_last : tiedApexLabel e (Fin.last _) = t.label e :=
  Fin.snoc_last (α := fun _ ↦ Label.{u}) ..

variable {e} (he : IsSelfVisible n (t.label e))
include he

/-- **The tied apex row is lawful**: the coded copy of the labels, with a value at the new cell
self-visible at `n`, at which locality caps the coded copy. -/
theorem isLawful_tiedApexRow :
    (t.toScheme.appendFullCell n (tiedApexRow ht e) ht.not_le).rows.IsLawful
      (tiedApexRow ht e) := by
  refine Scheme.isLawful_appendFullCell ?_ ?_ ?_ fun d hd ↦ absurd hd (ht.grade_lt d).ne
  · convert isLawful_blockEncode_apexCodes ht using 1
    funext d
    exact tiedApexRow_castSucc ht e d
  · rw [tiedApexRow_last]
    exact he.blockEncode le_rfl
  · exact (TransformsTo.refl _ _).min_const ht.grade_appendFullCellScheme_le
      (by rw [tiedApexRow_last]; exact he.blockEncode le_rfl)

/-- **The labels with the tied apex are lawful**: the decoding transforms the tie row to the labels
with the label of `e` at the new cell, and capping at the label of `e` (self-visible at `n`) gives
the locality target. -/
theorem isLawful_tiedApexLabel :
    (t.toScheme.appendFullCell n (tiedApexRow ht e) ht.not_le).rows.IsLawful
      (tiedApexLabel e) := by
  refine Scheme.isLawful_appendFullCell ?_ ?_ ?_ fun d hd ↦ absurd hd (ht.grade_lt d).ne
  · convert t.isLawful using 1
    funext d
    exact tiedApexLabel_castSucc e d
  · rw [tiedApexLabel_last]
    exact he
  · have hdec : TransformsTo (t.toScheme.appendFullCellScheme n).grade (tiedApexRow ht e)
        (tiedApexLabel e) := by
      refine ⟨fun _ ↦ ⊤, blockDecode (apexCodes ht), isWitness_blockDecode, fun d ↦ ?_⟩
      rw [min_top_right]
      induction d using Fin.lastCases with
      | last =>
        rw [tiedApexLabel_last, tiedApexRow_last,
          blockDecode_blockEncode (label_mem_apexCodes ht e)]
      | cast d =>
        rw [tiedApexLabel_castSucc, tiedApexRow_castSucc,
          blockDecode_blockEncode (label_mem_apexCodes ht d)]
    exact hdec.min_const ht.grade_appendFullCellScheme_le (by rw [tiedApexLabel_last]; exact he)

variable (hn : 0 < n)

/-- **The tied apex** over `t` at the cell `e`: one cell of full scope and full grade `n` appended
last, labelled with the label of `e`, whose row is the coded copy of the labels with the code of
the label of `e` at the new cell (`StageType.tiedApexRow`).

It is not `StageType.addApex` with another label: the row of the new cell is part of the scheme,
and here it takes the code of the label of `e` at the new cell, not the code of the formal top.
The two constructions share the laws of a full cell (`Scheme.isLawful_appendFullCell`,
`Scheme.isConsistent_appendFullCell`, `Scheme.isBountiful_appendFullCell`,
`Scheme.isComplete_appendFullCell`). -/
noncomputable def addTiedApex : StageType.{u} α n where
  toScheme := t.toScheme.appendFullCell n (tiedApexRow ht e) ht.not_le
  label := tiedApexLabel e
  isWellFormed := Scheme.isWellFormed_appendFullCell t.isWellFormed hn le_rfl
  isCoded := Scheme.isCoded_appendFullCell t.isCoded fun d ↦ by
    induction d using Fin.lastCases with
    | last => rw [tiedApexRow_last]; exact blockEncode_lt _
    | cast d => rw [tiedApexRow_castSucc]; exact blockEncode_lt _
  isLawful := isLawful_tiedApexLabel ht he
  atStage d := by
    induction d using Fin.lastCases with
    | last => rw [tiedApexLabel_last]; exact t.atStage e
    | cast d => rw [tiedApexLabel_castSucc]; exact t.atStage d

/-- The label of an old cell with the tied apex is its label in `t`. -/
@[simp] theorem addTiedApex_label_castSucc (d : Fin t.card) :
    (t.addTiedApex ht he hn).label d.castSucc = t.label d :=
  tiedApexLabel_castSucc e d

/-- The label of the tied apex is the label of `e`. -/
@[simp] theorem addTiedApex_label_last : (t.addTiedApex ht he hn).label (Fin.last _) = t.label e :=
  tiedApexLabel_last e

/-- **The tied apex is legal**: consistency, and the bountifulness and completeness of the apex,
unchanged. -/
theorem isLegal_addTiedApex : (t.addTiedApex ht he hn).IsLegal :=
  isLegal_iff.mpr ⟨Scheme.isConsistent_appendFullCell ht.isConsistent (isLawful_tiedApexRow ht he),
    Scheme.isBountiful_appendFullCell (h := ht.not_le) ht.isBountiful,
    Scheme.isComplete_appendFullCell (h := ht.not_le) ht.exists_gradedIndex_eq⟩

/-- The cells of the tied apex visible through a proper face are old. -/
theorem mem_range_castSucc_of_addTiedApex {k : ℕ} (f : Fin k ↪ Fin n) (hf : univ.map f ≠ univ)
    (z : Fin (t.addTiedApex ht he hn).card)
    (hz : ((t.addTiedApex ht he hn).toCellScheme.scope z : Set (Fin n)) ⊆ Set.range f) :
    z ∈ Set.range (Fin.castSucc : Fin t.card → Fin (t.card + 1)) := by
  induction z using Fin.lastCases with
  | last =>
    refine absurd (eq_univ_of_forall fun x ↦ ?_) hf
    obtain ⟨y, rfl⟩ : x ∈ Set.range f := hz (mem_coe.mpr (by
      -- the cell scheme of the tied apex is `appendFullCellScheme` by definition
      change x ∈ (t.toScheme.appendFullCellScheme n).scope (Fin.last _)
      rw [Scheme.appendFullCellScheme_scope_last]; exact mem_univ x))
    exact mem_map_of_mem _ (mem_univ y)
  | cast z => exact ⟨z, rfl⟩

/-- **The proper faces of the tied apex are those of `t`**, including definedness. -/
theorem restrictFace_addTiedApex {k : ℕ} (f : Fin k ↪ Fin n) (hf : univ.map f ≠ univ) :
    restrictFace f (t.addTiedApex ht he hn) = restrictFace f t :=
  restrictFace_eq_of_strictMono (t := t.addTiedApex ht he hn) (s := t) f
    (φ := (Fin.castSucc : Fin t.card → Fin (t.card + 1))) Fin.strictMono_castSucc
    (Scheme.isLowerEmbedding_castSucc n (tiedApexRow ht e) ht.not_le)
    (Scheme.appendFullCellScheme_scope_castSucc _ _) (Scheme.comap_rows_castSucc (h := ht.not_le))
    rfl rfl (addTiedApex_label_castSucc ht he hn) (mem_range_castSucc_of_addTiedApex ht he hn f hf)

/-- **The tied apex forces its grade at the tied cell.**  If `t` restricts to `p` along a proper
face `f`, the cell `d` of `p` is carried to `e`, and `e` is labelled at least `β`, a stage that is
zero or a limit, then the reduction of the tied apex to `β`, with `f`, forces `n` at `d`. -/
theorem forcesThreshold_addTiedApex {β : Ordinal.{u}} (hβ : Order.IsSuccPrelimit β) {k : ℕ}
    {f : Fin k ↪ Fin n} (hf : univ.map f ≠ univ) {p : StageType.{u} α k}
    (hfp : restrictFace f t = some p) {d : Fin p.card}
    (hde : ∀ i : Fin (t.toScheme.comap f).card, (i : ℕ) = d → t.cellMap f i = e)
    (hβe : (β : Label.{u}) ≤ t.label e) :
    ForcesThreshold α hβ ((t.addTiedApex ht he hn).reduce hβ) f (p.reduce hβ) d n := by
  set D := t.addTiedApex ht he hn
  have hfp' : restrictFace f (D.reduce hβ) = some (p.reduce hβ) := by
    rw [restrictFace_reduce, restrictFace_addTiedApex ht he hn f hf, hfp, Option.map_some]
  have heC : e.castSucc ∈ (D.reduce hβ).toCellScheme.below
      ((D.reduce hβ).toCellScheme.gradedIndex (Fin.last _)) := by
    -- the reduction keeps the scheme, which is `appendFullCellScheme` by definition
    change (t.toScheme.appendFullCellScheme n).gradedIndex e.castSucc ≤
      (t.toScheme.appendFullCellScheme n).gradedIndex (Fin.last _)
    rw [Scheme.appendFullCellScheme_gradedIndex_castSucc,
      Scheme.appendFullCellScheme_gradedIndex_last]
    exact ⟨subset_univ _, (ht.grade_lt e).le⟩
  have h := forcesThreshold_of_row_le (α := α) (hβ := hβ) (q := D.reduce hβ) (f := f)
    (d := d) (C := Fin.last _) (e := e.castSucc) hfp' ?_ ?_ heC ?_
  · rwa [show (D.reduce hβ).toCellScheme.grade (Fin.last _) = n from
      Scheme.appendFullCellScheme_grade_last _ _] at h
  · intro i hi
    have hlt : (i : ℕ) < (t.toScheme.comap f).card := by
      obtain ⟨hf', rfl⟩ := (restrictFace_eq_some_iff t f).mp hfp
      exact hi ▸ d.2
    -- the reduction keeps the scheme, hence the cell map
    change D.toScheme.cellMap f i = e.castSucc
    rw [Scheme.cellMap_eq_of_strictMono_of_mem_range (S := t.toScheme) (T := D.toScheme) f
      Fin.strictMono_castSucc (Scheme.appendFullCellScheme_scope_castSucc _ _)
      (mem_range_castSucc_of_addTiedApex ht he hn f hf) (i := ⟨i, hlt⟩) rfl,
      hde ⟨i, hlt⟩ hi]
  · -- the reduced label of the new cell is `Label.reduce β` of its label (`reduce_label`)
    exact Label.reduce_eq_top_iff.mpr (hβe.trans_eq (addTiedApex_label_last ht he hn).symm)
  · -- the reduction keeps the rows; both entries are read in the row of the new cell
    refine le_of_eq ((Scheme.appendFullCell_row_last (h := ht.not_le) _).trans
      (Eq.trans ?_ (Scheme.appendFullCell_row_last (h := ht.not_le) _).symm))
    rw [tiedApexRow_last, tiedApexRow_castSucc]

end TiedApex

/-! ### A forcing donor from a type legal below the full grade -/

variable {β : Ordinal.{u}} {N k : ℕ} {T : StageType.{u} α N} {t : StageType.{u} α k}

/-- **A forcing donor from a type legal below the full grade.**  If `t` is the face of `T` along a
proper face `g`, `T` is legal below the full grade on `N` points, and the label of `d` is at least
`β` (zero or a limit) and self-visible at `N`, then the tied apex over `T` at the cell carrying `d`
is a legal stage type with `t` as its face along `g`, whose reduction to `β` forces `N` at `d`.
The hypothesis `hg` gives `N > 0`: on no points, every face is the whole ground set. -/
theorem exists_donor_of_isLegalBelowFullGrade (hβ : Order.IsSuccPrelimit β)
    (hT : T.IsLegalBelowFullGrade) {g : Fin k ↪ Fin N} (hg : univ.map g ≠ univ)
    (hgt : restrictFace g T = some t) {d : Fin t.card} (hβd : (β : Label.{u}) ≤ t.label d)
    (hv : IsSelfVisible N (t.label d)) :
    ∃ D : StageType.{u} α N, D.IsLegal ∧ restrictFace g D = some t ∧
      ForcesThreshold α hβ (D.reduce hβ) g (t.reduce hβ) d N := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ hg (by subst h; exact Subsingleton.elim _ _)
  obtain ⟨hf, hcomap⟩ := (restrictFace_eq_some_iff T g).mp hgt
  have hcard : (T.comap g hf).card = t.card :=
    congrArg (fun s : StageType.{u} α k ↦ s.card) hcomap
  set i₀ : Fin (T.toScheme.comap g).card := ⟨d, lt_of_lt_of_eq d.2 hcard.symm⟩
  have hle : T.label (T.cellMap g i₀) = t.label d := by
    rw [← comap_label T g hf i₀]
    exact label_congr hcomap rfl
  have he : IsSelfVisible N (T.label (T.cellMap g i₀)) := hle ▸ hv
  exact ⟨T.addTiedApex hT he hN, isLegal_addTiedApex hT he hN,
    (restrictFace_addTiedApex hT he hN g hg).trans hgt,
    forcesThreshold_addTiedApex hT he hN hβ hg hgt
      (fun i hi ↦ congrArg (T.cellMap g) (Fin.ext hi)) (hle ▸ hβd)⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Extension.ForcingDonors
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FamilyCofaces
-- import VaughtConjecture.Extension.TiedApex
-- import VaughtConjecture.Extension.TwoFaceLift
-- import VaughtConjecture.Realization.BlockStages

/-!
# Forcing donors from the doubling chain: one-point types at low thresholds

Roadmap, Layer 3 (the finite construction for forcing donors), for Layer 4, output 2
(`ForcingDonors`, in `VaughtConjecture.Continuation.Normalization`); semantic contract, items 3–4.

Write `λ_η = blockStage η`.  An input of the forcing-donor property at `η` is a legal stage type
`t` at `λ_{η+1}` on `k` points, a cell `d` of `t` reducing to the formal top at `λ_η`, so that its
label is `λ_η + j` for some `j : ℕ` or the formal top (`j = ∞`; `StageType.label_mem_block`), and a
threshold `n ≤ j`.  A **forcing donor** for it is a legal `D` at `λ_{η+1}` on `m` points with `t`
as its face along some `g : Fin k ↪ Fin m`, such that `(D↓, g)` forces `n` at `d`, where `↓` is
reduction to `λ_η` (`StageType.ForcesThreshold`).  The donor is a stage type, and nothing here
involves a realization: the construction uses no uniqueness of expansions, no (R1), no receiving,
and no termination.

**The forcing-donor property is not proved here in general.**  It follows at every input from the
coatom extension property at `λ_{η+1}` (`forcingDonors_of_hasCoatomExtensions`, in
`VaughtConjecture.Extension.ForcingDonorsCoatom`), and so is compiled in this repository (theorem
named) at every block index (`forcingDonors_blockStage`, in
`VaughtConjecture.MainTheorem.CoatomExtensionTheorem`).  What is proved here, unconditionally or
from completions at given arities:

* **One-point inputs, `n ≤ 4`, unconditionally** (`exists_forcingDonor_onePoint`).
* **One-point inputs at every `n`, given completions up to the arity `n - 2`**
  (`exists_forcingDonor_onePoint_of_completions`).
* **Two-point inputs, through the doubling chain**, when the label of `d` is at least
  `λ_η + max n 3` and `n ≤ 4`, unconditionally (`exists_forcingDonor_twoPoint`).
* **Two-point inputs, through a face**: a cell carried from the first point, labelled at least
  `λ_η + 2`, at the threshold `2`, unconditionally (`exists_forcingDonor_twoPoint_face`).
* **Inputs on `m₀ + 1` points whose face along `Fin.castSuccEmb` is defined**, when the label of
  `d` is at least `λ_η + max n (m₀ + 2)`, given completions up to the arity
  `max n (m₀ + 2) - 2` (`exists_forcingDonor_of_completions`).

The trivial case `n ≤ grade d` holds with `D = t` (the order law,
`StageType.forcesThreshold_of_le_grade`).

**Completions.**  `CompletionsUpTo α M` says that every seed of two legal coatom types on
`m + 1 ≤ M + 1` points at the stage `α` (`Seed.ofCoatoms`) has a completion below the full grade:
the hypothesis of `StageType.HasApexCoatomExtensions.of_completionBelowFullGrade`, restricted to
the arities `m ≤ M`.  It holds for `M = 2` (`completionsUpTo_two`, from
`Seed.nonempty_completionBelowFullGrade_of_le_two`); beyond, it is a hypothesis.  Of the
hypothesis `CompletionsUpTo`, only the seeds `Seed.ofCoatoms` of a type with itself are used, and
for one such seed a completion follows from the two-face lifts `2FL(j)` at `2 ≤ j < m`
(`Seed.nonempty_completionBelowFullGrade_of_twoFaceLift`).
The apex of the completion and its maximality are not used.

**The doubling chain** (`StageType.exists_doublingChain`,
`StageType.exists_isLegalBelowFullGrade_doublingChain`).  From a legal `t` on `m₀ + 1` points
with a defined face along `Fin.castSuccEmb`, complete the seed of `t` with itself, and repeat:
step `i` uses a completion at the arity `m₀ + i`, and its result is legal on `m₀ + i + 2` points
with the previous type as its face along the first coatom.  The truncation of the last completion
is legal below the full grade and has `t` as a face along a proper face; the tied apex over it
(`StageType.exists_donor_of_isLegalBelowFullGrade`, `VaughtConjecture.Extension.TiedApex`) is the
donor.  The tie needs the label of `d` self-visible at the number `N` of points of the donor,
that is `N ≤ j` (`Label.isSelfVisible_of_coe_add_le`).  For a one-point type, `N = max n 2`.

**The arity of a donor is set by the threshold, not by the input.**  A pair at `λ_{η+1}` forcing `n`
at a cell labelled the formal top has a cell of grade at least `n`, hence at least `n` points
(`StageType.not_forcesThreshold_of_grade_le`), and legal one-point inputs exist at every offset
(`OnePoint.le_of_forcingDonor`: for every `j ≥ 1`, a legal one-point type labelled `λ_η + j` all
of whose donors at the threshold `j` have at least `j` points; the type is
`StageType.exists_onePoint_label`).  So the forcing-donor property needs donors on arbitrarily many
points already for one-point types.  The construction from the unconditional completions at the
arities `m ≤ 2` gives donors on at most `4` points, hence the thresholds `n ≤ 4`; the statements
assert only that some donor exists (`∃ m`), not this bound.

**Beyond the tie: forcing through the apex row** (`VaughtConjecture.Extension.ForcingDonorsCoatom`).
A tie cell `C` forcing `n` has its label at most that of `d` and at least `λ_η` plus its grade
(`StageType.forcesThreshold_of_row_le`), so its grade lies between `n` and `j`.  For the inputs
with `grade d < n ≤ j ≤ #(scope d)` no tie cell of full grade over a face containing `scope d`
exists (its grade would be at least `#(scope d) + 1 > j`).  These inputs are served without a tie:
locality at an apex whose row is the coded copy of the labels bounds `d` below by a second cell `x`
of grade `n` labelled between `λ_η` and the label of `d`, which need not lie above `d`
(`StageType.forcesThreshold_of_row_le_of_grade_le`).  So:

* the forcing-donor property holds at every input under the coatom extension property at
  `λ_{η+1}` (`forcingDonors_of_hasCoatomExtensions`), hence under the coatom extension property
  with apex (`forcingDonors_of_hasApexCoatomExtensions`);
* two-point inputs have donors up to the threshold `4` unconditionally, the inputs no tie serves
  included (`exists_forcingDonor_twoPoint_le_two`, `forcingDonorsUpTo_two_four`).

The prospective **`TiedLayer`** (for a seed `I` at the arity `m`, a grade `j' < m + 2`, and an
old cell `e` of grade at most `j'` whose glued label is self-visible at `j'`: a completion below
the full grade of `I` with one further cell at the graded index `(univ, j')`, tied to `e` and
labelled with the label of `e`) is therefore not needed for these inputs: the earlier claim that
they need a completion with one prescribed tie at an intermediate grade is false, unconditionally
for two points and in general under the coatom extension property.  `TiedLayer` itself is neither
proved nor refuted.

**A tie is an upper bound only.**  A tie bounds the tied cell from above and prescribes nothing at
the other cells of its graded index.  In a capped lift, locality at the tied cell and the tie never
need a value above the cap (`Label.TransformsTo.cap_tied`).  This does not cover availability at
the graded index of the tied cell, which can still force it upward, nor the rows of the cells that
read it; so it is not shown that a tied cell escapes the mechanism by which bottom twins and
availability force a cell above two incomparable cells, the obstruction met by the gated pinned
extension property (`StageType.HasGatedPinnedExtensions`).

## Placement

Layer 3 of `roadmap/README.md` (the finite construction for forcing donors, Layer 4, output 2).
-/

universe u

namespace VaughtConjecture

open Finset Label

/-! ### Completions up to an arity -/

variable {α : Ordinal.{u}}

/-- **Completions of every seed of two coatom types up to the arity `M`** at the stage `α`: the
hypothesis of `StageType.HasApexCoatomExtensions.of_completionBelowFullGrade`, restricted to the
arities `m ≤ M`.  It holds for `M ≤ 2` (`completionsUpTo_two`). -/
def CompletionsUpTo (α : Ordinal.{u}) (M : ℕ) : Prop :=
  ∀ m ≤ M, ∀ (ta tb : StageType.{u} α (m + 1)) (p : StageType.{u} α m) (hla : ta.IsLegal)
    (hlb : tb.IsLegal) (hpa : StageType.restrictFace Fin.castSuccEmb ta = some p)
    (hpb : StageType.restrictFace Fin.castSuccEmb tb = some p),
    Nonempty (CompletionBelowFullGrade (Seed.ofCoatoms hla hlb hpa hpb))

/-- **The completions up to the arity `2` exist**, at every stage. -/
theorem completionsUpTo_two : CompletionsUpTo α 2 := fun _ hm _ _ _ _ _ _ _ ↦
  Seed.nonempty_completionBelowFullGrade_of_le_two _ hm

/-- Completions up to an arity give completions up to every smaller arity. -/
theorem CompletionsUpTo.mono {M M' : ℕ} (h : CompletionsUpTo α M) (hM : M' ≤ M) :
    CompletionsUpTo α M' := fun m hm ↦ h m (hm.trans hM)

/-! ### The doubling chain -/

namespace StageType

variable {m₀ : ℕ} {t : StageType.{u} α (m₀ + 1)}

/-- **The doubling chain, legal stage types.**  From a legal `t` on `m₀ + 1` points whose face
along `Fin.castSuccEmb` is defined, completing the seed of a type with itself `r` times gives a
legal stage type on `m₀ + r + 1` points with `t` as a face and a defined face along
`Fin.castSuccEmb`, given completions up to the arity `m₀ + r - 1`. -/
theorem exists_doublingChain (hα : Order.IsSuccPrelimit α) (ht : t.IsLegal)
    (hp : ∃ p, restrictFace Fin.castSuccEmb t = some p) {M : ℕ} (hC : CompletionsUpTo α M) :
    ∀ r : ℕ, m₀ + r ≤ M + 1 → ∃ L : StageType.{u} α (m₀ + r + 1), L.IsLegal ∧
      (∃ p, restrictFace Fin.castSuccEmb L = some p) ∧
      ∃ g : Fin (m₀ + 1) ↪ Fin (m₀ + r + 1), restrictFace g L = some t
  | 0, _ => ⟨t, ht, hp, Function.Embedding.refl _, restrictFace_refl t⟩
  | r + 1, hr => by
    obtain ⟨L, hL, ⟨p, hLp⟩, g, hg⟩ := exists_doublingChain hα ht hp hC r (by omega)
    obtain ⟨F⟩ := hC (m₀ + r) (by omega) L L p hL hL hLp hLp
    refine ⟨F.completion hα, F.isLegal_completion hα, ⟨L, F.restrictFace_left_completion hα⟩,
      g.trans Fin.castSuccEmb, ?_⟩
    rw [← restrictFace_trans _ _ _ (F.restrictFace_left_completion hα)]
    exact hg

/-- **The doubling chain, a type legal below the full grade.**  Given completions up to the
arity `m₀ + r`, some stage type on `m₀ + r + 2` points legal below the full grade has `t` as its
face along a proper face. -/
theorem exists_isLegalBelowFullGrade_doublingChain (hα : Order.IsSuccPrelimit α) (ht : t.IsLegal)
    (hp : ∃ p, restrictFace Fin.castSuccEmb t = some p) {r : ℕ}
    (hC : CompletionsUpTo α (m₀ + r)) :
    ∃ T : StageType.{u} α (m₀ + r + 2), T.IsLegalBelowFullGrade ∧
      ∃ g : Fin (m₀ + 1) ↪ Fin (m₀ + r + 2), univ.map g ≠ univ ∧ restrictFace g T = some t := by
  obtain ⟨L, hL, ⟨p, hLp⟩, g, hg⟩ := exists_doublingChain hα ht hp hC r (by omega)
  obtain ⟨F⟩ := hC (m₀ + r) le_rfl L L p hL hL hLp hLp
  refine ⟨F.truncate hα, F.isLegalBelowFullGrade, g.trans (Coatom.left (m₀ + r)), ?_, ?_⟩
  · intro he
    have h := mem_univ (Fin.last (m₀ + r + 1))
    rw [← he, ← Finset.map_map] at h
    exact Coatom.last_notMem_univ_map_left (Finset.map_subset_map.mpr (subset_univ _) h)
  · rw [← restrictFace_trans _ _ _ (F.restrictFace_left_truncate hα)]
    exact hg

end StageType

/-! ### Forcing donors -/

section Forcing

variable {η : Ordinal.{u}}

/-- **Forcing donors from completions of the doubling chain.**  Let `t` be a legal type at
`λ_{η+1}` on `m₀ + 1` points whose face along `Fin.castSuccEmb` is defined, `d` a cell of `t`
reducing to the formal top, and `n` a threshold.  If the label of `d` is at least
`λ_η + max n (m₀ + 2)` and completions exist up to the arity `max n (m₀ + 2) - 2`, a forcing donor
exists: the tied apex over the doubling chain.  The construction gives a donor on `max n (m₀ + 2)`
points; the statement asserts only that some donor exists. -/
theorem exists_forcingDonor_of_completions {m₀ : ℕ}
    {t : StageType.{u} (blockStage (η + 1)) (m₀ + 1)} (ht : t.IsLegal)
    (hp : ∃ p, StageType.restrictFace Fin.castSuccEmb t = some p)
    {d : Fin t.card} (hd : (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤) {n : ℕ}
    (hn : ((blockStage η + max n (m₀ + 2) : Ordinal.{u}) : Label.{u}) ≤ t.label d)
    (hC : CompletionsUpTo (blockStage (η + 1)) (max n (m₀ + 2) - 2)) :
    ∃ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin (m₀ + 1) ↪ Fin m),
      D.IsLegal ∧ StageType.restrictFace g D = some t ∧
      StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
        (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η))
          d n := by
  obtain ⟨r, hr⟩ : ∃ r, max n (m₀ + 2) = m₀ + r + 2 :=
    ⟨max n (m₀ + 2) - (m₀ + 2), by omega⟩
  rw [hr] at hn hC
  have hC' : CompletionsUpTo (blockStage (η + 1)) (m₀ + r) := hC.mono (by omega)
  obtain ⟨T, hT, g, hg, hgt⟩ := StageType.exists_isLegalBelowFullGrade_doublingChain
    (isSuccPrelimit_blockStage (η + 1)) ht hp hC'
  have hblock := StageType.label_mem_block t hd
  obtain ⟨D, hD, hDt, hF⟩ := StageType.exists_donor_of_isLegalBelowFullGrade
    (isSuccPrelimit_blockStage η) hT hg hgt hblock.1
    (Label.isSelfVisible_of_coe_add_le (isSuccPrelimit_blockStage η) hblock.2
      (by exact_mod_cast hn))
  exact ⟨_, D, g, hD, hDt, hF.mono (by omega)⟩

/-- **Forcing donors for one-point types at every threshold, given completions** up to the arity
`n - 2`: the type itself when `n ≤ 1` (the order law), and otherwise the tied apex over the
doubling chain of `t`, on `n` points. -/
theorem exists_forcingDonor_onePoint_of_completions (t : StageType.{u} (blockStage (η + 1)) 1)
    (ht : t.IsLegal) (d : Fin t.card)
    (hd : (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤) (n : ℕ)
    (hn : ((blockStage η + n : Ordinal.{u}) : Label.{u}) ≤ t.label d)
    (hC : CompletionsUpTo (blockStage (η + 1)) (n - 2)) :
    ∃ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin 1 ↪ Fin m),
      D.IsLegal ∧ StageType.restrictFace g D = some t ∧
      StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
        (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η))
          d n := by
  rcases le_or_gt n 1 with h1 | h1
  · have hg : (t.reduce (isSuccPrelimit_blockStage η)).toCellScheme.grade d = 1 :=
      le_antisymm (t.grade_le d) (t.isWellFormed.isWellFormed.grade_pos d)
    exact ⟨1, t, Function.Embedding.refl _, ht, StageType.restrictFace_refl t,
      StageType.forcesThreshold_of_le_grade (StageType.restrictFace_refl _) hd
        (by rw [hg]; exact h1)⟩
  · have hmax : max n (0 + 2) = n := by omega
    exact exists_forcingDonor_of_completions (m₀ := 0) ht
      (Option.isSome_iff_exists.mp (t.isSome_restrictFace_of_zero _)) hd (by rwa [hmax])
      (by rwa [hmax])

/-- **Forcing donors for one-point types, up to the threshold `4`, unconditionally.**  Every input
of `ForcingDonors η` on one point with `n ≤ 4` has a donor: the completions of the doubling chain
are at the arities `m ≤ 2`.  The construction gives a donor on at most `4` points; the statement
asserts only that some donor exists. -/
theorem exists_forcingDonor_onePoint (t : StageType.{u} (blockStage (η + 1)) 1) (ht : t.IsLegal)
    (d : Fin t.card) (hd : (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤) (n : ℕ)
    (hn : ((blockStage η + n : Ordinal.{u}) : Label.{u}) ≤ t.label d) (hn4 : n ≤ 4) :
    ∃ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin 1 ↪ Fin m),
      D.IsLegal ∧ StageType.restrictFace g D = some t ∧
      StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
        (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η))
          d n :=
  exists_forcingDonor_onePoint_of_completions t ht d hd n hn (completionsUpTo_two.mono (by omega))

/-- **Forcing donors for two-point types, through the doubling chain**: unconditionally when the
label of `d` is at least `λ_η + max n 3` and `n ≤ 4`. -/
theorem exists_forcingDonor_twoPoint (t : StageType.{u} (blockStage (η + 1)) 2) (ht : t.IsLegal)
    (d : Fin t.card) (hd : (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤) (n : ℕ)
    (hn : ((blockStage η + max n 3 : Ordinal.{u}) : Label.{u}) ≤ t.label d) (hn4 : n ≤ 4) :
    ∃ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin 2 ↪ Fin m),
      D.IsLegal ∧ StageType.restrictFace g D = some t ∧
      StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
        (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η)) d n :=
  exists_forcingDonor_of_completions (m₀ := 1) ht
    (StageType.exists_restrictFace_castSuccEmb_of_two t) hd hn (completionsUpTo_two.mono (by omega))

/-- **Forcing donors for two-point types through a face**: a cell carried from the first point,
labelled at least `λ_η + 2`, is forced to `2` by the completion of the seed of `t` with the
two-point tied-apex donor of its first point; both completions are at the arities `0` and `1`.
This covers the label `λ_η + 2`, which the doubling chain of `t` (on three points) does not.  The
hypothesis `hf` always holds: the first point of a two-point type spans a closed face
(`StageType.exists_restrictFace_castSuccEmb_of_two`). -/
theorem exists_forcingDonor_twoPoint_face (t : StageType.{u} (blockStage (η + 1)) 2)
    (ht : t.IsLegal) (hf : univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ t.toCellScheme.faces)
    (d' : Fin (t.comap Fin.castSuccEmb hf).card)
    (hd : (t.reduce (isSuccPrelimit_blockStage η)).label (t.cellMap Fin.castSuccEmb d') = ⊤)
    (hn : ((blockStage η + 2 : Ordinal.{u}) : Label.{u}) ≤
      t.label (t.cellMap Fin.castSuccEmb d')) :
    ∃ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin 2 ↪ Fin m),
      D.IsLegal ∧ StageType.restrictFace g D = some t ∧
      StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
        (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η))
        (t.cellMap Fin.castSuccEmb d') 2 := by
  set hβ := isSuccPrelimit_blockStage η
  set hα := isSuccPrelimit_blockStage (η + 1)
  have ht'l : (t.comap Fin.castSuccEmb hf).IsLegal := ht.comap _ hf
  have htt' : StageType.restrictFace Fin.castSuccEmb t = some (t.comap Fin.castSuccEmb hf) :=
    StageType.restrictFace_of_mem t _ hf
  -- The donor of the first point: the tied apex over the doubling seed of its face.
  obtain ⟨p₀, hp₀⟩ := Option.isSome_iff_exists.mp
    ((t.comap Fin.castSuccEmb hf).isSome_restrictFace_of_zero Fin.castSuccEmb)
  obtain ⟨F₀⟩ := Seed.nonempty_completionBelowFullGrade_of_le_two
    (Seed.ofCoatoms ht'l ht'l hp₀ hp₀) (by omega)
  have hblock := StageType.label_mem_block t hd
  obtain ⟨E, hE, hEt', hFE⟩ := StageType.exists_donor_of_isLegalBelowFullGrade hβ
    F₀.isLegalBelowFullGrade Coatom.univ_map_left_ne (F₀.restrictFace_left_truncate hα)
    (d := d') hblock.1 (Label.isSelfVisible_of_coe_add_le hβ hblock.2 (by exact_mod_cast hn))
  -- The completion of the seed of `t` with the donor `E` over `t'`.
  obtain ⟨F⟩ := Seed.nonempty_completionBelowFullGrade_of_le_two
    (Seed.ofCoatoms ht hE htt' hEt') (by omega)
  refine ⟨_, F.completion hα, Coatom.left 1, F.isLegal_completion hα,
    F.restrictFace_left_completion hα, ?_⟩
  have hDE : StageType.restrictFace (Coatom.right 1) ((F.completion hα).reduce hβ) =
      some (E.reduce hβ) := by
    -- `rfl`: `Option.map` on `some`, and the second coatom type of the seed is `E`
    rw [StageType.restrictFace_reduce, F.restrictFace_right_completion hα]; rfl
  have hDt : StageType.restrictFace (Coatom.left 1) ((F.completion hα).reduce hβ) =
      some (t.reduce hβ) := by
    -- `rfl`: `Option.map` on `some`, and the first coatom type of the seed is `t`
    rw [StageType.restrictFace_reduce, F.restrictFace_left_completion hα]; rfl
  have h1 := hFE.trans_face hDE
  rw [show (Fin.castSuccEmb : Fin 1 ↪ Fin 2).trans (Coatom.right 1) =
      (Fin.castSuccEmb : Fin 1 ↪ Fin 2).trans (Coatom.left 1) from
    castSuccEmb_trans_extendByLast _] at h1
  -- the reduction keeps the scheme (`reduce_toScheme`), hence the faces
  have hf' : univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (t.reduce hβ).toCellScheme.faces := hf
  exact (StageType.ForcesThreshold.trans_comap_iff hDt hf' d').mp h1

end Forcing

/-! ### The arity of the donors of one-point types -/

namespace OnePoint

/-- **Donors of one-point types have unbounded arity.**  For every `j ≥ 1`, some legal one-point
type at `λ_{η+1}` labelled `λ_η + j` (`StageType.exists_onePoint_label`) is an input of
`ForcingDonors η` at the threshold `j`, and every donor for it, on `m` points, has `j ≤ m`
(`StageType.not_forcesThreshold_of_grade_le`). -/
theorem le_of_forcingDonor {η : Ordinal.{u}} {j : ℕ} (hj : 1 ≤ j) :
    ∃ t : StageType.{u} (blockStage (η + 1)) 1, t.IsLegal ∧
      ∃ d : Fin t.card, (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤ ∧
        t.label d = ((blockStage η + j : Ordinal.{u}) : Label.{u}) ∧
        ∀ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin 1 ↪ Fin m),
          StageType.restrictFace g D = some t →
          StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
            (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η))
            d j → j ≤ m := by
  have hβ := isSuccPrelimit_blockStage η
  have hlt (i : ℕ) : blockStage η + i < blockStage (η + 1) := by
    rw [blockStage_add_one]; exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 i)
  obtain ⟨t, ht, d, -, htd⟩ := StageType.exists_onePoint_label (α := blockStage (η + 1))
    (isSelfVisible_coe_add hβ hj) (hlt j)
  have hβd : (t.reduce hβ).label d = ⊤ := by
    rw [StageType.reduce_label, htd]
    exact Label.reduce_eq_top_iff.mpr (Label.coe_le_coe_add _ _)
  refine ⟨t, ht, d, hβd, htd, fun m D g hgD h ↦ ?_⟩
  by_contra hjm
  have hD : StageType.restrictFace g (D.reduce hβ) = some (t.reduce hβ) := by
    rw [StageType.restrictFace_reduce, hgD, Option.map_some]
  exact StageType.not_forcesThreshold_of_grade_le (hlt m) (fun c ↦ D.grade_le c) hD hβd
    (h.mono (by omega))

end OnePoint

end VaughtConjecture

end

-- VaughtConjecture.Extension.PartBelowFullGrade
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Apex
-- import VaughtConjecture.Extension.Gluing

/-!
# The part of a legal scheme below the full grade

Roadmap, Layer 3 (finite extension constructions), for Layer 4, output 2 (forcing donors,
`ForcingDonors`); semantic contract, items 3–4.

**The part below the full grade** (`Scheme.partBelowFullGrade`).  For a scheme `S` on `n` points,
keep the cells of grade below `n`, in their order (`Scheme.embBelowFullGrade`), with their scopes,
grades, and rows, and the same faces.  In a well-formed scheme the cells removed are exactly those
of graded index `(univ, n)`, and the cells kept are the cells below `(univ, n - 1)`: a lower set,
so the inclusion is a lower embedding (`Scheme.isLowerEmbedding_embBelowFullGrade`) and the rows
pull back along it.

**A legal scheme has a part below the full grade that is legal below the full grade**
(`Scheme.IsLegal.isLegalBelowFullGrade_partBelowFullGrade`):

* well-formedness, coding, and consistency pass to the cells of a lower set;
* completeness below the full grade: a graded face of grade below `n` is the graded index of a
  cell of `S`, and that cell has grade below `n`;
* bountifulness, at a fixed grade (`CellScheme.Rows.isBountiful_iff_forall_cappedLift_fst`): a
  lift from `X` to `(Y.1, X.2)` with `X.1 = Y.1` is within a face, and any rows have it
  (`CellScheme.Rows.cappedLift_of_fst_eq`); otherwise `X.1` is a proper subset of `Y.1`, so the
  grade `X.2` is below `n`, every cell below `X` or `(Y.1, X.2)` is kept, and the lift of `S`
  pulls back (`CellScheme.Rows.CappedLift.comap`).

For a stage type the labels are kept (`StageType.partBelowFullGrade`), and the faces along
embeddings onto proper subsets are unchanged (`StageType.restrictFace_partBelowFullGrade`): a cell
visible through such an embedding has scope of fewer than `n` points, hence grade below `n`.

So every legal stage type on `n` points with a face `t` along a proper embedding gives a stage type
legal below the full grade with the same face, to which the apex (`StageType.addApex`) or a tied
apex (`StageType.addTiedApex`) can be added.  This replaces the completion below the full grade
wherever only some legal type with a prescribed proper face is needed: there the coatom extension
property (`StageType.HasCoatomExtensions`) suffices.

## Placement

Layer 3 of `roadmap/README.md` (3.1, (R6): forcing donors from the plain form).
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Scheme

variable {n : ℕ} (S : Scheme.{u} n)

/-! ### The cells below the full grade -/

/-- The cells of `S` of grade below `n`. -/
def cellsBelowFullGrade : Finset (Fin S.card) := {d | S.toCellScheme.grade d < n}

/-- A cell is below the full grade exactly when its grade is below `n`. -/
@[simp] theorem mem_cellsBelowFullGrade {d : Fin S.card} :
    d ∈ S.cellsBelowFullGrade ↔ S.toCellScheme.grade d < n := by
  simp [cellsBelowFullGrade]

/-- The enumeration in increasing order of the cells of grade below `n`. -/
noncomputable def embBelowFullGrade : Fin #S.cellsBelowFullGrade ↪o Fin S.card :=
  S.cellsBelowFullGrade.orderEmbOfFin rfl

/-- The enumerated cells have grade below `n`. -/
theorem grade_embBelowFullGrade_lt (i : Fin #S.cellsBelowFullGrade) :
    S.toCellScheme.grade (S.embBelowFullGrade i) < n :=
  S.mem_cellsBelowFullGrade.mp (S.cellsBelowFullGrade.orderEmbOfFin_mem rfl i)

/-- Every cell of grade below `n` is enumerated. -/
theorem mem_range_embBelowFullGrade {d : Fin S.card} (hd : S.toCellScheme.grade d < n) :
    d ∈ Set.range S.embBelowFullGrade := by
  rw [embBelowFullGrade, range_orderEmbOfFin]
  exact mem_coe.mpr (S.mem_cellsBelowFullGrade.mpr hd)

/-- **The cells below the full grade form a lower embedding**: every cell below a cell of grade
below `n` has grade below `n`. -/
theorem isLowerEmbedding_embBelowFullGrade :
    (S.toCellScheme.reindex S.embBelowFullGrade).IsLowerEmbedding S.toCellScheme
      S.embBelowFullGrade where
  injective := S.embBelowFullGrade.injective
  grade_eq _ := rfl
  le_iff _ _ := Iff.rfl
  mem_range t _ hd := S.mem_range_embBelowFullGrade (lt_of_le_of_lt hd.2
    (S.grade_embBelowFullGrade_lt t))

/-- The **part below the full grade** of `S`: the cells of grade below `n`, in their order, with
their scopes, grades, and rows, and the faces of `S`. -/
noncomputable def partBelowFullGrade : Scheme.{u} n where
  card := #S.cellsBelowFullGrade
  toCellScheme := S.toCellScheme.reindex S.embBelowFullGrade
  rows := S.rows.comap S.isLowerEmbedding_embBelowFullGrade

/-- Below a pair of grade below `n`, the cells of the part below the full grade are the cells
of `S`. -/
theorem image_embBelowFullGrade_below {X : Finset (Fin n) × ℕ} (hX : X.2 < n) :
    S.embBelowFullGrade '' (S.toCellScheme.reindex S.embBelowFullGrade).below X =
      S.toCellScheme.below X := by
  ext d
  refine ⟨fun ⟨i, hi, hid⟩ ↦ hid ▸ hi, fun hd ↦ ?_⟩
  obtain ⟨i, rfl⟩ := S.mem_range_embBelowFullGrade (lt_of_le_of_lt hd.2 hX)
  exact ⟨i, hd, rfl⟩

/-- **The part below the full grade of a legal scheme is legal below the full grade.** -/
theorem IsLegal.isLegalBelowFullGrade_partBelowFullGrade (hS : S.IsLegal) :
    S.partBelowFullGrade.IsLegalBelowFullGrade where
  isWellFormed := ⟨hS.isWellFormed.ground_eq, hS.isWellFormed.isWellFormed.reindex _⟩
  isCoded _ _ := hS.isCoded _ _
  isConsistent := hS.isConsistent.comap S.isLowerEmbedding_embBelowFullGrade
  isBountiful := by
    refine CellScheme.Rows.isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY h ↦ ?_
    by_cases hXY : X.1 = Y.1
    · exact CellScheme.Rows.cappedLift_of_fst_eq _ hXY
    -- `X.1` is a proper subset of `Y.1`, so its grade is below `n`.
    have hlt : X.2 < n := by
      have hss : X.1 ⊂ Y.1 := ssubset_of_subset_of_ne h.1 hXY
      have h1 := card_lt_card hss
      have h2 : #Y.1 ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
      exact lt_of_le_of_lt hX.2.2 (lt_of_lt_of_le h1 h2)
    have hY' : (Y.1, X.2) ∈ S.toCellScheme.gradedFaces :=
      ⟨hY.1, hX.2.1, hX.2.2.trans (card_le_card h.1)⟩
    exact (hS.isBountiful hX hY' ⟨h.1, le_rfl⟩).comap S.isLowerEmbedding_embBelowFullGrade
      (S.image_embBelowFullGrade_below hlt) (S.image_embBelowFullGrade_below hlt) le_rfl
  grade_lt := S.grade_embBelowFullGrade_lt
  exists_gradedIndex_eq X hX hXn := by
    obtain ⟨d, hd⟩ := hS.isComplete X hX
    have hdn : S.toCellScheme.grade d < n := by rw [← hd] at hXn; exact hXn
    obtain ⟨i, rfl⟩ := S.mem_range_embBelowFullGrade hdn
    exact ⟨i, hd⟩

end Scheme

namespace StageType

variable {α : Ordinal.{u}} {n m : ℕ} (t : StageType.{u} α n)

/-- The **part below the full grade** of a stage type: the part below the full grade of its scheme
(`Scheme.partBelowFullGrade`), with the labels of the cells kept. -/
noncomputable def partBelowFullGrade : StageType.{u} α n where
  toScheme := t.toScheme.partBelowFullGrade
  label := t.label ∘ t.toScheme.embBelowFullGrade
  isWellFormed := ⟨t.isWellFormed.ground_eq, t.isWellFormed.isWellFormed.reindex _⟩
  isCoded _ _ := t.isCoded _ _
  isLawful := t.isLawful.comap t.toScheme.isLowerEmbedding_embBelowFullGrade
  atStage _ := t.atStage _

/-- The label of a cell of the part below the full grade is its label in `t`. -/
@[simp] theorem partBelowFullGrade_label (i : Fin t.partBelowFullGrade.card) :
    t.partBelowFullGrade.label i = t.label (t.toScheme.embBelowFullGrade i) := rfl

variable {t}

/-- **The part below the full grade of a legal stage type is legal below the full grade.** -/
theorem IsLegal.isLegalBelowFullGrade_partBelowFullGrade (ht : t.IsLegal) :
    t.partBelowFullGrade.IsLegalBelowFullGrade :=
  Scheme.IsLegal.isLegalBelowFullGrade_partBelowFullGrade t.toScheme ht

variable (t) in
/-- **The proper faces of the part below the full grade are those of `t`**: along an embedding
whose image is not the whole ground set, the face maps agree, including definedness. -/
theorem restrictFace_partBelowFullGrade (f : Fin m ↪ Fin n) (hf : univ.map f ≠ univ) :
    restrictFace f t.partBelowFullGrade = restrictFace f t := by
  refine (restrictFace_eq_of_strictMono (t := t) (s := t.partBelowFullGrade) f
    (φ := t.toScheme.embBelowFullGrade) t.toScheme.embBelowFullGrade.strictMono
    t.toScheme.isLowerEmbedding_embBelowFullGrade (fun _ ↦ rfl) rfl rfl rfl (fun _ ↦ rfl)
    fun z hz ↦ ?_).symm
  refine t.toScheme.mem_range_embBelowFullGrade ?_
  -- a cell visible through `f` has scope inside the proper subset `univ.map f`
  have hsub : t.toCellScheme.scope z ⊆ univ.map f := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hz (mem_coe.mpr hx)
    exact mem_map_of_mem _ (mem_univ y)
  have hlt : #(univ.map f) < n := by
    have h := card_lt_card (ssubset_univ_iff.mpr hf)
    rwa [card_univ, Fintype.card_fin] at h
  exact lt_of_le_of_lt (t.isWellFormed.isWellFormed.grade_le_card z)
    (lt_of_le_of_lt (card_le_card hsub) hlt)

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Extension.ForcingDonorsCoatom
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Normalization
-- import VaughtConjecture.Extension.FamilyCofaces
-- import VaughtConjecture.Extension.ForcingDonors
-- import VaughtConjecture.Extension.PartBelowFullGrade
-- import VaughtConjecture.Extension.TiedApex

/-!
# Forcing donors from the coatom extension property

Roadmap, Layer 3 (the finite construction for forcing donors), for Layer 4, output 2
(`ForcingDonors`, in `VaughtConjecture.Continuation.Normalization`); semantic contract, items 3–4.

Write `λ_η = blockStage η`.  **The coatom extension property at `λ_{η+1}` implies the forcing-donor
property at `η`** (`forcingDonors_of_hasCoatomExtensions`), at every input: every arity `k`, every
cell, every threshold.  Hence the coatom extension property with apex implies it too
(`forcingDonors_of_hasApexCoatomExtensions`).  So `ForcingDonors ξ` for all `ξ < ω₁` follows from
`StageType.HasCoatomExtensions (blockStage (ξ + 1))` for all `ξ < ω₁`
(`forcingDonors_of_forall_hasCoatomExtensions`), hence from
`StageType.HasApexCoatomExtensions (blockStage η)` for all `η < ω₁`
(`forcingDonors_of_forall_hasApexCoatomExtensions`).  The construction uses no completion below the
full grade, no tie at an intermediate grade, and nothing about the stage beyond its being a block
stage.

**Forcing through the row of a cell** (`StageType.forcesThreshold_of_row_le_of_grade_le`, in
`VaughtConjecture.Stage.Threshold`).  Let `C` and `x` be cells of `q` labelled the formal top, with
`x` and the cell `e` carrying `d` both below `C`.  If the row of `C` is at most as large at `x` as
at `e`, and the grade of `e` is at most that of `x`, then `(q, f)` forces at `d` every threshold up
to the grades of `C` and `x`.  Locality of a lift `Q` at `C` gives
`min (Q x) (Q C) ≤ min (Q e) (Q C)` (`Label.TransformsTo.le_of_le`: monotone in the row, antitone
in the grade), and the order law bounds `Q x` and `Q C` from below.  For `x = C` this is the tie
(`StageType.forcesThreshold_of_row_le`).  Here `x` need not lie above `e`: the bound reaches `e`
through the row of `C`, and the grade of `C` may exceed the label offset of `d`.

**At the apex** (`StageType.forcesThreshold_addApex_of_label_le`).  The row of the apex
(`StageType.addApex`) is the coded copy of the labels, monotone in the labels
(`Label.monotone_blockEncode`).  So if `t` is legal below the full grade, `f` is proper, and a cell
`x` of `t` with label at least `λ_η` and at most the label of `e` has grade at least that of `e`,
then the apex added to `t`, reduced to `λ_η`, forces the grade of `x` at `d`.

**The donor.**  Let `t` be legal at `λ_{η+1}` on `k` points, `d` a cell reducing to the formal top,
and `λ_η + n ≤ q(d)`.  If `n` is at most the grade of `d`, the type `t` itself forces `n` (the order
law).  Otherwise:

1. a legal stage type `U` on `n` points has a cell `x` of grade `n` labelled exactly `λ_η + n`
   (`StageType.exists_isLegal_grade_label_coe_add`): a legal one-point type labelled `λ_η + n`
   (`StageType.exists_onePoint_label`), padded by one-point extensions over the empty face to `n`
   points (`StageType.exists_isLegal_restrictFace_castLEEmb`), cut to its part below the full grade
   (`StageType.partBelowFullGrade`), and closed by the tied apex at the cell labelled `λ_η + n`
   (`StageType.addTiedApex`);
2. `t` and `U` are amalgamated over the empty face (`StageType.exists_amalgam`), padded by one
   point, and cut to the part below the full grade; along the (now proper) faces of `t` and `U`
   nothing changes (`StageType.restrictFace_partBelowFullGrade`);
3. the apex is added.  The cell `e` carrying `d` has grade below `n` and label `q(d) ≥ λ_η + n`;
   the copy of `x` has grade `n` and label `λ_η + n`; so the apex forces `n` at `d`.

Steps 1 and 2 use the coatom extension property through one-point extensions
(`StageType.exists_extension`) and amalgams (`StageType.exists_amalgam`); step 3 uses
nothing.  The two constructions on a legal type with a proper face, the tied apex at a cell of the
face (`StageType.exists_isLegal_tiedApex`) and the apex forcing through the row
(`StageType.exists_donor_addApex_of_isLegal`), are stated separately.

**What this settles.**  Every input of `ForcingDonors η` has a donor once
`StageType.HasCoatomExtensions (blockStage (η + 1))` holds.  The inputs that no tie of full grade
can serve (`grade d < n ≤ j ≤ #(scope d)`, where `q(d) = λ_η + j`; see
`VaughtConjecture.Extension.ForcingDonors`) are served through `x`, so no completion with a tie at
an intermediate grade is needed.

**Unconditionally** (`ForcingDonorsUpTo η k M`: the inputs on `k` points at the thresholds `n ≤ M`;
`ForcingDonors η` is this at every `k` and `M`, `forcingDonors_iff_forall_forcingDonorsUpTo`):
one-point inputs up to `4` (`forcingDonorsUpTo_one_four`), and two-point inputs up to `4`
(`forcingDonorsUpTo_two_four`).  For two points at `n ≤ 2` the same apex row works over completions
at the arities `0` and `1` (`exists_forcingDonor_twoPoint_le_two`): `U` is the tied apex over the
completion of the first point of `t` with a one-point type labelled `λ_η + 2`, and `t` and `U` are
the two coatom types of a seed over the first point.  Beyond, the construction needs coatom
extensions at the arity `3` and above, which are compiled (`StageType.hasCoatomExtensions`), so
forcing donors hold at every block index (`forcingDonors_blockStage`).

## Placement

Layer 3 of `roadmap/README.md` (3.1, (R6): forcing donors from the plain form).
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

/-! ### Forcing at the apex -/

section Apex

variable {α : Ordinal.{u}} {n : ℕ} {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade)
  (hn : 0 < n)

/-- **The apex forces through its row.**  If `t` restricts to `p` along a proper face `f`, the cell
`d` of `p` is carried to `e`, and a cell `x` of `t` with label at least `β` (zero or a limit) and at
most the label of `e` has grade at least that of `e`, then the reduction to `β` of `t` with the
apex added forces the grade of `x` at `d`. -/
theorem forcesThreshold_addApex_of_label_le {β : Ordinal.{u}} (hβ : Order.IsSuccPrelimit β)
    {k : ℕ} {f : Fin k ↪ Fin n} (hf : univ.map f ≠ univ) {p : StageType.{u} α k}
    (hfp : restrictFace f t = some p) {d : Fin p.card} {e x : Fin t.card}
    (hde : ∀ i : Fin (t.toScheme.comap f).card, (i : ℕ) = d → t.cellMap f i = e)
    (hβx : (β : Label.{u}) ≤ t.label x) (hxe : t.label x ≤ t.label e)
    (hgrade : t.toCellScheme.grade e ≤ t.toCellScheme.grade x) :
    ForcesThreshold α hβ ((t.addApex ht hn).reduce hβ) f (p.reduce hβ) d
      (t.toCellScheme.grade x) := by
  set D := t.addApex ht hn
  have hfp' : restrictFace f (D.reduce hβ) = some (p.reduce hβ) := by
    rw [restrictFace_reduce, restrictFace_addApex ht hn f hf, hfp, Option.map_some]
  -- the reduction keeps the scheme, which is `appendFullCellScheme` by definition
  have hgr (z : Fin t.card) :
      (D.reduce hβ).toCellScheme.grade z.castSucc = t.toCellScheme.grade z := by
    change (t.toScheme.appendFullCellScheme n).grade z.castSucc = _
    exact Scheme.appendFullCellScheme_grade_castSucc _ _ z
  have hbelow (z : Fin t.card) : z.castSucc ∈ (D.reduce hβ).toCellScheme.below
      ((D.reduce hβ).toCellScheme.gradedIndex (Fin.last _)) := by
    change (t.toScheme.appendFullCellScheme n).gradedIndex z.castSucc ≤
      (t.toScheme.appendFullCellScheme n).gradedIndex (Fin.last _)
    rw [Scheme.appendFullCellScheme_gradedIndex_castSucc,
      Scheme.appendFullCellScheme_gradedIndex_last]
    exact ⟨subset_univ _, (ht.grade_lt z).le⟩
  refine forcesThreshold_of_row_le_of_grade_le (q := D.reduce hβ) (C := Fin.last _)
    (x := x.castSucc) (e := e.castSucc) hfp' (fun i hi ↦ ?_) ?_ ?_ (hbelow x) (hbelow e) ?_
    (by rw [hgr, hgr]; exact hgrade) ?_ (by rw [hgr])
  · have hlt : (i : ℕ) < (t.toScheme.comap f).card := by
      obtain ⟨hf', rfl⟩ := (restrictFace_eq_some_iff t f).mp hfp
      exact hi ▸ d.2
    -- the reduction keeps the scheme, hence the cell map
    change D.toScheme.cellMap f i = e.castSucc
    rw [Scheme.cellMap_eq_of_strictMono_of_mem_range (S := t.toScheme) (T := D.toScheme) f
      Fin.strictMono_castSucc (Scheme.appendFullCellScheme_scope_castSucc _ _)
      (mem_range_castSucc_of_addApex ht hn f hf) (i := ⟨i, hlt⟩) rfl, hde ⟨i, hlt⟩ hi]
  · -- the reduced label of the apex is `Label.reduce β ⊤` (`reduce_label`)
    exact Label.reduce_eq_top_iff.mpr ((addApex_label_last ht hn).symm ▸ le_top)
  · exact Label.reduce_eq_top_iff.mpr (hβx.trans_eq (addApex_label_castSucc ht hn x).symm)
  · -- the reduction keeps the rows; both entries are read in the row of the apex
    refine le_of_eq_of_le (Scheme.appendFullCell_row_last (h := ht.not_le) _)
      (le_of_le_of_eq ?_ (Scheme.appendFullCell_row_last (h := ht.not_le) _).symm)
    rw [apexRow_castSucc, apexRow_castSucc]
    exact monotone_blockEncode hxe
  · -- the grade of the apex is `n`, above every grade of `t`
    rw [show (D.reduce hβ).toCellScheme.grade (Fin.last _) = n from
      Scheme.appendFullCellScheme_grade_last _ _]
    exact (ht.grade_lt x).le

end Apex

/-! ### Two constructions on a legal type -/

section Constructions

variable {α : Ordinal.{u}} {k l N : ℕ}

/-- **A cell of full grade tied to a cell of a proper face.**  If `W` is legal on `N` points, `r`
is its face along a proper face `h`, and the label of the cell `i` of `r` is self-visible at `N`,
then some legal `U` on `N` points has the proper faces of `W` and a cell of grade `N` labelled as
`i`: the tied apex over the part of `W` below the full grade. -/
theorem exists_isLegal_tiedApex {W : StageType.{u} α N} (hW : W.IsLegal) {h : Fin l ↪ Fin N}
    (hh : univ.map h ≠ univ) {r : StageType.{u} α l} (hhr : restrictFace h W = some r)
    (i : Fin r.card) (hv : IsSelfVisible N (r.label i)) :
    ∃ U : StageType.{u} α N, U.IsLegal ∧
      (∀ {k : ℕ} (g : Fin k ↪ Fin N), univ.map g ≠ univ → restrictFace g U = restrictFace g W) ∧
      ∃ x : Fin U.card, U.toCellScheme.grade x = N ∧ U.label x = r.label i := by
  have hN := pos_of_univ_map_ne hh
  set T := W.partBelowFullGrade
  have hT := hW.isLegalBelowFullGrade_partBelowFullGrade
  obtain ⟨j, -, hjl, -⟩ := exists_cellMap_of_restrictFace_eq
    ((restrictFace_partBelowFullGrade W h hh).trans hhr) i
  have he : IsSelfVisible N (T.label (T.cellMap h j)) := hjl ▸ hv
  exact ⟨T.addTiedApex hT he hN, isLegal_addTiedApex hT he hN,
    fun g hg ↦ (restrictFace_addTiedApex hT he hN g hg).trans
      (restrictFace_partBelowFullGrade W g hg),
    Fin.last _, Scheme.appendFullCellScheme_grade_last _ _,
    (addTiedApex_label_last hT he hN).trans hjl⟩

/-- **A donor from a legal type with two proper faces.**  If `W` is legal on `N` points with faces
`t` and `U` along proper faces `g` and `h`, and a cell `x` of `U` with label at least `β` (zero or a
limit) and at most the label of the cell `d` of `t` has grade at least that of `d`, then the apex
over the part of `W` below the full grade is a legal `D` with `t` as its face along `g`, whose
reduction to `β` forces the grade of `x` at `d`. -/
theorem exists_donor_addApex_of_isLegal {β : Ordinal.{u}} (hβ : Order.IsSuccPrelimit β)
    {W : StageType.{u} α N} (hW : W.IsLegal) {g : Fin k ↪ Fin N} (hg : univ.map g ≠ univ)
    {t : StageType.{u} α k} (hgt : restrictFace g W = some t) {h : Fin l ↪ Fin N}
    (hh : univ.map h ≠ univ) {U : StageType.{u} α l} (hhU : restrictFace h W = some U)
    {d : Fin t.card} {x : Fin U.card} (hβx : (β : Label.{u}) ≤ U.label x)
    (hxd : U.label x ≤ t.label d) (hgrade : t.toCellScheme.grade d ≤ U.toCellScheme.grade x) :
    ∃ D : StageType.{u} α N, D.IsLegal ∧ restrictFace g D = some t ∧
      ForcesThreshold α hβ (D.reduce hβ) g (t.reduce hβ) d (U.toCellScheme.grade x) := by
  have hN := pos_of_univ_map_ne hg
  set T := W.partBelowFullGrade
  have hT := hW.isLegalBelowFullGrade_partBelowFullGrade
  have hTt : restrictFace g T = some t := (restrictFace_partBelowFullGrade W g hg).trans hgt
  have hTU : restrictFace h T = some U := (restrictFace_partBelowFullGrade W h hh).trans hhU
  obtain ⟨jd, hjd, hjdl, hjdg⟩ := exists_cellMap_of_restrictFace_eq hTt d
  obtain ⟨jx, -, hjxl, hjxg⟩ := exists_cellMap_of_restrictFace_eq hTU x
  refine ⟨T.addApex hT hN, isLegal_addApex hT hN, (restrictFace_addApex hT hN g hg).trans hTt, ?_⟩
  have hF := forcesThreshold_addApex_of_label_le hT hN hβ hg hTt (e := T.cellMap g jd)
    (x := T.cellMap h jx) (fun i hi ↦ congrArg (T.cellMap g) (Fin.ext (hi.trans hjd.symm)))
    (hjxl ▸ hβx) (by rw [hjxl, hjdl]; exact hxd) (by rw [hjdg, hjxg]; exact hgrade)
  rwa [hjxg] at hF

end Constructions

/-! ### Legal types with a prescribed proper face, from coatom extensions -/

section Padding

variable {α : Ordinal.{u}} {k N : ℕ}

/-- **A legal type with a cell of full grade labelled `β + n`**, for `2 ≤ n`, `β` zero or a limit,
and `β + n < α`, under the coatom extension property: a legal one-point type labelled `β + n`,
padded to `n` points, cut to its part below the full grade, and closed by the tied apex at the cell
labelled `β + n`. -/
theorem exists_isLegal_grade_label_coe_add (hext : HasCoatomExtensions.{u} α) {β : Ordinal.{u}}
    (hβ : Order.IsSuccPrelimit β) {n : ℕ} (hn : 2 ≤ n) (hlt : β + n < α) :
    ∃ U : StageType.{u} α n, U.IsLegal ∧ ∃ x : Fin U.card, U.toCellScheme.grade x = n ∧
      U.label x = ((β + n : Ordinal.{u}) : Label.{u}) := by
  obtain ⟨t₁, ht₁, i₁, -, hi₁⟩ :=
    exists_onePoint_label (α := α) (isSelfVisible_coe_add hβ (by omega : 1 ≤ n)) hlt
  obtain ⟨V, hV, hVt⟩ := exists_isLegal_restrictFace_castLEEmb hext ht₁ (by omega : 1 ≤ n)
  obtain ⟨U, hU, -, x, hx, hxl⟩ := exists_isLegal_tiedApex hV (univ_map_castLEEmb_ne (by omega))
    hVt i₁ (by rw [hi₁]; exact isSelfVisible_coe_add hβ le_rfl)
  exact ⟨U, hU, x, hx, hxl.trans hi₁⟩

end Padding

end StageType

/-! ### Forcing donors -/

section Forcing

variable {η : Ordinal.{u}}

/-- **The coatom extension property at `λ_{η+1}` gives forcing donors at `η`**, at every input:
the order law when the threshold is at most the grade of the cell, and otherwise the apex over
the amalgam of the input with a legal type carrying a cell of grade `n` labelled `λ_η + n`, which
forces `n` through the row of the apex. -/
theorem forcingDonors_of_hasCoatomExtensions
    (hext : StageType.HasCoatomExtensions.{u} (blockStage (η + 1))) : ForcingDonors.{u} η := by
  intro k t ht d hd n hn
  have hβ := isSuccPrelimit_blockStage η
  -- The order law.
  by_cases hgd : n ≤ (t.reduce hβ).toCellScheme.grade d
  · exact ⟨k, t, Function.Embedding.refl _, ht, StageType.restrictFace_refl t,
      StageType.forcesThreshold_of_le_grade (StageType.restrictFace_refl _) hd hgd⟩
  rw [not_le] at hgd
  have hgd' : t.toCellScheme.grade d < n := hgd
  have hn2 : 2 ≤ n := lt_of_le_of_lt (t.isWellFormed.isWellFormed.grade_pos d) hgd'
  -- 1. A legal type `U` on `n` points with a cell `xU` of grade `n` labelled `λ_η + n`.
  obtain ⟨U, hU, xU, hxUg, hxUl⟩ :=
    StageType.exists_isLegal_grade_label_coe_add hext hβ hn2 (coe_add_lt_blockStage_add_one n)
  -- 2. The amalgam of `t` and `U` over the empty face, padded by one point.
  obtain ⟨p₀, hp₀⟩ := Option.isSome_iff_exists.mp
    (t.isSome_restrictFace_of_zero (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin k))
  obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp
    (U.isSome_restrictFace_of_zero (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin n))
  rw [StageType.eq_of_zero q₀ p₀] at hq₀
  obtain ⟨N, W, i, j, hW, hWt, hWU, -⟩ := StageType.exists_amalgam hext ht hU hp₀ hq₀
  obtain ⟨W', hW', hW'W⟩ := StageType.exists_extension hext hW
  -- the faces of `t` and `U` miss the last point
  have hproper {l : ℕ} (g : Fin l ↪ Fin N) : univ.map (g.trans Fin.castSuccEmb) ≠ univ :=
    fun h ↦ by
      have hmem := mem_univ (Fin.last N)
      rw [← h, mem_map] at hmem
      obtain ⟨y, -, hy⟩ := hmem
      exact Fin.castSucc_ne_last _ hy
  -- 3. The apex over the part below the full grade.
  obtain ⟨D, hD, hDt, hF⟩ := StageType.exists_donor_addApex_of_isLegal hβ hW' (hproper i)
    ((StageType.restrictFace_trans _ _ _ hW'W).symm.trans hWt) (hproper j)
    ((StageType.restrictFace_trans _ _ _ hW'W).symm.trans hWU) (d := d) (x := xU)
    (by rw [hxUl]; exact Label.coe_le_coe_add _ _) (by rw [hxUl]; exact hn)
    (by rw [hxUg]; exact hgd'.le)
  exact ⟨N + 1, D, _, hD, hDt, by rwa [hxUg] at hF⟩

/-- **The coatom extension property with apex at `λ_{η+1}` gives forcing donors at `η`.** -/
theorem forcingDonors_of_hasApexCoatomExtensions
    (hext : StageType.HasApexCoatomExtensions.{u} (blockStage (η + 1))) : ForcingDonors.{u} η :=
  forcingDonors_of_hasCoatomExtensions hext.hasCoatomExtensions

/-- **Forcing donors at every countable block index from the coatom extension property at every
countable successor block stage**: `ForcingDonors ξ` for `ξ < ω₁` follows from
`StageType.HasCoatomExtensions (blockStage (ξ + 1))` for `ξ < ω₁`. -/
theorem forcingDonors_of_forall_hasCoatomExtensions
    (hext : ∀ ξ < Ordinal.omega 1, StageType.HasCoatomExtensions.{0} (blockStage (ξ + 1))) :
    ∀ ξ < Ordinal.omega 1, ForcingDonors.{0} ξ := fun ξ hξ ↦
  forcingDonors_of_hasCoatomExtensions (hext ξ hξ)

/-- **Forcing donors at every countable block index from the coatom extension property with apex
at every countable block stage**: the hypothesis `ForcingDonors ξ` for `ξ < ω₁` follows from
`StageType.HasApexCoatomExtensions (blockStage η)` for `η < ω₁`, at `η = ξ + 1`. -/
theorem forcingDonors_of_forall_hasApexCoatomExtensions
    (hext : ∀ η < Ordinal.omega 1, StageType.HasApexCoatomExtensions.{0} (blockStage η)) :
    ∀ ξ < Ordinal.omega 1, ForcingDonors.{0} ξ := fun _ hξ ↦
  forcingDonors_of_hasApexCoatomExtensions (hext _ ((Cardinal.isSuccLimit_omega 1).succ_lt hξ))

end Forcing

/-! ### Unconditional cases through the apex row -/

section Unconditional

variable {η : Ordinal.{u}}

/-- **Forcing donors for two-point types at the thresholds `n ≤ 2`, unconditionally**, including
the inputs no tie serves (a cell of grade `1` and scope `{0, 1}` labelled exactly `λ_η + 2`, at
the threshold `2`).  Beyond the order law, `n = 2` and the cell has grade `1`.  With `p` the first
point of `t`: the completion of the seed of `p` and a one-point type labelled `λ_η + 2`, with a cell
of grade `2` tied to that label, gives a legal `U` on two points with first point `p`; the
completion of the seed of `t` and `U` (at the arity `1`) has `t` and `U` as proper faces, and the
apex over its part below the full grade forces `2` through the copy of the tied cell. -/
theorem exists_forcingDonor_twoPoint_le_two (t : StageType.{u} (blockStage (η + 1)) 2)
    (ht : t.IsLegal) (d : Fin t.card) (hd : (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤)
    (n : ℕ) (hn : ((blockStage η + n : Ordinal.{u}) : Label.{u}) ≤ t.label d) (hn2 : n ≤ 2) :
    ∃ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin 2 ↪ Fin m),
      D.IsLegal ∧ StageType.restrictFace g D = some t ∧
      StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
        (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η))
          d n := by
  have hβ := isSuccPrelimit_blockStage η
  have hα := isSuccPrelimit_blockStage (η + 1)
  -- The order law.
  by_cases hgd : n ≤ (t.reduce hβ).toCellScheme.grade d
  · exact ⟨2, t, Function.Embedding.refl _, ht, StageType.restrictFace_refl t,
      StageType.forcesThreshold_of_le_grade (StageType.restrictFace_refl _) hd hgd⟩
  rw [not_le] at hgd
  have hgd' : t.toCellScheme.grade d < n := hgd
  have hn' : n = 2 := by have := t.isWellFormed.isWellFormed.grade_pos d; omega
  subst hn'
  -- The first point `p` of `t`, and a one-point type `t₁` labelled `λ_η + 2`.
  obtain ⟨p, hp⟩ := StageType.exists_restrictFace_castSuccEmb_of_two t
  have hpl : p.IsLegal := ht.restrictFace _ hp
  obtain ⟨t₁, ht₁, i₁, -, hi₁⟩ := StageType.exists_onePoint_label (α := blockStage (η + 1))
    (isSelfVisible_coe_add hβ (by omega : 1 ≤ 2)) (coe_add_lt_blockStage_add_one 2)
  obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.mp (p.isSome_restrictFace_of_zero Fin.castSuccEmb)
  obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.mp (t₁.isSome_restrictFace_of_zero Fin.castSuccEmb)
  rw [StageType.eq_of_zero e₁ e₀] at he₁
  -- `U`: first point `p`, and a cell `x` of grade `2` labelled `λ_η + 2`.
  obtain ⟨F₀⟩ := Seed.nonempty_completionBelowFullGrade_of_le_two
    (Seed.ofCoatoms hpl ht₁ he₀ he₁) (by omega)
  obtain ⟨U, hU, hUW, x, hx, hxl⟩ := StageType.exists_isLegal_tiedApex (r := t₁)
    (F₀.isLegal_completion hα) Coatom.univ_map_right_ne (F₀.restrictFace_right_completion hα) i₁
    (by rw [hi₁]; exact isSelfVisible_coe_add hβ le_rfl)
  have hUp : StageType.restrictFace Fin.castSuccEmb U = some p :=
    (hUW _ Coatom.univ_map_left_ne).trans (F₀.restrictFace_left_completion hα)
  -- The completion of the seed of `t` and `U`, and the apex over it.
  obtain ⟨F⟩ := Seed.nonempty_completionBelowFullGrade_of_le_two
    (Seed.ofCoatoms ht hU hp hUp) (by omega)
  obtain ⟨D, hD, hDt, hF⟩ := StageType.exists_donor_addApex_of_isLegal (t := t) (U := U) hβ
    (F.isLegal_completion hα) Coatom.univ_map_left_ne (F.restrictFace_left_completion hα)
    Coatom.univ_map_right_ne (F.restrictFace_right_completion hα) (d := d) (x := x)
    (by rw [hxl, hi₁]; exact Label.coe_le_coe_add _ _) (by rw [hxl, hi₁]; exact hn)
    (by rw [hx]; exact hgd'.le)
  exact ⟨3, D, _, hD, hDt, by rwa [hx] at hF⟩

end Unconditional

/-! ### Forcing donors by arity and threshold -/

section UpTo

/-- **Forcing donors on `k` points up to the threshold `M`**: the inputs of `ForcingDonors η` on
`k` points at the thresholds `n ≤ M`. -/
def ForcingDonorsUpTo (η : Ordinal.{u}) (k M : ℕ) : Prop :=
  ∀ t : StageType.{u} (blockStage (η + 1)) k, t.IsLegal → ∀ d : Fin t.card,
    (t.reduce (isSuccPrelimit_blockStage η)).label d = ⊤ → ∀ n ≤ M,
      ((blockStage η + n : Ordinal.{u}) : Label.{u}) ≤ t.label d →
        ∃ (m : ℕ) (D : StageType.{u} (blockStage (η + 1)) m) (g : Fin k ↪ Fin m),
          D.IsLegal ∧ StageType.restrictFace g D = some t ∧
          StageType.ForcesThreshold (blockStage (η + 1)) (isSuccPrelimit_blockStage η)
            (D.reduce (isSuccPrelimit_blockStage η)) g (t.reduce (isSuccPrelimit_blockStage η)) d n

variable {η : Ordinal.{u}}

/-- `ForcingDonors η` is `ForcingDonorsUpTo η k M` at every arity `k` and every bound `M`. -/
theorem forcingDonors_iff_forall_forcingDonorsUpTo :
    ForcingDonors.{u} η ↔ ∀ k M, ForcingDonorsUpTo.{u} η k M :=
  ⟨fun hF _ _ t ht d hd n _ hn ↦ hF t ht d hd n hn,
    fun hF k t ht d hd n hn ↦ hF k n t ht d hd n le_rfl hn⟩

/-- **One-point inputs up to the threshold `4`, unconditionally**
(`exists_forcingDonor_onePoint`). -/
theorem forcingDonorsUpTo_one_four : ForcingDonorsUpTo.{u} η 1 4 :=
  fun t ht d hd n hn4 hn ↦ exists_forcingDonor_onePoint t ht d hd n hn hn4

/-- **Two-point inputs up to the threshold `4`, unconditionally**: through the apex row for
`n ≤ 2` (`exists_forcingDonor_twoPoint_le_two`), through the doubling chain for `n ∈ {3, 4}`
(`exists_forcingDonor_twoPoint`). -/
theorem forcingDonorsUpTo_two_four : ForcingDonorsUpTo.{u} η 2 4 := by
  intro t ht d hd n hn4 hn
  rcases le_or_gt n 2 with h2 | h2
  · exact exists_forcingDonor_twoPoint_le_two t ht d hd n hn h2
  · exact exists_forcingDonor_twoPoint t ht d hd n (by rwa [max_eq_left (by omega : 3 ≤ n)]) hn4

/-- **Every arity and threshold under the coatom extension property** at `λ_{η+1}`. -/
theorem forcingDonorsUpTo_of_hasCoatomExtensions
    (hext : StageType.HasCoatomExtensions.{u} (blockStage (η + 1))) (k M : ℕ) :
    ForcingDonorsUpTo.{u} η k M :=
  forcingDonors_iff_forall_forcingDonorsUpTo.mp (forcingDonors_of_hasCoatomExtensions hext) k M

end UpTo

end VaughtConjecture

end

-- VaughtConjecture.Extension.PrescribedFullRows
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.PinnedExtension
-- import VaughtConjecture.Realization.Model

/-!
# Prescribed rows at the cells of full scope

Roadmap, Layer 3, 3.4 (the receiving rows (R1)–(R4) and their finite hypotheses) and 3.1 (the
completion of the coatom amalgam, (R6)); semantic contract, items 3 and 5.

**The setting.**  Let `t'` be a stage type on `k` points and `d` a stage type on `n + 1` points
whose face along the first `n` points is the face `t` of `t'` along `h : Fin n ↪ Fin k`.  A
one-point extension `D` of `t'` *carries* `d` when its face along `extendByLast h` is `d`.  The
cells of `D` of graded index `(univ, g)` are its **cells of full scope**; the cells of `t'` and of
`d` are its **known cells** (`StageType.KnownCell`).  A **full-row prescription**
(`StageType.FullRowPrescription`) is, for every grade `g`, a condition `Φ g r w` on the readings
`r` of the known cells and the reading `w` of the cell itself by a cell of graded index
`(univ, g)`.  A scheme **extends `t'` and `d` with the rows prescribed by `Φ`**
(`StageType.ExtendsWithPrescribedRows`) when its faces are the schemes of `t'` and `d` and every
cell of full scope meets `Φ`; a **prescribed extension** (`StageType.IsPrescribedExtension`) is a
legal one-point extension of `t'` carrying `d` on such a scheme.  Since the condition concerns the
scheme, at a stage that is zero or a limit (`Order.IsSuccPrelimit α`) a model realizes over every
occurrence of type `t'`, by generalized saturation, a coface whose scheme meets `Φ`
(`Realization.IsModel.realizesOver_extendsWithPrescribedRows`).  Prescribed
extensions of particular prescriptions imply the conditions of the receiving routes at the inputs
where those prescriptions are compatible with the faces
(`VaughtConjecture.Extension.PrescribedFullRowsRoutes`).

**Forcing** (`CellScheme.Rows.IsLawful.le_of_forall_row_le`).  If every cell of a graded index
`Y` reads `x` at least as `s`, where `s` has the grade of `Y` and `x` at most that grade, then every
lawful section `p` has `p s ≤ p x`: availability puts `s` below a cell of graded index `Y` labelled
at least `p s`, and locality there is monotone in the row value and antitone in the grade.  With
bountifulness at the cap `⊥`, every lawful labelling of a face of a legal stage type extends to it
(`StageType.exists_isLawful_extend_of_restrictFace`), so a reading prescribed at every cell of full
scope constrains **every** lawful labelling of `t'`, not only its labels.

**Admissibility and its necessity.**  An **admissible row** (`StageType.IsAdmissibleRow`) at the
grade `g` for a labelling `L` of the known cells, with a value `v`, is a pair `(r, w)` meeting
`Φ g`, coded, lawful below `(univ, g)` in the rows of `t'` and of `d`, and transforming (with
`w ↦ v`) to `L` capped at `v` on the known cells of grade at most `g`.  A prescription is
**compatible with the faces** (`StageType.IsFaceCompatible`) when at every lawful labelling `a` of
`t'` some lawful labelling `b` of `d`, agreeing with `a` on `t`, makes `Φ` admissible: at every
grade of a cell of full scope and every known cell of that grade, an admissible row with a value at
least its label (`StageType.IsAdmissibleAt`).  It is **compatible at the labels of `t'`**
(`StageType.IsFaceCompatibleAtLabels`) when this holds at the labels of `t'`, with some lawful
labelling of `d`.  Both are necessary for a prescribed extension
(`StageType.IsPrescribedExtension.isFaceCompatible`,
`StageType.IsPrescribedExtension.isFaceCompatibleAtLabels`): every lawful labelling of `t'`
extends to the prescribed extension, completeness and availability give a cell of full scope above
the known cell, and its row is admissible (`StageType.ExtendsWithPrescribedRows.isAdmissibleAt`).

**The common core.**  `StageType.HasPrescribedFullRows α` (a hypothesis on stage types introduced
here, not on models) asks a prescribed extension for every prescription compatible with the faces,
over every legal `t'` and legal `d`.  The form with compatibility at the labels of `t'`,
`StageType.HasPrescribedFullRowsAtLabels α`, implies it
(`StageType.HasPrescribedFullRowsAtLabels.hasPrescribedFullRows`, vacuous: its hypothesis is
refuted) and is false at every stage
(`PrescribedFullRowsCounterexample.not_hasPrescribedFullRowsAtLabels`, at
`GatedExtensionCounterexample.P α`): compatibility at
the labels of `t'` does not suffice, because the reading forces an order on every lawful labelling
of the face.  The uniform form is not tested by that input, since its compatibility premise fails
there (`PrescribedFullRowsCounterexample.not_isFaceCompatible`); it is neither proved nor refuted.
Sufficiency of compatibility is unproved (it is the hypothesis itself): compatibility is asked per
lawful labelling and per served cell, and a construction of a prescribed extension would still
need finitely many fixed rows serving every lawful labelling, rows lawful on all of `D` (including
the cells that are neither known cells nor the cell itself), and legality of `D` at every graded
face.

**The empty prescription** (`StageType.emptyPrescription`).  Its prescribed extensions over `ta`
carrying `tb` along the first points are the coatom extensions.  The coatom extension property
`StageType.HasCoatomExtensions α` makes the empty prescription compatible at every input
(`StageType.HasCoatomExtensions.hasCompatibleEmptyPrescription`); conversely `HasPrescribedFullRows`
and that compatibility give the coatom extension property
(`StageType.HasPrescribedFullRows.hasCoatomExtensions`).  So under `HasPrescribedFullRows` the
coatom extension property is equivalent to `StageType.HasCompatibleEmptyPrescription α`
(`StageType.HasPrescribedFullRows.hasCoatomExtensions_iff`), a statement about lawful labellings of
two faces alone (it asks for coded readings of both faces with one transformation witness), not
proved here; it is compiled in this repository (theorem named) at every stage that is zero or a
limit, from the coatom extension property (`StageType.hasCompatibleEmptyPrescription`, in
`VaughtConjecture.MainTheorem.CoatomExtensionTheorem`).  Conversely the coatom extension property
gives a prescribed extension of the empty prescription at every input
(`StageType.HasCoatomExtensions.isPrescribedExtension_empty`).  So the empty prescription is the
case of the core that the completion addresses: any general proof of `HasPrescribedFullRows`
constructs, there, coatom extensions at every input where the empty prescription is compatible.  The
coatom extension property follows from completions below the full grade of every coatom seed
(`StageType.HasCoatomExtensions.of_completionBelowFullGrade`), compiled in this repository (theorem
named) for every seed (`Seed.nonempty_completionBelowFullGrade`, `StageType.hasCoatomExtensions`);
so that clause closes, through the completion and not through the core.

**What is not claimed.**  Nothing here proves or refutes (R1)–(R4) or the completion (the completion
is compiled elsewhere).  The refutation concerns the form of the core compatible at the labels of
`t'`.  That no clause of `Realization.IsModel` prescribes the row of a cell of full scope is argued,
not compiled.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.

## References

Lawful sections, locality and availability are [Kni26, Definition 2.5.4]; bountifulness is
[Kni26, Definition 2.5.14]; generalized saturation is [Kni26, Definition 3.2.1, clause 4(a)i]; the
coatom extension property is [Kni26, Corollary 4.3.22] without the apex.
-/

universe u v

namespace VaughtConjecture

open Finset Label

/-! ### Prescriptions, prescribed extensions, and admissibility -/

namespace StageType

variable {α : Ordinal.{u}} {k n : ℕ}

/-- The **known cells** of a one-point extension of `t'` carrying `d`: the cells of `t'` (on the
first points) and the cells of `d` (on a face through the new point). -/
abbrev KnownCell (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1)) : Type :=
  Fin t'.card ⊕ Fin d.card

/-- The grade of a known cell. -/
def knownGrade (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1)) :
    KnownCell t' d → ℕ :=
  Sum.elim (fun z ↦ t'.toCellScheme.grade z) fun j ↦ d.toCellScheme.grade j

/-- A **full-row prescription** for one-point extensions of `t'` carrying `d`: for every grade
`g`, a condition `Φ g r w` on the readings `r` of the known cells and the reading `w` of the cell
itself by a cell of graded index `(univ, g)`. -/
abbrev FullRowPrescription (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1)) :=
  ℕ → (KnownCell t' d → Label.{u}) → Label.{u} → Prop

/-- The readings of the known cells by the cell `u` of a scheme `S` on `k + 1` points whose face
along the first points is the scheme of `t'` and whose face along `extendByLast h` is the scheme
of `d`. -/
noncomputable def knownReading (t' : StageType.{u} α k) {h : Fin n ↪ Fin k}
    (d : StageType.{u} α (n + 1)) {S : Scheme.{u} (k + 1)}
    (he₁ : S.comap Fin.castSuccEmb = t'.toScheme) (he₂ : S.comap (extendByLast h) = d.toScheme)
    (u : Fin S.card) : KnownCell t' d → Label.{u} :=
  Sum.elim (fun z ↦ S.rowAt u (S.faceCell _ he₁ z)) fun j ↦ S.rowAt u (S.faceCell _ he₂ j)

/-- A scheme `S` on `k + 1` points **extends `t'` and `d` with the rows prescribed by `Φ`**: its
faces along the first points and along `extendByLast h` are the schemes of `t'` and `d`, and every
cell of graded index `(univ, g)` meets `Φ g` with its readings of the known cells and of itself.
The condition concerns the rows of `S` only, so it is a condition on schemes. -/
def ExtendsWithPrescribedRows (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
    (d : StageType.{u} α (n + 1)) (Φ : FullRowPrescription t' d) (S : Scheme.{u} (k + 1)) : Prop :=
  ∃ (he₁ : S.comap Fin.castSuccEmb = t'.toScheme) (he₂ : S.comap (extendByLast h) = d.toScheme),
    ∀ u g, S.toCellScheme.gradedIndex u = (univ, g) →
      Φ g (knownReading t' d he₁ he₂ u) (S.rowAt u u)

/-- A stage type `D` on `k + 1` points is a **prescribed extension** for `Φ` over `t'` carrying `d`
along `h`: a legal one-point extension of `t'` whose face along `extendByLast h` is `d`, on a scheme
that extends `t'` and `d` with the rows prescribed by `Φ`. -/
def IsPrescribedExtension (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
    (d : StageType.{u} α (n + 1)) (Φ : FullRowPrescription t' d) (D : StageType.{u} α (k + 1)) :
    Prop :=
  D.IsLegal ∧ restrictFace Fin.castSuccEmb D = some t' ∧ restrictFace (extendByLast h) D = some d ∧
    ExtendsWithPrescribedRows t' h d Φ D.toScheme

/-- An **admissible row** at the grade `g` for a labelling `L` of the known cells, with value `v`:
readings `r` of the known cells and `w` of the cell itself that meet `Φ g`, are coded, are lawful
below `(univ, g)` in the rows of `t'` and of `d`, and transform (with `w ↦ v`) to `L` capped at
`v` on the known cells of grade at most `g` (locality of a cell labelled `v`). -/
def IsAdmissibleRow (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1))
    (Φ : FullRowPrescription t' d) (L : KnownCell t' d → Label.{u}) (g : ℕ)
    (r : KnownCell t' d → Label.{u}) (w v : Label.{u}) : Prop :=
  Φ g r w ∧ (∀ T, r T < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})) ∧
    w < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) ∧
    t'.rows.IsLawfulBelow ((univ : Finset (Fin k)), g) (fun z ↦ r (.inl z.1)) ∧
    d.rows.IsLawfulBelow ((univ : Finset (Fin (n + 1))), g) (fun j ↦ r (.inr j.1)) ∧
    ∃ (gs : ℕ → Label.{u}) (σ : Label.{u} → Label.{u}), IsWitness gs σ ∧ v = min (σ w) (gs g) ∧
      ∀ T, knownGrade t' d T ≤ g → min (L T) v = min (σ (r T)) (gs (knownGrade t' d T))

/-- The admissibility of `Φ` at a labelling `a` of `t'` and a labelling `b` of `d` agreeing on
the common face: at every grade `g` of a cell of full scope, and for every known cell of grade
`g` (or none), an admissible row with a value at least the label of that cell. -/
def IsAdmissibleAt (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1))
    (Φ : FullRowPrescription t' d) (a : Fin t'.card → Label.{u}) (b : Fin d.card → Label.{u}) :
    Prop :=
  ∀ g, 0 < g → g ≤ k + 1 → ∀ T : Option (KnownCell t' d), (∀ T' ∈ T, knownGrade t' d T' = g) →
    ∃ r w v, (∀ T' ∈ T, Sum.elim a b T' ≤ v) ∧ IsAdmissibleRow t' d Φ (Sum.elim a b) g r w v

/-- A prescription is **compatible with the faces at the labels of `t'`**: admissible at the
labels of `t'` and some lawful labelling of `d` (not necessarily its labels) agreeing with them on
the common face `t`. -/
def IsFaceCompatibleAtLabels (t' : StageType.{u} α k) {h : Fin n ↪ Fin k} {t : StageType.{u} α n}
    (ht : restrictFace h t' = some t) (d : StageType.{u} α (n + 1))
    (hd : restrictFace Fin.castSuccEmb d = some t) (Φ : FullRowPrescription t' d) : Prop :=
  ∃ b : Fin d.card → Label.{u}, d.rows.IsLawful b ∧
    (∀ i, t'.label (faceCell ht i) = b (faceCell hd i)) ∧ IsAdmissibleAt t' d Φ t'.label b

/-- A prescription is **compatible with the faces** (uniformly): admissible at every lawful
labelling `a` of the rows of `t'`, with some lawful labelling of `d` agreeing with `a` on the
common face. -/
def IsFaceCompatible (t' : StageType.{u} α k) {h : Fin n ↪ Fin k} {t : StageType.{u} α n}
    (ht : restrictFace h t' = some t) (d : StageType.{u} α (n + 1))
    (hd : restrictFace Fin.castSuccEmb d = some t) (Φ : FullRowPrescription t' d) : Prop :=
  ∀ a : Fin t'.card → Label.{u}, t'.rows.IsLawful a → ∃ b : Fin d.card → Label.{u},
    d.rows.IsLawful b ∧ (∀ i, a (faceCell ht i) = b (faceCell hd i)) ∧ IsAdmissibleAt t' d Φ a b

/-- Uniform compatibility gives compatibility at the labels of `t'`. -/
theorem IsFaceCompatible.isFaceCompatibleAtLabels {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} {t : StageType.{u} α n} {ht : restrictFace h t' = some t}
    {d : StageType.{u} α (n + 1)} {hd : restrictFace Fin.castSuccEmb d = some t}
    {Φ : FullRowPrescription t' d} (hΦ : IsFaceCompatible t' ht d hd Φ) :
    IsFaceCompatibleAtLabels t' ht d hd Φ :=
  hΦ t'.label t'.isLawful

variable (α) in
/-- **Prescribed rows at the cells of full scope** (a named hypothesis on stage types, not on
models): over every legal `t'` on `k` points, every legal `d` on `n + 1` points whose face along
the first points is the face `t` of `t'` along `h`, and every prescription `Φ` compatible with
the faces (`IsFaceCompatible`), some legal one-point extension of `t'` carrying `d` along `h` is a
prescribed extension for `Φ`. -/
def HasPrescribedFullRows : Prop :=
  ∀ ⦃k n : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (t : StageType.{u} α n)
    (ht : restrictFace h t' = some t) (d : StageType.{u} α (n + 1))
    (hd : restrictFace Fin.castSuccEmb d = some t), t'.IsLegal → d.IsLegal →
    ∀ Φ : FullRowPrescription t' d, IsFaceCompatible t' ht d hd Φ →
      ∃ D, IsPrescribedExtension t' h d Φ D

variable (α) in
/-- **Prescribed rows at the cells of full scope, compatible at the labels**: the form of
`HasPrescribedFullRows` whose admissibility asks compatibility with the faces only at the labels of
`t'` (`IsFaceCompatibleAtLabels`).  It is false at every stage
(`PrescribedFullRowsCounterexample.not_hasPrescribedFullRowsAtLabels`). -/
def HasPrescribedFullRowsAtLabels : Prop :=
  ∀ ⦃k n : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (t : StageType.{u} α n)
    (ht : restrictFace h t' = some t) (d : StageType.{u} α (n + 1))
    (hd : restrictFace Fin.castSuccEmb d = some t), t'.IsLegal → d.IsLegal →
    ∀ Φ : FullRowPrescription t' d, IsFaceCompatibleAtLabels t' ht d hd Φ →
      ∃ D, IsPrescribedExtension t' h d Φ D

/-- The form compatible at the labels implies the uniform form (it asks less of a
prescription).  The implication is vacuous: its hypothesis is false at every stage
(`PrescribedFullRowsCounterexample.not_hasPrescribedFullRowsAtLabels`). -/
theorem HasPrescribedFullRowsAtLabels.hasPrescribedFullRows
    (hc : HasPrescribedFullRowsAtLabels.{u} α) : HasPrescribedFullRows.{u} α :=
  fun _ _ t' h t ht d hd ht' hd' Φ hΦ ↦ hc t' h t ht d hd ht' hd' Φ hΦ.isFaceCompatibleAtLabels

end StageType

/-! ### Necessity: prescribed extensions are compatible with the faces -/

namespace StageType

variable {α : Ordinal.{u}} {k n : ℕ}

/-- **The rows of a prescribed extension are admissible at every lawful labelling**: if `D` is a
legal one-point extension of `t'` carrying `d` along `h` on a scheme meeting `Φ`, then `Φ` is
admissible at the restrictions to `t'` and to `d` of every lawful labelling `a'` of `D`.  At a
grade `g` and a known cell of grade `g`, completeness and availability give a cell `u` of graded
index `(univ, g)` labelled at least as that cell; its readings meet `Φ g` (the scheme), are
coded, are lawful below `(univ, g)` in the faces (consistency of `D`), and locality at `u` is the
transformation. -/
theorem ExtendsWithPrescribedRows.isAdmissibleAt {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} {Φ : FullRowPrescription t' d} {D : StageType.{u} α (k + 1)}
    (hD : D.IsLegal) (h₁ : restrictFace Fin.castSuccEmb D = some t')
    (h₂ : restrictFace (extendByLast h) D = some d)
    (hS : ExtendsWithPrescribedRows t' h d Φ D.toScheme)
    {a' : Fin D.card → Label.{u}} (ha' : D.rows.IsLawful a') :
    IsAdmissibleAt t' d Φ (fun z ↦ a' (faceCell h₁ z)) (fun j ↦ a' (faceCell h₂ j)) := by
  intro g hg0 hgk T hT
  obtain ⟨he₁, he₂, hreal⟩ := hS
  -- the cells of `D` at the known cells
  set κ : KnownCell t' d → Fin D.card :=
    Sum.elim (fun z ↦ D.toScheme.faceCell _ he₁ z) fun j ↦ D.toScheme.faceCell _ he₂ j with hκ
  have hgrade (T' : KnownCell t' d) : D.toCellScheme.grade (κ T') = knownGrade t' d T' := by
    cases T' with
    | inl z => exact D.toScheme.grade_faceCell he₁ z
    | inr j => exact D.toScheme.grade_faceCell he₂ j
  have hL (T' : KnownCell t' d) : Sum.elim (fun z ↦ a' (faceCell h₁ z))
      (fun j ↦ a' (faceCell h₂ j)) T' = a' (κ T') := by
    cases T' <;> rfl
  have hr (u : Fin D.card) (T' : KnownCell t' d) :
      knownReading t' d he₁ he₂ u T' = D.rowAt u (κ T') := by
    cases T' <;> rfl
  -- a cell of graded index `(univ, g)` above the given known cell
  obtain ⟨u₀, hu₀⟩ := hD.isComplete ((univ : Finset (Fin (k + 1))), g)
    ⟨D.univ_mem_faces, hg0, by simpa using hgk⟩
  obtain ⟨u, hu, hTu⟩ : ∃ u, D.toCellScheme.gradedIndex u = ((univ : Finset (Fin (k + 1))), g) ∧
      ∀ T' ∈ T, a' (κ T') ≤ a' u := by
    cases T with
    | none => exact ⟨u₀, hu₀, by simp⟩
    | some T' =>
      have hs₀ : D.toCellScheme.scope u₀ = univ := congrArg Prod.fst hu₀
      have hg₀ : D.toCellScheme.grade u₀ = g := congrArg Prod.snd hu₀
      obtain ⟨u, hu, hle⟩ := ha'.availability (κ T') u₀ (hs₀ ▸ subset_univ _)
        ((hgrade T').trans ((hT T' rfl).trans hg₀.symm))
      exact ⟨u, hu.trans hu₀, by simpa using hle⟩
  have hgu : D.toCellScheme.grade u = g := congrArg Prod.snd hu
  have hmem (T' : KnownCell t' d) (hT' : knownGrade t' d T' ≤ g) :
      κ T' ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) := by
    rw [hu]
    exact (D.toCellScheme.gradedIndex_le_iff).mpr ⟨subset_univ _, (hgrade T').trans_le hT'⟩
  obtain ⟨gs, σ, hw, heq⟩ := ha'.locality u
  refine ⟨knownReading t' d he₁ he₂ u, D.rowAt u u, a' u, fun T' hT' ↦ (hL T').trans_le
    (hTu T' hT'), hreal u g hu, fun T' ↦ (hr u T').symm ▸ D.isCoded.rowAt_lt u _,
    D.isCoded.rowAt_lt u u, D.toScheme.isLawfulBelow_rowAt_faceCell hD.isConsistent hu he₁,
    D.toScheme.isLawfulBelow_rowAt_faceCell hD.isConsistent hu he₂, gs, σ, hw, ?_, ?_⟩
  · have := heq ⟨u, D.toCellScheme.mem_below_gradedIndex u⟩
    simp only [min_self] at this
    rw [Scheme.rowAt_of_mem (D.toCellScheme.mem_below_gradedIndex u), ← hgu]
    exact this
  · intro T' hT'
    have := heq ⟨κ T', hmem T' hT'⟩
    simp only at this
    rw [hL, hr, Scheme.rowAt_of_mem (hmem T' hT'), ← hgrade]
    exact this

/-- **Necessity of uniform compatibility**: a prescription with a prescribed extension is
compatible with the faces (`IsFaceCompatible`).  Every lawful labelling of `t'` extends to a lawful
labelling of the prescribed extension (bountifulness at the cap `⊥`), whose restriction to `d`
agrees with it on the common face; the rows of the prescribed extension are admissible there
(`StageType.ExtendsWithPrescribedRows.isAdmissibleAt`). -/
theorem IsPrescribedExtension.isFaceCompatible {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {t : StageType.{u} α n} (ht : restrictFace h t' = some t) {d : StageType.{u} α (n + 1)}
    (hd : restrictFace Fin.castSuccEmb d = some t) {Φ : FullRowPrescription t' d}
    {D : StageType.{u} α (k + 1)} (hD : IsPrescribedExtension t' h d Φ D) :
    IsFaceCompatible t' ht d hd Φ := by
  obtain ⟨hDl, h₁, h₂, hS⟩ := hD
  intro a ha
  obtain ⟨a', ha', hext⟩ := exists_isLawful_extend_of_restrictFace hDl h₁ ha
  refine ⟨fun j ↦ a' (faceCell h₂ j), isLawful_comp_faceCell h₂ ha', fun i ↦ ?_, ?_⟩
  · rw [← hext, faceCell_faceCell h₁ h₂ ht hd]
  · have := hS.isAdmissibleAt hDl h₁ h₂ ha'
    simp only [hext] at this
    exact this

/-- **Necessity of compatibility at the labels**: a prescription with a prescribed extension is
compatible with the faces at the labels of `t'`; the labels of the prescribed extension restrict
to those of `t'` and `d`. -/
theorem IsPrescribedExtension.isFaceCompatibleAtLabels {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} {t : StageType.{u} α n} (ht : restrictFace h t' = some t)
    {d : StageType.{u} α (n + 1)} (hd : restrictFace Fin.castSuccEmb d = some t)
    {Φ : FullRowPrescription t' d} {D : StageType.{u} α (k + 1)}
    (hD : IsPrescribedExtension t' h d Φ D) : IsFaceCompatibleAtLabels t' ht d hd Φ :=
  (hD.isFaceCompatible ht hd).isFaceCompatibleAtLabels

end StageType

/-! ### The empty prescription: the coatom extension property -/

namespace StageType

variable {α : Ordinal.{u}}

/-- The **empty prescription**: no condition on the rows. -/
def emptyPrescription {k n : ℕ} (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1)) :
    FullRowPrescription t' d :=
  fun _ _ _ ↦ True

variable (α) in
/-- The **empty prescription is compatible** at every input of the coatom extension property:
two legal stage types on `m + 1` points with a common face along the first points. -/
def HasCompatibleEmptyPrescription : Prop :=
  ∀ (m : ℕ) (ta tb : StageType.{u} α (m + 1)) (p : StageType.{u} α m)
    (hpa : restrictFace Fin.castSuccEmb ta = some p)
    (hpb : restrictFace Fin.castSuccEmb tb = some p), ta.IsLegal → tb.IsLegal →
    IsFaceCompatible ta hpa tb hpb (emptyPrescription ta tb)

/-- **The coatom extension property makes the empty prescription compatible**: a coatom
extension is a prescribed extension for the empty prescription, and prescribed extensions are
compatible with the faces
(`StageType.IsPrescribedExtension.isFaceCompatible`). -/
theorem HasCoatomExtensions.hasCompatibleEmptyPrescription (hext : HasCoatomExtensions.{u} α) :
    HasCompatibleEmptyPrescription.{u} α := by
  intro m ta tb p hpa hpb hta htb
  obtain ⟨t, ht, hta', htb'⟩ := hext m ta tb p hta htb hpa hpb
  exact IsPrescribedExtension.isFaceCompatible (D := t) hpa hpb
    ⟨ht, hta', htb', comap_toScheme_of_restrictFace hta', comap_toScheme_of_restrictFace htb',
      fun _ _ _ ↦ trivial⟩

/-- **A coatom extension is a prescribed extension for the empty prescription**: under the coatom
extension property, every legal `ta` and `tb` with a common face along the first points have a
prescribed extension for the empty prescription over `ta` carrying `tb`. -/
theorem HasCoatomExtensions.isPrescribedExtension_empty (hext : HasCoatomExtensions.{u} α)
    {m : ℕ} {ta tb : StageType.{u} α (m + 1)} {p : StageType.{u} α m} (hta : ta.IsLegal)
    (htb : tb.IsLegal) (hpa : restrictFace Fin.castSuccEmb ta = some p)
    (hpb : restrictFace Fin.castSuccEmb tb = some p) :
    ∃ D, IsPrescribedExtension ta Fin.castSuccEmb tb (emptyPrescription ta tb) D := by
  obtain ⟨t, ht, hta', htb'⟩ := hext m ta tb p hta htb hpa hpb
  exact ⟨t, ht, hta', htb', comap_toScheme_of_restrictFace hta',
    comap_toScheme_of_restrictFace htb', fun _ _ _ ↦ trivial⟩

/-- **Prescribed rows give the coatom extension property where the empty prescription is
compatible**: the coatom extension of `ta` and `tb` over `p` is a prescribed extension for the
empty prescription over `ta` carrying `tb` along the first points. -/
theorem HasPrescribedFullRows.hasCoatomExtensions (hpr : HasPrescribedFullRows.{u} α)
    (hc : HasCompatibleEmptyPrescription.{u} α) : HasCoatomExtensions.{u} α := by
  intro m ta tb p hta htb hpa hpb
  obtain ⟨D, hD, hDa, hDb, -⟩ := hpr ta Fin.castSuccEmb p hpa tb hpb hta htb _
    (hc m ta tb p hpa hpb hta htb)
  exact ⟨D, hD, hDa, hDb⟩

/-- **Under prescribed rows, the coatom extension property is the compatibility of the empty
prescription**, a statement about lawful labellings of the two faces alone. -/
theorem HasPrescribedFullRows.hasCoatomExtensions_iff (hpr : HasPrescribedFullRows.{u} α) :
    HasCoatomExtensions.{u} α ↔ HasCompatibleEmptyPrescription.{u} α :=
  ⟨HasCoatomExtensions.hasCompatibleEmptyPrescription, hpr.hasCoatomExtensions⟩

end StageType

/-! ### Prescribed extensions are reached by generalized saturation -/

namespace Realization

variable {α : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} α M}

/-- **Generalized saturation reaches a prescribed extension**: at a stage that is zero or a limit,
if a prescribed extension for `Φ` over the type of an occurrence `x` carries `d`, a model realizes
over `x` a coface of its type whose scheme meets `Φ`.  Meeting `Φ` is a condition on the scheme
(`StageType.ExtendsWithPrescribedRows`), and the saturation clause prescribes the scheme. -/
theorem IsModel.realizesOver_extendsWithPrescribedRows (hR : R.IsModel)
    (hα : Order.IsSuccPrelimit α)
    (x : R.Occurrence) {n : ℕ} {h : Fin n ↪ Fin x.arity} {d : StageType.{u} α (n + 1)}
    {Φ : StageType.FullRowPrescription x.type d} {D : StageType.{u} α (x.arity + 1)}
    (hD : StageType.IsPrescribedExtension x.type h d Φ D) :
    R.RealizesOver x.tuple
      (x.type.cofaces ∩ {q | StageType.ExtendsWithPrescribedRows x.type h d Φ q.toScheme}) := by
  obtain ⟨hDl, h₁, -, hS⟩ := hD
  refine (hR.saturation_of_isLegal hα x hDl
    ((StageType.restrictFace_eq_some_iff D _).mp h₁).1
    (StageType.comap_toScheme_of_restrictFace h₁)).mono fun q ⟨hq, hqS⟩ ↦ ⟨hq, ?_⟩
  rw [StageType.mem_saturationFamily] at hqS
  -- the saturation family is stated through `q.toScheme`; unfold membership to its condition
  change StageType.ExtendsWithPrescribedRows x.type h d Φ q.toScheme
  rw [hqS]
  exact hS

end Realization

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.AllCarriers
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Descriptive.PerfectSetDichotomy
-- import VaughtConjecture.Extension.PinnedExtension
-- import VaughtConjecture.MainTheorem.Assembly

/-!
# The main theorem on all countable carriers: the reduction to `ℕ`

Roadmap, Layer 6 (combine the two bounds, then apply the reduction to `ℕ`) and the reduction of
the main theorem to expansion domains (the all-countable-carrier version); `IMPLEMENTATION.md`,
"Scope and completion" (both formulations, with the reduction to `ℕ` explicit) and checkpoint 6;
semantic contract, item 1.

**Countable models on the carriers of a universe.**  For a language `L` and a sentence `φ`, a
countable model of `φ` on a carrier in the universe `w` (`CountableModel.{w} φ`) is a countable
type `carrier : Type w` with an `L`-structure satisfying `φ`.  Two of them are isomorphic when
their carriers are `L`-isomorphic (`CountableModel.isoSetoid`), and the **classes of countable
models** of `φ` on the carriers of `w` are the quotient `CountableModelClass.{w} φ`, a type in the
universe `max u v (w + 1)` for `L : Language.{u, v}` (the universe `w + 1` for the base language,
`Language.{0, 1}`).  The universe `w` is fixed: the classes on the carriers of all universes at once
do not form a type.

**The reduction to `ℕ`.**  A coded model `c` on `ℕ` gives the countable model
`CountableModel.ofCode c` on `ULift.{w} ℕ`, with the structure of `c` transported along
`Equiv.ulift`, isomorphic to `c` (`CountableModel.ofCodeEquiv`).  On classes this is
`classOfCode`, from the classes of coded models (`Quotient (isoSetoid φ)`, the infinitary-logic
library's classes) to the classes on the carriers of `w`.

* It is **injective** (`classOfCode_injective`), with no hypothesis on `φ`: isomorphic transported
  models have isomorphic codes.
* Every **infinite** countable model is in its range (`mk_mem_range_classOfCode`): it is isomorphic
  to a coded model, by the reduction to `ℕ` of a countably infinite model
  (`exists_mem_modelsOf_equiv` of `VaughtConjecture.MainTheorem.Spectrum`: the library's
  `StructureSpaceOn.encodeViaEquiv` along a bijection of the carrier with `ℕ`, and the invariance
  of infinitary satisfaction under isomorphism across carrier universes).
* So when `φ` has **no finite models** on the carriers of `w`, the reduction to `ℕ` is a bijection
  of classes (`codedClassEquiv`), and the two counts agree up to the lift of universes
  (`lift_mk_codedClass_eq`).  Conversely, if every countable model on a carrier of `w` is
  isomorphic to a coded model, then `φ` has no finite models there
  (`infinite_of_exists_mem_modelsOf_equiv`): the two forms of the hypothesis are interchangeable.

The infinitary-logic library's `AllCodedIsoClasses φ` and `codeModel` (`Descriptive/FiniteCarrier`)
represent the countable models on carriers in `Type`, with a tier for each finite carrier.  Here
the carriers are in any universe `w` and finite models are excluded by hypothesis, so the classes
correspond to the tier on `ℕ` alone; those declarations are not used.

For the density sentence the absence of finite models is not proved in this repository.  Here it
is derived from the cap-to-model theorem of Layer 3 (`CapToModel.infinite`), already a hypothesis
of `VaughtConjecture.MainTheorem.Assembly`, and is not added as a separate hypothesis.  A direct
proof from the receiving clause needs a coface of every legal stage type at stage `ω`: that is the
one-point extension `StageType.exists_extension`, which holds under the coatom extension property
`StageType.HasCoatomExtensions ω` of Layer 3.  This second derivation is
`infinite_of_realize_densitySentence_of_hasCoatomExtensions`: the receiving clause at the cutoff
`0` extends every occurrence by a point, so there are occurrences of every arity.  It does not use
the cap-to-model theorem; once the coatom extension property is proved, the reduction to `ℕ` for
the density sentence no longer depends on the cap-to-model theorem.

**The statement on all countable carriers.**  `HasThinAlephOneSpectrumOnCountableCarriers.{w} φ`
has the form of `HasThinAlephOneSpectrum φ`: the countable models of `φ` on the carriers of `w`
have exactly `ℵ₁` isomorphism classes, and there is no perfect set of pairwise nonisomorphic models
coded on `ℕ`.  Its second clause is the thinness of `HasThinAlephOneSpectrum`, unchanged.  The
library's coded form of perfect sets on all countable carriers
(`Sentenceω.PerfectSetDichotomyAllCountable`, over `AllCodedIsoClasses`: codes on `ℕ` and on each
`Fin n`) adds only the finite tiers.  These are empty when `φ` has no finite models
(`modelsOfOn_fin_eq_empty`), so under the absence of finite models the perfect-set failure on `ℕ`
is the perfect-set failure on all countable carriers
(`HasThinAlephOneSpectrum.not_perfectSetDichotomyAllCountable`; for the density sentence,
`densitySentence_not_perfectSetDichotomyAllCountable`).  Under the absence of finite models the two
spectrum statements are equivalent (`hasThinAlephOneSpectrumOnCountableCarriers_iff`).

## The conditional theorems

The theorems on all countable carriers are derived from the theorems on `ℕ` of
`VaughtConjecture.MainTheorem.Assembly`, with the same hypotheses, none of them proved here:

* `densitySentence_hasThinAlephOneSpectrumOnCountableCarriers_of_expansionDomains`,
  `…_of_presentations`, and `…_of_scatteredTails`: the thin `ℵ₁` spectrum of the density sentence
  on the carriers of `w`, from the hypotheses of the corresponding theorem on `ℕ` and the
  cap-to-model theorem for the carriers of `w`;
* `densitySentence_not_perfectSetDichotomyAllCountable`: the failure of the library's perfect-set
  dichotomy on all coded tiers, from the thin `ℵ₁` spectrum on `ℕ` and the cap-to-model theorem;
* `vaughtCounterexample_allCarriers_of_expansionDomains`, `…_of_presentations`, and
  `…_of_scatteredTails`: the conclusion of the corresponding theorem on `ℕ` together with the thin
  `ℵ₁` spectrum on the carriers of `w` and the failure of the library's perfect-set dichotomy on
  all coded tiers, derived from that conclusion alone (it contains the reduction to `ℕ` of every
  countable model, which excludes finite models).

The reduction to `ℕ` uses neither sentence separation nor López–Escobar: the theorems here add to
the theorems on `ℕ` only transport along bijections of carriers and, for the perfect-set
dichotomy on all coded tiers, the library's comparison of the classes on `ℕ` with the classes on
all coded tiers.

## Placement

This file belongs to Layer 6 of `roadmap/README.md`.
-/

universe w u v

namespace VaughtConjecture.MainTheorem

open FirstOrder Language Structure Cardinal
open scoped Ordinal

/-! ### Countable models on the carriers of a universe -/

section CountableModels

variable {L : Language.{u, v}}

/-- A **countable model** of `φ` on a carrier in the universe `w`. -/
structure CountableModel (φ : L.Sentenceω) : Type (max u v (w + 1)) where
  /-- The carrier. -/
  carrier : Type w
  /-- The structure on the carrier. -/
  [str : L.Structure carrier]
  /-- The carrier is countable. -/
  [countable : Countable carrier]
  /-- The structure satisfies `φ`. -/
  realize : φ.Realize carrier

attribute [instance] CountableModel.str CountableModel.countable

/-- **Isomorphism of countable models**: their carriers are `L`-isomorphic. -/
def CountableModel.isoSetoid (φ : L.Sentenceω) : Setoid (CountableModel.{w} φ) where
  r M N := Nonempty (M.carrier ≃[L] N.carrier)
  iseqv := ⟨fun M ↦ ⟨Language.Equiv.refl L M.carrier⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨f.comp e⟩⟩

/-- The **classes of countable models** of `φ` on the carriers of the universe `w`: the countable
models up to isomorphism. -/
abbrev CountableModelClass (φ : L.Sentenceω) : Type (max u v (w + 1)) :=
  Quotient (CountableModel.isoSetoid.{w} φ)

/-- Two countable models have the same class exactly when they are isomorphic. -/
theorem CountableModelClass.mk_eq_mk_iff {φ : L.Sentenceω} {M N : CountableModel.{w} φ} :
    (⟦M⟧ : CountableModelClass.{w} φ) = ⟦N⟧ ↔ Nonempty (M.carrier ≃[L] N.carrier) :=
  Quotient.eq

end CountableModels

/-! ### The reduction to `ℕ` -/

section Reduction

variable {L : Language.{u, v}} [L.IsRelational] {φ : L.Sentenceω}

/-- The **countable model of a code** on the carriers of `w`: the structure of a coded model of
`φ` on `ℕ`, transported to `ULift.{w} ℕ` along `Equiv.ulift`. -/
noncomputable def CountableModel.ofCode (c : ModelsOf φ) : CountableModel.{w} φ :=
  letI := c.1.toStructure
  letI : L.Structure (ULift.{w} ℕ) := Equiv.ulift.symm.inducedStructure
  { carrier := ULift.{w} ℕ
    realize := (realize_sentenceω_equiv (Equiv.ulift.symm.inducedStructureEquiv) φ).mp
      ((SmallVocabulary.mem_modelsOf_iff_realize L c.1 φ).mp c.2) }

/-- The countable model of a code is isomorphic to the coded model on `ℕ`. -/
noncomputable def CountableModel.ofCodeEquiv (c : ModelsOf φ) :
    @Language.Equiv L (CountableModel.ofCode.{w} c).carrier ℕ _ c.1.toStructure :=
  letI := c.1.toStructure
  letI : L.Structure (ULift.{w} ℕ) := Equiv.ulift.symm.inducedStructure
  (Equiv.ulift.symm.inducedStructureEquiv).symm

/-- The carrier of the countable model of a code is `ULift.{w} ℕ`. -/
@[simp] theorem CountableModel.ofCode_carrier (c : ModelsOf φ) :
    (CountableModel.ofCode.{w} c).carrier = ULift.{w} ℕ :=
  rfl

/-- The countable model of a code is infinite. -/
instance CountableModel.infinite_ofCode (c : ModelsOf φ) :
    Infinite (CountableModel.ofCode.{w} c).carrier :=
  inferInstanceAs (Infinite (ULift.{w} ℕ))

/-- **Countably infinite models reduce to codes**: a countable model of `φ` on an infinite carrier
in the universe `w` is isomorphic to the countable model of a code. -/
theorem CountableModel.exists_ofCode_equiv (M : CountableModel.{w} φ) [Infinite M.carrier] :
    ∃ c : ModelsOf φ, Nonempty ((CountableModel.ofCode.{w} c).carrier ≃[L] M.carrier) := by
  obtain ⟨c, hc, ⟨e⟩⟩ := exists_mem_modelsOf_equiv M.realize
  exact ⟨⟨c, hc⟩, ⟨@Language.Equiv.comp L _ ℕ _ c.toStructure _ _
    (@Language.Equiv.symm L M.carrier ℕ _ c.toStructure e) (ofCodeEquiv ⟨c, hc⟩)⟩⟩

variable (φ) in
/-- **The reduction to `ℕ` on classes**: the class of a coded model of `φ` goes to the class of
its countable model on `ULift.{w} ℕ`. -/
noncomputable def classOfCode : Quotient (isoSetoid φ) → CountableModelClass.{w} φ :=
  Quotient.map CountableModel.ofCode fun c d ⟨e⟩ ↦
    ⟨@Language.Equiv.comp L _ ℕ _ d.1.toStructure _ _
      (@Language.Equiv.symm L _ ℕ _ d.1.toStructure (CountableModel.ofCodeEquiv d))
      (@Language.Equiv.comp L _ ℕ _ c.1.toStructure ℕ d.1.toStructure e
        (CountableModel.ofCodeEquiv c))⟩

/-- The reduction to `ℕ` of the class of a code is the class of its countable model. -/
@[simp] theorem classOfCode_mk (c : ModelsOf φ) :
    classOfCode.{w} φ ⟦c⟧ = ⟦CountableModel.ofCode c⟧ :=
  rfl

/-- **The reduction to `ℕ` is injective on classes**, with no hypothesis on `φ`: coded models
whose countable models on `ULift.{w} ℕ` are isomorphic are isomorphic. -/
theorem classOfCode_injective : Function.Injective (classOfCode.{w} φ) := by
  rintro ⟨c⟩ ⟨d⟩ h
  obtain ⟨e⟩ := CountableModelClass.mk_eq_mk_iff.mp h
  exact Quotient.sound ⟨@Language.Equiv.comp L ℕ _ c.1.toStructure _ ℕ d.1.toStructure
    (CountableModel.ofCodeEquiv d)
    (@Language.Equiv.comp L ℕ _ c.1.toStructure _ _ _ e
      (@Language.Equiv.symm L _ ℕ _ c.1.toStructure (CountableModel.ofCodeEquiv c)))⟩

/-- **The class of a countably infinite model is the class of a code.** -/
theorem mk_mem_range_classOfCode (M : CountableModel.{w} φ) [Infinite M.carrier] :
    ⟦M⟧ ∈ Set.range (classOfCode.{w} φ) := by
  obtain ⟨c, hc⟩ := M.exists_ofCode_equiv
  exact ⟨⟦c⟧, CountableModelClass.mk_eq_mk_iff.mpr hc⟩

/-- **Absence of finite models from the reduction to `ℕ`**: if every countable model of `φ` on a
carrier in the universe `w` is isomorphic to a coded model, then every such model is infinite. -/
theorem infinite_of_exists_mem_modelsOf_equiv
    (hred : ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
      ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
        Nonempty (@Language.Equiv L M ℕ _ c.toStructure))
    {M : Type w} [L.Structure M] [Countable M] (h : φ.Realize M) : Infinite M := by
  obtain ⟨c, -, ⟨e⟩⟩ := hred M h
  let := c.toStructure
  exact Infinite.of_injective _ e.symm.injective

/-- **The reduction to `ℕ`, as a bijection of classes**: if `φ` has no finite models on the
carriers of the universe `w`, the classes of coded models of `φ` correspond to the classes of
countable models of `φ` on the carriers of `w`. -/
noncomputable def codedClassEquiv
    (hinf : ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M → Infinite M) :
    Quotient (isoSetoid φ) ≃ CountableModelClass.{w} φ :=
  Equiv.ofBijective (classOfCode.{w} φ) ⟨classOfCode_injective, fun q ↦
    q.inductionOn fun M ↦ have := hinf M.carrier M.realize; mk_mem_range_classOfCode M⟩

/-- The bijection of classes is the reduction to `ℕ` on classes. -/
@[simp] theorem codedClassEquiv_apply
    (hinf : ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M → Infinite M)
    (q : Quotient (isoSetoid φ)) : codedClassEquiv hinf q = classOfCode.{w} φ q :=
  rfl

/-- **The counts agree**: with no finite models on the carriers of `w`, the classes of coded models
of `φ` and the classes of countable models of `φ` on the carriers of `w` have the same cardinality,
up to the lift of universes. -/
theorem lift_mk_codedClass_eq
    (hinf : ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M → Infinite M) :
    lift.{max u v (w + 1)} #(Quotient (isoSetoid φ)) = lift.{v} #(CountableModelClass.{w} φ) :=
  lift_mk_eq'.mpr ⟨codedClassEquiv hinf⟩

/-- **The finite tiers are empty**: if `φ` has no finite models on the carriers of `w`, no code on
`Fin n` satisfies `φ` (the library's `ModelsOfOn` on `Fin n`). -/
theorem modelsOfOn_fin_eq_empty
    (hinf : ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M → Infinite M) (n : ℕ) :
    ModelsOfOn (α := Fin n) φ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun c hc ↦ ?_
  let := c.toStructure
  have h : φ.Realize (Fin n) := by
    change @BoundedFormulaω.Realize L (Fin n) c.toStructure Empty 0 φ Empty.elim Fin.elim0 at hc
    exact (iff_of_eq (congrArg (@BoundedFormulaω.Realize L (Fin n) c.toStructure Empty 0 φ
      Empty.elim) (Subsingleton.elim _ _))).mp hc
  let : L.Structure (ULift.{w} (Fin n)) := Equiv.ulift.symm.inducedStructure
  have := hinf (ULift.{w} (Fin n))
    ((realize_sentenceω_equiv (Equiv.ulift.symm.inducedStructureEquiv) φ).mp h)
  exact not_finite (ULift.{w} (Fin n))

end Reduction

/-! ### The statement on all countable carriers -/

section Statement

/-- **Thin `ℵ₁` spectrum on all countable carriers** (in the universe `w`): the countable models
of `φ` on the carriers of `w` have exactly `ℵ₁` isomorphism classes, and there is no perfect set
of pairwise nonisomorphic models coded on `ℕ`.  The second clause is the thinness of
`HasThinAlephOneSpectrum`; with no finite models it is also the library's perfect-set failure on
all coded tiers (`Sentenceω.PerfectSetDichotomyAllCountable`).  As for `HasThinAlephOneSpectrum`,
the binders include the countability of the language, part of the intended statement though the
body does not use it. -/
@[nolint unusedArguments]
def HasThinAlephOneSpectrumOnCountableCarriers {L : Language.{0, 1}} [L.IsRelational]
    [Countable (Σ n, L.Relations n)] (φ : L.Sentenceω) : Prop :=
  #(CountableModelClass.{w} φ) = Cardinal.aleph 1 ∧
    ¬ φ.HasPerfectSetOfPairwiseNonisomorphicNatModels

variable {L : Language.{0, 1}} [L.IsRelational] [Countable (Σ n, L.Relations n)]
  {φ : L.Sentenceω}

/-- **The two spectra agree** when `φ` has no finite models on the carriers of `w`. -/
theorem hasThinAlephOneSpectrumOnCountableCarriers_iff
    (hinf : ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M → Infinite M) :
    HasThinAlephOneSpectrumOnCountableCarriers.{w} φ ↔ HasThinAlephOneSpectrum φ := by
  have h := lift_mk_codedClass_eq hinf
  refine and_congr_left' ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
  · rw [h', lift_aleph, Ordinal.lift_one] at h
    rw [← lift_inj.{1, w + 1}, h, lift_aleph, Ordinal.lift_one]
  · rw [h', lift_aleph, Ordinal.lift_one] at h
    rw [← lift_inj.{w + 1, 1}, ← h, lift_aleph, Ordinal.lift_one]

/-- **The thin `ℵ₁` spectrum on all countable carriers from the spectrum on `ℕ` and the reduction
to `ℕ`**: if every countable model of `φ` on a carrier in the universe `w` is isomorphic to a coded
model (so that `φ` has no finite models there), the thin `ℵ₁` spectrum of `φ` on `ℕ` gives that on
the carriers of `w`. -/
theorem HasThinAlephOneSpectrum.onCountableCarriers (hs : HasThinAlephOneSpectrum φ)
    (hred : ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
      ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
        Nonempty (@Language.Equiv L M ℕ _ c.toStructure)) :
    HasThinAlephOneSpectrumOnCountableCarriers.{w} φ :=
  (hasThinAlephOneSpectrumOnCountableCarriers_iff
    fun _ _ _ h ↦ infinite_of_exists_mem_modelsOf_equiv hred h).mpr hs

/-- **The perfect-set dichotomy fails on all coded tiers**: the thin `ℵ₁` spectrum on `ℕ` and the
absence of finite models on the carriers of `w` refute the library's perfect-set dichotomy for
the countable models on all coded tiers (`Sentenceω.PerfectSetDichotomyAllCountable`), by
`Sentenceω.not_perfectSetDichotomyAllCountable_of_thin` with empty finite tiers. -/
theorem HasThinAlephOneSpectrum.not_perfectSetDichotomyAllCountable
    (hs : HasThinAlephOneSpectrum φ)
    (hinf : ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M → Infinite M) :
    ¬ φ.PerfectSetDichotomyAllCountable :=
  Sentenceω.not_perfectSetDichotomyAllCountable_of_thin hs.2
    (by rw [hs.1]; exact aleph0_lt_aleph_one) (modelsOfOn_fin_eq_empty.{w} hinf)

end Statement

/-! ### The density sentence on all countable carriers -/

section Density

open baseLanguage

/-- **No finite models of the density sentence, given the coatom extension property** at stage
`ω` (Layer 3): a structure satisfying the density sentence is infinite.  The empty face of an
occurrence gives an occurrence on no points; over an occurrence, the one-point extension
`StageType.exists_extension` of its legal type is a coface, and the receiving clause at the cutoff
`0` realizes a point extending the occurrence.  So there are occurrences of every arity
(`Realization.infinite_of_hasFiniteCutReceiving`).  The cap-to-model theorem is not used. -/
theorem infinite_of_realize_densitySentence_of_hasCoatomExtensions
    (hext : StageType.HasCoatomExtensions.{u} ω) {M : Type w} [baseLanguage.{u}.Structure M]
    (h : densitySentence.Realize M) : Infinite M := by
  obtain ⟨-, -, hcons, hcov, hrec⟩ := (realize_densitySentence_iff M).mp h
  refine Realization.infinite_of_hasFiniteCutReceiving Ordinal.omega0_pos hcons hcov hrec fun x ↦ ?_
  obtain ⟨Q, hQ, hQx⟩ :=
    StageType.exists_extension hext (hasLegalTypes_toRealization x.tuple x.type x.eval_tuple)
  exact ⟨Q, hQ, hQx⟩

/-- **The perfect-set dichotomy fails for the density sentence on all coded tiers**, given the thin
`ℵ₁` spectrum on `ℕ` and the cap-to-model theorem for the carriers of `w` (for the absence of finite
models).  Both are hypotheses, not proved here. -/
theorem densitySentence_not_perfectSetDichotomyAllCountable (hcap : CapToModel.{w})
    (hs : HasThinAlephOneSpectrum densitySentence.{0}) :
    ¬ densitySentence.{0}.PerfectSetDichotomyAllCountable :=
  hs.not_perfectSetDichotomyAllCountable.{w} fun _ _ _ h ↦ hcap.infinite h

/-- **The reduction to `ℕ` for the density sentence, given the cap-to-model theorem**: the
classes of models of the density sentence coded on `ℕ` correspond to the classes of its countable
models on the carriers of the universe `w`. -/
noncomputable def CapToModel.codedClassEquiv (hcap : CapToModel.{w}) :
    DensityClass ≃ CountableModelClass.{w} densitySentence.{0} :=
  MainTheorem.codedClassEquiv fun _ _ _ h ↦ hcap.infinite h

/-- **The main theorem on all countable carriers, conditionally**: the hypotheses of
`densitySentence_hasThinAlephOneSpectrum_of_expansionDomains` and the cap-to-model theorem for the
carriers of `w` give exactly `ℵ₁` classes of countable models of the density sentence on the
carriers of `w`, and no perfect set of pairwise nonisomorphic coded models.  The hypotheses are
statements of Layers 3–6 of the roadmap, not proved here. -/
theorem densitySentence_hasThinAlephOneSpectrumOnCountableCarriers_of_expansionDomains
    (D : ExpansionDomains DensityClass) (ha : D.HasLogicalAgreement densityTruth)
    (hc : D.HasCountableLosses) (hn : D.HasNonemptyLosses) (hcap : CapToModel.{w}) :
    HasThinAlephOneSpectrumOnCountableCarriers.{w} densitySentence.{0} :=
  (hasThinAlephOneSpectrumOnCountableCarriers_iff fun _ _ _ h ↦ hcap.infinite h).mpr
    (densitySentence_hasThinAlephOneSpectrum_of_expansionDomains D ha hc hn)

/-- **The main theorem on all countable carriers, conditionally, by full presentations**: the
hypotheses of `densitySentence_hasThinAlephOneSpectrum_of_presentations` and the cap-to-model
theorem for the carriers of `w` give the thin `ℵ₁` spectrum of the density sentence on the
carriers of `w`.  The hypotheses are statements of the full-presentation route (roadmap,
"Reduction to full presentations") and of Layer 3 of the roadmap, not proved here. -/
theorem densitySentence_hasThinAlephOneSpectrumOnCountableCarriers_of_presentations
    (P : FullPresentations DensityClass) (hb : P.HasBoundedComparison densityTruth)
    (hu : UncountablyManyClasses) (hcap : CapToModel.{w}) :
    HasThinAlephOneSpectrumOnCountableCarriers.{w} densitySentence.{0} :=
  (hasThinAlephOneSpectrumOnCountableCarriers_iff fun _ _ _ h ↦ hcap.infinite h).mpr
    (densitySentence_hasThinAlephOneSpectrum_of_presentations P hb hu)

/-- **The main theorem on all countable carriers, conditionally, by full presentations with
scattered tails**: the hypotheses of `densitySentence_hasThinAlephOneSpectrum_of_scatteredTails`
and the cap-to-model theorem for the carriers of `w` give the thin `ℵ₁` spectrum of the density
sentence on the carriers of `w`.  The hypotheses are statements of the full-presentation route
(roadmap, "Reduction to full presentations") and of Layer 3 of the roadmap, not proved here. -/
theorem densitySentence_hasThinAlephOneSpectrumOnCountableCarriers_of_scatteredTails
    (P : FullPresentations DensityClass) (hs : P.HasScatteredTails)
    (hu : UncountablyManyClasses) (hcap : CapToModel.{w}) :
    HasThinAlephOneSpectrumOnCountableCarriers.{w} densitySentence.{0} :=
  (hasThinAlephOneSpectrumOnCountableCarriers_iff fun _ _ _ h ↦ hcap.infinite h).mpr
    (densitySentence_hasThinAlephOneSpectrum_of_scatteredTails P hs hu)

/-- **A thin uncountable infinitary class on all countable carriers, conditionally**: under the
hypotheses of `vaughtCounterexample_of_expansionDomains`, there are a countable relational
language and a sentence of `L_{ω₁,ω}` whose models coded on `ℕ` have exactly `ℵ₁` isomorphism
classes with no perfect set of pairwise nonisomorphic ones, whose countable models on the carriers
of the universe `w` also have exactly `ℵ₁` isomorphism classes, for which the library's
perfect-set dichotomy on all coded tiers fails, and every countable model of which, on a carrier
in `w`, is isomorphic to a coded one.  The statement on all countable carriers
is derived from the conclusion of `vaughtCounterexample_of_expansionDomains` by the reduction to
`ℕ`.  The hypotheses are statements of Layers 3–6 of the roadmap, not proved here. -/
theorem vaughtCounterexample_allCarriers_of_expansionDomains (D : ExpansionDomains DensityClass)
    (ha : D.HasLogicalAgreement densityTruth) (hc : D.HasCountableLosses)
    (hn : D.HasNonemptyLosses) (hcap : CapToModel.{w}) :
    ∃ (L : Language.{0, 1}) (_ : L.IsRelational) (_ : Countable (Σ n, L.Relations n))
      (φ : L.Sentenceω), HasThinAlephOneSpectrum φ ∧
        HasThinAlephOneSpectrumOnCountableCarriers.{w} φ ∧ ¬ φ.PerfectSetDichotomyAllCountable ∧
        ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
          ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
            Nonempty (@Language.Equiv L M ℕ _ c.toStructure) := by
  obtain ⟨L, _, _, φ, hs, hred⟩ := vaughtCounterexample_of_expansionDomains D ha hc hn hcap
  exact ⟨L, inferInstance, inferInstance, φ, hs, hs.onCountableCarriers hred,
    hs.not_perfectSetDichotomyAllCountable fun _ _ _ h ↦
      infinite_of_exists_mem_modelsOf_equiv hred h, hred⟩

/-- **A thin uncountable infinitary class on all countable carriers, conditionally, by full
presentations**: the conclusion of `vaughtCounterexample_of_presentations`, under its hypotheses,
together with exactly `ℵ₁` isomorphism classes of countable models on the carriers of the
universe `w` and the failure of the perfect-set dichotomy on all coded tiers, derived from it by
the reduction to `ℕ`.  The hypotheses are statements of the full-presentation route (roadmap,
"Reduction to full presentations") and of Layer 3 of the roadmap, not proved here. -/
theorem vaughtCounterexample_allCarriers_of_presentations (P : FullPresentations DensityClass)
    (hb : P.HasBoundedComparison densityTruth) (hu : UncountablyManyClasses)
    (hcap : CapToModel.{w}) :
    ∃ (L : Language.{0, 1}) (_ : L.IsRelational) (_ : Countable (Σ n, L.Relations n))
      (φ : L.Sentenceω), HasThinAlephOneSpectrum φ ∧
        HasThinAlephOneSpectrumOnCountableCarriers.{w} φ ∧ ¬ φ.PerfectSetDichotomyAllCountable ∧
        ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
          ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
            Nonempty (@Language.Equiv L M ℕ _ c.toStructure) := by
  obtain ⟨L, _, _, φ, hs, hred⟩ := vaughtCounterexample_of_presentations P hb hu hcap
  exact ⟨L, inferInstance, inferInstance, φ, hs, hs.onCountableCarriers hred,
    hs.not_perfectSetDichotomyAllCountable fun _ _ _ h ↦
      infinite_of_exists_mem_modelsOf_equiv hred h, hred⟩

/-- **A thin uncountable infinitary class on all countable carriers, conditionally, by full
presentations with scattered tails**: the conclusion of `vaughtCounterexample_of_scatteredTails`,
under its hypotheses, together with exactly `ℵ₁` isomorphism classes of countable models on the
carriers of the universe `w` and the failure of the perfect-set dichotomy on all coded tiers,
derived from it by the reduction to `ℕ`.  The hypotheses are statements of the full-presentation
route (roadmap, "Reduction to full presentations") and of Layer 3 of the roadmap, not proved
here. -/
theorem vaughtCounterexample_allCarriers_of_scatteredTails (P : FullPresentations DensityClass)
    (hs : P.HasScatteredTails) (hu : UncountablyManyClasses) (hcap : CapToModel.{w}) :
    ∃ (L : Language.{0, 1}) (_ : L.IsRelational) (_ : Countable (Σ n, L.Relations n))
      (φ : L.Sentenceω), HasThinAlephOneSpectrum φ ∧
        HasThinAlephOneSpectrumOnCountableCarriers.{w} φ ∧ ¬ φ.PerfectSetDichotomyAllCountable ∧
        ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
          ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
            Nonempty (@Language.Equiv L M ℕ _ c.toStructure) := by
  obtain ⟨L, _, _, φ, hs, hred⟩ := vaughtCounterexample_of_scatteredTails P hs hu hcap
  exact ⟨L, inferInstance, inferInstance, φ, hs, hs.onCountableCarriers hred,
    hs.not_perfectSetDichotomyAllCountable fun _ _ _ h ↦
      infinite_of_exists_mem_modelsOf_equiv hred h, hred⟩

end Density

end VaughtConjecture.MainTheorem

end

-- VaughtConjecture.Realization.Partial
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.Model

/-!
# Partial realizations of stage charts

A stage type `P` on `k` points is a finite **chart**: a tuple `f : Fin n ↪ Fin k` of its points
has the type `restrictFace f P` of the face it spans when that face is closed, and no type when it
is not.  This module reads a chart as a realization, on its own points and on `ℕ`.

**The face realization of a chart** (`StageType.faceRealization`) is the realization on `Fin k`
whose evaluation is the face map of the chart.  It is exactly consistent, by the guarded
composition law of face maps (`StageType.restrictFace_trans`), covering, since every tuple of
points is a face of the identity tuple, and its types are legal when the chart is
(`StageType.isConsistent_faceRealization`, `StageType.isCovering_faceRealization`,
`StageType.hasLegalTypes_faceRealization`).

**Supported tuples.**  A chart on `k` points is placed on the initial segment `{0, …, k - 1}` of
`ℕ`.  A tuple `t : Fin n ↪ ℕ` is **supported** by the chart (`StageType.IsSupported k t`) when its
points lie in that segment; it then spans the face `IsSupported.face` of the chart.  Faces of a
supported tuple are supported (`IsSupported.trans`), and a supported tuple stays supported by
every larger chart (`IsSupported.mono`).

**The partial realization of a chart** (`StageType.chartRealization`) is the face realization
placed on `ℕ`: it gives a supported tuple the type of the face it spans, and an unsupported tuple
no type.  There are therefore two kinds of untyped tuples:

* a **supported invisible** tuple: its points are points of the chart, but they do not span a
  closed face (`StageType.chartRealization_eval_eq_none_iff`).  This is a property of the chart:
  a larger chart whose face on `{0, …, k - 1}` is the given chart gives every supported tuple the
  same evaluation (`StageType.chartRealization_eval_of_restrictFace_eq_some`), so the tuple stays
  untyped there;
* an **unsupported** tuple: some point is not a point of the chart
  (`StageType.chartRealization_eval_of_not_isSupported`).  The chart says nothing about it, and a
  larger chart containing its points may give it a type.

The partial realization of a chart is exactly consistent
(`StageType.isConsistent_chartRealization`), its types are legal when the chart is
(`StageType.hasLegalTypes_chartRealization`), it gives the points of the chart, in order, the type
of the whole chart (`StageType.chartRealization_eval_valEmbedding`), and its typed tuples are
supported (`StageType.isSupported_of_isSome_chartRealization_eval`).  It is not covering: a point
outside `{0, …, k - 1}` lies in no typed tuple.

**Role.**  The face realization of a chart gives the relations of the finite structure of the
chart on its points (roadmap, Layer 2): its visible faces with their types, an invisible face
carrying no relation.  It defines the structure of the chart in the hull language and in the
stage chart language (`StageType.Chart`, `VaughtConjecture.Language.HullOperations`), so the
top-free charts of `VaughtConjecture.ClassicalLimit.Age` carry its relations.  It is the local
input of the reconstruction of partial evaluation from a classical limit of the age of top-free
charts (`VaughtConjecture.ClassicalLimit.Reconstruction`): the evaluation at a tuple of the limit
is the evaluation in the face realization of one chart at a tuple of its points through which the
tuple factors (`reconstruct_eval_trans_chart`), so exact consistency of the reconstruction is
checked in one face realization.  The partial realization is the placement of the face
realization on `ℕ`; restricted to the points `{0, …, k - 1}` it gives the same relations, and it
separates the supported invisible tuples from the unsupported ones.  The reconstruction does not
use it.

## Placement

The use of these statements in the construction of the top-free witnesses (the finite charts, the
reconstruction of partial evaluation, and its exact consistency) is described in
`roadmap/README.md`, Layer 2 and "The top-free witnesses: the finite age and its classical limit".

## References

Realizations, exact consistency, and covering are [Kni26, Definition 3.2.1], clauses 2 and 3, for
R. W. Knight, *A counterexample to Vaught's Conjecture using generalised Stone spaces* (draft,
20 February 2026).  The partial realization of a chart and the distinction between supported
invisible and unsupported tuples make explicit the finite charts of the construction of
[Kni26, Proposition 4.4.5].
-/

universe u

namespace VaughtConjecture

open Finset

variable {α : Ordinal.{u}} {k m n : ℕ}

namespace StageType

/-! ### Supported tuples -/

/-- A tuple of natural numbers is **supported** by a chart on `k` points when its points lie in the
initial segment `{0, …, k - 1}`. -/
def IsSupported (k : ℕ) (t : Fin n ↪ ℕ) : Prop :=
  ∀ i, t i < k

instance (k : ℕ) (t : Fin n ↪ ℕ) : Decidable (IsSupported k t) :=
  inferInstanceAs (Decidable (∀ i, t i < k))

namespace IsSupported

variable {t : Fin n ↪ ℕ}

/-- The face of a chart on `k` points spanned by a supported tuple. -/
def face (h : IsSupported k t) : Fin n ↪ Fin k :=
  ⟨fun i ↦ ⟨t i, h i⟩, fun _ _ hij ↦ t.injective (congrArg Fin.val hij)⟩

/-- The points of the face spanned by a supported tuple are the points of the tuple. -/
@[simp] theorem val_face (h : IsSupported k t) (i : Fin n) : (h.face i : ℕ) = t i :=
  rfl

/-- A supported tuple is its face, placed on the initial segment. -/
@[simp] theorem face_trans_valEmbedding (h : IsSupported k t) :
    h.face.trans Fin.valEmbedding = t :=
  rfl

/-- A supported tuple is supported by every larger chart. -/
theorem mono (h : IsSupported k t) (hk : k ≤ m) : IsSupported m t :=
  fun i ↦ (h i).trans_le hk

/-- In a larger chart, the face of a supported tuple is its face in the smaller chart, moved along
the initial segment. -/
theorem face_mono (h : IsSupported k t) (hk : k ≤ m) :
    (h.mono hk).face = h.face.trans (Fin.castLEEmb hk) :=
  rfl

/-- Faces of a supported tuple are supported. -/
theorem trans (h : IsSupported k t) (f : Fin m ↪ Fin n) : IsSupported k (f.trans t) :=
  fun i ↦ h (f i)

/-- The face spanned by a face of a supported tuple is the composite face. -/
theorem face_trans (h : IsSupported k t) (f : Fin m ↪ Fin n) :
    (h.trans f).face = f.trans h.face :=
  rfl

end IsSupported

/-- A face of the chart, placed on the initial segment, is supported. -/
theorem isSupported_trans_valEmbedding (f : Fin n ↪ Fin k) :
    IsSupported k (f.trans Fin.valEmbedding) :=
  fun i ↦ (f i).isLt

/-- The face spanned by a face of the chart, placed on the initial segment, is that face. -/
@[simp] theorem face_isSupported_trans_valEmbedding (f : Fin n ↪ Fin k) :
    (isSupported_trans_valEmbedding f).face = f :=
  rfl

/-! ### The face realization of a chart -/

variable (P : StageType.{u} α k)

/-- The **face realization** of a chart: the realization on its points `Fin k` in which a tuple of
points has the type of the face it spans, and no type when that face is not closed. -/
noncomputable def faceRealization : Realization.{u, 0} α (Fin k) where
  eval f := restrictFace f P

variable {P}

/-- A tuple of points of a chart has, in its face realization, the type of the face it spans. -/
@[simp] theorem faceRealization_eval (f : Fin n ↪ Fin k) :
    P.faceRealization.eval f = restrictFace f P :=
  rfl

/-- **The face realization of a chart is exactly consistent**: face maps compose. -/
theorem isConsistent_faceRealization : P.faceRealization.IsConsistent :=
  fun _ _ t _ f h ↦ (restrictFace_trans P t f h).symm

/-- **The face realization of a chart is covering**: every tuple of points is a face of the
identity tuple, which has the type of the whole chart. -/
theorem isCovering_faceRealization : P.faceRealization.IsCovering :=
  fun _ t ↦ ⟨k, Function.Embedding.refl _, t, by ext; simp, by simp⟩

/-- The types of the face realization of a legal chart are legal. -/
theorem hasLegalTypes_faceRealization (hP : P.IsLegal) : P.faceRealization.HasLegalTypes :=
  fun _ t _ h ↦ hP.restrictFace t h

/-! ### The partial realization of a chart -/

variable (P)

/-- The **partial realization of a chart** on the initial segment `{0, …, k - 1}` of `ℕ`: the face
realization placed on `ℕ`.  A supported tuple has the type of the face it spans, and an
unsupported tuple has no type. -/
noncomputable def chartRealization : Realization.{u, 0} α ℕ where
  eval t := if h : IsSupported k t then P.faceRealization.eval h.face else none

variable {P} {t : Fin n ↪ ℕ}

/-- A supported tuple has the type of the face it spans. -/
theorem chartRealization_eval_of_isSupported (h : IsSupported k t) :
    P.chartRealization.eval t = restrictFace h.face P :=
  dite_eq_left h

/-- **Unsupported tuples** have no type: the chart says nothing about them. -/
theorem chartRealization_eval_of_not_isSupported (h : ¬ IsSupported k t) :
    P.chartRealization.eval t = none :=
  dite_eq_right h

/-- **Supported invisible tuples**: a supported tuple has no type exactly when the face it spans is
not closed. -/
theorem chartRealization_eval_eq_none_iff (h : IsSupported k t) :
    P.chartRealization.eval t = none ↔ univ.map h.face ∉ P.toCellScheme.faces := by
  rw [chartRealization_eval_of_isSupported h, restrictFace_eq_none_iff]

/-- A typed tuple is supported. -/
theorem isSupported_of_isSome_chartRealization_eval (h : (P.chartRealization.eval t).isSome) :
    IsSupported k t := by
  by_contra hn
  rw [chartRealization_eval_of_not_isSupported hn] at h
  exact Bool.false_ne_true h

/-- A face of the chart, placed on the initial segment, has the type of that face. -/
@[simp] theorem chartRealization_eval_trans_valEmbedding (f : Fin n ↪ Fin k) :
    P.chartRealization.eval (f.trans Fin.valEmbedding) = restrictFace f P :=
  chartRealization_eval_of_isSupported (isSupported_trans_valEmbedding f)

/-- The points of the chart, in order, have the type of the whole chart. -/
@[simp] theorem chartRealization_eval_valEmbedding :
    P.chartRealization.eval (Fin.valEmbedding : Fin k ↪ ℕ) = some P := by
  simpa using chartRealization_eval_trans_valEmbedding (P := P) (Function.Embedding.refl _)

/-- **Restriction to a smaller chart**: if the face of a chart `Q` on the initial segment
`{0, …, k - 1}` is the chart `P`, then `Q` gives every tuple supported by `P` its evaluation in the
partial realization of `P`.  Typed tuples keep their types, and supported invisible tuples stay
untyped. -/
theorem chartRealization_eval_of_restrictFace_eq_some (hk : k ≤ m) {Q : StageType.{u} α m}
    (hQ : restrictFace (Fin.castLEEmb hk) Q = some P) (h : IsSupported k t) :
    Q.chartRealization.eval t = P.chartRealization.eval t := by
  rw [chartRealization_eval_of_isSupported (h.mono hk), chartRealization_eval_of_isSupported h,
    h.face_mono hk, ← restrictFace_trans Q _ _ hQ]

/-- **The partial realization of a chart is exactly consistent.** -/
theorem isConsistent_chartRealization : P.chartRealization.IsConsistent := by
  intro m n t p f ht
  have hs : IsSupported k t := isSupported_of_isSome_chartRealization_eval (by rw [ht]; rfl)
  rw [chartRealization_eval_of_isSupported hs] at ht
  rw [chartRealization_eval_of_isSupported (hs.trans f), hs.face_trans]
  exact (restrictFace_trans P _ f ht).symm

/-- The types of the partial realization of a legal chart are legal. -/
theorem hasLegalTypes_chartRealization (hP : P.IsLegal) : P.chartRealization.HasLegalTypes := by
  intro n t p ht
  have hs : IsSupported k t := isSupported_of_isSome_chartRealization_eval (by rw [ht]; rfl)
  rw [chartRealization_eval_of_isSupported hs] at ht
  exact hP.restrictFace _ ht

end StageType

end VaughtConjecture

end
