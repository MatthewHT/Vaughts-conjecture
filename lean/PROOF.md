# Guide to the transfer proof

The application starts with the infinitary density sentence of Ackerman,
Freer and Knight. To read the transfer independently of that example, start
with [FullTransfer.lean](Transfer/FullTransfer.lean).

## The statement

For a sentence of infinitary logic in a countable signature, the space of
labelled models includes structures on ℕ and on every nonempty finite
carrier. Its topology is the disjoint sum of the product topologies on
the tables. [CodeTopology.lean](Transfer/CodeTopology.lean) identifies the
measurable structure on these codes with the Borel σ-algebra.

The hypothesis `ThinSource` says that there are uncountably many
isomorphism classes and that no nonempty perfect set consists of pairwise
nonisomorphic models. The transfer produces a first-order theory with
these properties and the same number of isomorphism classes.

[Precise.lean](Transfer/Precise.lean) states the stronger conclusion.
The models of the first-order theory on ℕ are exactly the models of
the complete theory of one such structure. On the subspace where the
named sorts exhaust the universe, there is an invariant Borel domain
and a Borel decoding map inducing a bijection of isomorphism classes
with the input models. The complement in this subspace is Borel and
has only countably many isomorphism classes. In the one-sorted coding,
the proof partitions the models according to the number of elements
outside all the named sorts and controls each part separately.

## Reduction to relational structures on ℕ

[Principle.lean](Transfer/Principle.lean) treats normalized relational
sentences on ℕ. The passage to general signatures has two steps.

1. [GraphTransfer.lean](Transfer/GraphTransfer.lean) and the modules it
   imports replace functions by their graphs, impose totality and uniqueness,
   and verify the translation of terms, satisfaction, topology and isomorphisms.
2. [FiniteModels.lean](Transfer/FiniteModels.lean) shows that there are
   only countably many labelled finite models under the thinness hypothesis.
   [FullReduction.lean](Transfer/FullReduction.lean) identifies the classes
   lost by restricting to ℕ. [Orbit.lean](Transfer/Orbit.lean) proves that
   each relational isomorphism class is Borel. [Absorb.lean](Transfer/Absorb.lean)
   then reassigns countably many classes so the decoding also reaches the
   finite models.

## Application to the density sentence

[FromAFK.lean](Transfer/FromAFK.lean) invokes
`VaughtConjecture.MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels`.
The proof transports this statement to the relational coding. In
[VaughtSolution.lean](VaughtSolution.lean), `Transfer.density_spectrum`
computes the cardinality of the translated quotient and
`Transfer.complete_spectrum` applies spectrum preservation.

The final theorem in the challenge namespace has type

```lean
VaughtChallenge.challenge : VaughtChallenge.Counterexample
```

The accompanying theorems `VaughtChallenge.not_statement` and
`VaughtChallenge.not_complete` refute the general and complete-theory
versions, respectively.

## Guide to the construction

The following module names refer to files in [Transfer/](Transfer/).
The existence assertion called `Construction` in intermediate reductions is
proved in [Principle.lean](Transfer/Principle.lean).


### Diagrams and their representations

The translation, measurable expansion, witness requests, and countability
of the finite expanded diagrams are in Translate, Normal, Relational,
Perfect, and Diagrams. The reduction uses relational input on the natural
numbers, as in the AFK comparator.

Admissible implements the recursive finite test and turns it into the
finite copy condition. Attachments, Reindex, GlueDistance, and Glue
verify the attachment procedure. The proof checks preservation of the
old principal ideals, controls chains through the new vertices, and
finishes the top list. The following results require no gluing hypothesis.

* `Transfer.Normal.Admission.represent` constructs a countably infinite
  admissible diagram for each input model.
* `Transfer.Normal.Admission.recovers` recovers the original sentence
  and the unique expansion from a valid chart with allowed lists.
* `Transfer.Normal.Admission.Representation.matches_iff` proves the
  equivalence between isomorphism of the input models and a match of
  their diagrams. Relabel proves invariance under arbitrary changes of
  labels. ChartIso combines the local identifications into a bijection.

DiagramTypes constructs finite increasing catalogues, closed under
restriction to principal ideals. DiagramMenu uses a fixed natural number
for each entry across all levels. MenuDiagrams relates a placed block to
the tuple codes used by the numerical amalgam. The order and the
relational tables on labels are part of the finite data.

### Finite amalgamation and the first-order axioms

Strength, Predimension, and Simultaneous prove the numerical bounds,
strong closure results, canonical auxiliary-symbol construction,
countable coherent representations, alignment, and numerical
amalgamation inequalities. Deadlines and Assign check the one-sided
edge estimates and the mixed deadline assignment.

Generic proves the countable extension construction from a catalogue
of finite diagrams, including preservation of closure under unions,
uniqueness over closed copies, and restriction to prefixes. Orders
proves the three-way classification of the countable value order and
the finite-prefix matching result.

NodeAmalgam and its companion modules construct the numerical and
decorated amalgams over a common finite strong part. TreeAmalgam
checks the transport maps and mixed deadlines. The construction uses
renamed copies with a specified common part. TreeGeneric gives the
countable construction for a family of requests that can be met by
finite attachments.

FirstOrder is a collection of finitary formula constructors. Language
defines the signature and the level of each symbol. OrderTheory treats
the order, tree, maps, metric and marking. NodeTest proves that the
bounded tests for strength and closure have their intended meanings.
It also proves that the local tests on finite tables of integers give
exactly the required numerical nodes on the owner fibres. BlockTest
handles block restrictions, pending sets, deadlines and forward
transport. The transport rule tests the set of images, allowing points
outside a common block to merge.

ExtensionTheory quantifies over all order parameters of the proposed
larger copy before asking for the new points. It tests absence of
images on included edges. The index set consists of finite closed
inclusions witnessed in a model of the local axioms. The formula
constructors use only finite conjunctions and disjunctions internally.

BaseCover and BaseDescription prove finite coverage on the actual
one-sorted carriers. BaseMatch extends an initial pair of closed copies
by back-and-forth over a map of the value orders. The result is a
bijection on the selected levels that agrees locally with closed
matches. The window can contain every level.

### Classification of countable models

Stabilization, Ideals, Quotient, and Joint construct the semilattice of
surviving representatives from the local path data. Realization builds
the identity path, its slowed exhaustion, private auxiliary symbols, and
deadlines. It checks recovery of the order and labels in extensions that
preserve the required data and absorb the new survivors.

LateCut, Transport, PathLifting, Hulls and PathData prove the lifting
theorem
`Transfer.PathLifting.Decorated.lift`. It starts with countable bases,
a common identification of the quotient order and canonical codes,
local closure and enlargement laws, and bounded extension in both
directions. It gives a bijection that preserves the local tuple codes,
parent maps, and transport, and induces the prescribed map on every
surviving representative.

The proof locates a later target block containing the actual old
representatives, enlarges just the layer at the cut, and checks
closure of the truncated match. The finite extension cannot change
the already matched layer. Agreement at earlier levels follows by
working backwards through present and absent images. Iterating the
two directions and taking the union gives the isomorphism.

### Decoding and lifting isomorphisms

Balls, BallIso, BallModel, Recovery, and FiniteLift construct countable
towers over a specified tree, encode and recover paths, classify rows over
an identified base, count exceptional types over one base, and lift finite
matches.

Sorted constructs a countable one-sorted language for a countable
sorted signature. The typing conditions are finitary sentences.
Reconstruction and the isomorphism criterion include the elements
outside the named sorts. Enumeration and Readout prove measurability of
path recovery, survival, both quotient enumerations, the resulting
relations, and the partition by the size of the unused set. Assembly and
AssemblyCharts combine these results with the diagram construction.
Prefix, Completion, Counting, and Conclusion give the final implications.

Rows, RowsConcrete and Skeleton identify the marked rows and the
base on the actual sorts. RowPresentation and its companion modules
implement the reverse construction with arbitrary countable carriers.
ModelBorel and the related modules construct the measurable model
space, the two quotient enumerations, and the readout of block symbols
from the concrete language.

TreeRecords, TreeConcrete, TreeTarget, TreeReflection and TreeConcreteRun
connect finite copies in the extension scheme to the generic construction.
TreeNumbering identifies each graph in the disjoint union on ℕ with
its interpretation on the tree. TreeFibre, TreeBlocks, TreeDeadlines
and TreeTransport check the numerical, block, deadline, and transport
axioms. ModelBorelRetains identifies the prescribed diagram in the
resulting model, including its tuple codes.

PathSide, PathCut, PathPair, PathExtend and PathCompare verify the
extension argument on the actual finite selections. PathMatchLift
combines these selections into a coherent map, and PathLift takes as
input just an isomorphism of decoded diagrams. The two directions
meet in Principle.
