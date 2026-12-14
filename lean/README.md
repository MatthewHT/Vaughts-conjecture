# From an infinitary sentence to a complete first-order theory

**Matthew Harrison-Trainor**

This Lean 4 project proves a transfer theorem and applies it to the
infinitary counterexample of Nathanael Ackerman, Cameron Freer and Robin
Knight ([AFK](#ackerman-freer-and-knight)). The resulting **complete first-order theory** in a countable
language has exactly ℵ₁ countably infinite models up to isomorphism and
no nonempty perfect set of pairwise nonisomorphic models.

This refutes the perfect-set formulation of Vaught’s conjecture. Perfectness
is measured in the product space of tables for structures on ℕ, before
passing to isomorphism classes. The proof makes no assumption about the
continuum. The separate cardinal formulation would require ℵ₁ ≠ 2^ℵ₀
for this example to refute it.

## Check the proof

Use [Elan](https://github.com/leanprover/elan) and Git. The project pins
Lean **4.36.0** in [lean-toolchain](lean-toolchain) and the library
revisions in [lake-manifest.json](lake-manifest.json). From the folder
containing [lakefile.toml](lakefile.toml), run

```sh
lake exe cache get
lake build
```

The default build includes the proof, the challenge check and two audits.
To rerun the challenge check and see the axioms even after a cached build, run

```sh
lake env lean CheckVaught.lean
```

[CheckVaught.lean](CheckVaught.lean) compares the definitions with the
[original challenge](reference/VaughtChallenge.lean.txt) in a fresh namespace.
It applies the solution to the resulting statement and checks both refutations.
The last line on success is `Challenge proof and axiom checks passed.`
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The two original challenge templates in `reference/` contain proof holes
by design and are excluded from compilation.

For an additional kernel check after the default build, run

```sh
lake env lean Replay.lean
```

[Replay.lean](Replay.lean) starts with the external imports and replays
the local declarations in the [227 proof and audit modules](replay-modules.txt).
It checks that twelve named theorems, including the transfer theorem, the
AFK theorem and the final challenge theorem, are absent initially and present
after replay. The standalone challenge comparison is a separate test.

## Dependencies

Lake downloads the four direct dependencies into `.lake/packages/`. Commit
[lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json)
with the project. Git ignores the downloaded sources and build products.

| Package | Revision |
| --- | --- |
| InfinitaryLogic | [`004f638`](https://github.com/cameronfreer/infinitary-logic/commit/004f63817589d1308c834d2511576bbb173b50ef) |
| ComputableModelTheory | [`5d5f65c`](https://github.com/cameronfreer/computable-model-theory/commit/5d5f65cef1e47776f0e3e60b3bacfda507f00aed) |
| TauCeti | [`330da7f`](https://github.com/TauCetiProject/TauCeti/commit/330da7fe53677e67643acface66a2ed799c37088) |
| Mathlib | [`fc4f59e`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) |

The first three pins match the AFK snapshot. The Mathlib revision is for
the Lean 4.36.0 release. AFK used Mathlib `2e318fa` with Lean 4.36.0-rc1.
Only the adapted AFK proof remains in [vendor/](vendor/README.md).

After fetching the dependencies, the optional command
`python vendor/check.py --packages` verifies the four Git revisions, checks
for changes to tracked dependency files and verifies the local AFK hashes.

## Where to read the proof

| Declaration | Source | Role |
| --- | --- | --- |
| `Transfer.AllModels.precise_transfer` | [FullTransfer.lean](Transfer/FullTransfer.lean) | General transfer, including finite models and function symbols |
| `Transfer.AllModels.transfer_spectrum` | [FullTransfer.lean](Transfer/FullTransfer.lean) | Preserves the cardinality of the set of isomorphism classes |
| `Transfer.transfer` | [Principle.lean](Transfer/Principle.lean) | Relational case on ℕ used in the application |
| `Transfer.afkSource` | [FromAFK.lean](Transfer/FromAFK.lean) | Derives the hypotheses from AFK’s proof for the density sentence |
| `Transfer.complete_spectrum` | [VaughtSolution.lean](VaughtSolution.lean) | Complete first-order counterexample with exactly ℵ₁ classes |
| `VaughtChallenge.challenge` | [VaughtSolution.lean](VaughtSolution.lean) | Proves [`VaughtChallenge.Counterexample`](Transfer/Challenge.lean) with no hypotheses |

The [proof guide](PROOF.md) describes the construction, its Borel decoding
and the passage to the complete theory. The general transfer can be built
separately with `lake build Transfer`. The command `lake build VaughtSolution`
builds the application, including the infinitary proof.

[AFKCheck.lean](AFKCheck.lean) checks the reduction against the infinitary
challenge with its conclusion supplied as a hypothesis. The final solution
imports the proved AFK theorem through [Application.lean](Transfer/Application.lean)
and [FromAFK.lean](Transfer/FromAFK.lean). [AFKPort/Audit.lean](AFKPort/Audit.lean)
checks the axioms of the imported project declarations.

## Ackerman, Freer and Knight

The infinitary counterexample and its Lean formalization are due to AFK.
The transfer theorem and the application to first-order theories build on
both works.

- **Paper.** Nathanael L. Ackerman, Cameron E. Freer and Robin W. Knight,
  [*A counterexample to Vaught’s Conjecture for Lω₁,ω*](https://arxiv.org/abs/2610.15217),
  2026. [Hexagon 2610.00188](https://hexagonmath.org/2610.00188) · [arXiv 2610.15217](https://arxiv.org/abs/2610.15217).
- **Lean code.** Nathanael Ackerman, Cameron Freer and Robin Knight,
  [*Formalization of a counterexample to Vaught’s conjecture for Lω₁ω*](https://github.com/cameronfreer/vaught-conjecture-counterexample),
  2026. The authors cite the release [`main-theorem-2026-10-11`](https://github.com/cameronfreer/vaught-conjecture-counterexample/tree/main-theorem-2026-10-11).

The [BibTeX entries](REFERENCES.bib) cover both works. The
[software citation](vendor/licenses/VaughtConjecture/CITATION.cff)
is reproduced from AFK. The source actually adapted here is snapshot
`abcfb65`. See the [source notes](vendor/README.md) for the Lean 4.36.0
changes, dependencies and instructions for comparing the proof with upstream.

## License

The [Apache License, Version 2.0](LICENSE) applies to the code only,
including the Lean sources, build configuration and verification scripts.
This grant excludes the documentation and any accompanying paper.
Third-party code retains its [original licenses and notices](vendor/README.md).
See [NOTICE](NOTICE) for third-party attributions.
