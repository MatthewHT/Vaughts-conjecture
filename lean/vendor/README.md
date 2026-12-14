# Sources of the infinitary proof

The application imports the theorem
`VaughtConjecture.MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels`
from [AFKBatch/Gf010b9bf17348.lean](AFKBatch/Gf010b9bf17348.lean).
The source for this theorem is [Ackerman, Freer and Knight’s Lean proof](https://github.com/cameronfreer/vaught-conjecture-counterexample)
at snapshot [`abcfb65`](https://github.com/cameronfreer/vaught-conjecture-counterexample/commit/abcfb65).
Their [software citation](licenses/VaughtConjecture/CITATION.cff) identifies
the release `main-theorem-2026-10-11`. For their mathematical result see
[*A counterexample to Vaught’s Conjecture for Lω₁,ω*](https://arxiv.org/abs/2610.15217).
Both references are in [REFERENCES.bib](../REFERENCES.bib).

## Source changes

This directory contains the portion of AFK used in the proof, licensed under
[Apache 2.0](licenses/VaughtConjecture/LICENSE). The original snapshot used
Lean 4.36.0-rc1. The transfer project targets Lean 4.36.0.

- The 357 upstream modules compile as 39 local AFK modules. The 21 files in
  `AFKBatch/` combine sources in anonymous sections with shared imports.
  The other 18 retain their original module names.
- The combined imports bring three helpers into scope from two different
  modules. In `VaughtConjecture.Continuation.SourceGapDoubledReading` the
  corresponding names and their local uses have the prefix `doubled_`.
- Each of the 28 modified files has a notice at the top. Original copyright
  and attribution notices have been retained.

The [original infinitary challenge](../reference/InfinitaryChallenge.lean.txt)
also comes from AFK. [Reference.lean](../AFKCheck/Reference.lean) uses its
definitions with local imports. [Result.lean](../AFKCheck/Result.lean) uses
the existential statement as an input for the conditional reduction. Both
files identify the changes and keep the original copyright notice.

## Checking the sources

[SOURCES.json](SOURCES.json) records the AFK source revision, the SHA-256
hashes of the original files, their positions in the combined modules, and
the hashes of the compiled sources. From the project root, run

```sh
python vendor/check.py
```

To reconstruct the source transformations, pass the directory of an AFK
checkout at `abcfb65`. For example, with the checkout in a sibling folder,
run

```sh
python vendor/check.py ../vaught-conjecture-counterexample
```

The script verifies the original hashes with LF line endings, applies the
grouping and renaming, and compares the resulting text with the local files.

## External dependencies

Lake fetches [InfinitaryLogic](https://github.com/cameronfreer/infinitary-logic),
[ComputableModelTheory](https://github.com/cameronfreer/computable-model-theory),
[TauCeti](https://github.com/TauCetiProject/TauCeti) and
[Mathlib](https://github.com/leanprover-community/mathlib4) into
`.lake/packages/`. Their sources are outside this directory. The build
uses the original imports and documentation attributes of those libraries.

After Lake fetches the packages, `python vendor/check.py --packages` also
checks each of these four Git checkouts for the commit recorded in
[lake-manifest.json](../lake-manifest.json) and for changes to tracked files.
The script requires Python 3 and Git. It is optional for the Lean build.
