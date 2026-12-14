# Vaught's conjecture is false

[Paper (PDF)](Vaught.pdf) · [Lean 4 formalization](lean/) · [Build instructions](lean/README.md)

We construct a complete first-order theory in a countable language with exactly
$\aleph_1$ countable models up to isomorphism and no nonempty perfect set of
pairwise nonisomorphic countable models. This refutes the Vaught's conjecture.

The paper is ChatGPT output produced by Gabe Conant, James Freitag,
Matthew Harrison-Trainor, and Caroline Terry. The first page describes
how ChatGPT was used in the proof and the Lean formalization. A human written version is forthcoming.

The argument builds on the counterexample of Nathanael Ackerman, Cameron Freer, and Robin Knight (AFK) for
infinitary logic, showing how to transfer any such counterexample to first-order logic. Our Lean formalization builds on their Lean formalization (updated for Lean 4.36).

- **In the paper**, Theorem 1.1 transfers a counterexample in
  $L_{\omega_1,\omega}$ to a complete first-order theory. We apply it to the
  sentence constructed in [AFK's paper](https://arxiv.org/abs/2610.15217).
- **In the Lean code**, [FromAFK.lean](lean/Transfer/FromAFK.lean) uses
  [AFK's Lean formalization](https://github.com/cameronfreer/vaught-conjecture-counterexample)
  to verify the hypotheses of the transfer theorem for their sentence.
  [VaughtSolution.lean](lean/VaughtSolution.lean) gives the resulting
  first-order counterexample.

[BibTeX entries for both works](lean/REFERENCES.bib) are included with the code.

## Checking the proof

With Git and [Elan](https://github.com/leanprover/elan) installed, run
the following commands from the repository root.

```sh
cd lean
lake exe cache get
lake build
```

The [Lean README](lean/README.md) describes the checks performed by the build.
The code is distributed under the [Apache License 2.0](lean/LICENSE).
See [NOTICE](lean/NOTICE) for third-party credits.
