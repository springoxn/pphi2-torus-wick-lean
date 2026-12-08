# Wick limits and holomorphic exponentials for periodic lattice Gibbs measures

Research manuscripts and replayable Lean source for periodic two-dimensional lattice `P(phi)_2` Gibbs measures.

The current article studies a Hilbert-valued holomorphic Wick exponential, its sharp Gaussian square-mean disk, convergence under the Gibbs tilt, and positive atomic measures throughout the real subcritical interval. The companion manuscript establishes joint Sobolev limits of site Wick powers and the factorially weighted infinite hierarchy.

- [Current article PDF](paper/main.pdf) | [LaTeX source](paper/main.tex)
- [Wick-vector companion PDF](paper/companion-wick-vector/main.pdf) | [LaTeX source](paper/companion-wick-vector/main.tex)

## Formalized results

| Result | Declaration | Replay record |
| --- | --- | --- |
| Actual site Gibbs law, lifted field | `gibbsActualSiteLaw_nyquist_tendsto` | [Dec 6 package](audit/replay-20261206.log) |
| Finite vector of site Wick powers | `gibbsActualSiteWickVector_tendsto` | [Dec 6 package](audit/replay-20261206.log) |
| Factorially weighted infinite Wick hierarchy | `gibbsActualSiteWickHierarchy_tendsto` | [Hierarchy package and evidence](formalization/hierarchy/) |
| Continuous finite projections of the hierarchy limit | `gibbsActualSiteWickHierarchy_project_map` | [Hierarchy package and evidence](formalization/hierarchy/) |

The hierarchy package includes its complete local import closure, Lean and Mathlib pins, server build output, endpoint replays, and source checksums. Its recorded build and targeted replays ran on Server 161 on December 7, 2026, with Lean 4.34.0-rc2 and Mathlib revision `852d20a84581aeba8527bd01d0be361d8c0e71c0`. Both hierarchy declarations report `propext`, `Classical.choice`, and `Quot.sound`; neither depends on `sorryAx` or project-specific axioms.

To replay the hierarchy package with elan installed:

```sh
cd formalization/hierarchy
lake exe cache get
lake build AImathPPhi2Clean
lake env lean AImathPPhi2Clean/GibbsActualWickHierarchyLimit.lean
lake env lean AImathPPhi2Clean/GibbsActualWickHierarchyMarginals.lean
```

The December 6 package and its earlier field, finite-vector, moment, and tail checks remain at the repository root; see [verification notes](paper/verification.md).

## Scope

The Lean hierarchy endpoint formalizes sequence-valued Gibbs weak convergence under its stated factorial-weight condition. The sharp holomorphic radius, compact-open convergence, Wasserstein conclusions, heat-cutoff identification, and Gaussian multiplicative chaos arguments in the current article are analytic paper proofs; this repository does not claim that those results are formalized in Lean. The mixed-observation moment corollary and concrete lattice tail parameter choice in the companion paper are likewise analytic.

No raw agent sessions are included.

## Attribution

The Lean code is licensed under Apache-2.0. Source headers credit Michael R. Douglas for adaptations from GaussianField, including the finite-lattice operator and weak-dual reconstruction. See [LICENSE](LICENSE) and [GaussianField](https://github.com/mrdouglasny/GaussianField).
