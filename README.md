# Periodic lattice Gibbs limits and Gaussian chaos

Research manuscripts and replayable Lean source for periodic two-dimensional lattice `P(phi)_2` Gibbs measures.

## Articles

- **Joint Sobolev limits of site Wick powers for periodic lattice Gibbs measures** — aiXiv:2612.02306. [PDF](paper/companion-wick-vector/main.pdf) | [LaTeX source](paper/companion-wick-vector/main.tex). This is the article record's Wick-limit paper; it establishes joint limits for finite Wick vectors and the factorially weighted infinite hierarchy.
- **Subcritical Gaussian Multiplicative Chaos on Actual Periodic Lattices and Its Gibbs Transfer** — independent GMC article. [PDF](paper/actual-periodic-lattice-gmc/main.pdf) | [LaTeX source](paper/actual-periodic-lattice-gmc/main.tex). It treats positive atomic GMC limits under the massive Gaussian law and actual lattice Gibbs laws. The article-specific scope and formalization note is in [its directory](paper/actual-periodic-lattice-gmc/README.md).
- **Wick Powers, Critical Chaos and Extremes of the Periodic Lattice P(phi)2 Field** — latest combined manuscript. [PDF](paper/periodic-pphi2-wick-chaos-extremes/main.pdf) | [LaTeX source and included sections](paper/periodic-pphi2-wick-chaos-extremes/). Its proof notes, targeted checks, and the related torus extremal-process paper are in [research support](research-support/periodic-pphi2-wick-chaos-extremes/). This manuscript has not been submitted to aiXiv.
- **A holomorphic Wick exponential for periodic lattice Gibbs limits** — separate manuscript. [PDF](paper/main.pdf) | [LaTeX source](paper/main.tex). This manuscript is not the article published as aiXiv:2612.02306.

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

The Lean hierarchy endpoint formalizes sequence-valued Gibbs weak convergence under its stated factorial-weight condition. The sharp holomorphic radius, compact-open convergence, Wasserstein conclusions, heat-cutoff identification, and Gaussian multiplicative chaos arguments in these manuscripts are analytic paper proofs; this repository does not claim that those results are formalized in Lean. In particular, the GMC article's atomic-measure and Gibbs-transfer theorems are not claimed as Lean theorems. The mixed-observation moment corollary and concrete lattice tail parameter choice in the Wick article are likewise analytic.

No raw agent sessions are included.

## Attribution

The Lean code is licensed under Apache-2.0. Source headers credit Michael R. Douglas for adaptations from GaussianField, including the finite-lattice operator and weak-dual reconstruction. See [LICENSE](LICENSE) and [GaussianField](https://github.com/mrdouglasny/GaussianField).
