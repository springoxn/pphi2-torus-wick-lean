# Joint Wick limits for periodic lattice Gibbs measures

Lean 4 companion to *Joint Wick limits for periodic lattice Gibbs measures and their Lean formalization* by YJ Zheng. For every finite `K` and `s > 0`, the symmetric Nyquist lifts of the first `K` site Wick powers under the actual periodic lattice `P(phi)_2` Gibbs law converge jointly in the product of negative Sobolev spaces on the fixed two-dimensional torus.

[Read the paper (PDF)](paper/main.pdf) | [LaTeX source](paper/main.tex)

## Main declarations

| Result | Lean declaration |
| --- | --- |
| Joint weak convergence of the Wick vector | [`gibbsActualSiteWickVector_tendsto`](AImathPPhi2Clean/GibbsActualWickVectorLimit.lean) |
| Weak convergence of the lifted field | [`gibbsActualSiteLaw_nyquist_tendsto`](AImathPPhi2Clean/GibbsActualMeasureLimit.lean) |

Both declarations are in `Pphi2Clean.UpstreamLattice`. Their complete axiom footprint is `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

From the repository root with elan installed, run the following commands.

```sh
lake exe cache get
lake build AImathPPhi2Clean
lake env lean AImathPPhi2Clean/GibbsActualMeasureLimit.lean
lake env lean AImathPPhi2Clean/GibbsActualWickVectorLimit.lean
lake env lean AImathPPhi2Clean/GibbsHalfDegreeMoments.lean
lake env lean AImathPPhi2Clean/GibbsDoubleExponentialTail.lean
```

The toolchain and all Lake package revisions are pinned. The source tree includes all local transitive imports of the four replay files. The endpoint files print their axiom dependencies. The server transcript records the build, all four replays, and source hashes. [elan](https://github.com/leanprover/elan) | [Server transcript](audit/replay-20261206.log)

The auxiliary Lean modules cover half-degree growth at natural moment orders and the conditional Markov tail implication. The paper gives the mixed-moment corollary and the concrete double-exponential tail parameter choice analytically.

## Attribution

The Lean code carries the Apache 2.0 license. Source headers credit Michael R. Douglas for adaptations from GaussianField, including the finite-lattice operator and weak-dual reconstruction. [License](LICENSE) | [GaussianField](https://github.com/mrdouglasny/GaussianField)

Related published replay packages cover the finite-lattice Gaussian covariance and the free-field Nyquist limit. [Finite-lattice covariance](https://github.com/springoxn/pphi2-clean-finite-lattice) | [Free-field limit](https://github.com/springoxn/periodic-gaussian-lean)
