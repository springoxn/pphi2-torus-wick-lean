# Wick Powers, Critical Chaos and Extremes

Version 2 of the manuscript, dated December 26, 2026, proves joint limits for the actual periodic lattice P(phi)2 field, critical chaos, and the all-site extremal process. It also treats the weighted Wick hierarchy, its holomorphic generating function, real subcritical chaos, fixed-parameter supercritical atomic limits, and the near-critical and two-sided boundary-layer crossovers.

`main.pdf` is the compiled v2 manuscript. `main.tex` inputs the adjacent source files, including `construction-trajectory.tex`, `model.tex`, `coupling.tex`, `energies.tex`, `moments.tex`, `stability.tex`, `gibbs.tex`, `subcritical.tex`, `holomorphic.tex`, `critical.tex`, `supercritical.tex`, `near-critical.tex`, `intermediate-crossover.tex`, `formal-scope.tex`, `audit-normalization.tex`, `appendix-near-critical.tex`, and `appendix-crossover.tex`. The bibliography is embedded in `main.tex`; there are no external figure or bibliography files.

The manuscript's chaos and extremal-process results are analytic proofs. The related Lean package in this repository formalizes field and Wick-hierarchy weak-limit endpoints only; it does not formalize the critical GMC, supercritical GMC, or extremal-process theorems. `AUDIT.md` is a historical review of the earlier manuscript version. No aiXiv submission or original agent sessions are included.
