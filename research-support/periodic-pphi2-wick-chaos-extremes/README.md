# Research support

This directory collects the proof notes and targeted symbolic or numerical probes cited by the December 10, 2026 manuscript. It also includes the related article Critical Chaos and the Extremal Process of the Lattice P(phi)2 Field on the Torus as related-extremal-process/main.tex and main.pdf.

## Contents

- proofs/ contains the critical GMC localization and Gibbs transfer arguments, local Dirichlet and harmonic covariance comparisons, Fourier-shift estimates, finite-part normalization, BGH derivative calibration, extremal-process shift identification, and the common Gibbs coupling note.
- probes/ contains the corresponding targeted SymPy checks. They check displayed identities and selected finite-mesh estimates; they are not substitutes for the analytic arguments.
- related-extremal-process/ is the related standalone paper source and PDF.

The main manuscript and each support document describe their mathematical scope. In particular, the Lean replay package covers the field and Wick hierarchy endpoints; no Lean formalization of the critical GMC or extremal-process theorem is claimed here. This repository snapshot does not include the AImath project graph, runtime logs, or agent sessions.

To run an individual probe, use Python 3 with SymPy and call its run_all() function. The probes are copied as source; this directory does not claim to pin a Python environment or reproduce a full project-wide verification run.
