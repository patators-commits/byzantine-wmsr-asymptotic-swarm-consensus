# Resilient Asymptotic W-MSR Multi-Agent Consensus Under Adaptive Equivocating Byzantine Attacks and Sharpness Against Minimum Degree 2f

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25659668.svg)](https://doi.org/10.5281/zenodo.25659668)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of `OperationalByzantineWMSR.resilient_asymptotic_wmsr_consensus_and_degree_insufficiency` (LeBlanc, Zhang, Koutsoukos, and Sundaram, *IEEE JSAC* 2013):
1. On any $(2f + 1)$-robust network, operational synchronous `W-MSR` ($f$-trimmed mean) converges asymptotically as $t \to \infty$ to exact consensus inside the initial honest convex hull against **every adaptive, time-varying, recipient-equivocating $f$-Byzantine attack schedule**;
2. Minimum degree $2f$ alone is insufficient even when $0$ nodes are Byzantine (`|x(t) u - x(t) w| = 1` for all $t \ge 0$).
