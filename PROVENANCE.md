# Authorship, provenance, and verification

## Human research contribution

**Paweł Małmyga** formulated and directed the research. His contribution includes the original question concerning the position of the current observation relative to its exponentially weighted reference level, the endpoint-coordinate framework, the connection to Wilder's RSI and its log odds, the selection of research assumptions and mathematical claims, and the practical and financial interpretation of the results.

He reviewed and selected the final mathematical statements and is responsible for their interpretation, the correspondence between informal and formal claims, and publication and citation decisions.

## AI-assisted research and implementation

AI systems contributed substantially to candidate derivations and extensions, proof design, auxiliary definitions and lemmas, translation into Lean 4, identification of Mathlib results, tactic construction, debugging, symbolic checking, literature contextualization, module organization, documentation and editorial preparation.

The work was iterative: Paweł Małmyga supplied the research direction, constraints, interpretive framework and final judgment, while AI tools assisted with detailed mathematical arguments and the checked formal implementation. AI systems are not listed as authors because they cannot accept responsibility for published claims. AI-generated arguments and proof scripts were not treated as evidence of correctness on their own.

## Verification and reproducibility

The Lean kernel checks that each accepted declaration follows from its formal assumptions and the imported foundations. The public formalization release contains no proof placeholders or project-defined axioms. The exact declaration-level scope is documented in [FORMALIZATION.md](FORMALIZATION.md).

The main manuscript supplies conventional proofs of the complete stationary nonlinear limit, the Berry–Esseen bound and the analytic variance-remainder estimates. The pinned symbolic audit independently reproduces the finite coefficient algebra. The heavy-tail note provides a separate conventional argument; the numerical supplements document reproducible synthetic experiments.

Machine verification establishes formal derivability. Mathematical novelty, the suitability of modeling assumptions for observed time series, empirical calibration and trading performance are distinct questions.

The Lean toolchain and Mathlib dependencies are pinned. From the repository root:

```bash
lake exe cache get
lake build
```

For reproducible citation, use the exact tagged repository revision corresponding to the published material. The December 2026 manuscript identifies the original formalization commit explicitly.

See the [main manuscript](manuscript/Endpoint_Coordinate_Formalized.pdf), [formalization map](FORMALIZATION.md) and [supplementary materials](supplement/README.md).
