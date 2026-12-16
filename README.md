# Endpoint Coordinate

[![Lean build](https://github.com/pawelmalmyga-ai/EndpointCoordinate/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/pawelmalmyga-ai/EndpointCoordinate/actions/workflows/lean_action_ci.yml)
[![Zenodo concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23221388.svg)](https://doi.org/10.5281/zenodo.23221388)

**Paweł Małmyga — Independent researcher**

Endpoint Coordinate develops the exact geometry and statistical foundations of Wilder's RSI and its log-odds transform across lookbacks. The research combines conventional mathematical proofs, a companion Lean 4 formalization, exact symbolic calculations, and reproducible numerical experiments.

## Research manuscript

**Endpoint Coordinates and Wilder's Log-Odds RSI: Geometry and Statistical Foundations of Cross-Lookback Normalization**  
September 2026 — revised December 2026

- [Read the manuscript (PDF)](manuscript/Endpoint_Coordinate_Formalized.pdf)
- [LaTeX source](manuscript/Endpoint_Coordinate_Formalized.tex)
- [SSRN paper record](https://doi.org/10.2139/ssrn.7715899) (the record may temporarily display the earlier manuscript during revision processing)
- [Zenodo research archive — all versions](https://doi.org/10.5281/zenodo.23221388)

## Main idea: RSI as an endpoint coordinate

Let $X_t$ be a time series and $M_t$ its exponential mean. Let $S_t$ and $A_t$ be the exponentially smoothed signed and absolute increments, respectively, all using the same gain $\alpha$. Under matched initialization,

$$X_t-M_t=\frac{1-\alpha}{\alpha}S_t.$$

With Wilder's gain $\alpha=1/n$, $n>1$, and $A_t>0$, the normalized displacement from the mean is bounded by $n-1$. Wilder's RSI is its affine representation:

$$\mathrm{RSI}_t=50+50\frac{X_t-M_t}{(n-1)A_t}.$$

Writing $F_t=S_t/A_t$, the log-odds coordinate is

$$L_t=\log\frac{\mathrm{RSI}_t}{100-\mathrm{RSI}_t}=2\operatorname{atanh}(F_t),$$

for positive upward and downward directional masses. These identities are distribution-free; any initial mismatch decays geometrically. At the directional endpoints the log odds take extended-real values. The manuscript specifies the initialization and domain conditions.

## Statistical results

For stationary infinite-past smoothers with centered i.i.d. innovations of finite positive variance, the manuscript proves

$$\frac{\sqrt n}{C_F}L_n\Rightarrow\mathcal N(0,1),\qquad C_F=\frac{\sqrt 2\,\sigma}{\mathbb E|\varepsilon|}.$$

A finite third absolute moment yields a uniform Berry–Esseen bound of order $n^{-1/2}$ for the full nonlinear coordinate. For symmetric innovation laws with no atom at zero and the exponential and logarithmic integrability conditions in the manuscript, a fourth-order variance expansion gives

$$g_F^*(n)=\frac{C_F^2}{\operatorname{Var}(L_n)}=n-K_F+\frac{A_F}{n}+\frac{B_F}{n^2}+O(n^{-3}).$$

| Innovation law | Leading scale $C_F$ | First correction $K_F$ |
| --- | ---: | ---: |
| Laplace | 2 | 4/3 |
| Gaussian | $\sqrt\pi$ | $(15\pi-28)/12$ |

The distinct first corrections imply that even with law-specific leading scales, no single fixed shift $n-c$ eliminates the first-order variance error for both laws. Matching variances alone does not ensure equal tail probabilities.

Three lengths therefore have distinct meanings:

| Quantity | Meaning |
| --- | --- |
| $n-1$ | Exact geometric support scale of normalized endpoint displacement |
| $2n-1$ | Standard inverse-energy effective length of the linear Wilder smoother |
| $g_F^*(n)$ | Law-dependent variance-normalizing length of the nonlinear log odds |

The probabilistic results in the manuscript use integer $n\ge2$. The deterministic identities apply to real $n>1$. The additive innovation model applies directly to increments of the chosen input, which can be price or log price; multiplicative price dynamics are studied separately in the numerical supplements.

## Lean 4 formalization and verification

The companion formalization cited in the paper is [release v1.0.0, commit 1d8013c](https://github.com/pawelmalmyga-ai/EndpointCoordinate/commit/1d8013c8ae9c7d11a96550cb377ca95f72b7d4b4). The Lean source contains 250 named theorem declarations and was built without proof placeholders or project-defined axioms in the recorded public release.

| Layer | Verification method |
| --- | --- |
| Matched recursion, finite-path geometry, Wilder directional masses, RSI and log-odds identities | Lean kernel |
| Exponential weight energy, effective length, weighted variance and selected limit results | Lean kernel |
| Finite-variance CLT for normalized finite linear rows with vanishing omitted squared-weight mass | Lean kernel |
| Conditional local and distributional log-odds transfer | Lean kernel |
| Full stationary nonlinear CLT, Berry–Esseen bound and analytic variance remainder | Conventional proofs in the main manuscript |
| Moment and cumulant coefficients | Exact symbolic audit |
| Student-t first-shift extension | Conventional companion note; selected formula identities checked in Lean |
| Finite-lookback normality and multiplicative price paths | Reproducible synthetic experiments |

The linear-row CLT and conditional nonlinear transfer are formalized separately. The complete stationary nonlinear theorem is proved in the manuscript. The Lean definitions of finite-variance shift coefficients have checked algebraic consequences; their interpretation as coefficients of the nonlinear variance expansion follows from the analytic arguments.

See [FORMALIZATION.md](FORMALIZATION.md) for the declaration-level map, hypotheses and scope.

### Repository structure

| Module | Role |
| --- | --- |
| `EndpointCoordinate/Core.lean` | Exact finite-path geometry and classical Wilder recursion |
| `EndpointCoordinate/Probability.lean` | Exponential kernel, energy, effective length and finite variances |
| `EndpointCoordinate/Stationary.lean` | Infinite-past smoother, tail energy and law-dependent constants |
| `EndpointCoordinate/Asymptotics.lean` | Local calculus and deterministic transfer |
| `EndpointCoordinate/CLT.lean` | Conditional weak-convergence transfer |
| `EndpointCoordinate/Gaussian.lean` | Gaussian finite-row benchmark |
| `EndpointCoordinate/Laplace.lean` | Laplace characteristic-function benchmark |
| `EndpointCoordinate/TriangularArray.lean` | Laplace triangular-array limit |
| `EndpointCoordinate/Student.lean` | Student-t moment-profile and formula interfaces |
| `EndpointCoordinate/FiniteVarianceCLT.lean` | Finite-variance linear-row CLT |
| `EndpointCoordinate.lean` | Root module |

## Supplementary research

| Material | Purpose |
| --- | --- |
| [Symbolic coefficient audit](supplement/moment_expansion_audit.py) | Exact moment–cumulant and formal-series algebra |
| [Student-t First Shift Note](supplement/Student_t_First_Shift_Note.pdf) | Heavy-tail first-order variance correction |
| [Numerical Normality Audit](supplement/normality_audit/Numerical_Normality_Audit.pdf) | Synthetic finite-lookback distribution and calibration diagnostics |
| [Price-Path Normality Audit](supplement/price_path_normality_audit/Price_Path_Normality_Audit.pdf) | Classical price RSI under exponentiated log returns versus the additive log-price benchmark |

The numerical supplements include generating code, pinned dependencies, aggregate outputs, representative draws, figures and validation checks. The price-path study separates scale calibration from shape effects introduced by exponentiation. The experiments use synthetic data rather than empirical market returns.

See [supplement/README.md](supplement/README.md), the [normality audit guide](supplement/normality_audit/README.md) and the [price-path audit guide](supplement/price_path_normality_audit/README.md).

## Reproduction

The Lean toolchain and Mathlib revision are pinned in `lean-toolchain` and `lake-manifest.json`.

```bash
git clone https://github.com/pawelmalmyga-ai/EndpointCoordinate.git
cd EndpointCoordinate
lake exe cache get
lake build
```

Run the exact symbolic audit from the repository root:

```bash
python -m pip install -r supplement/requirements.txt
python supplement/moment_expansion_audit.py
```

The audit uses SymPy 1.14.0. GitHub Actions checks Lean sources for proof placeholders, runs the symbolic audit and builds the Lean project on pushes to `main` and pull requests.

The [release record](RELEASE_CHECKLIST.md) documents verification checks, and [CHANGELOG.md](CHANGELOG.md) records project revisions.

## Citation

- **Research paper:** Małmyga, P. (2026). *Endpoint Coordinates and Wilder's Log-Odds RSI: Geometry and Statistical Foundations of Cross-Lookback Normalization*. September 2026, revised December 2026. [SSRN](https://doi.org/10.2139/ssrn.7715899).
- **Software and research materials:** use the [Zenodo concept DOI](https://doi.org/10.5281/zenodo.23221388) to locate the archive and cite the version-specific DOI and release tag for the snapshot used. The original formalization release cited in the manuscript is [v1.0.0](https://github.com/pawelmalmyga-ai/EndpointCoordinate/releases/tag/v1.0.0), [DOI 10.5281/zenodo.23221389](https://doi.org/10.5281/zenodo.23221389).

Machine-readable metadata is available in [CITATION.cff](CITATION.cff).

## Authorship and license

Paweł Małmyga formulated the research question, selected the mathematical framework and assumptions, directed the work and accepts responsibility for the published claims. AI tools contributed substantially to derivations, proof drafting, Lean implementation, symbolic checks, debugging and editorial preparation. See [PROVENANCE.md](PROVENANCE.md) for the full disclosure and verification boundary.

Software is licensed under MIT; manuscripts, documentation, figures, tables and published research data are licensed under CC BY 4.0. See [LICENSE](LICENSE) for the file-level scope and attribution guidance.
