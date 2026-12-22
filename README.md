# FedigLean: Lean 4 Formalization of FedIG

This repository contains the Lean 4 + Mathlib formalization accompanying the paper ***Federated Domain Generalization via Causal Invariance*** (FedIG).

The formalization covers both theoretical pillars of the paper:

1. **Optimization theory (`FedigLean.Opt`):** Danskin's theorem, V-REx objective equivalence on the extended simplex, relative interiority conditions, Lipschitz continuity of the aggregated gradient, deterministic Algorithm 1 correspondence, and `O(1/T)` sublinear convergence.
2. **Causal invariance and block-identifiability (`FedigLean.Causal`):** the `BregmanLoss` interface (with a squared-error instance), `DiffeoOntoImage`, the structural data-generating process (DGP-1 to DGP-5), auxiliary Lemmas 1–3, Proposition 1 (ERM exploits spurious features), Theorem 5 (risk equalization), Theorem 6 (causal factorization and worst-case optimality over `𝒫°`), Definition 1 (block-identifiability), and Corollary 1 (spurious-free, complete, and block-identified representations).

All proofs are checked with `autoImplicit = false` and `relaxedAutoImplicit = false`, with **no `sorry`, `admit`, or custom `axiom` declarations** across the library.

---

## Toolchain & Versions

| Component | Version / Pinned Revision |
| :--- | :--- |
| Lean 4 | `leanprover/lean4:v4.37.0-rc2` ([`lean-toolchain`](lean-toolchain)) |
| Mathlib 4 | `f32678fb6cd34a4a6cd8eb0f89cab6197b079716` ([`lake-manifest.json`](lake-manifest.json)) |
| Package | `fedig_lean` v0.1.0, default target `FedigLean` ([`lakefile.toml`](lakefile.toml)) |
| CI | [`leanprover/lean-action@v1`](.github/workflows/lean_action_ci.yml) |

---

## Build & Verify

With [`elan`](https://github.com/leanprover/elan) installed, run from the repository root:

```bash
# Build the entire library (fetches the pinned Lean toolchain and Mathlib cache if needed)
lake build

# Verify there are no sorry, admit, or custom axiom declarations
grep -rnE '\b(sorry|admit|axiom)\b' FedigLean/ FedigLean.lean Main.lean
```

---

## Repository Structure

```text
.
├── FedigLean.lean                        # Library root importing all modules
├── FedigLean/
│   ├── Basic.lean                        # Template module
│   ├── Common/
│   │   ├── Simplex.lean                  # Extended simplex Δ_K(λ_min), compactness, 1-Lipschitz Euclidean projection
│   │   └── ClientStats.lean              # clientMean, clientVar, chi2Unif, completing-the-square identities
│   ├── Opt/
│   │   ├── Danskin.lean                  # Theorem 1: Danskin's theorem (Fréchet & gradient forms)
│   │   ├── ObjectiveEquiv.lean           # Theorem 2: V-REx objective equivalence & Remark 1 (interiority)
│   │   ├── LipschitzGrad.lean            # Theorem 3: Lipschitz continuity of ∇_h F
│   │   └── Convergence.lean              # Descent lemma, Algorithm 1 step equivalence, Theorem 4, r1Witness
│   └── Causal/
│       ├── Loss.lean                     # BregmanLoss interface & squaredErrorLoss instance
│       ├── Diffeo.lean                   # DiffeoOntoImage, composition, left-cancellation, σ-algebra invariance
│       ├── DGP.lean                      # FedigDGP (DGP-1..5) & Lemmas 1–3
│       ├── RiskEqualization.lean         # Proposition 1 (ERM) & Theorem 5 (risk equalization)
│       ├── Factorization.lean            # Theorem 6 (causal factorization, unseen clients, worst-case optimality)
│       └── BlockIdentifiability.lean     # measureSupport, Definition 1, Corollary 1, end-to-end chain, r2Witness
├── lakefile.toml
├── lake-manifest.json
└── lean-toolchain
```

---

## Paper-to-Lean Correspondence

| Paper Result | Label | Lean Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (Danskin's theorem) | `th:danskin` | `danskin_maximizer_tendsto`, `danskin_hasFDerivAt`, `danskin_hasGradientAt`, `danskin_gradient` | [`FedigLean/Opt/Danskin.lean`](FedigLean/Opt/Danskin.lean) |
| **Theorem 2** (Objective equivalence) | `th:vrex` | `vrex_objective_equivalence`, `lambdaStar_isMax`, `lambdaStar_unique`, `lambdaStar_eq_lambdaUnc_of_relint` | [`FedigLean/Opt/ObjectiveEquiv.lean`](FedigLean/Opt/ObjectiveEquiv.lean) |
| **Remark 1** (Relative interiority) | `rem:interiority` | `remark_interiority` | [`FedigLean/Opt/ObjectiveEquiv.lean`](FedigLean/Opt/ObjectiveEquiv.lean) |
| **Theorem 3** (Lipschitz gradient) | `th:lipschitz` | `fedigPrimalObj_hasGradientAt`, `lambdaStar_lipschitz`, `fedig_grad_lipschitz` | [`FedigLean/Opt/LipschitzGrad.lean`](FedigLean/Opt/LipschitzGrad.lean) |
| **Algorithm 1** (deterministic step) | — | `alg1CandidateLam_eq_lambdaStar`, `alg1_step_eq_gd` | [`FedigLean/Opt/Convergence.lean`](FedigLean/Opt/Convergence.lean) |
| **Theorem 4** (Sublinear convergence) | `th:convergence` | `descent_lemma`, `gd_sublinear_convergence`, `fedig_sublinear_convergence`, `fedig_sublinear_convergence_inf` | [`FedigLean/Opt/Convergence.lean`](FedigLean/Opt/Convergence.lean) |
| **Lemma 1** (Invariant reference risk) | `lemma:invariant_bayes` | `FedigDGP.lemma1_invariant_bayes`, `FedigDGP.risk_P_bar_causalPredictor` | [`FedigLean/Causal/DGP.lean`](FedigLean/Causal/DGP.lean) |
| **Lemma 2** (Decorrelated client `Q°`) | `lemma:decorrelated_client` | `FedigDGP.Q_circ_measure_affine`, `FedigDGP.risk_Q_circ_eq_affine`, `FedigDGP.risk_Q_circ_excess`, `FedigDGP.condExpPred_Q_circ_ae_eq` | [`FedigLean/Causal/DGP.lean`](FedigLean/Causal/DGP.lean) |
| **Lemma 3** (Null-set transfer) | `lemma:abs_cont` | `FedigDGP.null_set_transfer`, `FedigDGP.null_set_transfer_client`, `FedigDGP.null_set_transfer_P_bar` | [`FedigLean/Causal/DGP.lean`](FedigLean/Causal/DGP.lean) |
| **Proposition 1** (ERM exploits spurious features) | `prop:erm_spurious` | `FedigDGP.prop1_erm_spurious` | [`FedigLean/Causal/RiskEqualization.lean`](FedigLean/Causal/RiskEqualization.lean) |
| **Theorem 5** (Risk equalization) | `th:invariance` | `FedigDGP.thm5_part1_vanishing_variance`, `FedigDGP.thm5_part2_clusterPt`, `FedigDGP.thm5_invariance` | [`FedigLean/Causal/RiskEqualization.lean`](FedigLean/Causal/RiskEqualization.lean) |
| **Theorem 6** (Causal factorization) | `th:causal_factorization` | `FedigDGP.thm6_part1_condIndep`, `FedigDGP.thm6_causal_factorization` | [`FedigLean/Causal/Factorization.lean`](FedigLean/Causal/Factorization.lean) |
| **Definition 1** (Block-identifiability) | `df:block_identifiability` | `FedigDGP.BlockIdentifiable` | [`FedigLean/Causal/BlockIdentifiability.lean`](FedigLean/Causal/BlockIdentifiability.lean) |
| **Corollary 1** (Block identification) | `cor:block_identification` | `FedigDGP.cor1_part1_rep_eq`, `FedigDGP.cor1_part1_same_law`, `FedigDGP.cor1_part1_condIndep`, `FedigDGP.cor1_part1_bayes_readout`, `FedigDGP.cor1_part1_condExp_readout`, `FedigDGP.cor1_part2_complete`, `FedigDGP.cor1_part3_block_identification`, `FedigDGP.cor1_block_identification` | [`FedigLean/Causal/BlockIdentifiability.lean`](FedigLean/Causal/BlockIdentifiability.lean) |
| **End-to-end chain** (Thm. 6 → Cor. 1) | — | `FedigDGP.thm6_cor1_end_to_end` | [`FedigLean/Causal/BlockIdentifiability.lean`](FedigLean/Causal/BlockIdentifiability.lean) |

---

## Non-Vacuity Witnesses

To ensure the hypothesis bundles are satisfiable rather than vacuously true, the library includes concrete inhabitants:

- **`FedigLean.Opt.r1Witness`** ([`FedigLean/Opt/Convergence.lean`](FedigLean/Opt/Convergence.lean)): instantiates Theorems 2, 3, and 4 for `K = 2`, `d = 1`, `μ = 1`, `γ = 1`, `λ_min = -1`, and constant client risks `R₀(h) = 1`, `R₁(h) = 2`.
- **`FedigLean.Causal.squaredErrorLoss`** ([`FedigLean/Causal/Loss.lean`](FedigLean/Causal/Loss.lean)): proves that squared error `(ŷ - y)²` with `L²` admissibility, conditional expectation `Q[Y | m]`, and pointwise mean `∫ y, y ∂μ` satisfies every axiom of `BregmanLoss`.
- **`FedigLean.Causal.r2Witness`** ([`FedigLean/Causal/BlockIdentifiability.lean`](FedigLean/Causal/BlockIdentifiability.lean)): constructs a concrete 2-client `FedigDGP` instance using `squaredErrorLoss` with `Zc = Zs = Y = YHat = ℝ`, `X = ℝ × ℝ`, `P_Zc = δ₀`, `K_Y zc = δ_{zc}`, `K_Zs 0 = δ₀`, `K_Zs 1 = δ₁`, and `λ° = (1/2, 1/2)`.

---

## Formalization Notes & Scope

- **Deterministic Algorithm 1 correspondence:** `alg1_step_eq_gd` establishes that under full batches (`B_i^t = D_i`), zero momentum (`β = 0`), and inner step size `η_λ = 1 / (2 μ K)`, one step of Algorithm 1 coincides identically with exact gradient descent on the primal objective `F(h)`.
- **Measure-level affine decomposition:** DGP-3 and Lemma 2 express the affine combination `Q° = ∑ᵢ λ°ᵢ Pᵢ` as a positive-measure equality by splitting `λ°ᵢ` into its positive and negative parts (`Q_circ_measure_affine`), avoiding signed-measure integration.
- **Integral-free descent lemma:** `descent_lemma` is proved via 1D monotonicity (`antitoneOn_of_hasDerivWithinAt_nonpos`) rather than Bochner line integrals.
- **Diffeomorphisms onto their image:** `DiffeoOntoImage S` packages a `ContDiffOn ℝ ⊤` bijection onto its image with a globally measurable inverse `invFun` and `ContDiffOn ℝ ⊤` regularity on `toFun '' S`. In Corollary 1 Part 3, the left-cancellation map `κ := (ψ̂*)⁻¹ ∘ ψ` is constructed via `DiffeoOntoImage.leftCancel`.
- **Conditional expectation readout:** `cor1_part1_condExp_readout` states `E[Y | Φ(X), E = i] = ψ̂*(Φ(X))` a.s. via measurable real-valued scalarizations `yVal : Y → ℝ` and `pVal : YHat → ℝ` (specializing to `id` when `Y = YHat = ℝ`).
- **Strictly proper losses:** `BregmanLoss` abstracts conditional and pointwise Bregman decompositions over sub-σ-algebras `m ≤ m₀` and probability measures on `Y`, instantiated concretely by `squaredErrorLoss`.

---

