module

public import FedigLean.Common.Simplex
public import FedigLean.Common.ClientStats

/-!
# V-REx Objective Equivalence (Theorem 2, `th:vrex`) and Remark 1 (`rem:interiority`)

This file defines the FedIG inner objective `fedigInnerObj`, the closed-form unconstrained
maximizer `lambdaUnc`, the constrained maximizer `lambdaStar`, and the primal objective
`fedigPrimalObj`, and proves:
- `lambdaStar_isMax` and `lambdaStar_unique`
- `vrex_objective_equivalence` (Theorem 2): in the relative interior of `Δ_K(lam_min)`,
  `F(h) = clientMean (R · h) + (1 / (4 * μ)) * clientVar (R · h) + γ * ‖h‖^2`.
- `remark_interiority` (Remark 1): explicit `lam_min` bound ensuring relative interiority.
-/

@[expose] public section

namespace FedigLean.Opt

open scoped BigOperators
open FedigLean.Common

section Definitions

/-- Inner min-max objective `φ(h, lam) = ∑ i, lam i * R i h + γ * ‖h‖^2 - μ * χ²(lam ‖ 1/K)`. -/
noncomputable def fedigInnerObj {d K : ℕ}
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (μ γ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (∑ i : Fin K, lam i * R i h) + γ * ‖h‖ ^ 2 - μ * chi2Unif lam

/-- Unconstrained maximizer `λ^unc_i(h) = 1/K + (R_i(h) - R̄(h)) / (2 μ K)`. -/
noncomputable def lambdaUnc {d K : ℕ}
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin K) :=
  (WithLp.equiv 2 (Fin K → ℝ)).symm
    (fun i => 1 / (K : ℝ) + (R i h - clientMean (fun j => R j h)) / (2 * μ * (K : ℝ)))

/-- Projection center `c_i(h) = 1/K + R_i(h) / (2 μ K)` in Appendix E. -/
noncomputable def projCenter {d K : ℕ}
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin K) :=
  (WithLp.equiv 2 (Fin K → ℝ)).symm
    (fun i => 1 / (K : ℝ) + R i h / (2 * μ * (K : ℝ)))

/-- Unique constrained maximizer `λ*(h) = Π_{Δ_K}(c(h))`. -/
noncomputable def lambdaStar {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin K) :=
  projExtendedSimplex hK hmin (projCenter R μ h)

/-- Primal objective `F(h) = max_{lam ∈ Δ_K} φ(h, lam) = φ(h, λ*(h))`. -/
noncomputable def fedigPrimalObj {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (μ γ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fedigInnerObj R μ γ h (lambdaStar hK hmin R μ h)

end Definitions

section MaximizerProperties

lemma lambdaStar_mem {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    lambdaStar hK hmin R μ h ∈ extendedSimplex K lam_min :=
  projExtendedSimplex_mem hK hmin (projCenter R μ h)

lemma fedigInnerObj_eq_neg_sq_dist {d K : ℕ} (hK : 0 < K) {μ : ℝ} (hμ : 0 < μ)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin K)) :
    fedigInnerObj R μ γ h lam =
      -μ * (K : ℝ) * ‖lam - projCenter R μ h‖ ^ 2 +
        (clientMean (fun i => R i h) +
          (1 / (4 * μ * (K : ℝ))) * ∑ i : Fin K, (R i h) ^ 2 + γ * ‖h‖ ^ 2) := by
  unfold fedigInnerObj projCenter
  have hid := inner_obj_eq_neg_sq_dist hK hμ lam (fun i => R i h)
  dsimp only at hid
  linarith

lemma lambdaStar_isMax {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    ∀ lam ∈ extendedSimplex K lam_min,
      fedigInnerObj R μ γ h lam ≤ fedigInnerObj R μ γ h (lambdaStar hK hmin R μ h) := by
  intro lam hlam
  rw [fedigInnerObj_eq_neg_sq_dist hK hμ, fedigInnerObj_eq_neg_sq_dist hK hμ]
  have hdist : ‖projCenter R μ h - lambdaStar hK hmin R μ h‖ ≤ ‖projCenter R μ h - lam‖ :=
    projExtendedSimplex_min hK hmin (projCenter R μ h) lam hlam
  have hsq : ‖lambdaStar hK hmin R μ h - projCenter R μ h‖ ^ 2 ≤
      ‖lam - projCenter R μ h‖ ^ 2 := by
    rw [norm_sub_rev (lambdaStar hK hmin R μ h) (projCenter R μ h),
      norm_sub_rev lam (projCenter R μ h)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hdist
  have hμK : 0 ≤ μ * (K : ℝ) := mul_nonneg (le_of_lt hμ) (Nat.cast_nonneg K)
  nlinarith

lemma lambdaStar_unique {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) {lam : EuclideanSpace ℝ (Fin K)}
    (hlam : lam ∈ extendedSimplex K lam_min)
    (heq : fedigInnerObj R μ γ h lam = fedigInnerObj R μ γ h (lambdaStar hK hmin R μ h)) :
    lam = lambdaStar hK hmin R μ h := by
  rw [fedigInnerObj_eq_neg_sq_dist hK hμ, fedigInnerObj_eq_neg_sq_dist hK hμ] at heq
  have hμK_pos : 0 < μ * (K : ℝ) := mul_pos hμ (Nat.cast_pos.mpr hK)
  have hsq_eq : ‖projCenter R μ h - lam‖ ^ 2 =
      ‖projCenter R μ h - lambdaStar hK hmin R μ h‖ ^ 2 := by
    rw [norm_sub_rev (projCenter R μ h) lam,
      norm_sub_rev (projCenter R μ h) (lambdaStar hK hmin R μ h)]
    nlinarith
  have hnorm_eq : ‖projCenter R μ h - lam‖ = ‖projCenter R μ h - lambdaStar hK hmin R μ h‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
  have hmin_lam : ∀ q ∈ extendedSimplex K lam_min, ‖projCenter R μ h - lam‖ ≤ ‖projCenter R μ h - q‖ := by
    intro q hq
    rw [hnorm_eq]
    exact projExtendedSimplex_min hK hmin (projCenter R μ h) q hq
  exact (projExtendedSimplex_eq_of_min hK hmin hlam hmin_lam).symm

lemma lambdaUnc_sum_eq_one {d K : ℕ} (hK : 0 < K) {μ : ℝ} (_hμ : 0 < μ)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin K, lambdaUnc R μ h i) = 1 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  change ∑ i : Fin K, (1 / (K : ℝ) + (R i h - clientMean (fun j => R j h)) / (2 * μ * (K : ℝ))) = 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_div, sum_dev_eq_zero hK (fun i => R i h), zero_div, add_zero]
  field_simp [hKne]

end MaximizerProperties

section ObjectiveEquivalence

/-- If `λ*(h)` lies in the relative interior of `Δ_K(lam_min)`, then `λ*(h) = λ^unc(h)`. -/
lemma lambdaStar_eq_lambdaUnc_of_relint {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d))
    (hrel : inRelIntExtendedSimplex K lam_min (lambdaStar hK hmin R μ h)) :
    lambdaStar hK hmin R μ h = lambdaUnc R μ h := by
  let lam_s := lambdaStar hK hmin R μ h
  let c := projCenter R μ h
  have hlam_s_mem : lam_s ∈ extendedSimplex K lam_min := lambdaStar_mem hK hmin R μ h
  have hinner_le : ∀ q ∈ extendedSimplex K lam_min, @inner ℝ _ _ (c - lam_s) (q - lam_s) ≤ 0 :=
    proj_inner_le (extendedSimplex_convex K lam_min) hlam_s_mem
      (projExtendedSimplex_min hK hmin c)
  -- Coordinate differences of (c - lam_s) vanish
  have hdiff_zero : ∀ i j : Fin K, (c i - lam_s i) = (c j - lam_s j) := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · let δ : ℝ := min (lam_s i - lam_min) (lam_s j - lam_min)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr (hrel.2 i)) (sub_pos.mpr (hrel.2 j))
      let e_diff : EuclideanSpace ℝ (Fin K) :=
        (WithLp.equiv 2 (Fin K → ℝ)).symm (fun k => if k = i then 1 else if k = j then -1 else 0)
      have he_coord : ∀ k : Fin K, e_diff k = if k = i then 1 else if k = j then -1 else 0 :=
        fun _ => rfl
      have he_sum : ∑ k : Fin K, e_diff k = 0 := by
        simp_rw [he_coord]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have h2 : ∑ k ∈ Finset.univ.erase i, (if k = i then (1 : ℝ) else if k = j then -1 else 0) = -1 := by
          trans ∑ k ∈ Finset.univ.erase i, (if k = j then (-1 : ℝ) else 0)
          · refine Finset.sum_congr rfl fun k hk => ?_
            simp [(Finset.mem_erase.mp hk).1]
          · rw [Finset.sum_ite_eq']
            simp [Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩]
        linarith
      let q_plus : EuclideanSpace ℝ (Fin K) := lam_s + δ • e_diff
      let q_minus : EuclideanSpace ℝ (Fin K) := lam_s - δ • e_diff
      have hq_plus_mem : q_plus ∈ extendedSimplex K lam_min := by
        refine ⟨?_, ?_⟩
        · simp only [q_plus, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hlam_s_mem.1, he_sum, mul_zero, add_zero]
        · intro k
          simp only [q_plus, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_coord]
          by_cases hki : k = i
          · simp [hki]; linarith [hrel.2 i]
          · by_cases hkj : k = j
            · simp [hkj, Ne.symm hij]
              linarith [min_le_right (lam_s i - lam_min) (lam_s j - lam_min)]
            · simp [hki, hkj]; exact hlam_s_mem.2 k
      have hq_minus_mem : q_minus ∈ extendedSimplex K lam_min := by
        refine ⟨?_, ?_⟩
        · simp only [q_minus, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hlam_s_mem.1, he_sum, mul_zero, sub_zero]
        · intro k
          simp only [q_minus, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he_coord]
          by_cases hki : k = i
          · simp [hki]
            linarith [min_le_left (lam_s i - lam_min) (lam_s j - lam_min)]
          · by_cases hkj : k = j
            · simp [hkj, Ne.symm hij]; linarith [hrel.2 j]
            · simp [hki, hkj]; exact hlam_s_mem.2 k
      have h1 : @inner ℝ _ _ (c - lam_s) (δ • e_diff) ≤ 0 := by
        simpa [q_plus, add_sub_cancel_left] using hinner_le q_plus hq_plus_mem
      have h2 : @inner ℝ _ _ (c - lam_s) (-(δ • e_diff)) ≤ 0 := by
        have : q_minus - lam_s = -(δ • e_diff) := by dsimp [q_minus]; abel
        rw [← this]
        exact hinner_le q_minus hq_minus_mem
      rw [inner_neg_right] at h2
      have h0 : @inner ℝ _ _ (c - lam_s) (δ • e_diff) = 0 := le_antisymm h1 (by linarith)
      rw [real_inner_smul_right, mul_eq_zero, or_iff_right (ne_of_gt hδ_pos)] at h0
      have hinner_val : @inner ℝ _ _ (c - lam_s) e_diff = (c i - lam_s i) - (c j - lam_s j) := by
        rw [PiLp.inner_apply]
        simp_rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, he_coord]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, one_mul]
        have h_rest : ∑ k ∈ Finset.univ.erase i,
            (if k = i then (1 : ℝ) else if k = j then -1 else 0) * (c k - lam_s k) =
            -(c j - lam_s j) := by
          trans ∑ k ∈ Finset.univ.erase i,
              (if k = j then -(c j - lam_s j) else 0)
          · refine Finset.sum_congr rfl fun k hk => ?_
            simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte]
            split_ifs with hkj
            · subst hkj; ring
            · simp
          · rw [Finset.sum_ite_eq']
            simp [Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩]
        linarith
      linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hμne : μ ≠ 0 := ne_of_gt hμ
  ext i
  have hsum_c_lam : ∑ j : Fin K, (c j - lam_s j) =
      clientMean (fun j => R j h) / (2 * μ) := by
    rw [Finset.sum_sub_distrib, hlam_s_mem.1]
    have hsum_c : ∑ j : Fin K, c j = 1 + clientMean (fun j => R j h) / (2 * μ) := by
      change ∑ j : Fin K, (1 / (K : ℝ) + R j h / (2 * μ * (K : ℝ))) =
        1 + clientMean (fun j => R j h) / (2 * μ)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div]
      unfold clientMean
      field_simp [hKne, hμne]
    linarith
  have hconst : (K : ℝ) * (c i - lam_s i) = ∑ j : Fin K, (c j - lam_s j) := by
    calc (K : ℝ) * (c i - lam_s i)
        = ∑ _j : Fin K, (c i - lam_s i) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin K, (c j - lam_s j) := Finset.sum_congr rfl fun j _ => hdiff_zero i j
  have hval : c i - lam_s i = clientMean (fun j => R j h) / (2 * μ * (K : ℝ)) := by
    have h1 : (K : ℝ) * (c i - lam_s i) = clientMean (fun j => R j h) / (2 * μ) := by
      rw [hconst, hsum_c_lam]
    field_simp [hKne, hμne] at h1 ⊢
    linarith
  have hc_i : c i = 1 / (K : ℝ) + R i h / (2 * μ * (K : ℝ)) := rfl
  have hunc_i : lambdaUnc R μ h i =
      1 / (K : ℝ) + (R i h - clientMean (fun j => R j h)) / (2 * μ * (K : ℝ)) := rfl
  change lam_s i = lambdaUnc R μ h i
  rw [hunc_i]
  have hlam_eq : lam_s i = c i - clientMean (fun j => R j h) / (2 * μ * (K : ℝ)) := by linarith
  rw [hlam_eq, hc_i]
  ring

/-- **Theorem 2 (`th:vrex`: Objective Equivalence).**
Under uniform reference weights `1/K`, whenever `λ*(h)` lies in the relative interior of
`Δ_K(lam_min)`, the primal objective equals the V-REx objective plus weight decay. -/
theorem vrex_objective_equivalence {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin d))
    (hrel : inRelIntExtendedSimplex K lam_min (lambdaStar hK hmin R μ h)) :
    fedigPrimalObj hK hmin R μ γ h =
      clientMean (fun i => R i h) + (1 / (4 * μ)) * clientVar (fun i => R i h) + γ * ‖h‖ ^ 2 := by
  unfold fedigPrimalObj fedigInnerObj
  rw [lambdaStar_eq_lambdaUnc_of_relint hK hmin hμ R h hrel]
  have hsum : (∑ i : Fin K, lambdaUnc R μ h i) = 1 := lambdaUnc_sum_eq_one hK hμ R h
  have hsq := vrex_complete_square hK hμ hsum (fun i => R i h)
  have hzero : ∑ i : Fin K,
      (lambdaUnc R μ h i -
        (1 / (K : ℝ) + (R i h - clientMean (fun j => R j h)) / (2 * μ * (K : ℝ)))) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : lambdaUnc R μ h i =
        1 / (K : ℝ) + (R i h - clientMean (fun j => R j h)) / (2 * μ * (K : ℝ)) := rfl
    rw [hi, sub_self, sq, mul_zero]
  rw [hzero, mul_zero, sub_zero] at hsq
  linarith

/-- **Remark 1 (`rem:interiority`: Relative Interiority).**
If `lam_min < 1/K - (R̄(h) - R_i(h)) / (2 μ K)` for every client `i`, then `λ*(h)` lies in
the relative interior of `Δ_K(lam_min)` and equals `λ^unc(h)`. -/
theorem remark_interiority {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin d))
    (hbound : ∀ i : Fin K,
      lam_min < 1 / (K : ℝ) - (clientMean (fun j => R j h) - R i h) / (2 * μ * (K : ℝ))) :
    inRelIntExtendedSimplex K lam_min (lambdaStar hK hmin R μ h) ∧
      lambdaStar hK hmin R μ h = lambdaUnc R μ h := by
  have hunc_rel : inRelIntExtendedSimplex K lam_min (lambdaUnc R μ h) := by
    refine ⟨lambdaUnc_sum_eq_one hK hμ R h, fun i => ?_⟩
    have hi : lambdaUnc R μ h i =
        1 / (K : ℝ) + (R i h - clientMean (fun j => R j h)) / (2 * μ * (K : ℝ)) := rfl
    rw [hi]
    have hbi := hbound i
    have halg : 1 / (K : ℝ) - (clientMean (fun j => R j h) - R i h) / (2 * μ * (K : ℝ)) =
        1 / (K : ℝ) + (R i h - clientMean (fun j => R j h)) / (2 * μ * (K : ℝ)) := by ring
    linarith
  have hunc_mem : lambdaUnc R μ h ∈ extendedSimplex K lam_min :=
    inRelIntExtendedSimplex_subset hunc_rel
  have hunc_max : fedigInnerObj R μ γ h (lambdaStar hK hmin R μ h) ≤
      fedigInnerObj R μ γ h (lambdaUnc R μ h) := by
    let r : Fin K → ℝ := fun i => R i h
    have hlam_s_mem := lambdaStar_mem hK hmin R μ h
    have h1 := vrex_complete_square hK hμ hlam_s_mem.1 r
    have h2 := vrex_complete_square hK hμ hunc_mem.1 r
    have hzero : ∑ i : Fin K,
        (lambdaUnc R μ h i -
          (1 / (K : ℝ) + (r i - clientMean r) / (2 * μ * (K : ℝ)))) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : lambdaUnc R μ h i =
          1 / (K : ℝ) + (r i - clientMean r) / (2 * μ * (K : ℝ)) := rfl
      rw [hi, sub_self, sq, mul_zero]
    rw [hzero, mul_zero, sub_zero] at h2
    have hnonneg : 0 ≤ μ * (K : ℝ) * ∑ i : Fin K,
        (lambdaStar hK hmin R μ h i -
          (1 / (K : ℝ) + (r i - clientMean r) / (2 * μ * (K : ℝ)))) ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hμ) (Nat.cast_nonneg K))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    unfold fedigInnerObj
    linarith
  have hle_s : fedigInnerObj R μ γ h (lambdaUnc R μ h) ≤
      fedigInnerObj R μ γ h (lambdaStar hK hmin R μ h) :=
    lambdaStar_isMax hK hmin hμ R γ h (lambdaUnc R μ h) hunc_mem
  have heq_val : fedigInnerObj R μ γ h (lambdaUnc R μ h) =
      fedigInnerObj R μ γ h (lambdaStar hK hmin R μ h) := le_antisymm hle_s hunc_max
  have heq : lambdaUnc R μ h = lambdaStar hK hmin R μ h :=
    lambdaStar_unique hK hmin hμ R γ h hunc_mem heq_val
  exact ⟨heq ▸ hunc_rel, heq.symm⟩

end ObjectiveEquivalence

end FedigLean.Opt
