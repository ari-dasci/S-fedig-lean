module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Client Risk Statistics and Quadratic Identities

This file defines `clientMean`, `clientVar`, and `chi2Unif` for `K` clients and proves
the algebraic completing-the-square identities needed for Theorem 2 (V-REx objective equivalence)
and Theorem 3 (Lipschitz continuity of the aggregated gradient).
-/

@[expose] public section

namespace FedigLean.Common

open scoped BigOperators

section Definitions

/-- Mean of client risks `r : Fin K → ℝ`. -/
noncomputable def clientMean {K : ℕ} (r : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K, r i

/-- Population variance of client risks `r : Fin K → ℝ`. -/
noncomputable def clientVar {K : ℕ} (r : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K, (r i - clientMean r) ^ 2

/-- Uniform `χ²` divergence `χ²(lam ‖ 1/K) = K * ∑ i, (lam i - 1/K)^2`. -/
noncomputable def chi2Unif {K : ℕ} (lam : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (K : ℝ) * ∑ i : Fin K, (lam i - 1 / (K : ℝ)) ^ 2

end Definitions

section BasicLemmas

lemma clientVar_nonneg {K : ℕ} (r : Fin K → ℝ) : 0 ≤ clientVar r := by
  unfold clientVar
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma chi2Unif_nonneg {K : ℕ} (lam : EuclideanSpace ℝ (Fin K)) : 0 ≤ chi2Unif lam := by
  unfold chi2Unif
  exact mul_nonneg (Nat.cast_nonneg K) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma clientMean_const {K : ℕ} (hK : 0 < K) (c : ℝ) :
    clientMean (fun _ : Fin K => c) = c := by
  unfold clientMean
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKne]

lemma clientVar_const {K : ℕ} (hK : 0 < K) (c : ℝ) :
    clientVar (fun _ : Fin K => c) = 0 := by
  unfold clientVar
  simp [clientMean_const hK c]

lemma clientVar_eq_zero_iff {K : ℕ} (hK : 0 < K) (r : Fin K → ℝ) :
    clientVar r = 0 ↔ ∀ i : Fin K, r i = clientMean r := by
  unfold clientVar
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKne : (1 / (K : ℝ)) ≠ 0 := one_div_ne_zero (ne_of_gt hKpos)
  rw [mul_eq_zero, or_iff_right hKne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sub_eq_zero]

lemma sum_dev_eq_zero {K : ℕ} (hK : 0 < K) (r : Fin K → ℝ) :
    ∑ i : Fin K, (r i - clientMean r) = 0 := by
  unfold clientMean
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hKne]
  ring

lemma sum_dev_mul_eq_sum_dev_sq {K : ℕ} (hK : 0 < K) (r : Fin K → ℝ) :
    ∑ i : Fin K, (r i - clientMean r) * r i = ∑ i : Fin K, (r i - clientMean r) ^ 2 := by
  have h0 : ∑ i : Fin K, (r i - clientMean r) * clientMean r = 0 := by
    rw [← Finset.sum_mul, sum_dev_eq_zero hK r, zero_mul]
  calc ∑ i : Fin K, (r i - clientMean r) * r i
      = ∑ i : Fin K, (r i - clientMean r) * r i -
          ∑ i : Fin K, (r i - clientMean r) * clientMean r := by rw [h0, sub_zero]
    _ = ∑ i : Fin K, ((r i - clientMean r) * r i - (r i - clientMean r) * clientMean r) :=
          (Finset.sum_sub_distrib _ _).symm
    _ = ∑ i : Fin K, (r i - clientMean r) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

end BasicLemmas

section CompletingTheSquare

/-- Completing-the-square identity for Theorem 2 (Objective Equivalence). -/
lemma vrex_complete_square {K : ℕ} {μ : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    {lam : EuclideanSpace ℝ (Fin K)} (hlam : (∑ i : Fin K, lam i) = 1)
    (r : Fin K → ℝ) :
    (∑ i : Fin K, lam i * r i) - μ * chi2Unif lam =
      clientMean r + (1 / (4 * μ)) * clientVar r -
        μ * (K : ℝ) * ∑ i : Fin K,
          (lam i - (1 / (K : ℝ) + (r i - clientMean r) / (2 * μ * (K : ℝ)))) ^ 2 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hμne : μ ≠ 0 := ne_of_gt hμ
  unfold chi2Unif clientVar clientMean
  have hlin : ∑ i : Fin K, lam i * r i =
      (1 / (K : ℝ)) * ∑ i : Fin K, r i +
        ∑ i : Fin K, (lam i - 1 / (K : ℝ)) * (r i - (1 / (K : ℝ)) * ∑ j : Fin K, r j) := by
    have hexp : ∑ i : Fin K, (lam i - 1 / (K : ℝ)) * (r i - (1 / (K : ℝ)) * ∑ j : Fin K, r j) =
        ∑ i : Fin K, lam i * r i -
          (∑ i : Fin K, lam i) * ((1 / (K : ℝ)) * ∑ j : Fin K, r j) -
          (1 / (K : ℝ)) * ∑ i : Fin K, r i +
          (∑ _i : Fin K, (1 / (K : ℝ))) * ((1 / (K : ℝ)) * ∑ j : Fin K, r j) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hlam, one_mul] at hexp
    have hsum_unif : ∑ _i : Fin K, (1 / (K : ℝ)) = 1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKne]
    rw [hsum_unif, one_mul] at hexp
    linarith
  have hsq : ∑ i : Fin K,
      (lam i - (1 / (K : ℝ) + (r i - (1 / (K : ℝ)) * ∑ j : Fin K, r j) / (2 * μ * (K : ℝ)))) ^ 2 =
      ∑ i : Fin K, (lam i - 1 / (K : ℝ)) ^ 2 -
        (1 / (μ * (K : ℝ))) * ∑ i : Fin K, (lam i - 1 / (K : ℝ)) *
          (r i - (1 / (K : ℝ)) * ∑ j : Fin K, r j) +
        (1 / (4 * μ ^ 2 * (K : ℝ) ^ 2)) *
          ∑ i : Fin K, (r i - (1 / (K : ℝ)) * ∑ j : Fin K, r j) ^ 2 := by
    have hterm : ∀ i : Fin K,
        (lam i - (1 / (K : ℝ) + (r i - (1 / (K : ℝ)) * ∑ j : Fin K, r j) / (2 * μ * (K : ℝ)))) ^ 2 =
        (lam i - 1 / (K : ℝ)) ^ 2 -
          (1 / (μ * (K : ℝ))) * ((lam i - 1 / (K : ℝ)) *
            (r i - (1 / (K : ℝ)) * ∑ j : Fin K, r j)) +
          (1 / (4 * μ ^ 2 * (K : ℝ) ^ 2)) *
            (r i - (1 / (K : ℝ)) * ∑ j : Fin K, r j) ^ 2 := fun i => by
      field_simp [hμne, hKne]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlin, hsq]
  field_simp [hμne, hKne]
  ring

/-- Quadratic-projection identity for Theorem 3 (Lipschitz continuity of the gradient). -/
lemma inner_obj_eq_neg_sq_dist {K : ℕ} {μ : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (lam : EuclideanSpace ℝ (Fin K)) (r : Fin K → ℝ) :
    let c : EuclideanSpace ℝ (Fin K) :=
      (WithLp.equiv 2 (Fin K → ℝ)).symm (fun i => 1 / (K : ℝ) + r i / (2 * μ * (K : ℝ)))
    (∑ i : Fin K, lam i * r i) - μ * chi2Unif lam =
      -μ * (K : ℝ) * ‖lam - c‖ ^ 2 +
        (clientMean r + (1 / (4 * μ * (K : ℝ))) * ∑ i : Fin K, (r i) ^ 2) := by
  intro c
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hμne : μ ≠ 0 := ne_of_gt hμ
  rw [EuclideanSpace.norm_sq_eq]
  unfold chi2Unif clientMean
  have hnorm_coord : ∀ i : Fin K, ‖(lam - c) i‖ ^ 2 =
      (lam i - 1 / (K : ℝ)) ^ 2 - (1 / (μ * (K : ℝ))) * ((lam i - 1 / (K : ℝ)) * r i) +
        (1 / (4 * μ ^ 2 * (K : ℝ) ^ 2)) * (r i) ^ 2 := fun i => by
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    have hc : c i = 1 / (K : ℝ) + r i / (2 * μ * (K : ℝ)) := rfl
    rw [hc]
    field_simp [hμne, hKne]
    ring
  simp_rw [hnorm_coord, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcross : ∑ i : Fin K, (lam i - 1 / (K : ℝ)) * r i =
      ∑ i : Fin K, lam i * r i - (1 / (K : ℝ)) * ∑ i : Fin K, r i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcross]
  field_simp [hμne, hKne]
  ring

end CompletingTheSquare

end FedigLean.Common
