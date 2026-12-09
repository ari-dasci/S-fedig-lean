module

public import FedigLean.Opt.Danskin
public import FedigLean.Opt.ObjectiveEquiv

/-!
# Lipschitz Continuity of the Aggregated Gradient (Theorem 3, `th:lipschitz`)

This file proves:
1. `hasGradientAt_norm_sq` and `norm_grad_le_of_lipschitz`
2. `fedigPrimalObj_hasGradientAt`: `∇_h F(h) = ∑ i, λ*_i(h) • g_i(h) + (2 * γ) • h` via Danskin's theorem
3. `lambdaStar_lipschitz`: `‖λ*(h₁) - λ*(h₂)‖ ≤ (M / (2 * μ * √K)) * ‖h₁ - h₂‖`
4. `fedig_grad_lipschitz` (Theorem 3): `∇_h F` is Lipschitz with constant
   `L = (1 + 2 * (K - 1) * |lam_min|) * L_R + M^2 / (2 * μ) + 2 * γ`.
-/

@[expose] public section

namespace FedigLean.Opt

open scoped BigOperators
open Filter Topology
open FedigLean.Common

section GradientHelpers

/-- Gradient of `x ↦ ‖x‖^2` in a real inner product space is `2 • x`. -/
lemma hasGradientAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E) :
    HasGradientAt (fun x : E => ‖x‖ ^ 2) ((2 : ℝ) • h) h := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have halg : ‖h + y‖ ^ 2 - ‖h‖ ^ 2 - ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • h)) y = ‖y‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, norm_add_sq_real]
    ring
  rw [halg, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg y)

/-- If `f` is `M`-Lipschitz and has gradient `v` at `x`, then `‖v‖ ≤ M`. -/
lemma norm_grad_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {v x : E} {M : ℝ} (hM : 0 ≤ M)
    (hf : HasGradientAt f v x) (hlip : ∀ y z : E, ‖f y - f z‖ ≤ M * ‖y - z‖) :
    ‖v‖ ≤ M := by
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact hM
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlo := (Asymptotics.isLittleO_iff.mp
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasGradientAt_iff_hasFDerivAt.mp hf))) hε
    have htend : Tendsto (fun t : ℝ => t • v) (nhds 0) (nhds (0 : E)) := by
      simpa using (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).smul (tendsto_const_nhds (x := v))
    have h_ev := htend hlo
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_ev
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
    have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (le_of_lt ht_pos)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have happrox := hδ_ball ht_mem
    change ‖f (x + t • v) - f x - ((InnerProductSpace.toDual ℝ E) v) (t • v)‖ ≤ ε * ‖t • v‖ at happrox
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos),
      Real.norm_eq_abs] at happrox
    have hlip_t := hlip (x + t • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos),
      Real.norm_eq_abs] at hlip_t
    have htri : t * ‖v‖ ^ 2 ≤ |f (x + t • v) - f x| + ε * (t * ‖v‖) := by
      have h1 := (abs_le.mp happrox).1
      have h2 := le_abs_self (f (x + t • v) - f x)
      linarith
    have hcomb : t * ‖v‖ ^ 2 ≤ (M + ε) * (t * ‖v‖) := by linarith
    have htv_pos : 0 < t * ‖v‖ := mul_pos ht_pos hv_pos
    have hsq : ‖v‖ * (t * ‖v‖) ≤ (M + ε) * (t * ‖v‖) := by linarith
    exact le_of_mul_le_mul_right hsq htv_pos

end GradientHelpers

section PrimalGradient

/-- Differentiability of `fedigPrimalObj` via Danskin's theorem (`th:danskin`). -/
lemma fedigPrimalObj_hasGradientAt {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (hgrad : ∀ i : Fin K, ∀ h : EuclideanSpace ℝ (Fin d), HasGradientAt (R i) (g i h) h)
    (hg_cont : ∀ i : Fin K, Continuous (g i))
    (h : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fedigPrimalObj hK hmin R μ γ)
      ((∑ i : Fin K, lambdaStar hK hmin R μ h i • g i h) + (2 * γ) • h) h := by
  have hR_cont : ∀ i : Fin K, Continuous (R i) := fun i =>
    continuous_iff_continuousAt.mpr fun x => (hgrad i x).continuousAt
  have hφ_cont : Continuous (Function.uncurry (fedigInnerObj R μ γ)) := by
    unfold Function.uncurry fedigInnerObj chi2Unif
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin K) =>
        ∑ i : Fin K, p.2 i * R i p.1) := by fun_prop
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin K) =>
        γ * ‖p.1‖ ^ 2) := by fun_prop
    have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin K) =>
        μ * ((K : ℝ) * ∑ i : Fin K, (p.2 i - 1 / (K : ℝ)) ^ 2)) := by fun_prop
    exact (h1.add h2).sub h3
  let g_inner : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin d) :=
    fun x lam => (∑ i : Fin K, lam i • g i x) + (2 * γ) • x
  have hg_inner_grad : ∀ x : EuclideanSpace ℝ (Fin d), ∀ lam ∈ extendedSimplex K lam_min,
      HasGradientAt (fun y => fedigInnerObj R μ γ y lam) (g_inner x lam) x := by
    intro x lam _
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt (fun y => ∑ i : Fin K, lam i * R i y)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (∑ i : Fin K, lam i • g i x)) x := by
      have hterm : ∀ i : Fin K, HasFDerivAt (fun y => lam i * R i y)
          (lam i • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (g i x)) x := fun i =>
        (hasGradientAt_iff_hasFDerivAt.mp (hgrad i x)).const_mul (lam i)
      have hs := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [map_sum]
      simp_rw [map_smul]
      convert hs using 1
      ext y
      simp
    have hreg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => γ * ‖y‖ ^ 2)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((2 * γ) • x)) x := by
      have h1 := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_sq x)).const_mul γ
      have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((2 * γ) • x) =
          γ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x) := by
        rw [← map_smul, smul_smul, mul_comm]
      rw [heq]
      exact h1
    have hchi : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) => μ * chi2Unif lam) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (μ * chi2Unif lam) x
    have hcomb := (hsum.add hreg).sub hchi
    rw [sub_zero, ← map_add] at hcomb
    exact hcomb
  have hg_inner_cont : ContinuousAt (Function.uncurry g_inner)
      (h, lambdaStar hK hmin R μ h) := by
    have hcont_all : Continuous (Function.uncurry g_inner) := by
      unfold Function.uncurry g_inner
      fun_prop
    exact hcont_all.continuousAt
  exact danskin_hasGradientAt (extendedSimplex_isCompact hK hmin) hφ_cont hg_inner_grad
    (lambdaStar_mem hK hmin R μ) (fun x lam hlam => lambdaStar_isMax hK hmin hμ R γ x lam hlam)
    (fun lam hlam heq => lambdaStar_unique hK hmin hμ R γ h hlam heq) hg_inner_cont

end PrimalGradient

section LipschitzConstant

lemma lambdaStar_lipschitz {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hR_lip : ∀ i : Fin K, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin d), ‖R i h₁ - R i h₂‖ ≤ M * ‖h₁ - h₂‖)
    (h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    ‖lambdaStar hK hmin R μ h₁ - lambdaStar hK hmin R μ h₂‖ ≤
      (M / (2 * μ * Real.sqrt (K : ℝ))) * ‖h₁ - h₂‖ := by
  have h1 : ‖lambdaStar hK hmin R μ h₁ - lambdaStar hK hmin R μ h₂‖ ≤
      ‖projCenter R μ h₁ - projCenter R μ h₂‖ := by
    have hlip := (projExtendedSimplex_lipschitz hK hmin).dist_le_mul
      (projCenter R μ h₁) (projCenter R μ h₂)
    simpa [lambdaStar, dist_eq_norm] using hlip
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hμne : μ ≠ 0 := ne_of_gt hμ
  have hsq : ‖projCenter R μ h₁ - projCenter R μ h₂‖ ^ 2 ≤
      ((M / (2 * μ * Real.sqrt (K : ℝ))) * ‖h₁ - h₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin K, ‖(projCenter R μ h₁ - projCenter R μ h₂) i‖ ^ 2 ≤
        (M * ‖h₁ - h₂‖ / (2 * μ * (K : ℝ))) ^ 2 := fun i => by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hc : (projCenter R μ h₁ i - projCenter R μ h₂ i) =
          (R i h₁ - R i h₂) / (2 * μ * (K : ℝ)) := by
        change (1 / (K : ℝ) + R i h₁ / (2 * μ * (K : ℝ))) -
          (1 / (K : ℝ) + R i h₂ / (2 * μ * (K : ℝ))) = _
        ring
      rw [hc, div_pow]
      have hden_pos : 0 < (2 * μ * (K : ℝ)) ^ 2 := by positivity
      have hi := hR_lip i h₁ h₂
      rw [Real.norm_eq_abs] at hi
      have hsq_num : (R i h₁ - R i h₂) ^ 2 ≤ (M * ‖h₁ - h₂‖) ^ 2 := by
        rw [← sq_abs (R i h₁ - R i h₂)]
        exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr hi
      rw [div_pow]
      exact div_le_div_of_nonneg_right hsq_num (le_of_lt hden_pos)
    calc ∑ i : Fin K, ‖(projCenter R μ h₁ - projCenter R μ h₂) i‖ ^ 2
        ≤ ∑ _i : Fin K, (M * ‖h₁ - h₂‖ / (2 * μ * (K : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = (K : ℝ) * (M * ‖h₁ - h₂‖ / (2 * μ * (K : ℝ))) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((M / (2 * μ * Real.sqrt (K : ℝ))) * ‖h₁ - h₂‖) ^ 2 := by
          field_simp [hKne, hμne]
          rw [Real.sq_sqrt (Nat.cast_nonneg K)]
          ring
  have hnonneg : 0 ≤ (M / (2 * μ * Real.sqrt (K : ℝ))) * ‖h₁ - h₂‖ := by positivity
  exact le_trans h1 ((sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq)

/-- **Theorem 3 (`th:lipschitz`: Lipschitz Continuity of the Aggregated Gradient).**
If each client risk `R_i` is `M`-Lipschitz and has an `L_R`-Lipschitz gradient, then
`∇_h F` is Lipschitz continuous with constant
`L = (1 + 2 * (K - 1) * |lam_min|) * L_R + M^2 / (2 * μ) + 2 * γ`. -/
theorem fedig_grad_lipschitz {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ γ M L_R : ℝ} (hμ : 0 < μ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hLR : 0 ≤ L_R)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ i : Fin K, ∀ h : EuclideanSpace ℝ (Fin d), HasGradientAt (R i) (g i h) h)
    (hR_lip : ∀ i : Fin K, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin d), ‖R i h₁ - R i h₂‖ ≤ M * ‖h₁ - h₂‖)
    (hg_lip : ∀ i : Fin K, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin d), ‖g i h₁ - g i h₂‖ ≤ L_R * ‖h₁ - h₂‖) :
    let F := fedigPrimalObj hK hmin R μ γ
    let L := (1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R + M ^ 2 / (2 * μ) + 2 * γ
    (∀ h, HasGradientAt F ((∑ i : Fin K, lambdaStar hK hmin R μ h i • g i h) + (2 * γ) • h) h) ∧
      (∀ h₁ h₂, ‖gradient F h₁ - gradient F h₂‖ ≤ L * ‖h₁ - h₂‖) := by
  intro F L
  have hg_cont : ∀ i : Fin K, Continuous (g i) := fun i =>
    Metric.continuous_iff.mpr fun x ε hε =>
      ⟨ε / (L_R + 1), div_pos hε (by linarith), fun y hy => by
        rw [dist_eq_norm] at hy ⊢
        calc ‖g i y - g i x‖ ≤ L_R * ‖y - x‖ := hg_lip i y x
          _ ≤ (L_R + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (L_R + 1) * (ε / (L_R + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  have hF_grad : ∀ h, HasGradientAt F
      ((∑ i : Fin K, lambdaStar hK hmin R μ h i • g i h) + (2 * γ) • h) h :=
    fedigPrimalObj_hasGradientAt hK hmin hμ R g γ hgrad hg_cont
  refine ⟨hF_grad, fun h₁ h₂ => ?_⟩
  rw [(hF_grad h₁).gradient, (hF_grad h₂).gradient]
  let lam₁ := lambdaStar hK hmin R μ h₁
  let lam₂ := lambdaStar hK hmin R μ h₂
  have hsplit : (∑ i : Fin K, lam₁ i • g i h₁) + (2 * γ) • h₁ -
      ((∑ i : Fin K, lam₂ i • g i h₂) + (2 * γ) • h₂) =
      (∑ i : Fin K, lam₁ i • (g i h₁ - g i h₂)) +
        (∑ i : Fin K, (lam₁ i - lam₂ i) • g i h₂) +
        (2 * γ) • (h₁ - h₂) := by
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [hsplit]
  have htri1 := norm_add_le
    ((∑ i : Fin K, lam₁ i • (g i h₁ - g i h₂)) + (∑ i : Fin K, (lam₁ i - lam₂ i) • g i h₂))
    ((2 * γ) • (h₁ - h₂))
  have htri2 := norm_add_le
    (∑ i : Fin K, lam₁ i • (g i h₁ - g i h₂))
    (∑ i : Fin K, (lam₁ i - lam₂ i) • g i h₂)
  -- Term (a)
  have hterm_a : ‖∑ i : Fin K, lam₁ i • (g i h₁ - g i h₂)‖ ≤
      (1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R * ‖h₁ - h₂‖ := by
    calc ‖∑ i : Fin K, lam₁ i • (g i h₁ - g i h₂)‖
        ≤ ∑ i : Fin K, ‖lam₁ i • (g i h₁ - g i h₂)‖ := norm_sum_le _ _
      _ = ∑ i : Fin K, |lam₁ i| * ‖g i h₁ - g i h₂‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin K, |lam₁ i| * (L_R * ‖h₁ - h₂‖) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_lip i h₁ h₂) (abs_nonneg _)
      _ = (∑ i : Fin K, |lam₁ i|) * (L_R * ‖h₁ - h₂‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + 2 * ((K : ℝ) - 1) * |lam_min|) * (L_R * ‖h₁ - h₂‖) :=
          mul_le_mul_of_nonneg_right
            (extendedSimplex_l1_bound hK hmin (lambdaStar_mem hK hmin R μ h₁))
            (mul_nonneg hLR (norm_nonneg _))
      _ = (1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R * ‖h₁ - h₂‖ := by ring
  -- Term (b)
  have hterm_b : ‖∑ i : Fin K, (lam₁ i - lam₂ i) • g i h₂‖ ≤
      (M ^ 2 / (2 * μ)) * ‖h₁ - h₂‖ := by
    have hg_bound : ∀ i : Fin K, ‖g i h₂‖ ≤ M := fun i =>
      norm_grad_le_of_lipschitz hM (hgrad i h₂) (hR_lip i)
    have hcs : ∑ i : Fin K, |lam₁ i - lam₂ i| ≤ Real.sqrt (K : ℝ) * ‖lam₁ - lam₂‖ := by
      have hsq_cs : (∑ i : Fin K, |lam₁ i - lam₂ i| * 1) ^ 2 ≤
          (∑ i : Fin K, |lam₁ i - lam₂ i| ^ 2) * (∑ _i : Fin K, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |lam₁ i - lam₂ i|) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsq_cs
      have hnorm_sq : ∑ i : Fin K, |lam₁ i - lam₂ i| ^ 2 = ‖lam₁ - lam₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq] at hsq_cs
      have hrhs : ‖lam₁ - lam₂‖ ^ 2 * (K : ℝ) = (Real.sqrt (K : ℝ) * ‖lam₁ - lam₂‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; ring
      rw [hrhs] at hsq_cs
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq_cs
    have hlam_lip := lambdaStar_lipschitz hK hmin hμ R hM hR_lip h₁ h₂
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsqrt_ne : Real.sqrt (K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
    have hμne : μ ≠ 0 := ne_of_gt hμ
    calc ‖∑ i : Fin K, (lam₁ i - lam₂ i) • g i h₂‖
        ≤ ∑ i : Fin K, ‖(lam₁ i - lam₂ i) • g i h₂‖ := norm_sum_le _ _
      _ = ∑ i : Fin K, |lam₁ i - lam₂ i| * ‖g i h₂‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin K, |lam₁ i - lam₂ i| * M :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_bound i) (abs_nonneg _)
      _ = M * ∑ i : Fin K, |lam₁ i - lam₂ i| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ M * (Real.sqrt (K : ℝ) * ‖lam₁ - lam₂‖) := mul_le_mul_of_nonneg_left hcs hM
      _ ≤ M * (Real.sqrt (K : ℝ) * ((M / (2 * μ * Real.sqrt (K : ℝ))) * ‖h₁ - h₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlam_lip (Real.sqrt_nonneg _)) hM
      _ = (M ^ 2 / (2 * μ)) * ‖h₁ - h₂‖ := by
          field_simp [hsqrt_ne, hμne]
  -- Weight decay term
  have hterm_c : ‖(2 * γ) • (h₁ - h₂)‖ = 2 * γ * ‖h₁ - h₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  dsimp [L]
  linarith

end LipschitzConstant

end FedigLean.Opt
