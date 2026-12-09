module

public import FedigLean.Opt.LipschitzGrad
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Sublinear Convergence (Theorem 4, `th:convergence`) and Algorithm 1 Correspondence

This file proves:
1. `descent_lemma`: standard `L`-smoothness quadratic upper bound (integral-free via 1D monotonicity).
2. Algorithm 1 deterministic correspondence (`alg1CandidateLam`, `alg1NextH`, `alg1_step_eq_gd`):
   with `B_i^t = D_i`, `β = 0`, and `η_lam = 1 / (2 * μ * K)`, Algorithm 1 coincides with exact
   gradient descent on `F`.
3. `fedig_sublinear_convergence` (Theorem 4):
   `min_{t < T} ‖∇_h F(h^t)‖^2 ≤ 2 * (F(h⁰) - F*) / (η_h * T)`.
4. `r1Witness`: concrete non-vacuity instantiation of Theorems 2, 3, and 4.
-/

@[expose] public section

namespace FedigLean.Opt

open scoped BigOperators
open FedigLean.Common

section DescentLemma

/-- **Descent Lemma** for `L`-smooth functions on `EuclideanSpace ℝ (Fin d)` (integral-free). -/
lemma descent_lemma {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ} (_hL : 0 ≤ L)
    (hgrad : ∀ x, HasGradientAt F (g x) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin d)) :
    F y ≤ F x + @inner ℝ _ _ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := y - x
  let c₀ : ℝ := @inner ℝ _ _ (g x) v
  let ψ : ℝ → ℝ := fun t => F (x + t • v) - F x - t * c₀ - (L / 2) * t ^ 2 * ‖v‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt ψ
      (@inner ℝ _ _ (g (x + t • v) - g x) v - L * t * ‖v‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
        (hasDerivAt_id t).smul_const v
      simpa using h1.const_add x
    have hF : HasDerivAt (fun s : ℝ => F (x + s • v)) (@inner ℝ _ _ (g (x + t • v)) v) t := by
      have hcomp := HasFDerivAt.comp_hasDerivAt t
        (hasGradientAt_iff_hasFDerivAt.mp (hgrad (x + t • v))) hline
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hlin : HasDerivAt (fun s : ℝ => F x + s * c₀ + (L / 2) * s ^ 2 * ‖v‖ ^ 2)
        (c₀ + L * t * ‖v‖ ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * c₀) (1 * c₀) t := (hasDerivAt_id t).mul_const c₀
      have h2 : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * ‖v‖ ^ 2)
          ((L / 2) * ((2 : ℝ) * t ^ (2 - 1)) * ‖v‖ ^ 2) t :=
        (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2))
      have h3 := (h1.const_add (F x)).add h2
      convert h3 using 1
      ring
    have hsub := hF.sub hlin
    convert hsub using 1
    · ext s; simp [ψ]; ring
    · rw [inner_sub_left]; dsimp [c₀]; ring
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun t => @inner ℝ _ _ (g (x + t • v) - g x) v - L * t * ‖v‖ ^ 2) ?_ ?_ ?_
    · refine Continuous.continuousOn (by
        have hcont_line : Continuous (fun s : ℝ => x + s • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hcont_F : Continuous F :=
          continuous_iff_continuousAt.mpr fun z => (hgrad z).continuousAt
        exact (((hcont_F.comp hcont_line).sub continuous_const).sub
          (continuous_id.mul continuous_const)).sub
          ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const))
    · intro t _
      exact (hderiv t).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (Set.mem_Icc.mp (interior_subset ht)).1
      have hcs : @inner ℝ _ _ (g (x + t • v) - g x) v ≤ ‖g (x + t • v) - g x‖ * ‖v‖ :=
        real_inner_le_norm _ _
      have hlip_t : ‖g (x + t • v) - g x‖ ≤ L * ‖t • v‖ := by
        simpa [add_sub_cancel_left] using hlip (x + t • v) x
      rw [norm_smul, Real.norm_of_nonneg ht0] at hlip_t
      have hbound : ‖g (x + t • v) - g x‖ * ‖v‖ ≤ L * t * ‖v‖ ^ 2 := by
        calc ‖g (x + t • v) - g x‖ * ‖v‖
            ≤ (L * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg v)
          _ = L * t * ‖v‖ ^ 2 := by ring
      linarith
  have hle : ψ 1 ≤ ψ 0 := hanti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = F y - F x - @inner ℝ _ _ (g x) (y - x) - (L / 2) * ‖y - x‖ ^ 2 := by
    simp [ψ, v, c₀]
  linarith

end DescentLemma

section Algorithm1Correspondence

/-- Inner gradient with respect to `lam` of `∑ i, lam_i * R_i(h) - μ * χ²(lam ‖ 1/K)`. -/
noncomputable def fedigInnerGradLam {d K : ℕ}
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  (WithLp.equiv 2 (Fin K → ℝ)).symm
    (fun i => R i h - 2 * μ * (K : ℝ) * (lam i - 1 / (K : ℝ)))

/-- Candidate weight update `λ̃^{t+1}` in Algorithm 1 with `η_lam = 1 / (2 * μ * K)`. -/
noncomputable def alg1CandidateLam {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  let η_lam : ℝ := 1 / (2 * μ * (K : ℝ))
  projExtendedSimplex hK hmin (lam + η_lam • fedigInnerGradLam R μ h lam)

/-- Deterministic Algorithm 1 model update (`β = 0`, `B_i^t = D_i`, `η_lam = 1 / (2 * μ * K)`). -/
noncomputable def alg1NextH {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ γ η_h : ℝ) (h : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin d) :=
  let lam_next := alg1CandidateLam hK hmin R μ h lam
  let g_agg := ∑ i : Fin K, lam_next i • g i h
  h - η_h • (g_agg + (2 * γ) • h)

/-- With `η_lam = 1 / (2 * μ * K)`, the previous weights cancel and `λ̃^{t+1} = λ*(h)`. -/
lemma alg1CandidateLam_eq_lambdaStar {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin K)) :
    alg1CandidateLam hK hmin R μ h lam = lambdaStar hK hmin R μ h := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hμne : μ ≠ 0 := ne_of_gt hμ
  unfold alg1CandidateLam lambdaStar
  dsimp only
  congr 1
  ext i
  change lam i + (1 / (2 * μ * (K : ℝ))) * (R i h - 2 * μ * (K : ℝ) * (lam i - 1 / (K : ℝ))) =
    1 / (K : ℝ) + R i h / (2 * μ * (K : ℝ))
  field_simp [hKne, hμne]
  ring

/-- Deterministic Algorithm 1 step equals exact gradient descent on `F`. -/
theorem alg1_step_eq_gd {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ i : Fin K, ∀ x : EuclideanSpace ℝ (Fin d), HasGradientAt (R i) (g i x) x)
    (hg_cont : ∀ i : Fin K, Continuous (g i))
    (γ η_h : ℝ) (h : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin K)) :
    alg1NextH hK hmin R g μ γ η_h h lam =
      h - η_h • gradient (fedigPrimalObj hK hmin R μ γ) h := by
  unfold alg1NextH
  rw [alg1CandidateLam_eq_lambdaStar hK hmin hμ R h lam]
  rw [(fedigPrimalObj_hasGradientAt hK hmin hμ R g γ hgrad hg_cont h).gradient]

end Algorithm1Correspondence

section SublinearConvergence

/-- Gradient descent iterate sequence `h^{t+1} = step (h^t)`. -/
def gdSeq {d : ℕ} (step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h0 : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => h0
  | t + 1 => step (gdSeq step h0 t)

/-- Generic `O(1/T)` convergence of gradient descent for `L`-smooth functions bounded below. -/
lemma gd_sublinear_convergence {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L F_star η_h : ℝ}
    (hL : 0 ≤ L) (hgrad : ∀ x, HasGradientAt F (g x) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hF_lb : ∀ x, F_star ≤ F x) (hη_pos : 0 < η_h) (hη_le : η_h * L ≤ 1)
    (h0 : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T) :
    ∃ t : Fin T, ‖g (gdSeq (fun x => x - η_h • g x) h0 t)‖ ^ 2 ≤
      2 * (F h0 - F_star) / (η_h * (T : ℝ)) := by
  let seq := gdSeq (fun x => x - η_h • g x) h0
  have hstep : ∀ t : ℕ, (η_h / 2) * ‖g (seq t)‖ ^ 2 ≤ F (seq t) - F (seq (t + 1)) := by
    intro t
    have hdesc := descent_lemma hL hgrad hlip (seq t) (seq t - η_h • g (seq t))
    have hdiff : (seq t - η_h • g (seq t)) - seq t = -(η_h • g (seq t)) := by abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)] at hdesc
    have hseq_succ : seq (t + 1) = seq t - η_h • g (seq t) := rfl
    rw [← hseq_succ] at hdesc
    have hcoef : (L / 2) * (η_h * ‖g (seq t)‖) ^ 2 - η_h * ‖g (seq t)‖ ^ 2 ≤
        -(η_h / 2) * ‖g (seq t)‖ ^ 2 := by
      have h1 : (L / 2) * (η_h * ‖g (seq t)‖) ^ 2 - η_h * ‖g (seq t)‖ ^ 2 =
          (η_h / 2) * (η_h * L - 2) * ‖g (seq t)‖ ^ 2 := by ring
      rw [h1]
      have h2 : η_h * L - 2 ≤ -1 := by linarith
      have h3 : (η_h / 2) * (η_h * L - 2) ≤ -(η_h / 2) := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    linarith
  have hsum_le : (η_h / 2) * ∑ t ∈ Finset.range T, ‖g (seq t)‖ ^ 2 ≤ F h0 - F_star := by
    calc (η_h / 2) * ∑ t ∈ Finset.range T, ‖g (seq t)‖ ^ 2
        = ∑ t ∈ Finset.range T, (η_h / 2) * ‖g (seq t)‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range T, (F (seq t) - F (seq (t + 1))) :=
          Finset.sum_le_sum fun t _ => hstep t
      _ = F (seq 0) - F (seq T) := Finset.sum_range_sub' (fun t => F (seq t)) T
      _ ≤ F h0 - F_star := by
          have h0_eq : seq 0 = h0 := rfl
          rw [h0_eq]
          linarith [hF_lb (seq T)]
  have h_avg : (∑ t : Fin T, ‖g (seq t)‖ ^ 2) / (T : ℝ) ≤
      2 * (F h0 - F_star) / (η_h * (T : ℝ)) := by
    have hsum_fin : ∑ t : Fin T, ‖g (seq t)‖ ^ 2 = ∑ t ∈ Finset.range T, ‖g (seq t)‖ ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun t => ‖g (seq t)‖ ^ 2) T
    rw [hsum_fin]
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    rw [div_le_div_iff₀ hTpos (mul_pos hη_pos hTpos)]
    calc (∑ t ∈ Finset.range T, ‖g (seq t)‖ ^ 2) * (η_h * (T : ℝ))
        = 2 * ((η_h / 2) * ∑ t ∈ Finset.range T, ‖g (seq t)‖ ^ 2) * (T : ℝ) := by ring
      _ ≤ 2 * (F h0 - F_star) * (T : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right this (le_of_lt hTpos)
  by_contra hnone
  push Not at hnone
  have hsum_gt : (2 * (F h0 - F_star) / (η_h * (T : ℝ))) * (T : ℝ) <
      ∑ t : Fin T, ‖g (seq t)‖ ^ 2 := by
    have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun t _ => hnone t)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hlt
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlt_avg : 2 * (F h0 - F_star) / (η_h * (T : ℝ)) <
      (∑ t : Fin T, ‖g (seq t)‖ ^ 2) / (T : ℝ) :=
    (lt_div_iff₀ hTpos).mpr hsum_gt
  linarith

/-- **Theorem 4 (`th:convergence`: Sublinear Convergence of FedIG).**
Under the assumptions of Theorem 3, exact server gradient descent on `F` with `η_h * L ≤ 1`
(e.g., `η_h ≤ 1 / L` when `0 < L`) visits a point with
`‖∇_h F(h^t)‖^2 ≤ 2 * (F(h⁰) - F*) / (η_h * T)`. -/
theorem fedig_sublinear_convergence {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ γ M L_R F_star η_h : ℝ} (hμ : 0 < μ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hLR : 0 ≤ L_R)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ i : Fin K, ∀ h : EuclideanSpace ℝ (Fin d), HasGradientAt (R i) (g i h) h)
    (hR_lip : ∀ i : Fin K, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin d), ‖R i h₁ - R i h₂‖ ≤ M * ‖h₁ - h₂‖)
    (hg_lip : ∀ i : Fin K, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin d), ‖g i h₁ - g i h₂‖ ≤ L_R * ‖h₁ - h₂‖)
    (hF_lb : ∀ h, F_star ≤ fedigPrimalObj hK hmin R μ γ h)
    (hη_pos : 0 < η_h)
    (hη_le : η_h * ((1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R + M ^ 2 / (2 * μ) + 2 * γ) ≤ 1)
    (h0 : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T) :
    let F := fedigPrimalObj hK hmin R μ γ
    ∃ t : Fin T, ‖gradient F (gdSeq (fun h => h - η_h • gradient F h) h0 t)‖ ^ 2 ≤
      2 * (F h0 - F_star) / (η_h * (T : ℝ)) := by
  intro F
  let L : ℝ := (1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R + M ^ 2 / (2 * μ) + 2 * γ
  have hL_nonneg : 0 ≤ L := by
    have hK1 : 0 ≤ (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
      linarith
    have h1 : 0 ≤ (1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R :=
      mul_nonneg (by positivity) hLR
    have h2 : 0 ≤ M ^ 2 / (2 * μ) := by positivity
    dsimp [L]
    linarith
  have hthm3 := fedig_grad_lipschitz hK hmin hμ hγ hM hLR R g hgrad hR_lip hg_lip
  have hF_grad : ∀ h, HasGradientAt F (gradient F h) h := fun h => by
    have hg := hthm3.1 h
    rwa [← hg.gradient] at hg
  exact gd_sublinear_convergence hL_nonneg hF_grad hthm3.2 hF_lb hη_pos hη_le h0 hT

/-- `Finset.univ.inf'` minimum form of Theorem 4 matching `min_{t < T} ‖∇F(h^t)‖^2 ≤ ...`
with explicit `0 < L` and `η_h ≤ 1 / L`. -/
theorem fedig_sublinear_convergence_inf {d K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {μ γ M L_R F_star η_h : ℝ} (hμ : 0 < μ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hLR : 0 ≤ L_R)
    (R : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ i : Fin K, ∀ h : EuclideanSpace ℝ (Fin d), HasGradientAt (R i) (g i h) h)
    (hR_lip : ∀ i : Fin K, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin d), ‖R i h₁ - R i h₂‖ ≤ M * ‖h₁ - h₂‖)
    (hg_lip : ∀ i : Fin K, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin d), ‖g i h₁ - g i h₂‖ ≤ L_R * ‖h₁ - h₂‖)
    (hF_lb : ∀ h, F_star ≤ fedigPrimalObj hK hmin R μ γ h)
    (hη_pos : 0 < η_h)
    (hL_pos : 0 < (1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R + M ^ 2 / (2 * μ) + 2 * γ)
    (hη_le : η_h ≤ 1 / ((1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R + M ^ 2 / (2 * μ) + 2 * γ))
    (h0 : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T) :
    let F := fedigPrimalObj hK hmin R μ γ
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
        (fun t : Fin T => ‖gradient F (gdSeq (fun h => h - η_h • gradient F h) h0 t)‖ ^ 2) ≤
      2 * (F h0 - F_star) / (η_h * (T : ℝ)) := by
  intro F
  have hηL : η_h * ((1 + 2 * ((K : ℝ) - 1) * |lam_min|) * L_R + M ^ 2 / (2 * μ) + 2 * γ) ≤ 1 :=
    (le_div_iff₀ hL_pos).mp (by simpa [one_div] using hη_le)
  obtain ⟨t, ht⟩ := fedig_sublinear_convergence hK hmin hμ hγ hM hLR R g hgrad hR_lip hg_lip
    hF_lb hη_pos hηL h0 hT
  exact le_trans (Finset.inf'_le _ (Finset.mem_univ t)) ht

end SublinearConvergence

section ConcreteWitness

/-- Concrete non-vacuity witness for R1 (Theorems 2, 3, and 4):
`K = 2`, `d = 1`, constant client risks `R₀(h) = 1`, `R₁(h) = 2`, `μ = 1`, `γ = 1`, `lam_min = -1`. -/
theorem r1Witness :
    let hK : 0 < (2 : ℕ) := by decide
    let hmin : (-1 : ℝ) ≤ 0 := by norm_num
    let R : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ => if i = 0 then 1 else 2
    let h0 : EuclideanSpace ℝ (Fin 1) := 0
    (fedigPrimalObj hK hmin R 1 1 h0 =
      clientMean (fun i => R i h0) + (1 / (4 * 1)) * clientVar (fun i => R i h0) + 1 * ‖h0‖ ^ 2) ∧
    (∃ t : Fin 4, ‖gradient (fedigPrimalObj hK hmin R 1 1)
      (gdSeq (fun h => h - (1 / 2 : ℝ) • gradient (fedigPrimalObj hK hmin R 1 1) h) h0 t)‖ ^ 2 ≤
      2 * (fedigPrimalObj hK hmin R 1 1 h0 - 0) / ((1 / 2 : ℝ) * (4 : ℝ))) := by
  intro hK hmin R h0
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ => 0
  have hgrad : ∀ i : Fin 2, ∀ h : EuclideanSpace ℝ (Fin 1), HasGradientAt (R i) (g i h) h := by
    intro i h
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa [g, map_zero] using hasFDerivAt_const (𝕜 := ℝ) (R i h) h
  have hR_lip : ∀ i : Fin 2, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin 1), ‖R i h₁ - R i h₂‖ ≤ 0 * ‖h₁ - h₂‖ := by
    intro i h₁ h₂
    simp [R]
  have hg_lip : ∀ i : Fin 2, ∀ h₁ h₂ : EuclideanSpace ℝ (Fin 1), ‖g i h₁ - g i h₂‖ ≤ 0 * ‖h₁ - h₂‖ := by
    intro i h₁ h₂
    simp [g]
  have hF_lb : ∀ h : EuclideanSpace ℝ (Fin 1), 0 ≤ fedigPrimalObj hK hmin R 1 1 h := by
    intro h
    have hmax := lambdaStar_isMax hK hmin (by norm_num : (0 : ℝ) < 1) R 1 h
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ => 1 / 2))
      (by
        refine ⟨?_, fun i => ?_⟩
        · simp
        · change (-1 : ℝ) ≤ 1 / 2; norm_num)
    have hval : 0 ≤ fedigInnerObj R 1 1 h ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun _ => 1 / 2)) := by
      unfold fedigInnerObj chi2Unif
      have hsum : (∑ i : Fin 2, (1 / 2 : ℝ) * R i h) = 3 / 2 := by
        simp [R, Fin.sum_univ_two]; norm_num
      have hchi : ∑ i : Fin 2, ((1 / 2 : ℝ) - 1 / (2 : ℕ)) ^ 2 = 0 := by
        simp
      change (∑ i : Fin 2, (1 / 2 : ℝ) * R i h) + 1 * ‖h‖ ^ 2 -
          1 * ((2 : ℕ) * ∑ i : Fin 2, ((1 / 2 : ℝ) - 1 / (2 : ℕ)) ^ 2) ≥ 0
      rw [hsum, hchi]
      linarith [sq_nonneg ‖h‖]
    exact le_trans hval hmax
  refine ⟨?_, ?_⟩
  · have hbound : ∀ i : Fin 2, (-1 : ℝ) <
        1 / (2 : ℕ) - (clientMean (fun j => R j h0) - R i h0) / (2 * 1 * (2 : ℕ)) := by
      intro i
      fin_cases i <;> simp [R, clientMean, Fin.sum_univ_two] <;> norm_num
    have hrel := (remark_interiority hK hmin (by norm_num) R 1 h0 hbound).1
    exact vrex_objective_equivalence hK hmin (by norm_num) R 1 h0 hrel
  · exact fedig_sublinear_convergence hK hmin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      R g hgrad hR_lip hg_lip hF_lb (by norm_num) (by norm_num) h0 (by decide)

end ConcreteWitness

end FedigLean.Opt
