module

public import FedigLean.Common.ClientStats
public import FedigLean.Causal.DGP

/-!
# Risk Equalization: Proposition 1 (`prop:erm_spurious`) and Theorem 5 (`th:invariance`)

This file formalizes:
1. `risk_P_bar_eq_clientMean`: pooled risk equals `clientMean` of client risks.
2. `prop1_erm_spurious` (`prop:erm_spurious`): if the pooled Bayes predictor `η_bar` differs
   from `ψ(Z_c)` with positive `P_bar`-probability, then `clientMean (clientRisk · η_bar) < B_c`,
   `B_c < risk Q_circ η_bar`, and `0 < clientVar (clientRisk · η_bar)`.
3. `vrexPrimal`, `exists_minimizer_vrexPrimal`, `thm5_part1_vanishing_variance`,
   `thm5_part2_clusterPt`, and `thm5_invariance` (`th:invariance`): vanishing risk variance
   and equal client risks at any cluster point as `μ → 0⁺`.
-/

@[expose] public section

namespace FedigLean.Causal

open scoped BigOperators
open MeasureTheory Filter Topology
open FedigLean.Common

section Proposition1

variable (dgp : FedigDGP)

/-- Pooled risk under `P_bar` equals the uniform average of client risks. -/
lemma risk_P_bar_eq_clientMean (h : dgp.X → dgp.YHat)
    (hP_int : ∀ i : Fin dgp.K,
      Integrable (fun ω => dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω)) (dgp.P_client i)) :
    dgp.risk dgp.P_bar h = clientMean (fun i => dgp.clientRisk i h) := by
  unfold FedigDGP.risk FedigDGP.P_bar clientMean FedigDGP.clientRisk
  rw [integral_smul_measure, FedigDGP.integral_finset_sum_measure' (fun i _ => hP_int i)]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- **Proposition 1 (`prop:erm_spurious`: ERM Exploits Spurious Features).**
If the pooled Bayes predictor `η_bar` differs from `ψ(Z_c)` with positive `P_bar`-probability,
then:
1. `clientMean (clientRisk · η_bar) < B_c`
2. `B_c < risk Q_circ η_bar`
3. `0 < clientVar (clientRisk · η_bar)`. -/
theorem prop1_erm_spurious (η_bar : dgp.X → dgp.YHat)
    (hη_eq : ∀ ω, dgp.L.condExpPred dgp.mX dgp.P_bar dgp.projY ω = η_bar (dgp.projX ω))
    (hη_meas : Measurable η_bar) (hψ_meas : Measurable dgp.psi)
    (h_diag : MeasurableSet {p : dgp.YHat × dgp.YHat | p.1 ≠ p.2})
    (hη_adm_bar : dgp.L.Admissible dgp.P_bar dgp.projY (fun ω => η_bar (dgp.projX ω)))
    (hψ_adm_bar : dgp.L.Admissible dgp.P_bar dgp.projY (fun ω => dgp.psi (dgp.projZc ω)))
    (hη_int_client : ∀ i : Fin dgp.K,
      Integrable (fun ω => dgp.L.loss (η_bar (dgp.projX ω)) (dgp.projY ω)) (dgp.P_client i))
    (hψ_int_client : ∀ i : Fin dgp.K,
      Integrable (fun ω => dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω)) (dgp.P_client i))
    (hη_int_Q : Integrable (fun ω => dgp.L.loss (η_bar (dgp.projX ω)) (dgp.projY ω)) dgp.Q_circ)
    (hψ_int_Q : Integrable (fun ω => dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω)) dgp.Q_circ)
    (hdiv_int_Q : Integrable (fun ω => dgp.L.div (dgp.psi (dgp.projZc ω)) (η_bar (dgp.projX ω)))
      dgp.Q_circ)
    (hadm_Q : ∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ zs ∂(dgp.K_Q zc),
      dgp.L.PointwiseAdmissible (dgp.K_Y zc) (η_bar (dgp.mix.toFun (zc, zs))))
    (hdisagree : 0 < dgp.P_bar {ω | η_bar (dgp.projX ω) ≠ dgp.psi (dgp.projZc ω)}) :
    clientMean (fun i => dgp.clientRisk i η_bar) < dgp.B_c ∧
      dgp.B_c < dgp.risk dgp.Q_circ η_bar ∧
      0 < clientVar (fun i => dgp.clientRisk i η_bar) := by
  -- Step 1: clientMean (clientRisk · η_bar) < B_c
  have h_η_adm_ce : dgp.L.Admissible dgp.P_bar dgp.projY (dgp.L.condExpPred dgp.mX dgp.P_bar dgp.projY) := by
    convert hη_adm_bar using 1
    ext ω
    exact hη_eq ω
  have hψ_mX : Measurable[dgp.mX] (fun ω => dgp.psi (dgp.projZc ω)) :=
    (hψ_meas.comp (measurable_iff_comap_le.mpr le_rfl)).mono dgp.mZc_le_mX le_rfl
  have h_breg_bar := @BregmanLoss.bregman_decomp _ _ _ _ dgp.L
    ((dgp.Zc × dgp.Y) × dgp.Zs) dgp.mX inferInstance dgp.mX_le_ambient dgp.P_bar inferInstance
    dgp.projY (fun ω => dgp.psi (dgp.projZc ω)) hψ_mX hψ_adm_bar h_η_adm_ce
  have h_div_int_bar : Integrable
      (fun ω => dgp.L.div (dgp.L.condExpPred dgp.mX dgp.P_bar dgp.projY ω) (dgp.psi (dgp.projZc ω)))
      dgp.P_bar :=
    dgp.L.div_integrable dgp.P_bar dgp.projY _ _ h_η_adm_ce hψ_adm_bar
  have h_div_pos_bar : 0 < ∫ ω,
      dgp.L.div (dgp.L.condExpPred dgp.mX dgp.P_bar dgp.projY ω) (dgp.psi (dgp.projZc ω)) ∂dgp.P_bar := by
    have hnn : 0 ≤ ∫ ω,
        dgp.L.div (dgp.L.condExpPred dgp.mX dgp.P_bar dgp.projY ω) (dgp.psi (dgp.projZc ω)) ∂dgp.P_bar :=
      integral_nonneg fun ω => dgp.L.div_nonneg _ _
    refine lt_of_le_of_ne hnn fun hzero => ?_
    have hae_zero : (fun ω =>
        dgp.L.div (dgp.L.condExpPred dgp.mX dgp.P_bar dgp.projY ω) (dgp.psi (dgp.projZc ω))) =ᵐ[dgp.P_bar] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω => dgp.L.div_nonneg _ _) h_div_int_bar).mp hzero.symm
    have hae_eq : ∀ᵐ ω ∂dgp.P_bar, η_bar (dgp.projX ω) = dgp.psi (dgp.projZc ω) := by
      filter_upwards [hae_zero] with ω hω
      rw [← hη_eq ω]
      exact (dgp.L.div_eq_zero_iff _ _).mp hω
    have hnull : dgp.P_bar {ω | η_bar (dgp.projX ω) ≠ dgp.psi (dgp.projZc ω)} = 0 :=
      ae_iff.mp hae_eq
    rw [hnull] at hdisagree
    exact lt_irrefl 0 hdisagree
  have h_ψ_bar_eq : ∫ ω, dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω) ∂dgp.P_bar = dgp.B_c := by
    have hψ_aem : AEStronglyMeasurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (dgp.psi zcy.1) zcy.2)
        dgp.P_ZcY :=
      (dgp.L.loss_measurable.comp ((hψ_meas.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    have hψ_int_c : ∀ i : Fin dgp.K,
        Integrable (fun ω => dgp.L.loss (dgp.causalPredictor (dgp.projX ω)) (dgp.projY ω))
          (dgp.P_client i) := by
      intro i
      simpa [dgp.causalPredictor_projX] using hψ_int_client i
    have h1 := dgp.risk_P_bar_causalPredictor hψ_aem hψ_int_c
    unfold FedigDGP.risk at h1
    simpa [dgp.causalPredictor_projX] using h1
  have h_η_bar_eq : ∫ ω,
      dgp.L.loss (dgp.L.condExpPred dgp.mX dgp.P_bar dgp.projY ω) (dgp.projY ω) ∂dgp.P_bar =
      clientMean (fun i => dgp.clientRisk i η_bar) := by
    have h1 : dgp.risk dgp.P_bar η_bar = clientMean (fun i => dgp.clientRisk i η_bar) :=
      risk_P_bar_eq_clientMean dgp η_bar hη_int_client
    rw [← h1]
    unfold FedigDGP.risk
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hη_eq ω]
  have hstep1 : clientMean (fun i => dgp.clientRisk i η_bar) < dgp.B_c := by
    linarith
  -- Step 2: B_c < risk Q_circ η_bar
  let N : Set (dgp.Zc × dgp.Zs) := {p | η_bar (dgp.mix.toFun p) ≠ dgp.psi p.1}
  have hN_meas : MeasurableSet N :=
    h_diag.preimage ((hη_meas.comp dgp.mix.measurable_to).prodMk (hψ_meas.comp measurable_fst))
  have hQ_ne0 : dgp.Q_circ {ω | (ω.1.1, ω.2) ∈ N} ≠ 0 := by
    intro hQ0
    have hbar0 : dgp.P_bar {ω | (ω.1.1, ω.2) ∈ N} = 0 :=
      dgp.null_set_transfer_P_bar hN_meas hQ0
    have heq_set : {ω : (dgp.Zc × dgp.Y) × dgp.Zs | (ω.1.1, ω.2) ∈ N} =
        {ω | η_bar (dgp.projX ω) ≠ dgp.psi (dgp.projZc ω)} := rfl
    rw [← heq_set, hbar0] at hdisagree
    exact lt_irrefl 0 hdisagree
  have hex_Q := dgp.risk_Q_circ_excess η_bar hη_meas hψ_meas hη_int_Q hψ_int_Q hadm_Q
  have h_div_pos_Q : 0 < ∫ ω, dgp.L.div (dgp.psi (dgp.projZc ω)) (η_bar (dgp.projX ω)) ∂dgp.Q_circ := by
    have hnn : 0 ≤ ∫ ω, dgp.L.div (dgp.psi (dgp.projZc ω)) (η_bar (dgp.projX ω)) ∂dgp.Q_circ :=
      integral_nonneg fun ω => dgp.L.div_nonneg _ _
    refine lt_of_le_of_ne hnn fun hzero => ?_
    have hae_zero : (fun ω => dgp.L.div (dgp.psi (dgp.projZc ω)) (η_bar (dgp.projX ω))) =ᵐ[dgp.Q_circ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω => dgp.L.div_nonneg _ _) hdiv_int_Q).mp hzero.symm
    have hae_eq : ∀ᵐ ω ∂dgp.Q_circ, η_bar (dgp.projX ω) = dgp.psi (dgp.projZc ω) := by
      filter_upwards [hae_zero] with ω hω
      exact ((dgp.L.div_eq_zero_iff _ _).mp hω).symm
    have hnull : dgp.Q_circ {ω | (ω.1.1, ω.2) ∈ N} = 0 := ae_iff.mp hae_eq
    exact hQ_ne0 hnull
  have hstep2 : dgp.B_c < dgp.risk dgp.Q_circ η_bar := by
    linarith [hex_Q.1]
  -- Step 3: 0 < clientVar (clientRisk · η_bar)
  have hstep3 : 0 < clientVar (fun i => dgp.clientRisk i η_bar) := by
    refine lt_of_le_of_ne (clientVar_nonneg _) fun hzero => ?_
    have hconst : ∀ i : Fin dgp.K, dgp.clientRisk i η_bar = clientMean (fun j => dgp.clientRisk j η_bar) :=
      (clientVar_eq_zero_iff dgp.hK _).mp hzero.symm
    have hQ_aff := dgp.risk_Q_circ_eq_affine η_bar hη_int_Q hη_int_client
    have hsum_const : (∑ i : Fin dgp.K, dgp.lam_circ i * dgp.clientRisk i η_bar) =
        (∑ i : Fin dgp.K, dgp.lam_circ i) * clientMean (fun j => dgp.clientRisk j η_bar) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [hconst i]
    rw [hsum_const, dgp.hlam_sum, one_mul] at hQ_aff
    linarith
  exact ⟨hstep1, hstep2, hstep3⟩

end Proposition1

section Theorem5

/-- Primal V-REx objective `J_μ(h) = R̄(h) + (1 / (4μ)) * Var(R_i(h))`. -/
noncomputable def vrexPrimal {K : ℕ} {H : Type*} (R : Fin K → H → ℝ) (μ : ℝ) (h : H) : ℝ :=
  clientMean (fun i => R i h) + (1 / (4 * μ)) * clientVar (fun i => R i h)

lemma continuousOn_finset_sum' {H ι : Type*} [TopologicalSpace H]
    {s : Finset ι} {f : ι → H → ℝ} {S : Set H}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun h => ∑ i ∈ s, f i h) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
      have h_eq : (fun h => ∑ i ∈ insert a s, f i h) = fun h => f a h + ∑ i ∈ s, f i h := by
        ext h; rw [Finset.sum_insert ha]
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma vrexPrimal_continuousOn {K : ℕ} {H : Type*} [TopologicalSpace H]
    (R : Fin K → H → ℝ) (μ : ℝ) (ℋ : Set H) (hR_cont : ∀ i : Fin K, ContinuousOn (R i) ℋ) :
    ContinuousOn (vrexPrimal R μ) ℋ := by
  unfold vrexPrimal clientMean clientVar
  have hmean : ContinuousOn (fun h => (1 / (K : ℝ)) * ∑ i : Fin K, R i h) ℋ :=
    continuousOn_const.mul (continuousOn_finset_sum' fun i _ => hR_cont i)
  have hvar : ContinuousOn
      (fun h => (1 / (K : ℝ)) * ∑ i : Fin K, (R i h - (1 / (K : ℝ)) * ∑ j : Fin K, R j h) ^ 2) ℋ :=
    continuousOn_const.mul (continuousOn_finset_sum' fun i _ => ((hR_cont i).sub hmean).pow 2)
  exact hmean.add (continuousOn_const.mul hvar)

/-- Existence of minimizers of `vrexPrimal R μ` and `clientMean` on compact `ℋ`. -/
lemma exists_minimizer_vrexPrimal {K : ℕ} {H : Type*} [TopologicalSpace H]
    (R : Fin K → H → ℝ) (μ : ℝ) (ℋ : Set H) (hℋ_comp : IsCompact ℋ)
    (hℋ_ne : ℋ.Nonempty) (hR_cont : ∀ i : Fin K, ContinuousOn (R i) ℋ) :
    (∃ h_μ ∈ ℋ, IsMinOn (vrexPrimal R μ) ℋ h_μ) ∧
      (∃ h_bar ∈ ℋ, IsMinOn (fun h => clientMean (fun i => R i h)) ℋ h_bar) := by
  have hmean_cont : ContinuousOn (fun h => clientMean (fun i => R i h)) ℋ := by
    unfold clientMean
    exact continuousOn_const.mul (continuousOn_finset_sum' fun i _ => hR_cont i)
  exact ⟨hℋ_comp.exists_isMinOn hℋ_ne (vrexPrimal_continuousOn R μ ℋ hR_cont),
    hℋ_comp.exists_isMinOn hℋ_ne hmean_cont⟩

/-- **Theorem 5 Part 1 (`th:invariance`: Vanishing Risk Variance).**
For any `μ > 0` and minimizer `h_μ` of `vrexPrimal R μ` on `ℋ`:
`Var(R_i(h_μ)) ≤ 4 μ (B_c - R_min)` and `R̄(h_μ) ≤ B_c`. -/
theorem thm5_part1_vanishing_variance {K : ℕ} {H : Type*} (hK : 0 < K) {μ B_c R_min : ℝ}
    (hμ : 0 < μ) (R : Fin K → H → ℝ) (ℋ : Set H)
    (h_c : H) (hhc_mem : h_c ∈ ℋ) (hhc_risk : ∀ i : Fin K, R i h_c = B_c)
    (h_μ : H) (hmin : IsMinOn (vrexPrimal R μ) ℋ h_μ)
    (hR_lb : ∀ h ∈ ℋ, R_min ≤ clientMean (fun i => R i h)) (hhμ_mem : h_μ ∈ ℋ) :
    clientVar (fun i => R i h_μ) ≤ 4 * μ * (B_c - R_min) ∧
      clientMean (fun i => R i h_μ) ≤ B_c := by
  have hhc_val : vrexPrimal R μ h_c = B_c := by
    unfold vrexPrimal
    have hmean : clientMean (fun i => R i h_c) = B_c := by
      simp_rw [hhc_risk]
      exact clientMean_const hK B_c
    have hvar : clientVar (fun i => R i h_c) = 0 := by
      simp_rw [hhc_risk]
      exact clientVar_const hK B_c
    rw [hmean, hvar, mul_zero, add_zero]
  have hle_Bc : vrexPrimal R μ h_μ ≤ B_c := by
    calc vrexPrimal R μ h_μ ≤ vrexPrimal R μ h_c := hmin hhc_mem
      _ = B_c := hhc_val
  unfold vrexPrimal at hle_Bc
  have hvar_nonneg : 0 ≤ clientVar (fun i => R i h_μ) := clientVar_nonneg _
  have hterm_nonneg : 0 ≤ (1 / (4 * μ)) * clientVar (fun i => R i h_μ) :=
    mul_nonneg (by positivity) hvar_nonneg
  have hmean_le : clientMean (fun i => R i h_μ) ≤ B_c := by linarith
  have hvar_le : clientVar (fun i => R i h_μ) ≤ 4 * μ * (B_c - R_min) := by
    have h1 : (1 / (4 * μ)) * clientVar (fun i => R i h_μ) ≤ B_c - clientMean (fun i => R i h_μ) := by
      linarith
    have h2 : B_c - clientMean (fun i => R i h_μ) ≤ B_c - R_min := by
      linarith [hR_lb h_μ hhμ_mem]
    have h3 : (1 / (4 * μ)) * clientVar (fun i => R i h_μ) ≤ B_c - R_min := le_trans h1 h2
    have h4 : 0 < 4 * μ := by positivity
    calc clientVar (fun i => R i h_μ)
        = (4 * μ) * ((1 / (4 * μ)) * clientVar (fun i => R i h_μ)) := by field_simp [ne_of_gt h4]
      _ ≤ (4 * μ) * (B_c - R_min) := mul_le_mul_of_nonneg_left h3 (le_of_lt h4)
  exact ⟨hvar_le, hmean_le⟩

/-- **Theorem 5 Part 2 (`th:invariance`: Equal Client Risks at Any Cluster Point).**
For any sequence `μ_n → 0⁺`, minimizers `h_n ∈ ℋ` of `vrexPrimal R (μ_n)`, and any cluster
point `h* ∈ ℋ` of `(h_n)`, we have `Var(R_i(h*)) = 0`, `R_i(h*) = R̄(h*)` for all `i`,
and `R̄(h*) ≤ B_c`. -/
theorem thm5_part2_clusterPt {K : ℕ} {H : Type*} [TopologicalSpace H]
    (hK : 0 < K) {B_c R_min : ℝ} (R : Fin K → H → ℝ) (ℋ : Set H)
    (hR_cont : ∀ i : Fin K, ContinuousOn (R i) ℋ)
    (h_c : H) (hhc_mem : h_c ∈ ℋ) (hhc_risk : ∀ i : Fin K, R i h_c = B_c)
    (hR_lb : ∀ h ∈ ℋ, R_min ≤ clientMean (fun i => R i h))
    (μ_seq : ℕ → ℝ) (hμ_pos : ∀ n, 0 < μ_seq n) (hμ_tend : Tendsto μ_seq atTop (nhds 0))
    (h_seq : ℕ → H) (hh_mem : ∀ n, h_seq n ∈ ℋ)
    (hh_min : ∀ n, IsMinOn (vrexPrimal R (μ_seq n)) ℋ (h_seq n))
    (h_star : H) (hh_star_mem : h_star ∈ ℋ)
    (h_clus : ClusterPt h_star (Filter.map h_seq atTop)) :
    clientVar (fun i => R i h_star) = 0 ∧
      (∀ i : Fin K, R i h_star = clientMean (fun j => R j h_star)) ∧
      clientMean (fun j => R j h_star) ≤ B_c := by
  have hmean_cont : ContinuousOn (fun h => clientMean (fun i => R i h)) ℋ := by
    unfold clientMean
    exact continuousOn_const.mul (continuousOn_finset_sum' fun i _ => hR_cont i)
  have hvar_cont : ContinuousOn (fun h => clientVar (fun i => R i h)) ℋ := by
    unfold clientVar
    exact continuousOn_const.mul (continuousOn_finset_sum' fun i _ => ((hR_cont i).sub hmean_cont).pow 2)
  have h_part1 : ∀ n, clientVar (fun i => R i (h_seq n)) ≤ 4 * μ_seq n * (B_c - R_min) ∧
      clientMean (fun i => R i (h_seq n)) ≤ B_c := fun n =>
    thm5_part1_vanishing_variance hK (hμ_pos n) R ℋ h_c hhc_mem hhc_risk (h_seq n) (hh_min n) hR_lb
      (hh_mem n)
  -- Show clientVar (R · h_star) ≤ 0 by ∀ ε > 0
  have hvar_le_zero : clientVar (fun i => R i h_star) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have h_ev_μ : ∀ᶠ n in atTop, 4 * μ_seq n * (B_c - R_min) < ε / 2 := by
      have ht : Tendsto (fun n => 4 * μ_seq n * (B_c - R_min)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul hμ_tend).mul tendsto_const_nhds
      exact ht (Iio_mem_nhds (half_pos hε))
    have h_nhds_var : {h ∈ ℋ | clientVar (fun i => R i h_star) - ε / 2 < clientVar (fun i => R i h)} ∈
        nhdsWithin h_star ℋ := by
      have h1 : ContinuousWithinAt (fun h => clientVar (fun i => R i h)) ℋ h_star :=
        hvar_cont h_star hh_star_mem
      have hmem : Set.Ioi (clientVar (fun i => R i h_star) - ε / 2) ∈
          nhds (clientVar (fun i => R i h_star)) :=
        Ioi_mem_nhds (by linarith)
      have hpre := h1.preimage_mem_nhdsWithin hmem
      exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hpre) fun h ⟨hhℋ, hhgt⟩ =>
        ⟨hhℋ, hhgt⟩
    have h_freq_h : ∃ᶠ n in atTop, h_seq n ∈
        {h ∈ ℋ | clientVar (fun i => R i h_star) - ε / 2 < clientVar (fun i => R i h)} := by
      rw [clusterPt_iff_frequently] at h_clus
      have h_mem_nhds : {h | h ∈ ℋ → clientVar (fun i => R i h_star) - ε / 2 < clientVar (fun i => R i h)} ∈
          nhds h_star := by
        rw [nhdsWithin] at h_nhds_var
        obtain ⟨U, hU_nhds, V, hV_prin, hUV⟩ := Filter.mem_inf_iff.mp h_nhds_var
        refine Filter.mem_of_superset hU_nhds fun h hhU hhℋ => ?_
        have hmem_V : h ∈ V := Filter.mem_principal.mp hV_prin hhℋ
        have hmem : h ∈ U ∩ V := ⟨hhU, hmem_V⟩
        rw [← hUV] at hmem
        exact hmem.2
      have hfreq := h_clus _ h_mem_nhds
      rw [Filter.frequently_map] at hfreq
      exact hfreq.mono fun n hn => ⟨hh_mem n, hn (hh_mem n)⟩
    obtain ⟨n, hn_gt, hn_μ⟩ := (h_freq_h.and_eventually h_ev_μ).exists
    linarith [hn_gt.2, (h_part1 n).1]
  have hvar_zero : clientVar (fun i => R i h_star) = 0 :=
    le_antisymm hvar_le_zero (clientVar_nonneg _)
  -- Show clientMean (R · h_star) ≤ B_c by ∀ ε > 0
  have hmean_le_Bc : clientMean (fun i => R i h_star) ≤ B_c := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [clusterPt_iff_frequently] at h_clus
    have h_mem_nhds : {h | h ∈ ℋ → clientMean (fun i => R i h_star) - ε < clientMean (fun i => R i h)} ∈
        nhds h_star := by
      have h1 : ContinuousWithinAt (fun h => clientMean (fun i => R i h)) ℋ h_star :=
        hmean_cont h_star hh_star_mem
      have hpre := h1.preimage_mem_nhdsWithin
        (Ioi_mem_nhds (by linarith : clientMean (fun i => R i h_star) - ε < clientMean (fun i => R i h_star)))
      rw [nhdsWithin] at hpre
      obtain ⟨U, hU_nhds, V, hV_prin, hUV⟩ := Filter.mem_inf_iff.mp hpre
      refine Filter.mem_of_superset hU_nhds fun h hhU hhℋ => ?_
      have hmem : h ∈ U ∩ V := ⟨hhU, Filter.mem_principal.mp hV_prin hhℋ⟩
      rw [← hUV] at hmem
      exact hmem
    have hfreq := h_clus _ h_mem_nhds
    rw [Filter.frequently_map] at hfreq
    obtain ⟨n, hn⟩ := hfreq.exists
    linarith [hn (hh_mem n), (h_part1 n).2]
  exact ⟨hvar_zero, (clientVar_eq_zero_iff hK _).mp hvar_zero, hmean_le_Bc⟩

/-- **Theorem 5 (`th:invariance`: Risk Equalization).**
Combines Part 1, existence of a cluster point `h* ∈ ℋ`, and Part 2. -/
theorem thm5_invariance {K : ℕ} {H : Type*} [TopologicalSpace H]
    (hK : 0 < K) {B_c R_min : ℝ} (R : Fin K → H → ℝ) (ℋ : Set H)
    (hℋ_comp : IsCompact ℋ) (hR_cont : ∀ i : Fin K, ContinuousOn (R i) ℋ)
    (h_c : H) (hhc_mem : h_c ∈ ℋ) (hhc_risk : ∀ i : Fin K, R i h_c = B_c)
    (hR_lb : ∀ h ∈ ℋ, R_min ≤ clientMean (fun i => R i h))
    (μ_seq : ℕ → ℝ) (hμ_pos : ∀ n, 0 < μ_seq n) (hμ_tend : Tendsto μ_seq atTop (nhds 0))
    (h_seq : ℕ → H) (hh_mem : ∀ n, h_seq n ∈ ℋ)
    (hh_min : ∀ n, IsMinOn (vrexPrimal R (μ_seq n)) ℋ (h_seq n)) :
    (∀ n, clientVar (fun i => R i (h_seq n)) ≤ 4 * μ_seq n * (B_c - R_min) ∧
      clientMean (fun i => R i (h_seq n)) ≤ B_c) ∧
    (∃ h_star ∈ ℋ, ClusterPt h_star (Filter.map h_seq atTop)) ∧
    (∀ h_star ∈ ℋ, ClusterPt h_star (Filter.map h_seq atTop) →
      clientVar (fun i => R i h_star) = 0 ∧
      (∀ i : Fin K, R i h_star = clientMean (fun j => R j h_star)) ∧
      clientMean (fun j => R j h_star) ≤ B_c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact thm5_part1_vanishing_variance hK (hμ_pos n) R ℋ h_c hhc_mem hhc_risk
      (h_seq n) (hh_min n) hR_lb (hh_mem n)
  · have hle : Filter.map h_seq atTop ≤ 𝓟 ℋ :=
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hh_mem))
    exact hℋ_comp.exists_clusterPt (f := Filter.map h_seq atTop) hle
  · intro h_star hh_star_mem h_clus
    exact thm5_part2_clusterPt hK R ℋ hR_cont h_c hhc_mem hhc_risk hR_lb
      μ_seq hμ_pos hμ_tend h_seq hh_mem hh_min h_star hh_star_mem h_clus

end Theorem5

end FedigLean.Causal
