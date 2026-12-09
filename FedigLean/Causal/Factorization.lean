module

public import FedigLean.Causal.RiskEqualization
public import Mathlib.Probability.Independence.Conditional

/-!
# Causal Factorization of the Global Predictor (Theorem 6, `th:causal_factorization`)

This file formalizes:
1. `condIndepFun_of_ae_eq_measurable`: any measurable function `f` that agrees `μ`-a.e. with an
   `m'`-measurable function `f'` is conditionally independent of any `g` given `m'`.
2. `P_joint`, `mZc_joint`, and `thm6_part1_condIndep`: `h*(X) ⊥ (Z_s, E) | Z_c`.
3. `P_circ_family`: the family of unseen client distributions `P_new = P_ZcY ⊗ₘ K'` with
   `K' zcy ≪ K_Q zc`.
4. `thm6_causal_factorization` (`th:causal_factorization`): Parts 1–4 (causal factorization,
   invariant risk `R_i(h*) = B_c`, unseen client generalization, and worst-case optimality).
-/

@[expose] public section

namespace FedigLean.Causal

open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology
open FedigLean.Common

section ConditionalIndependence

/-- If `f` agrees `μ`-a.e. with an `m'`-measurable function `f'`, then `f` is conditionally
independent of any measurable `g` given `m'` (conditional expectation factorization form). -/
lemma condExp_inter_of_ae_eq_measurable
    {Ω β γ : Type*} (m' : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (hm' : m' ≤ mΩ)
    [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f f' : Ω → β} {g : Ω → γ}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable[m'] f')
    (hae : f =ᵐ[μ] f') :
    ∀ t₁ t₂, MeasurableSet[MeasurableSpace.comap f mβ] t₁ →
      MeasurableSet[MeasurableSpace.comap g mγ] t₂ →
      μ⟦t₁ ∩ t₂ | m'⟧ =ᵐ[μ] μ⟦t₁ | m'⟧ * μ⟦t₂ | m'⟧ := by
  classical
  rintro t₁ t₂ ⟨s₁, hs₁, rfl⟩ ht₂_meas
  have ht₂ : MeasurableSet t₂ := hg.comap_le _ ht₂_meas
  let t₁' : Set Ω := f' ⁻¹' s₁
  have ht₁'_m' : MeasurableSet[m'] t₁' := hf' hs₁
  have ht₁'_mΩ : MeasurableSet t₁' := hm' _ ht₁'_m'
  have ht₁_mΩ : MeasurableSet (f ⁻¹' s₁) := hf hs₁
  have h_ind_eq : (f ⁻¹' s₁).indicator (fun _ => (1 : ℝ)) =ᵐ[μ] t₁'.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hae] with ω hω
    simp only [Set.indicator_apply, Set.mem_preimage, t₁', hω]
  have h_inter_eq : ((f ⁻¹' s₁) ∩ t₂).indicator (fun _ => (1 : ℝ)) =ᵐ[μ]
      (t₁' ∩ t₂).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hae] with ω hω
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, t₁', hω]
  have h_sm_t₁' : StronglyMeasurable[m'] (t₁'.indicator (fun _ => (1 : ℝ))) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator ht₁'_m'
  have h_int_t₁' : Integrable (t₁'.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator ht₁'_mΩ
  have h_int_t₂ : Integrable (t₂.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator ht₂
  have h_prod_eq : (t₁' ∩ t₂).indicator (fun _ => (1 : ℝ)) =
      (t₁'.indicator (fun _ => (1 : ℝ))) * (t₂.indicator (fun _ => (1 : ℝ))) := by
    ext ω
    by_cases h1 : ω ∈ t₁' <;> by_cases h2 : ω ∈ t₂ <;> simp [h1, h2]
  have h_int_prod : Integrable
      ((t₁'.indicator (fun _ => (1 : ℝ))) * (t₂.indicator (fun _ => (1 : ℝ)))) μ := by
    rw [← h_prod_eq]
    exact (integrable_const (1 : ℝ)).indicator (ht₁'_mΩ.inter ht₂)
  have hce1 : μ⟦f ⁻¹' s₁ | m'⟧ =ᵐ[μ] t₁'.indicator (fun _ => (1 : ℝ)) := by
    calc μ⟦f ⁻¹' s₁ | m'⟧
        = μ[(f ⁻¹' s₁).indicator (fun _ => (1 : ℝ)) | m'] := rfl
      _ =ᵐ[μ] μ[t₁'.indicator (fun _ => (1 : ℝ)) | m'] := condExp_congr_ae h_ind_eq
      _ = t₁'.indicator (fun _ => (1 : ℝ)) :=
          condExp_of_stronglyMeasurable hm' h_sm_t₁' (μ := μ) h_int_t₁'
  have hce_inter : μ⟦f ⁻¹' s₁ ∩ t₂ | m'⟧ =ᵐ[μ]
      (t₁'.indicator (fun _ => (1 : ℝ))) * μ⟦t₂ | m'⟧ := by
    calc μ⟦f ⁻¹' s₁ ∩ t₂ | m'⟧
        = μ[(f ⁻¹' s₁ ∩ t₂).indicator (fun _ => (1 : ℝ)) | m'] := rfl
      _ =ᵐ[μ] μ[(t₁' ∩ t₂).indicator (fun _ => (1 : ℝ)) | m'] := condExp_congr_ae h_inter_eq
      _ = μ[(t₁'.indicator (fun _ => (1 : ℝ))) * (t₂.indicator (fun _ => (1 : ℝ))) | m'] := by
          rw [h_prod_eq]
      _ =ᵐ[μ] (t₁'.indicator (fun _ => (1 : ℝ))) * μ[t₂.indicator (fun _ => (1 : ℝ)) | m'] :=
          condExp_mul_of_stronglyMeasurable_left h_sm_t₁' h_int_prod h_int_t₂
      _ = (t₁'.indicator (fun _ => (1 : ℝ))) * μ⟦t₂ | m'⟧ := rfl
  filter_upwards [hce1, hce_inter] with ω h1 h2
  simp only [Pi.mul_apply] at h2 ⊢
  rw [h2, h1]

end ConditionalIndependence

namespace FedigDGP

section JointEnvironmentMeasure

variable (dgp : FedigDGP)

/-- Joint measure over environment index `E ∈ Fin K` and data `((Z_c, Y), Z_s)`. -/
noncomputable def P_joint : Measure (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs)) :=
  (ENNReal.ofReal (1 / (dgp.K : ℝ))) • ∑ i : Fin dgp.K, (Measure.dirac i).prod (dgp.P_client i)

instance instIsProbabilityMeasure_P_joint : IsProbabilityMeasure dgp.P_joint := by
  refine ⟨?_⟩
  unfold P_joint
  rw [smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin dgp.K, (Measure.dirac i).prod (dgp.P_client i)) Set.univ = (dgp.K : ENNReal) := by
    have h1 : ∀ i : Fin dgp.K, ((Measure.dirac i).prod (dgp.P_client i)) Set.univ = 1 := fun i =>
      measure_univ
    simp [h1]
  rw [hsum]
  have hKpos : (0 : ℝ) < dgp.K := Nat.cast_pos.mpr dgp.hK
  have hKne : (dgp.K : ℝ) ≠ 0 := ne_of_gt hKpos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hKne,
    ENNReal.ofReal_one]

/-- Sub-σ-algebra generated by `Z_c` on the joint `(E, (Z_c, Y, Z_s))` space. -/
abbrev mZc_joint : MeasurableSpace (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs)) :=
  MeasurableSpace.comap (fun p => dgp.projZc p.2) inferInstance

lemma mZc_joint_le :
    dgp.mZc_joint ≤ (inferInstance : MeasurableSpace (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs))) :=
  (dgp.measurable_projZc.comp measurable_snd).comap_le

/-- If `h* (X) = ψ (Z_c)` `P_i`-a.s. for all `i`, then `h*(X) = ψ(Z_c)` `P_joint`-a.s. -/
lemma ae_P_joint_of_forall_client {h_star : dgp.X → dgp.YHat}
    (h_meas : Measurable h_star) (hψ_meas : Measurable dgp.psi)
    (h_diag : MeasurableSet {p : dgp.YHat × dgp.YHat | p.1 ≠ p.2})
    (h_ae : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), h_star (dgp.projX ω) = dgp.psi (dgp.projZc ω)) :
    ∀ᵐ p ∂dgp.P_joint, h_star (dgp.projX p.2) = dgp.psi (dgp.projZc p.2) := by
  let S : Set (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs)) :=
    {p | h_star (dgp.projX p.2) ≠ dgp.psi (dgp.projZc p.2)}
  have hS : MeasurableSet S :=
    h_diag.preimage ((h_meas.comp (dgp.measurable_projX.comp measurable_snd)).prodMk
      (hψ_meas.comp (dgp.measurable_projZc.comp measurable_snd)))
  rw [ae_iff]
  change dgp.P_joint S = 0
  unfold P_joint
  rw [smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin dgp.K, (Measure.dirac i).prod (dgp.P_client i)) S = 0 := by
    have h_zero : ∀ i : Fin dgp.K, ((Measure.dirac i).prod (dgp.P_client i)) S = 0 := by
      intro i
      let S₀ : Set ((dgp.Zc × dgp.Y) × dgp.Zs) :=
        {ω | h_star (dgp.projX ω) ≠ dgp.psi (dgp.projZc ω)}
      have hS₀ : MeasurableSet S₀ :=
        h_diag.preimage ((h_meas.comp dgp.measurable_projX).prodMk (hψ_meas.comp dgp.measurable_projZc))
      have h_sub : S ⊆ Set.univ ×ˢ S₀ := fun p hp => ⟨Set.mem_univ _, hp⟩
      have h_le : ((Measure.dirac i).prod (dgp.P_client i)) S ≤
          ((Measure.dirac i).prod (dgp.P_client i)) (Set.univ ×ˢ S₀) := measure_mono h_sub
      rw [Measure.prod_prod] at h_le
      have hP0 : dgp.P_client i S₀ = 0 := ae_iff.mp (h_ae i)
      rw [hP0, mul_zero] at h_le
      exact le_antisymm h_le bot_le
    simp [h_zero]
  rw [hsum, mul_zero]

/-- Conditional independence `h*(X) ⊥ (Z_s, E) | Z_c` under `P_joint`. -/
theorem thm6_part1_condIndep
    [StandardBorelSpace (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs))]
    {h_star : dgp.X → dgp.YHat}
    (h_meas : Measurable h_star) (hψ_meas : Measurable dgp.psi)
    (h_diag : MeasurableSet {p : dgp.YHat × dgp.YHat | p.1 ≠ p.2})
    (h_ae : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), h_star (dgp.projX ω) = dgp.psi (dgp.projZc ω)) :
    CondIndepFun dgp.mZc_joint dgp.mZc_joint_le
      (fun p => h_star (dgp.projX p.2)) (fun p => (dgp.projZs p.2, p.1)) dgp.P_joint := by
  have hf : Measurable (fun p : Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs) => h_star (dgp.projX p.2)) :=
    h_meas.comp (dgp.measurable_projX.comp measurable_snd)
  have hg : Measurable (fun p : Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs) => (dgp.projZs p.2, p.1)) :=
    (dgp.measurable_projZs.comp measurable_snd).prodMk measurable_fst
  have hf' : Measurable[dgp.mZc_joint]
      (fun p : Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs) => dgp.psi (dgp.projZc p.2)) :=
    hψ_meas.comp (measurable_iff_comap_le.mpr le_rfl)
  rw [condIndepFun_iff _ _ _ _ hf hg]
  exact condExp_inter_of_ae_eq_measurable dgp.mZc_joint dgp.mZc_joint_le hf hg hf'
    (dgp.ae_P_joint_of_forall_client h_meas hψ_meas h_diag h_ae)

end JointEnvironmentMeasure

section Theorem6

variable (dgp : FedigDGP)

/-- Family `𝒫°` of client distributions sharing `(Z_c, Y)` and `f`, with `P(· | z_c, y) ≪ Q°(· | z_c)`. -/
def P_circ_family : Set (Measure ((dgp.Zc × dgp.Y) × dgp.Zs)) :=
  { P | ∃ (K' : Kernel (dgp.Zc × dgp.Y) dgp.Zs) (_ : IsMarkovKernel K'),
      (∀ᵐ zcy ∂dgp.P_ZcY, K' zcy ≪ dgp.K_Q zcy.1) ∧ P = dgp.P_ZcY.compProd K' }

lemma Q_circ_mem_P_circ_family : dgp.Q_circ ∈ dgp.P_circ_family := by
  refine ⟨dgp.K_Q_lift, dgp.instIsMarkovKernel_K_Q_lift, ?_, rfl⟩
  exact Filter.Eventually.of_forall fun _ => Measure.AbsolutelyContinuous.rfl

/-- **Theorem 6 (`th:causal_factorization`: Causal Factorization of the Global Predictor).**
Under Assumption 1 and DGP-1 to DGP-5, any limit/cluster point `h* = eval h_star` of `h_μ` as
`μ → 0⁺` satisfies:
1. **Causal factorization:** `h*(X) = ψ(Z_c)` `P_i`-a.s. for every client `i`.
2. **Invariant risk:** `R_i(h*) = B_c` for every client `i`.
3. **Generalization to unseen clients:** for every `P_new ∈ 𝒫°`, `h*(X) = ψ(Z_c)` `P_new`-a.s.
   and `R_{P_new}(h*) = B_c`.
4. **Worst-case optimality:** `sup_{P ∈ 𝒫°} R_P(h*) = B_c`, and `B_c` is a lower bound on
   `sup_{P ∈ 𝒫°} R_P(h)` for every admissible measurable predictor `h`. -/
theorem thm6_causal_factorization {H : Type*} [TopologicalSpace H]
    (ℋ : Set H) (_hℋ_comp : IsCompact ℋ)
    (eval : H → dgp.X → dgp.YHat)
    (hR_cont : ∀ i : Fin dgp.K, ContinuousOn (fun h => dgp.clientRisk i (eval h)) ℋ)
    (h_c : H) (hhc_mem : h_c ∈ ℋ)
    (hhc_risk : ∀ i : Fin dgp.K, dgp.clientRisk i (eval h_c) = dgp.B_c)
    {R_min : ℝ} (hR_lb : ∀ h ∈ ℋ, R_min ≤ clientMean (fun i => dgp.clientRisk i (eval h)))
    (μ_seq : ℕ → ℝ) (hμ_pos : ∀ n, 0 < μ_seq n) (hμ_tend : Tendsto μ_seq atTop (nhds 0))
    (h_seq : ℕ → H) (hh_mem : ∀ n, h_seq n ∈ ℋ)
    (hh_min : ∀ n, IsMinOn (vrexPrimal (fun i h => dgp.clientRisk i (eval h)) (μ_seq n)) ℋ (h_seq n))
    (h_star : H) (hh_star_mem : h_star ∈ ℋ)
    (h_clus : ClusterPt h_star (Filter.map h_seq atTop))
    (hh_meas : Measurable (eval h_star)) (hψ_meas : Measurable dgp.psi)
    (h_diag : MeasurableSet {p : dgp.YHat × dgp.YHat | p.1 ≠ p.2})
    (h_int_client : ∀ i : Fin dgp.K,
      Integrable (fun ω => dgp.L.loss (eval h_star (dgp.projX ω)) (dgp.projY ω)) (dgp.P_client i))
    (h_int_Q : Integrable (fun ω => dgp.L.loss (eval h_star (dgp.projX ω)) (dgp.projY ω)) dgp.Q_circ)
    (hψ_int_Q : Integrable (fun ω => dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω)) dgp.Q_circ)
    (hdiv_int_Q : Integrable (fun ω => dgp.L.div (dgp.psi (dgp.projZc ω)) (eval h_star (dgp.projX ω)))
      dgp.Q_circ)
    (hadm_Q : ∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ zs ∂(dgp.K_Q zc),
      dgp.L.PointwiseAdmissible (dgp.K_Y zc) (eval h_star (dgp.mix.toFun (zc, zs)))) :
    let h_fn := eval h_star
    (∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), h_fn (dgp.projX ω) = dgp.psi (dgp.projZc ω)) ∧
    (∀ i : Fin dgp.K, dgp.clientRisk i h_fn = dgp.B_c) ∧
    (∀ P_new ∈ dgp.P_circ_family,
      (∀ᵐ ω ∂P_new, h_fn (dgp.projX ω) = dgp.psi (dgp.projZc ω)) ∧
      dgp.risk P_new h_fn = dgp.B_c) ∧
    (sSup { r : ℝ | ∃ P ∈ dgp.P_circ_family, r = dgp.risk P h_fn } = dgp.B_c ∧
      ∀ (h : dgp.X → dgp.YHat),
        Measurable h →
        Integrable (fun ω => dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω)) dgp.Q_circ →
        (∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ zs ∂(dgp.K_Q zc),
          dgp.L.PointwiseAdmissible (dgp.K_Y zc) (h (dgp.mix.toFun (zc, zs)))) →
        ∀ M : ℝ, (∀ P ∈ dgp.P_circ_family, dgp.risk P h ≤ M) → dgp.B_c ≤ M) := by
  intro h_fn
  -- By Theorem 5, all client risks of h_star equal r* ≤ B_c
  have hthm5 := thm5_part2_clusterPt dgp.hK (fun i h => dgp.clientRisk i (eval h)) ℋ hR_cont
    h_c hhc_mem hhc_risk hR_lb μ_seq hμ_pos hμ_tend h_seq hh_mem hh_min h_star hh_star_mem h_clus
  let r_star : ℝ := clientMean (fun i => dgp.clientRisk i h_fn)
  have h_eq_risk : ∀ i : Fin dgp.K, dgp.clientRisk i h_fn = r_star := hthm5.2.1
  have hr_le_Bc : r_star ≤ dgp.B_c := hthm5.2.2
  -- Step 1: R_{Q_circ}(h*) = r*
  have h_Q_eq_r : dgp.risk dgp.Q_circ h_fn = r_star := by
    have haff := dgp.risk_Q_circ_eq_affine h_fn h_int_Q h_int_client
    have hsum : (∑ i : Fin dgp.K, dgp.lam_circ i * dgp.clientRisk i h_fn) =
        (∑ i : Fin dgp.K, dgp.lam_circ i) * r_star := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [h_eq_risk i]
    rw [hsum, dgp.hlam_sum, one_mul] at haff
    exact haff
  -- Step 2: Identification under Q_circ: r* = B_c and div = 0 Q_circ-a.s.
  have hex_Q := dgp.risk_Q_circ_excess h_fn hh_meas hψ_meas h_int_Q hψ_int_Q hadm_Q
  have hr_eq_Bc : r_star = dgp.B_c := by linarith [hex_Q.1, hex_Q.2]
  have h_div_zero_Q : ∫ ω, dgp.L.div (dgp.psi (dgp.projZc ω)) (h_fn (dgp.projX ω)) ∂dgp.Q_circ = 0 := by
    linarith [hex_Q.1]
  have h_ae_Q : ∀ᵐ ω ∂dgp.Q_circ, h_fn (dgp.projX ω) = dgp.psi (dgp.projZc ω) := by
    have hae_div0 : (fun ω => dgp.L.div (dgp.psi (dgp.projZc ω)) (h_fn (dgp.projX ω))) =ᵐ[dgp.Q_circ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω => dgp.L.div_nonneg _ _) hdiv_int_Q).mp h_div_zero_Q
    filter_upwards [hae_div0] with ω hω
    exact ((dgp.L.div_eq_zero_iff _ _).mp hω).symm
  -- Step 3: Latent disagreement set N is Q_circ-null
  let N : Set (dgp.Zc × dgp.Zs) := {p | h_fn (dgp.mix.toFun p) ≠ dgp.psi p.1}
  have hN_meas : MeasurableSet N :=
    h_diag.preimage ((hh_meas.comp dgp.mix.measurable_to).prodMk (hψ_meas.comp measurable_fst))
  have hQ_null : dgp.Q_circ {ω | (ω.1.1, ω.2) ∈ N} = 0 := ae_iff.mp h_ae_Q
  -- Part 1: Transfer to training clients
  have hpart1 : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      h_fn (dgp.projX ω) = dgp.psi (dgp.projZc ω) := by
    intro i
    rw [ae_iff]
    exact dgp.null_set_transfer_client i hN_meas hQ_null
  -- Part 2: Invariant risk R_i(h*) = B_c
  have hpart2 : ∀ i : Fin dgp.K, dgp.clientRisk i h_fn = dgp.B_c := fun i => by
    rw [h_eq_risk i, hr_eq_Bc]
  -- Part 3: Unseen clients P_new ∈ P_circ_family
  have hpart3 : ∀ P_new ∈ dgp.P_circ_family,
      (∀ᵐ ω ∂P_new, h_fn (dgp.projX ω) = dgp.psi (dgp.projZc ω)) ∧
      dgp.risk P_new h_fn = dgp.B_c := by
    rintro P_new ⟨K', hK'_markov, hac, rfl⟩
    have hae_new : ∀ᵐ ω ∂(dgp.P_ZcY.compProd K'),
        h_fn (dgp.projX ω) = dgp.psi (dgp.projZc ω) := by
      rw [ae_iff]
      exact dgp.null_set_transfer K' hac hN_meas hQ_null
    refine ⟨hae_new, ?_⟩
    have hψ_aem : AEStronglyMeasurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (dgp.psi zcy.1) zcy.2)
        dgp.P_ZcY :=
      (dgp.L.loss_measurable.comp ((hψ_meas.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    have hr_eq : dgp.risk (dgp.P_ZcY.compProd K') h_fn =
        ∫ ω, dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω) ∂(dgp.P_ZcY.compProd K') := by
      unfold risk
      refine integral_congr_ae ?_
      filter_upwards [hae_new] with ω hω
      rw [hω]
    rw [hr_eq]
    exact (dgp.lemma1_invariant_bayes).1 K' dgp.psi hψ_aem
  -- Part 4: Worst-case optimality
  have hpart4 : sSup { r : ℝ | ∃ P ∈ dgp.P_circ_family, r = dgp.risk P h_fn } = dgp.B_c ∧
      ∀ (h : dgp.X → dgp.YHat),
        Measurable h →
        Integrable (fun ω => dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω)) dgp.Q_circ →
        (∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ zs ∂(dgp.K_Q zc),
          dgp.L.PointwiseAdmissible (dgp.K_Y zc) (h (dgp.mix.toFun (zc, zs)))) →
        ∀ M : ℝ, (∀ P ∈ dgp.P_circ_family, dgp.risk P h ≤ M) → dgp.B_c ≤ M := by
    refine ⟨?_, ?_⟩
    · have hne : ({ r : ℝ | ∃ P ∈ dgp.P_circ_family, r = dgp.risk P h_fn }).Nonempty :=
        ⟨dgp.risk dgp.Q_circ h_fn, dgp.Q_circ, dgp.Q_circ_mem_P_circ_family, rfl⟩
      have h_all_eq : ∀ r ∈ { r : ℝ | ∃ P ∈ dgp.P_circ_family, r = dgp.risk P h_fn }, r = dgp.B_c := by
        rintro r ⟨P, hP, rfl⟩
        exact (hpart3 P hP).2
      refine le_antisymm ?_ ?_
      · refine csSup_le hne fun r hr => ?_
        rw [h_all_eq r hr]
      · refine le_csSup ⟨dgp.B_c, fun r hr => ?_⟩ ?_
        · rw [h_all_eq r hr]
        · exact ⟨dgp.Q_circ, dgp.Q_circ_mem_P_circ_family, (hpart3 dgp.Q_circ dgp.Q_circ_mem_P_circ_family).2.symm⟩
    · intro h hh_m hh_intQ hh_admQ M hM
      have hex := dgp.risk_Q_circ_excess h hh_m hψ_meas hh_intQ hψ_int_Q hh_admQ
      have hQ_le_M : dgp.risk dgp.Q_circ h ≤ M := hM dgp.Q_circ dgp.Q_circ_mem_P_circ_family
      linarith [hex.2]
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end Theorem6

end FedigDGP

end FedigLean.Causal
