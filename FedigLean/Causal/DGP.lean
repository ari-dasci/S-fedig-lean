module

public import FedigLean.Causal.Loss
public import FedigLean.Causal.Diffeo
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Data-Generating Process (DGP-1..5) and Auxiliary Lemmas 1–3

This file formalizes:
- `FedigDGP`: DGP-1 (stationary `P_Zc`), DGP-2 (client-specific anti-causal `K_Zs i`),
  DGP-3 (affine spurious diversity `lam_circ`, `K_Q`, and absolute continuity `K_Zs i ≪ K_Q`),
  DGP-4 (shared target mechanism `K_Y`), and DGP-5 (diffeomorphic mixing `mix`).
- `lemma1_invariant_bayes` (`lemma:invariant_bayes`): marginal invariance, invariant risk of
  `Zc`-only predictors, and optimality of `psi(Zc)`.
- `lemma2_decorrelated_client` (`lemma:decorrelated_client`): affine measure identity for `Q_circ`,
  `risk Q_circ h = ∑ i, lam_circ i * clientRisk i h`, Bregman excess risk under `Q_circ`, and
  `condExpPred_Q_circ_ae_eq`.
- `lemma3_abs_cont` (`lemma:abs_cont`): null-set transfer from `Q_circ` to any `P'` with
  `P'(· | zc, y) ≪ Q°(· | zc)`, and in particular to every training client `P_client i` and `P_bar`.
-/

@[expose] public section

namespace FedigLean.Causal

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Data-Generating Process satisfying DGP-1 to DGP-5. -/
structure FedigDGP where
  K : ℕ
  hK : 0 < K
  Zc : Type
  Zs : Type
  X : Type
  Y : Type
  YHat : Type
  [normedZc : NormedAddCommGroup Zc]
  [spaceZc : NormedSpace ℝ Zc]
  [measZc : MeasurableSpace Zc]
  [normedZs : NormedAddCommGroup Zs]
  [spaceZs : NormedSpace ℝ Zs]
  [measZs : MeasurableSpace Zs]
  [normedX : NormedAddCommGroup X]
  [spaceX : NormedSpace ℝ X]
  [measX : MeasurableSpace X]
  [measY : MeasurableSpace Y]
  [measYHat : MeasurableSpace YHat]
  L : BregmanLoss YHat Y
  -- DGP-1: Stationary causal core
  P_Zc : Measure Zc
  hP_Zc : IsProbabilityMeasure P_Zc
  -- DGP-4: Shared target mechanism
  K_Y : Kernel Zc Y
  hK_Y : IsMarkovKernel K_Y
  -- DGP-2: Client-specific spurious mechanism
  K_Zs : Fin K → Kernel (Zc × Y) Zs
  hK_Zs : ∀ i : Fin K, IsMarkovKernel (K_Zs i)
  -- DGP-3: Affine spurious diversity
  lam_circ : Fin K → ℝ
  hlam_sum : (∑ i : Fin K, lam_circ i) = 1
  K_Q : Kernel Zc Zs
  hK_Q : IsMarkovKernel K_Q
  hK_Q_affine : ∀ (zcy : Zc × Y) (s : Set Zs), MeasurableSet s →
    K_Q zcy.1 s + ∑ i : Fin K, ENNReal.ofReal (max (-lam_circ i) 0) * K_Zs i zcy s =
      ∑ i : Fin K, ENNReal.ofReal (max (lam_circ i) 0) * K_Zs i zcy s
  hK_Zs_ac : ∀ i : Fin K, ∀ᵐ zcy ∂(P_Zc.compProd K_Y), K_Zs i zcy ≪ K_Q zcy.1
  -- DGP-5: Diffeomorphic mixing
  mix : DiffeoOntoImage (E := Zc × Zs) (F := X) Set.univ

attribute [instance]
  FedigDGP.normedZc FedigDGP.spaceZc FedigDGP.measZc
  FedigDGP.normedZs FedigDGP.spaceZs FedigDGP.measZs
  FedigDGP.normedX FedigDGP.spaceX FedigDGP.measX
  FedigDGP.measY FedigDGP.measYHat
  FedigDGP.hP_Zc FedigDGP.hK_Y FedigDGP.hK_Q

namespace FedigDGP

section DerivedObjects

variable (dgp : FedigDGP)

instance instIsMarkovKernel_K_Zs (i : Fin dgp.K) : IsMarkovKernel (dgp.K_Zs i) :=
  dgp.hK_Zs i

/-- Shared joint distribution of `(Z_c, Y)`. -/
noncomputable def P_ZcY : Measure (dgp.Zc × dgp.Y) :=
  dgp.P_Zc.compProd dgp.K_Y

instance instIsProbabilityMeasure_P_ZcY : IsProbabilityMeasure dgp.P_ZcY := by
  unfold P_ZcY
  infer_instance

/-- Client `i` joint distribution over `((Z_c, Y), Z_s)`. -/
noncomputable def P_client (i : Fin dgp.K) : Measure ((dgp.Zc × dgp.Y) × dgp.Zs) :=
  dgp.P_ZcY.compProd (dgp.K_Zs i)

instance instIsProbabilityMeasure_P_client (i : Fin dgp.K) : IsProbabilityMeasure (dgp.P_client i) := by
  unfold P_client
  infer_instance

/-- Lifted decorrelated kernel `(z_c, y) ↦ K_Q z_c`. -/
noncomputable def K_Q_lift : Kernel (dgp.Zc × dgp.Y) dgp.Zs :=
  dgp.K_Q.comap Prod.fst measurable_fst

instance instIsMarkovKernel_K_Q_lift : IsMarkovKernel dgp.K_Q_lift := by
  unfold K_Q_lift
  infer_instance

/-- Decorrelated client distribution `Q°` over `((Z_c, Y), Z_s)`. -/
noncomputable def Q_circ : Measure ((dgp.Zc × dgp.Y) × dgp.Zs) :=
  dgp.P_ZcY.compProd dgp.K_Q_lift

instance instIsProbabilityMeasure_Q_circ : IsProbabilityMeasure dgp.Q_circ := by
  unfold Q_circ
  infer_instance

/-- Pooled client distribution `P̄ = (1/K) ∑ i, P_i`. -/
noncomputable def P_bar : Measure ((dgp.Zc × dgp.Y) × dgp.Zs) :=
  (ENNReal.ofReal (1 / (dgp.K : ℝ))) • ∑ i : Fin dgp.K, dgp.P_client i

instance instIsProbabilityMeasure_P_bar : IsProbabilityMeasure dgp.P_bar := by
  refine ⟨?_⟩
  unfold P_bar
  rw [smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin dgp.K, dgp.P_client i) Set.univ = (dgp.K : ENNReal) := by
    simp [measure_univ]
  rw [hsum]
  have hKpos : (0 : ℝ) < dgp.K := Nat.cast_pos.mpr dgp.hK
  have hKne : (dgp.K : ℝ) ≠ 0 := ne_of_gt hKpos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hKne,
    ENNReal.ofReal_one]

/-- Coordinate projections on `Ω = (Z_c × Y) × Z_s`. -/
def projZc (ω : (dgp.Zc × dgp.Y) × dgp.Zs) : dgp.Zc := ω.1.1
def projY (ω : (dgp.Zc × dgp.Y) × dgp.Zs) : dgp.Y := ω.1.2
def projZs (ω : (dgp.Zc × dgp.Y) × dgp.Zs) : dgp.Zs := ω.2
def projX (ω : (dgp.Zc × dgp.Y) × dgp.Zs) : dgp.X := dgp.mix.toFun (ω.1.1, ω.2)

lemma measurable_projZc : Measurable dgp.projZc := measurable_fst.comp measurable_fst
lemma measurable_projY : Measurable dgp.projY := measurable_snd.comp measurable_fst
lemma measurable_projZs : Measurable dgp.projZs := measurable_snd
lemma measurable_projX : Measurable dgp.projX :=
  dgp.mix.measurable_to.comp (dgp.measurable_projZc.prodMk dgp.measurable_projZs)

/-- Sub-σ-algebra generated by `Z_c`. -/
abbrev mZc : MeasurableSpace ((dgp.Zc × dgp.Y) × dgp.Zs) :=
  MeasurableSpace.comap dgp.projZc inferInstance

/-- Sub-σ-algebra generated by `(Z_c, Z_s)`. -/
abbrev mZcZs : MeasurableSpace ((dgp.Zc × dgp.Y) × dgp.Zs) :=
  MeasurableSpace.comap (fun ω => (ω.1.1, ω.2)) inferInstance

/-- Sub-σ-algebra generated by `X = f(Z_c, Z_s)`. -/
abbrev mX : MeasurableSpace ((dgp.Zc × dgp.Y) × dgp.Zs) :=
  MeasurableSpace.comap dgp.projX inferInstance

lemma mX_eq_mZcZs : dgp.mX = dgp.mZcZs := by
  change MeasurableSpace.comap (dgp.mix.toFun ∘ fun ω : (dgp.Zc × dgp.Y) × dgp.Zs => (ω.1.1, ω.2))
      inferInstance =
    MeasurableSpace.comap (fun ω : (dgp.Zc × dgp.Y) × dgp.Zs => (ω.1.1, ω.2)) inferInstance
  rw [← MeasurableSpace.comap_comp, DiffeoOntoImage.comap_eq_self dgp.mix]

lemma mZc_le_mX : dgp.mZc ≤ dgp.mX := by
  rw [dgp.mX_eq_mZcZs]
  intro s ⟨t, ht, hst⟩
  refine ⟨Prod.fst ⁻¹' t, ht.preimage measurable_fst, hst⟩

lemma mX_le_ambient :
    dgp.mX ≤ (inferInstance : MeasurableSpace ((dgp.Zc × dgp.Y) × dgp.Zs)) :=
  dgp.measurable_projX.comap_le

/-- True causal target mechanism `ψ(z_c) = bayesAct (K_Y z_c)`. -/
noncomputable def psi (zc : dgp.Zc) : dgp.YHat :=
  dgp.L.bayesAct (dgp.K_Y zc)

/-- Causal predictor lifted to `X` via `f⁻¹(x).1`. -/
noncomputable def causalPredictor (x : dgp.X) : dgp.YHat :=
  dgp.psi (dgp.mix.invFun x).1

lemma causalPredictor_projX (ω : (dgp.Zc × dgp.Y) × dgp.Zs) :
    dgp.causalPredictor (dgp.projX ω) = dgp.psi (dgp.projZc ω) := by
  unfold causalPredictor projX projZc
  rw [dgp.mix.left_inv (ω.1.1, ω.2) (Set.mem_univ _)]

/-- Population risk `R_Q(h) = E_Q[L(h(X), Y)]`. -/
noncomputable def risk (Q : Measure ((dgp.Zc × dgp.Y) × dgp.Zs)) (h : dgp.X → dgp.YHat) : ℝ :=
  ∫ ω, dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω) ∂Q

/-- Client `i` risk `R_i(h)`. -/
noncomputable def clientRisk (i : Fin dgp.K) (h : dgp.X → dgp.YHat) : ℝ :=
  dgp.risk (dgp.P_client i) h

/-- Risk of a `Z_c`-only predictor `g : Z_c → YHat` under the shared `(Z_c, Y)` law. -/
noncomputable def causalRisk (g : dgp.Zc → dgp.YHat) : ℝ :=
  ∫ zcy, dgp.L.loss (g zcy.1) zcy.2 ∂dgp.P_ZcY

/-- Reference causal risk `B_c = R(ψ(Z_c))`. -/
noncomputable def B_c : ℝ :=
  dgp.causalRisk dgp.psi

end DerivedObjects

section Lemma1

variable (dgp : FedigDGP)

/-- Marginal of `P_ZcY.compProd K'` on `Z_c × Y` is `P_ZcY` for any Markov kernel `K'`. -/
lemma compProd_fst_marginal (K' : Kernel (dgp.Zc × dgp.Y) dgp.Zs) [IsMarkovKernel K'] :
    (dgp.P_ZcY.compProd K').map Prod.fst = dgp.P_ZcY := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.compProd_apply (hs.preimage measurable_fst)]
  have hset : ∀ zcy : dgp.Zc × dgp.Y,
      Prod.mk zcy ⁻¹' (Prod.fst ⁻¹' s) =
        if zcy ∈ s then (Set.univ : Set dgp.Zs) else (∅ : Set dgp.Zs) := fun zcy => by
    ext zs
    by_cases h : zcy ∈ s <;> simp [h]
  simp_rw [hset]
  have hval : ∀ zcy : dgp.Zc × dgp.Y,
      K' zcy (if zcy ∈ s then Set.univ else ∅) = s.indicator (fun _ => (1 : ENNReal)) zcy := by
    intro zcy
    by_cases h : zcy ∈ s <;> simp [h, measure_univ]
  simp_rw [hval, lintegral_indicator hs, setLIntegral_one]

/-- **Lemma 1 (`lemma:invariant_bayes`: Invariant Reference Risk).**
1. Under any distribution `P_ZcY.compProd K'` (in particular every client `P_client i`,
   `Q_circ`, and `P_bar`), any `Z_c`-only predictor `g` has risk `causalRisk g`.
2. In particular, `dgp.risk (dgp.P_client i) dgp.causalPredictor = dgp.B_c`,
   `dgp.risk dgp.Q_circ dgp.causalPredictor = dgp.B_c`, and
   `dgp.risk dgp.P_bar dgp.causalPredictor = dgp.B_c`.
3. Among `Z_c`-only predictors, `psi` minimizes `causalRisk`. -/
theorem lemma1_invariant_bayes :
    (∀ (K' : Kernel (dgp.Zc × dgp.Y) dgp.Zs) [IsMarkovKernel K'] (g : dgp.Zc → dgp.YHat),
      AEStronglyMeasurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (g zcy.1) zcy.2) dgp.P_ZcY →
      ∫ ω, dgp.L.loss (g (dgp.projZc ω)) (dgp.projY ω) ∂(dgp.P_ZcY.compProd K') =
        dgp.causalRisk g) ∧
    (∀ i : Fin dgp.K,
      AEStronglyMeasurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (dgp.psi zcy.1) zcy.2) dgp.P_ZcY →
      dgp.clientRisk i dgp.causalPredictor = dgp.B_c) ∧
    (AEStronglyMeasurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (dgp.psi zcy.1) zcy.2) dgp.P_ZcY →
      dgp.risk dgp.Q_circ dgp.causalPredictor = dgp.B_c) ∧
    (∀ (g : dgp.Zc → dgp.YHat),
      Integrable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (g zcy.1) zcy.2) dgp.P_ZcY →
      Integrable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (dgp.psi zcy.1) zcy.2) dgp.P_ZcY →
      (∀ᵐ zc ∂dgp.P_Zc, dgp.L.PointwiseAdmissible (dgp.K_Y zc) (g zc)) →
      dgp.causalRisk g - dgp.B_c = ∫ zc, dgp.L.div (dgp.psi zc) (g zc) ∂dgp.P_Zc ∧
        dgp.B_c ≤ dgp.causalRisk g) := by
  have hpart1 : ∀ (K' : Kernel (dgp.Zc × dgp.Y) dgp.Zs) [IsMarkovKernel K'] (g : dgp.Zc → dgp.YHat),
      AEStronglyMeasurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (g zcy.1) zcy.2) dgp.P_ZcY →
      ∫ ω, dgp.L.loss (g (dgp.projZc ω)) (dgp.projY ω) ∂(dgp.P_ZcY.compProd K') =
        dgp.causalRisk g := by
    intro K' _ g hg
    have hmap := dgp.compProd_fst_marginal K'
    have hg' : AEStronglyMeasurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (g zcy.1) zcy.2)
        ((dgp.P_ZcY.compProd K').map Prod.fst) := by
      rwa [hmap]
    have hint := integral_map (measurable_fst.aemeasurable) hg'
    rw [hmap] at hint
    exact hint.symm
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro i hψ
    unfold clientRisk risk
    simp_rw [dgp.causalPredictor_projX]
    exact hpart1 (dgp.K_Zs i) dgp.psi hψ
  · intro hψ
    unfold risk
    simp_rw [dgp.causalPredictor_projX]
    exact hpart1 dgp.K_Q_lift dgp.psi hψ
  · intro g hg_int hψ_int hadm
    have h_g_eq : dgp.causalRisk g = ∫ zc, ∫ y, dgp.L.loss (g zc) y ∂dgp.K_Y zc ∂dgp.P_Zc :=
      Measure.integral_compProd hg_int
    have h_ψ_eq : dgp.B_c = ∫ zc, ∫ y, dgp.L.loss (dgp.psi zc) y ∂dgp.K_Y zc ∂dgp.P_Zc :=
      Measure.integral_compProd hψ_int
    rw [h_g_eq, h_ψ_eq]
    have hg_zc : Integrable (fun zc : dgp.Zc => ∫ y, dgp.L.loss (g zc) y ∂dgp.K_Y zc) dgp.P_Zc :=
      hg_int.integral_compProd
    have hψ_zc : Integrable (fun zc : dgp.Zc => ∫ y, dgp.L.loss (dgp.psi zc) y ∂dgp.K_Y zc) dgp.P_Zc :=
      hψ_int.integral_compProd
    rw [← integral_sub hg_zc hψ_zc]
    have hae : (fun zc : dgp.Zc =>
        (∫ y, dgp.L.loss (g zc) y ∂dgp.K_Y zc) - ∫ y, dgp.L.loss (dgp.psi zc) y ∂dgp.K_Y zc) =ᵐ[dgp.P_Zc]
        fun zc => dgp.L.div (dgp.psi zc) (g zc) := by
      filter_upwards [hadm] with zc hzc
      exact dgp.L.pointwise_bregman (dgp.K_Y zc) (g zc) hzc
    have heq := integral_congr_ae hae
    have hsub : (∫ zc, ∫ y, dgp.L.loss (g zc) y ∂dgp.K_Y zc ∂dgp.P_Zc) -
        (∫ zc, ∫ y, dgp.L.loss (dgp.psi zc) y ∂dgp.K_Y zc ∂dgp.P_Zc) =
        ∫ zc, dgp.L.div (dgp.psi zc) (g zc) ∂dgp.P_Zc := by
      rw [← integral_sub hg_zc hψ_zc]
      exact heq
    refine ⟨heq, ?_⟩
    have hdiv_nonneg : 0 ≤ ∫ zc, dgp.L.div (dgp.psi zc) (g zc) ∂dgp.P_Zc :=
      integral_nonneg fun zc => dgp.L.div_nonneg _ _
    linarith [hsub, hdiv_nonneg]

lemma integrable_finset_sum_measure' {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} {μ : ι → Measure Ω} {f : Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add_measure
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_measure' {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} {μ : ι → Measure Ω} {f : Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ ω, f ω ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ ω, f ω ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure' fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma risk_P_bar_causalPredictor
    (hψ : AEStronglyMeasurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (dgp.psi zcy.1) zcy.2) dgp.P_ZcY)
    (hψ_int : ∀ i : Fin dgp.K,
      Integrable (fun ω => dgp.L.loss (dgp.causalPredictor (dgp.projX ω)) (dgp.projY ω))
        (dgp.P_client i)) :
    dgp.risk dgp.P_bar dgp.causalPredictor = dgp.B_c := by
  unfold risk P_bar
  rw [integral_smul_measure, integral_finset_sum_measure' (fun i _ => hψ_int i)]
  have hcl : ∀ i : Fin dgp.K,
      ∫ ω, dgp.L.loss (dgp.causalPredictor (dgp.projX ω)) (dgp.projY ω) ∂dgp.P_client i = dgp.B_c :=
    fun i => (dgp.lemma1_invariant_bayes).2.1 i hψ
  simp_rw [hcl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  have hKpos : (0 : ℝ) < dgp.K := Nat.cast_pos.mpr dgp.hK
  have hKne : (dgp.K : ℝ) ≠ 0 := ne_of_gt hKpos
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp [hKne]

end Lemma1

section Lemma2

variable (dgp : FedigDGP)

lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ENNReal} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Measure-level affine identity for `Q_circ` (avoiding `SignedMeasure` integrals). -/
lemma Q_circ_measure_affine :
    dgp.Q_circ + ∑ i : Fin dgp.K, ENNReal.ofReal (max (-dgp.lam_circ i) 0) • dgp.P_client i =
      ∑ i : Fin dgp.K, ENNReal.ofReal (max (dgp.lam_circ i) 0) • dgp.P_client i := by
  ext s hs
  simp only [add_apply]
  have hsum_apply : ∀ (m : Fin dgp.K → Measure ((dgp.Zc × dgp.Y) × dgp.Zs)),
      (∑ i : Fin dgp.K, m i) s = ∑ i : Fin dgp.K, m i s := fun m => by
    simp
  simp_rw [hsum_apply, smul_apply, smul_eq_mul]
  unfold Q_circ P_client
  rw [Measure.compProd_apply hs]
  simp_rw [Measure.compProd_apply hs]
  have h_pos_sum : ∑ i : Fin dgp.K,
      ENNReal.ofReal (max (dgp.lam_circ i) 0) * ∫⁻ zcy, dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s) ∂dgp.P_ZcY =
      ∫⁻ zcy, ∑ i : Fin dgp.K,
        ENNReal.ofReal (max (dgp.lam_circ i) 0) * dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s) ∂dgp.P_ZcY := by
    have hmul : ∀ i : Fin dgp.K,
        ENNReal.ofReal (max (dgp.lam_circ i) 0) * ∫⁻ zcy, dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s) ∂dgp.P_ZcY =
        ∫⁻ zcy, ENNReal.ofReal (max (dgp.lam_circ i) 0) * dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s) ∂dgp.P_ZcY :=
      fun i => (lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)).symm
    simp_rw [hmul]
    rw [← lintegral_finset_sum' fun i _ => (Kernel.measurable_kernel_prodMk_left hs).const_mul _]
  have h_neg_sum : ∑ i : Fin dgp.K,
      ENNReal.ofReal (max (-dgp.lam_circ i) 0) * ∫⁻ zcy, dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s) ∂dgp.P_ZcY =
      ∫⁻ zcy, ∑ i : Fin dgp.K,
        ENNReal.ofReal (max (-dgp.lam_circ i) 0) * dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s) ∂dgp.P_ZcY := by
    have hmul : ∀ i : Fin dgp.K,
        ENNReal.ofReal (max (-dgp.lam_circ i) 0) * ∫⁻ zcy, dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s) ∂dgp.P_ZcY =
        ∫⁻ zcy, ENNReal.ofReal (max (-dgp.lam_circ i) 0) * dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s) ∂dgp.P_ZcY :=
      fun i => (lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)).symm
    simp_rw [hmul]
    rw [← lintegral_finset_sum' fun i _ => (Kernel.measurable_kernel_prodMk_left hs).const_mul _]
  rw [h_pos_sum, h_neg_sum]
  have hsum_meas : Measurable (fun zcy : dgp.Zc × dgp.Y =>
      ∑ i : Fin dgp.K, ENNReal.ofReal (max (-dgp.lam_circ i) 0) * dgp.K_Zs i zcy (Prod.mk zcy ⁻¹' s)) :=
    Finset.measurable_sum _ fun i _ => (Kernel.measurable_kernel_prodMk_left hs).const_mul _
  rw [← lintegral_add_right _ hsum_meas]
  refine lintegral_congr fun zcy => ?_
  have hpre : MeasurableSet (Prod.mk zcy ⁻¹' s) := hs.preimage measurable_prodMk_left
  have hKQ : dgp.K_Q_lift zcy (Prod.mk zcy ⁻¹' s) = dgp.K_Q zcy.1 (Prod.mk zcy ⁻¹' s) := rfl
  rw [hKQ]
  exact dgp.hK_Q_affine zcy (Prod.mk zcy ⁻¹' s) hpre

/-- **Lemma 2 Part 1 (`lemma:decorrelated_client`):**
For any predictor `h` whose loss is integrable under `Q_circ` and every client `P_client i`,
`risk Q_circ h = ∑ i, lam_circ i * clientRisk i h`. -/
theorem risk_Q_circ_eq_affine (h : dgp.X → dgp.YHat)
    (hQ_int : Integrable (fun ω => dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω)) dgp.Q_circ)
    (hP_int : ∀ i : Fin dgp.K,
      Integrable (fun ω => dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω)) (dgp.P_client i)) :
    dgp.risk dgp.Q_circ h = ∑ i : Fin dgp.K, dgp.lam_circ i * dgp.clientRisk i h := by
  let f : (dgp.Zc × dgp.Y) × dgp.Zs → ℝ := fun ω => dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω)
  have h_pos_int : ∀ i ∈ Finset.univ,
      Integrable f (ENNReal.ofReal (max (dgp.lam_circ i) 0) • dgp.P_client i) :=
    fun i _ => (hP_int i).smul_measure ENNReal.ofReal_ne_top
  have h_neg_int : ∀ i ∈ Finset.univ,
      Integrable f (ENNReal.ofReal (max (-dgp.lam_circ i) 0) • dgp.P_client i) :=
    fun i _ => (hP_int i).smul_measure ENNReal.ofReal_ne_top
  have h_neg_sum_int : Integrable f
      (∑ i : Fin dgp.K, ENNReal.ofReal (max (-dgp.lam_circ i) 0) • dgp.P_client i) :=
    integrable_finset_sum_measure' h_neg_int
  have h_eq := congrArg (fun m => ∫ ω, f ω ∂m) dgp.Q_circ_measure_affine
  rw [integral_add_measure hQ_int h_neg_sum_int,
    integral_finset_sum_measure' h_neg_int,
    integral_finset_sum_measure' h_pos_int] at h_eq
  have hsplit : ∀ i : Fin dgp.K,
      max (dgp.lam_circ i) 0 - max (-dgp.lam_circ i) 0 = dgp.lam_circ i := fun i => by
    rcases le_total (dgp.lam_circ i) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  unfold risk clientRisk
  have h1 : ∑ i : Fin dgp.K,
      ∫ ω, f ω ∂(ENNReal.ofReal (max (-dgp.lam_circ i) 0) • dgp.P_client i) =
      ∑ i : Fin dgp.K, max (-dgp.lam_circ i) 0 * ∫ ω, f ω ∂dgp.P_client i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
  have h2 : ∑ i : Fin dgp.K,
      ∫ ω, f ω ∂(ENNReal.ofReal (max (dgp.lam_circ i) 0) • dgp.P_client i) =
      ∑ i : Fin dgp.K, max (dgp.lam_circ i) 0 * ∫ ω, f ω ∂dgp.P_client i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
  rw [h1, h2] at h_eq
  calc ∫ ω, f ω ∂dgp.Q_circ
      = (∑ i : Fin dgp.K, max (dgp.lam_circ i) 0 * ∫ ω, f ω ∂dgp.P_client i) -
          ∑ i : Fin dgp.K, max (-dgp.lam_circ i) 0 * ∫ ω, f ω ∂dgp.P_client i := by linarith
    _ = ∑ i : Fin dgp.K,
          (max (dgp.lam_circ i) 0 - max (-dgp.lam_circ i) 0) * ∫ ω, f ω ∂dgp.P_client i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin dgp.K, dgp.lam_circ i * ∫ ω, f ω ∂dgp.P_client i := by
          simp_rw [hsplit]

/-- **Lemma 2 Part 2 (`lemma:decorrelated_client`):**
Under `Q_circ`, the Bayes predictor is `ψ(Z_c)`, and the excess risk equals the expected
Bregman divergence `∫ L.div (ψ(Z_c)) (h(X)) ∂Q_circ ≥ 0`. -/
theorem risk_Q_circ_excess (h : dgp.X → dgp.YHat)
    (hh_meas : Measurable h) (hψ_meas : Measurable dgp.psi)
    (hQ_int : Integrable (fun ω => dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω)) dgp.Q_circ)
    (hψ_int : Integrable (fun ω => dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω)) dgp.Q_circ)
    (hadm : ∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ zs ∂(dgp.K_Q zc),
      dgp.L.PointwiseAdmissible (dgp.K_Y zc) (h (dgp.mix.toFun (zc, zs)))) :
    dgp.risk dgp.Q_circ h - dgp.B_c =
      ∫ ω, dgp.L.div (dgp.psi (dgp.projZc ω)) (h (dgp.projX ω)) ∂dgp.Q_circ ∧
      0 ≤ dgp.risk dgp.Q_circ h - dgp.B_c := by
  have hF_meas : Measurable (fun p : (dgp.Zc × dgp.Y) × dgp.Zs =>
      dgp.L.loss (h (dgp.mix.toFun (p.1.1, p.2))) p.1.2) :=
    dgp.L.loss_measurable.comp
      ((hh_meas.comp (dgp.mix.measurable_to.comp (dgp.measurable_projZc.prodMk dgp.measurable_projZs))).prodMk
        dgp.measurable_projY)
  have hQ_comp : dgp.risk dgp.Q_circ h =
      ∫ zcy, ∫ zs, dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2 ∂(dgp.K_Q zcy.1) ∂dgp.P_ZcY := by
    unfold risk Q_circ
    rw [Measure.integral_compProd hQ_int]
    rfl
  have hψ_comp : dgp.B_c =
      ∫ zcy, ∫ _zs, dgp.L.loss (dgp.psi zcy.1) zcy.2 ∂(dgp.K_Q zcy.1) ∂dgp.P_ZcY := by
    have h1 := (dgp.lemma1_invariant_bayes).2.2.1 (by
      have hm : Measurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (dgp.psi zcy.1) zcy.2) :=
        dgp.L.loss_measurable.comp ((hψ_meas.comp measurable_fst).prodMk measurable_snd)
      exact hm.aestronglyMeasurable)
    rw [← h1]
    unfold risk Q_circ
    simp_rw [dgp.causalPredictor_projX]
    rw [Measure.integral_compProd hψ_int]
    rfl
  have hQ_zcy_int : Integrable (fun zcy : dgp.Zc × dgp.Y =>
      ∫ zs, dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2 ∂(dgp.K_Q zcy.1)) dgp.P_ZcY :=
    hQ_int.integral_compProd
  have hψ_zcy_int : Integrable (fun zcy : dgp.Zc × dgp.Y =>
      ∫ _zs, dgp.L.loss (dgp.psi zcy.1) zcy.2 ∂(dgp.K_Q zcy.1)) dgp.P_ZcY :=
    hψ_int.integral_compProd
  -- Show for P_Zc-a.e. zc, the function (y, zs) ↦ L(h(f(zc, zs)), y) is (K_Y zc × K_Q zc)-integrable
  have hQ_ae_prod : ∀ᵐ zc ∂dgp.P_Zc,
      Integrable (Function.uncurry fun y zs => dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y)
        ((dgp.K_Y zc).prod (dgp.K_Q zc)) := by
    have h_comp := (Measure.integrable_compProd_iff hQ_int.aestronglyMeasurable).mp hQ_int
    have h_ae_zcy : ∀ᵐ zcy ∂dgp.P_ZcY,
        Integrable (fun zs => dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2) (dgp.K_Q zcy.1) :=
      h_comp.1
    have h_norm_int : Integrable (fun zcy : dgp.Zc × dgp.Y =>
        ∫ zs, ‖dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2‖ ∂(dgp.K_Q zcy.1))
        (dgp.P_Zc.compProd dgp.K_Y) := h_comp.2
    have h_ae_zc_norm : ∀ᵐ zc ∂dgp.P_Zc,
        Integrable (fun y : dgp.Y =>
          ∫ zs, ‖dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y‖ ∂(dgp.K_Q zc)) (dgp.K_Y zc) :=
      ((Measure.integrable_compProd_iff h_norm_int.aestronglyMeasurable).mp h_norm_int).1
    have h_meas_int : MeasurableSet
        {zcy : dgp.Zc × dgp.Y |
          Integrable (fun zs => dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2) (dgp.K_Q zcy.1)} := by
      have h_eq : {zcy : dgp.Zc × dgp.Y |
          Integrable (fun zs => dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2) (dgp.K_Q zcy.1)} =
          {zcy : dgp.Zc × dgp.Y |
            (∫⁻ zs, ‖dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2‖ₑ ∂(dgp.K_Q zcy.1)) < ⊤} := by
        ext zcy
        simp only [Set.mem_ofPred_eq]
        have hm_zs : Measurable (fun zs => dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2) :=
          hF_meas.comp (measurable_const.prodMk measurable_id)
        exact ⟨fun hi => hi.hasFiniteIntegral, fun hfin => ⟨hm_zs.aestronglyMeasurable, hfin⟩⟩
      rw [h_eq]
      have h_lint_meas : Measurable (fun zcy : dgp.Zc × dgp.Y =>
          ∫⁻ zs, ‖dgp.L.loss (h (dgp.mix.toFun (zcy.1, zs))) zcy.2‖ₑ ∂(dgp.K_Q zcy.1)) := by
        have h1 : Measurable (fun p : (dgp.Zc × dgp.Y) × dgp.Zs =>
            (‖dgp.L.loss (h (dgp.mix.toFun (p.1.1, p.2))) p.1.2‖ₑ : ENNReal)) :=
          hF_meas.eNorm
        exact Measurable.lintegral_kernel_prod_right' (κ := dgp.K_Q_lift) h1
      exact h_lint_meas measurableSet_Iio
    have h_ae_zc_y : ∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ y ∂(dgp.K_Y zc),
        Integrable (fun zs => dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y) (dgp.K_Q zc) :=
      (Measure.ae_compProd_iff h_meas_int).mp h_ae_zcy
    filter_upwards [h_ae_zc_y, h_ae_zc_norm] with zc hy_int hnorm
    rw [integrable_prod_iff]
    · exact ⟨hy_int, hnorm⟩
    · have hm : Measurable (Function.uncurry fun y zs =>
          dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y) := by
        have hcomp : (Function.uncurry fun y zs => dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y) =
            (fun p : dgp.Y × dgp.Zs => dgp.L.loss (h (dgp.mix.toFun (zc, p.2))) p.1) := rfl
        rw [hcomp]
        exact dgp.L.loss_measurable.comp
          ((hh_meas.comp (dgp.mix.measurable_to.comp (measurable_const.prodMk measurable_snd))).prodMk
            measurable_fst)
      exact hm.aestronglyMeasurable
  -- Same for psi(zc)
  have hψ_ae_prod : ∀ᵐ zc ∂dgp.P_Zc,
      Integrable (Function.uncurry fun y (_zs : dgp.Zs) => dgp.L.loss (dgp.psi zc) y)
        ((dgp.K_Y zc).prod (dgp.K_Q zc)) := by
    have h_comp := (Measure.integrable_compProd_iff hψ_int.aestronglyMeasurable).mp hψ_int
    have h_ae_zc_y : ∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ y ∂(dgp.K_Y zc),
        Integrable (fun _zs : dgp.Zs => dgp.L.loss (dgp.psi zc) y) (dgp.K_Q zc) := by
      refine Filter.Eventually.of_forall fun zc => Filter.Eventually.of_forall fun y => ?_
      exact integrable_const _
    have h_norm_int : Integrable (fun zcy : dgp.Zc × dgp.Y =>
        ∫ _zs : dgp.Zs, ‖dgp.L.loss (dgp.psi zcy.1) zcy.2‖ ∂(dgp.K_Q zcy.1))
        (dgp.P_Zc.compProd dgp.K_Y) := h_comp.2
    have h_ae_zc_norm : ∀ᵐ zc ∂dgp.P_Zc,
        Integrable (fun y : dgp.Y =>
          ∫ _zs : dgp.Zs, ‖dgp.L.loss (dgp.psi zc) y‖ ∂(dgp.K_Q zc)) (dgp.K_Y zc) :=
      ((Measure.integrable_compProd_iff h_norm_int.aestronglyMeasurable).mp h_norm_int).1
    filter_upwards [h_ae_zc_y, h_ae_zc_norm] with zc hy_int hnorm
    rw [integrable_prod_iff]
    · exact ⟨hy_int, hnorm⟩
    · exact (dgp.L.loss_measurable.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable
  -- Swap integrals on (K_Y zc).prod (K_Q zc) for P_Zc-a.e. zc
  have hQ_zc_int : Integrable (fun zc : dgp.Zc =>
      ∫ y, ∫ zs, dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y ∂(dgp.K_Q zc) ∂(dgp.K_Y zc)) dgp.P_Zc :=
    hQ_zcy_int.integral_compProd
  have hψ_zc_int : Integrable (fun zc : dgp.Zc =>
      ∫ y, ∫ _zs, dgp.L.loss (dgp.psi zc) y ∂(dgp.K_Q zc) ∂(dgp.K_Y zc)) dgp.P_Zc :=
    hψ_zcy_int.integral_compProd
  have h_diff_ae : (fun zc : dgp.Zc =>
      (∫ y, ∫ zs, dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y ∂(dgp.K_Q zc) ∂(dgp.K_Y zc)) -
      (∫ y, ∫ _zs, dgp.L.loss (dgp.psi zc) y ∂(dgp.K_Q zc) ∂(dgp.K_Y zc))) =ᵐ[dgp.P_Zc]
      fun zc => ∫ zs, dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs))) ∂(dgp.K_Q zc) := by
    filter_upwards [hQ_ae_prod, hψ_ae_prod, hadm] with zc hQp hψp hadm_zc
    rw [integral_integral_swap hQp, integral_integral_swap hψp]
    have h_int_zs_Q : Integrable (fun zs => ∫ y, dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y ∂(dgp.K_Y zc))
        (dgp.K_Q zc) := Integrable.integral_prod_right hQp
    have h_int_zs_ψ : Integrable (fun _zs : dgp.Zs => ∫ y, dgp.L.loss (dgp.psi zc) y ∂(dgp.K_Y zc))
        (dgp.K_Q zc) := Integrable.integral_prod_right hψp
    rw [← integral_sub h_int_zs_Q h_int_zs_ψ]
    refine integral_congr_ae ?_
    filter_upwards [hadm_zc] with zs hzs
    exact dgp.L.pointwise_bregman (dgp.K_Y zc) (h (dgp.mix.toFun (zc, zs))) hzs
  have h_eq_div : dgp.risk dgp.Q_circ h - dgp.B_c =
      ∫ zc, ∫ zs, dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs))) ∂(dgp.K_Q zc) ∂dgp.P_Zc := by
    rw [hQ_comp, hψ_comp]
    unfold P_ZcY
    rw [Measure.integral_compProd hQ_zcy_int, Measure.integral_compProd hψ_zcy_int,
      ← integral_sub hQ_zc_int hψ_zc_int]
    exact integral_congr_ae h_diff_ae
  -- Express ∫ ω, L.div (psi (projZc ω)) (h (projX ω)) ∂Q_circ as the same iterated integral
  have h_div_meas : Measurable (fun ω : (dgp.Zc × dgp.Y) × dgp.Zs =>
      dgp.L.div (dgp.psi (dgp.projZc ω)) (h (dgp.projX ω))) :=
    dgp.L.div_measurable.comp ((hψ_meas.comp dgp.measurable_projZc).prodMk (hh_meas.comp dgp.measurable_projX))
  have h_div_int_Q : Integrable (fun ω => dgp.L.div (dgp.psi (dgp.projZc ω)) (h (dgp.projX ω)))
      dgp.Q_circ := by
    -- Integrable because L.div ≥ 0 and we can bound / relate it, OR use integrable_compProd_iff:
    -- Wait: let's check integrability via hQ_zc_int - hψ_zc_int!
    -- Even better: for Q_circ, `(zcy, zs) ↦ L.div (psi zcy.1) (h (mix (zcy.1, zs)))` does not depend on y,
    -- and ∫ zs, L.div ... ∂K_Q zc = (∫ y, ∫ zs, L(h,y) ∂K_Q zc ∂K_Y zc) - (∫ y, ∫ _zs, L(ψ,y) ∂K_Q zc ∂K_Y zc) a.e.!
    rw [show dgp.Q_circ = dgp.P_ZcY.compProd dgp.K_Q_lift from rfl]
    rw [Measure.integrable_compProd_iff h_div_meas.aestronglyMeasurable]
    have h_ae_zcy_div : ∀ᵐ zcy ∂dgp.P_ZcY,
        Integrable (fun zs => dgp.L.div (dgp.psi zcy.1) (h (dgp.mix.toFun (zcy.1, zs)))) (dgp.K_Q zcy.1) := by
      have h_meas_div : MeasurableSet {zc : dgp.Zc |
          Integrable (fun zs => dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs)))) (dgp.K_Q zc)} := by
        have h_eq : {zc : dgp.Zc |
            Integrable (fun zs => dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs)))) (dgp.K_Q zc)} =
            {zc : dgp.Zc |
              (∫⁻ zs, ‖dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs)))‖ₑ ∂(dgp.K_Q zc)) < ⊤} := by
          ext zc
          simp only [Set.mem_ofPred_eq]
          have hm : Measurable (fun zs => dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs)))) :=
            dgp.L.div_measurable.comp
              (measurable_const.prodMk (hh_meas.comp (dgp.mix.measurable_to.comp (measurable_const.prodMk measurable_id))))
          exact ⟨fun hi => hi.hasFiniteIntegral, fun hfin => ⟨hm.aestronglyMeasurable, hfin⟩⟩
        rw [h_eq]
        have h_lint : Measurable (fun zc : dgp.Zc =>
            ∫⁻ zs, ‖dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs)))‖ₑ ∂(dgp.K_Q zc)) :=
          Measurable.lintegral_kernel_prod_right'
            (dgp.L.div_measurable.comp
              ((hψ_meas.comp measurable_fst).prodMk (hh_meas.comp dgp.mix.measurable_to))).eNorm
        exact h_lint measurableSet_Iio
      have h_ae_zc_div : ∀ᵐ zc ∂dgp.P_Zc,
          Integrable (fun zs => dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs)))) (dgp.K_Q zc) := by
        filter_upwards [hQ_ae_prod, hψ_ae_prod, hadm] with zc hQp hψp hadm_zc
        have h_sub := (Integrable.integral_prod_right hQp).sub (Integrable.integral_prod_right hψp)
        refine h_sub.congr ?_
        filter_upwards [hadm_zc] with zs hzs
        exact dgp.L.pointwise_bregman (dgp.K_Y zc) (h (dgp.mix.toFun (zc, zs))) hzs
      exact (Measure.ae_compProd_iff (h_meas_div.preimage measurable_fst)).mpr (by
        filter_upwards [h_ae_zc_div] with zc hzc
        exact Filter.Eventually.of_forall fun _ => hzc)
    refine ⟨h_ae_zcy_div, ?_⟩
    have h_norm_eq : (fun zcy : dgp.Zc × dgp.Y =>
        ∫ zs, ‖dgp.L.div (dgp.psi zcy.1) (h (dgp.mix.toFun (zcy.1, zs)))‖ ∂(dgp.K_Q zcy.1)) =
        fun zcy => ∫ zs, dgp.L.div (dgp.psi zcy.1) (h (dgp.mix.toFun (zcy.1, zs))) ∂(dgp.K_Q zcy.1) := by
      ext zcy
      refine integral_congr_ae (Filter.Eventually.of_forall fun zs =>
        Real.norm_of_nonneg (dgp.L.div_nonneg _ _))
    change Integrable (fun zcy : dgp.Zc × dgp.Y =>
        ∫ zs, ‖dgp.L.div (dgp.psi zcy.1) (h (dgp.mix.toFun (zcy.1, zs)))‖ ∂(dgp.K_Q zcy.1))
      dgp.P_ZcY
    rw [h_norm_eq]
    change Integrable (fun zcy : dgp.Zc × dgp.Y =>
        ∫ zs, dgp.L.div (dgp.psi zcy.1) (h (dgp.mix.toFun (zcy.1, zs))) ∂(dgp.K_Q zcy.1))
      (dgp.P_Zc.compProd dgp.K_Y)
    have h_sm_fn : StronglyMeasurable (fun zcy : dgp.Zc × dgp.Y =>
        ∫ zs, dgp.L.div (dgp.psi zcy.1) (h (dgp.mix.toFun (zcy.1, zs))) ∂(dgp.K_Q zcy.1)) := by
      have h1 : Measurable (fun ω : (dgp.Zc × dgp.Y) × dgp.Zs =>
          dgp.L.div (dgp.psi ω.1.1) (h (dgp.mix.toFun (ω.1.1, ω.2)))) := h_div_meas
      exact StronglyMeasurable.integral_kernel_prod_right' (κ := dgp.K_Q_lift) h1.stronglyMeasurable
    rw [Measure.integrable_compProd_iff h_sm_fn.aestronglyMeasurable]
    have h_ae_zc_const : ∀ᵐ zc ∂dgp.P_Zc,
        Integrable (fun _y : dgp.Y =>
          ∫ zs, dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs))) ∂(dgp.K_Q zc)) (dgp.K_Y zc) :=
      Filter.Eventually.of_forall fun _ => integrable_const _
    refine ⟨h_ae_zc_const, ?_⟩
    have h_norm_zc : (fun zc : dgp.Zc =>
        ∫ _y : dgp.Y, ‖∫ zs, dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs))) ∂(dgp.K_Q zc)‖ ∂(dgp.K_Y zc)) =ᵐ[dgp.P_Zc]
        fun zc => ‖(∫ y, ∫ zs, dgp.L.loss (h (dgp.mix.toFun (zc, zs))) y ∂(dgp.K_Q zc) ∂(dgp.K_Y zc)) -
          (∫ y, ∫ _zs, dgp.L.loss (dgp.psi zc) y ∂(dgp.K_Q zc) ∂(dgp.K_Y zc))‖ := by
      filter_upwards [h_diff_ae] with zc hzc
      rw [integral_const, smul_eq_mul]
      simp [← hzc]
    exact (hQ_zc_int.sub hψ_zc_int).norm.congr h_norm_zc.symm
  have h_div_iter : ∫ ω, dgp.L.div (dgp.psi (dgp.projZc ω)) (h (dgp.projX ω)) ∂dgp.Q_circ =
      ∫ zc, ∫ zs, dgp.L.div (dgp.psi zc) (h (dgp.mix.toFun (zc, zs))) ∂(dgp.K_Q zc) ∂dgp.P_Zc := by
    unfold Q_circ
    rw [Measure.integral_compProd h_div_int_Q]
    have h_int_zcy : Integrable (fun zcy : dgp.Zc × dgp.Y =>
        ∫ zs, dgp.L.div (dgp.psi zcy.1) (h (dgp.mix.toFun (zcy.1, zs))) ∂(dgp.K_Q zcy.1)) dgp.P_ZcY :=
      h_div_int_Q.integral_compProd
    change (∫ zcy : dgp.Zc × dgp.Y,
        ∫ zs, dgp.L.div (dgp.psi zcy.1) (h (dgp.mix.toFun (zcy.1, zs))) ∂(dgp.K_Q zcy.1) ∂(dgp.P_Zc.compProd dgp.K_Y)) = _
    rw [Measure.integral_compProd h_int_zcy]
    refine integral_congr_ae (Filter.Eventually.of_forall fun zc => ?_)
    dsimp only
    rw [integral_const, smul_eq_mul]
    simp
  refine ⟨h_eq_div.trans h_div_iter.symm, ?_⟩
  rw [h_eq_div.trans h_div_iter.symm]
  exact integral_nonneg fun ω => dgp.L.div_nonneg _ _

/-- Under `Q_circ`, `condExpPred mX Q_circ projY` agrees `Q_circ`-a.e. with `ψ(Z_c)`. -/
theorem condExpPred_Q_circ_ae_eq
    (hψ_meas : Measurable dgp.psi)
    (hψ_adm : dgp.L.Admissible dgp.Q_circ dgp.projY (fun ω => dgp.psi (dgp.projZc ω)))
    (h_Q_adm : dgp.L.Admissible dgp.Q_circ dgp.projY (dgp.L.condExpPred dgp.mX dgp.Q_circ dgp.projY))
    (h_Q_fn : ∃ h : dgp.X → dgp.YHat, Measurable h ∧
      (∀ ω, dgp.L.condExpPred dgp.mX dgp.Q_circ dgp.projY ω = h (dgp.projX ω)) ∧
      (∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ zs ∂(dgp.K_Q zc),
        dgp.L.PointwiseAdmissible (dgp.K_Y zc) (h (dgp.mix.toFun (zc, zs))))) :
    dgp.L.condExpPred dgp.mX dgp.Q_circ dgp.projY =ᵐ[dgp.Q_circ] fun ω => dgp.psi (dgp.projZc ω) := by
  rcases h_Q_fn with ⟨h, hh_meas, hh_eq, hadm⟩
  have hψ_mX : Measurable[dgp.mX] (fun ω => dgp.psi (dgp.projZc ω)) :=
    (hψ_meas.comp (measurable_iff_comap_le.mpr le_rfl)).mono dgp.mZc_le_mX le_rfl
  have h_breg := @BregmanLoss.bregman_decomp _ _ _ _ dgp.L
    ((dgp.Zc × dgp.Y) × dgp.Zs) dgp.mX inferInstance dgp.mX_le_ambient dgp.Q_circ inferInstance
    dgp.projY (fun ω => dgp.psi (dgp.projZc ω)) hψ_mX hψ_adm h_Q_adm
  have h_div_nonneg : 0 ≤ ∫ ω, dgp.L.div (dgp.L.condExpPred dgp.mX dgp.Q_circ dgp.projY ω)
      (dgp.psi (dgp.projZc ω)) ∂dgp.Q_circ :=
    integral_nonneg fun ω => dgp.L.div_nonneg _ _
  have hQ_int : Integrable (fun ω => dgp.L.loss (h (dgp.projX ω)) (dgp.projY ω)) dgp.Q_circ := by
    simpa [hh_eq] using dgp.L.loss_integrable dgp.Q_circ dgp.projY
      (dgp.L.condExpPred dgp.mX dgp.Q_circ dgp.projY) h_Q_adm
  have hψ_int : Integrable (fun ω => dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω)) dgp.Q_circ :=
    dgp.L.loss_integrable dgp.Q_circ dgp.projY (fun ω => dgp.psi (dgp.projZc ω)) hψ_adm
  have hex := dgp.risk_Q_circ_excess h hh_meas hψ_meas hQ_int hψ_int hadm
  have hBc_eq : dgp.B_c = ∫ ω, dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω) ∂dgp.Q_circ := by
    have h1 := (dgp.lemma1_invariant_bayes).2.2.1 (by
      have hm : Measurable (fun zcy : dgp.Zc × dgp.Y => dgp.L.loss (dgp.psi zcy.1) zcy.2) :=
        dgp.L.loss_measurable.comp ((hψ_meas.comp measurable_fst).prodMk measurable_snd)
      exact hm.aestronglyMeasurable)
    rw [← h1]
    unfold risk
    simp_rw [dgp.causalPredictor_projX]
  have h_risk_eq : dgp.risk dgp.Q_circ h =
      ∫ ω, dgp.L.loss (dgp.L.condExpPred dgp.mX dgp.Q_circ dgp.projY ω) (dgp.projY ω) ∂dgp.Q_circ := by
    unfold risk
    simp_rw [hh_eq]
  have h_div_zero : ∫ ω, dgp.L.div (dgp.psi (dgp.projZc ω)) (h (dgp.projX ω)) ∂dgp.Q_circ = 0 := by
    linarith
  have h_div_int : Integrable (fun ω => dgp.L.div (dgp.psi (dgp.projZc ω)) (h (dgp.projX ω)))
      dgp.Q_circ := by
    simpa [hh_eq] using dgp.L.div_integrable dgp.Q_circ dgp.projY
      (fun ω => dgp.psi (dgp.projZc ω)) (dgp.L.condExpPred dgp.mX dgp.Q_circ dgp.projY)
      hψ_adm h_Q_adm
  have hae_zero : (fun ω => dgp.L.div (dgp.psi (dgp.projZc ω)) (h (dgp.projX ω))) =ᵐ[dgp.Q_circ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => dgp.L.div_nonneg _ _) h_div_int).mp h_div_zero
  filter_upwards [hae_zero] with ω hω
  rw [hh_eq ω]
  exact ((dgp.L.div_eq_zero_iff _ _).mp hω).symm

end Lemma2

section Lemma3

variable (dgp : FedigDGP)

/-- **Lemma 3 (`lemma:abs_cont`: Null Sets of the Decorrelated Client).**
If `P' = P_ZcY.compProd K'` satisfies `K' zcy ≪ K_Q zcy.1` for `P_ZcY`-a.e. `zcy`, then
every measurable latent set `N ⊆ Z_c × Z_s` with `Q_circ`-measure zero also has `P'`-measure zero. -/
theorem null_set_transfer (K' : Kernel (dgp.Zc × dgp.Y) dgp.Zs) [IsMarkovKernel K']
    (hac : ∀ᵐ zcy ∂dgp.P_ZcY, K' zcy ≪ dgp.K_Q zcy.1)
    {N : Set (dgp.Zc × dgp.Zs)} (hN : MeasurableSet N)
    (hQ0 : dgp.Q_circ {ω | (ω.1.1, ω.2) ∈ N} = 0) :
    (dgp.P_ZcY.compProd K') {ω | (ω.1.1, ω.2) ∈ N} = 0 := by
  let S : Set ((dgp.Zc × dgp.Y) × dgp.Zs) := {ω | (ω.1.1, ω.2) ∈ N}
  have hS : MeasurableSet S := hN.preimage (dgp.measurable_projZc.prodMk dgp.measurable_projZs)
  change (dgp.P_ZcY.compProd K') S = 0
  change dgp.Q_circ S = 0 at hQ0
  unfold Q_circ at hQ0
  rw [Measure.compProd_apply hS] at hQ0
  rw [Measure.compProd_apply hS]
  have h_ae_Q0 : ∀ᵐ zcy ∂dgp.P_ZcY, dgp.K_Q zcy.1 (Prod.mk zcy ⁻¹' S) = 0 := by
    have h_meas : Measurable (fun zcy : dgp.Zc × dgp.Y => dgp.K_Q_lift zcy (Prod.mk zcy ⁻¹' S)) :=
      Kernel.measurable_kernel_prodMk_left hS
    exact (lintegral_eq_zero_iff h_meas).mp hQ0
  have h_ae_K0 : ∀ᵐ zcy ∂dgp.P_ZcY, K' zcy (Prod.mk zcy ⁻¹' S) = 0 := by
    filter_upwards [h_ae_Q0, hac] with zcy hQ_zcy h_ac
    exact h_ac hQ_zcy
  exact lintegral_eq_zero_of_ae_eq_zero h_ae_K0

/-- Corollary of Lemma 3 for every training client `P_client i`. -/
theorem null_set_transfer_client (i : Fin dgp.K)
    {N : Set (dgp.Zc × dgp.Zs)} (hN : MeasurableSet N)
    (hQ0 : dgp.Q_circ {ω | (ω.1.1, ω.2) ∈ N} = 0) :
    dgp.P_client i {ω | (ω.1.1, ω.2) ∈ N} = 0 :=
  dgp.null_set_transfer (dgp.K_Zs i) (dgp.hK_Zs_ac i) hN hQ0

/-- Corollary of Lemma 3 for the pooled client distribution `P_bar`. -/
theorem null_set_transfer_P_bar
    {N : Set (dgp.Zc × dgp.Zs)} (hN : MeasurableSet N)
    (hQ0 : dgp.Q_circ {ω | (ω.1.1, ω.2) ∈ N} = 0) :
    dgp.P_bar {ω | (ω.1.1, ω.2) ∈ N} = 0 := by
  unfold P_bar
  rw [smul_apply, smul_eq_mul]
  have hcl : ∀ i : Fin dgp.K, dgp.P_client i {ω | (ω.1.1, ω.2) ∈ N} = 0 := fun i =>
    dgp.null_set_transfer_client i hN hQ0
  simp [hcl]

end Lemma3

end FedigDGP

end FedigLean.Causal
