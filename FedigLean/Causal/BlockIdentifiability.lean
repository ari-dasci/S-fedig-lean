module

public import FedigLean.Causal.Factorization

/-!
# Block-Identifiability and Corollary 1 (`cor:block_identification`)

This file formalizes Section 4.2 (Assumption 2, DGP-4', Definition 1, and Corollary 1) and
Appendix D of the FedIG paper:
- `measureSupport`: topological support of a measure, closedness, density of full-measure sets,
  and `ae_mem_measureSupport` in second-countable spaces.
- `FedigDGP.BlockIdentifiable`: Definition 1 (`df:block_identifiability`).
- `FedigDGP.cor1_part1_rep_eq`, `cor1_part1_same_law`, `cor1_part1_condIndep`,
  `cor1_part1_bayes_readout`, `cor1_part1_condExp_readout`: Corollary 1 Part 1
  (spurious-free representation).
- `FedigDGP.cor1_part2_complete`: Corollary 1 Part 2 (complete representation).
- `FedigDGP.cor1_part3_block_identification`: Corollary 1 Part 3 (block identification).
- `FedigDGP.cor1_block_identification` and `FedigDGP.thm6_cor1_end_to_end`: combined and
  end-to-end statements chaining Theorem 6 into Corollary 1.
- `r2Witness`: concrete `FedigDGP` instance with `squaredErrorLoss` (non-vacuity witness for R2).
-/

@[expose] public section

namespace FedigLean.Causal

open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

section MeasureSupport

/-- Topological support of a measure `μ`: points whose every open neighborhood has positive measure. -/
def measureSupport {α : Type*} [TopologicalSpace α] [MeasurableSpace α] (μ : Measure α) : Set α :=
  {x | ∀ U : Set α, IsOpen U → x ∈ U → 0 < μ U}

lemma isClosed_measureSupport {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) : IsClosed (measureSupport μ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, measureSupport, Set.mem_ofPred_eq, not_forall, not_lt,
    nonpos_iff_eq_zero] at hx
  rcases hx with ⟨U, hU_open, hxU, hU0⟩
  refine mem_nhds_iff.mpr ⟨U, ?_, hU_open, hxU⟩
  intro y hyU hy_supp
  exact (hy_supp U hU_open hyU).ne' hU0

lemma measureSupport_subset_closure_of_ae {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {A : Set α} (hA : ∀ᵐ x ∂μ, x ∈ A) :
    measureSupport μ ⊆ closure A := by
  intro x hx
  rw [mem_closure_iff]
  intro U hU_open hxU
  by_contra h_empty
  have hU_sub : U ⊆ Aᶜ := fun y hyU hyA => h_empty ⟨y, hyU, hyA⟩
  have hμA : μ Aᶜ = 0 := ae_iff.mp hA
  have hμU : μ U = 0 := measure_mono_null hU_sub hμA
  exact (hx U hU_open hxU).ne' hμU

lemma ae_mem_measureSupport {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] (μ : Measure α) :
    ∀ᵐ x ∂μ, x ∈ measureSupport μ := by
  rw [ae_iff]
  let B : Set (Set α) := TopologicalSpace.countableBasis α
  let B₀ : Set (Set α) := {b ∈ B | μ b = 0}
  have hB₀_count : B₀.Countable :=
    (TopologicalSpace.countable_countableBasis α).mono fun _ hb => hb.1
  have hsub : (measureSupport μ)ᶜ ⊆ ⋃ b ∈ B₀, b := by
    intro x hx
    simp only [Set.mem_compl_iff, measureSupport, Set.mem_ofPred_eq, not_forall, not_lt,
      nonpos_iff_eq_zero] at hx
    rcases hx with ⟨U, hU_open, hxU, hU0⟩
    rcases (TopologicalSpace.isBasis_countableBasis α).exists_subset_of_mem_open hxU hU_open with
      ⟨b, hbB, hxb, hbU⟩
    exact Set.mem_biUnion ⟨hbB, le_antisymm ((measure_mono hbU).trans_eq hU0) bot_le⟩ hxb
  have hnull : μ (⋃ b ∈ B₀, b) = 0 := (measure_biUnion_null_iff hB₀_count).mpr fun _ hb => hb.2
  exact measure_mono_null hsub hnull

end MeasureSupport

namespace FedigDGP

section SupportAndMarginals

variable (dgp : FedigDGP)

/-- Marginal of client `i`'s distribution on `Z_c` equals `P_Zc`. -/
lemma P_client_map_projZc (i : Fin dgp.K) : (dgp.P_client i).map dgp.projZc = dgp.P_Zc := by
  have h1 : (dgp.P_client i).map Prod.fst = dgp.P_ZcY := dgp.compProd_fst_marginal (dgp.K_Zs i)
  have h2 : dgp.P_ZcY.map Prod.fst = dgp.P_Zc := Measure.fst_compProd dgp.P_Zc dgp.K_Y
  rw [show dgp.projZc = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst, h1, h2]

/-- Under `P_client i`, `Z_c` lies in `measureSupport dgp.P_Zc` almost surely. -/
lemma ae_projZc_mem_measureSupport
    [SecondCountableTopology dgp.Zc] [OpensMeasurableSpace dgp.Zc] (i : Fin dgp.K) :
    ∀ᵐ ω ∂(dgp.P_client i), dgp.projZc ω ∈ measureSupport dgp.P_Zc := by
  rw [ae_iff]
  have hopen : MeasurableSet (measureSupport dgp.P_Zc)ᶜ :=
    (isClosed_measureSupport dgp.P_Zc).isOpen_compl.measurableSet
  have hmap := dgp.P_client_map_projZc i
  calc dgp.P_client i {ω | dgp.projZc ω ∉ measureSupport dgp.P_Zc}
      = ((dgp.P_client i).map dgp.projZc) (measureSupport dgp.P_Zc)ᶜ :=
        (Measure.map_apply dgp.measurable_projZc hopen).symm
    _ = dgp.P_Zc (measureSupport dgp.P_Zc)ᶜ := by rw [hmap]
    _ = 0 := ae_iff.mp (ae_mem_measureSupport dgp.P_Zc)

/-- If `f(X) = g(Z_c)` `P_i`-a.s. for all `i`, then `f(X) = g(Z_c)` `P_joint`-a.s. -/
lemma ae_P_joint_of_forall_client_eq {β : Type*} [MeasurableSpace β]
    {f : dgp.X → β} {g : dgp.Zc → β}
    (hf : Measurable f) (hg : Measurable g)
    (h_diag : MeasurableSet {p : β × β | p.1 ≠ p.2})
    (h_ae : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), f (dgp.projX ω) = g (dgp.projZc ω)) :
    ∀ᵐ p ∂dgp.P_joint, f (dgp.projX p.2) = g (dgp.projZc p.2) := by
  let S : Set (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs)) :=
    {p | f (dgp.projX p.2) ≠ g (dgp.projZc p.2)}
  have hS : MeasurableSet S :=
    h_diag.preimage ((hf.comp (dgp.measurable_projX.comp measurable_snd)).prodMk
      (hg.comp (dgp.measurable_projZc.comp measurable_snd)))
  rw [ae_iff]
  change dgp.P_joint S = 0
  unfold P_joint
  rw [smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin dgp.K, (Measure.dirac i).prod (dgp.P_client i)) S = 0 := by
    have h_zero : ∀ i : Fin dgp.K, ((Measure.dirac i).prod (dgp.P_client i)) S = 0 := by
      intro i
      let S₀ : Set ((dgp.Zc × dgp.Y) × dgp.Zs) :=
        {ω | f (dgp.projX ω) ≠ g (dgp.projZc ω)}
      have hS₀ : MeasurableSet S₀ :=
        h_diag.preimage ((hf.comp dgp.measurable_projX).prodMk (hg.comp dgp.measurable_projZc))
      have h_sub : S ⊆ Set.univ ×ˢ S₀ := fun p hp => ⟨Set.mem_univ _, hp⟩
      have h_le : ((Measure.dirac i).prod (dgp.P_client i)) S ≤
          ((Measure.dirac i).prod (dgp.P_client i)) (Set.univ ×ˢ S₀) := measure_mono h_sub
      rw [Measure.prod_prod] at h_le
      have hP0 : dgp.P_client i S₀ = 0 := ae_iff.mp (h_ae i)
      rw [hP0, mul_zero] at h_le
      exact le_antisymm h_le bot_le
    simp [h_zero]
  rw [hsum, mul_zero]

end SupportAndMarginals

section Definition1AndCorollary1

variable (dgp : FedigDGP)

/-- **Definition 1 (`df:block_identifiability`: Block-Identifiability).**
The causal latent block `Z_c` is block-identified by an encoder `Φ : X → Rep` if there exists a
diffeomorphism `κ` from `supp(Z_c)` onto its image such that `Φ(X) = κ(Z_c)` `P_i`-a.s. for
every client `i`. -/
def BlockIdentifiable {Rep : Type}
    [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    (Φ : dgp.X → Rep) : Prop :=
  ∃ κ : DiffeoOntoImage (E := dgp.Zc) (F := Rep) (measureSupport dgp.P_Zc),
    ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) = κ.toFun (dgp.projZc ω)

/-- **Corollary 1, Part 1 (a): Representation recovery.**
Under Assumption 2 (`head : DiffeoOntoImage S_Φ`), `Φ(X) = (ψ̂*)⁻¹(ψ(Z_c))` `P_i`-a.s. for every `i`. -/
theorem cor1_part1_rep_eq
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat]
    {Rep : Type} [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    {S_Φ : Set Rep} (head : DiffeoOntoImage (E := Rep) (F := dgp.YHat) S_Φ)
    (Φ : dgp.X → Rep)
    (hΦ_mem : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) ∈ S_Φ)
    (h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head.toFun (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω)) :
    ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      Φ (dgp.projX ω) = head.invFun (dgp.psi (dgp.projZc ω)) := by
  intro i
  filter_upwards [hΦ_mem i, h_fact i] with ω hmem hfac
  calc Φ (dgp.projX ω)
      = head.invFun (head.toFun (Φ (dgp.projX ω))) := (head.left_inv _ hmem).symm
    _ = head.invFun (dgp.psi (dgp.projZc ω)) := by rw [hfac]

/-- **Corollary 1, Part 1 (b): Client-invariant representation distribution.**
Under Assumption 2, `Φ(X)` has the same pushforward distribution in every client. -/
theorem cor1_part1_same_law
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat]
    {Rep : Type} [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    {S_Φ : Set Rep} (head : DiffeoOntoImage (E := Rep) (F := dgp.YHat) S_Φ)
    (Φ : dgp.X → Rep) (hψ_meas : Measurable dgp.psi)
    (hΦ_mem : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) ∈ S_Φ)
    (h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head.toFun (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω)) :
    ∀ i j : Fin dgp.K,
      (dgp.P_client i).map (fun ω => Φ (dgp.projX ω)) =
        (dgp.P_client j).map (fun ω => Φ (dgp.projX ω)) := by
  have hlaw : ∀ i : Fin dgp.K,
      (dgp.P_client i).map (fun ω => Φ (dgp.projX ω)) =
        dgp.P_Zc.map (head.invFun ∘ dgp.psi) := by
    intro i
    have hcongr : (dgp.P_client i).map (fun ω => Φ (dgp.projX ω)) =
        (dgp.P_client i).map ((head.invFun ∘ dgp.psi) ∘ dgp.projZc) :=
      Measure.map_congr (dgp.cor1_part1_rep_eq head Φ hΦ_mem h_fact i)
    rw [hcongr, ← Measure.map_map (head.measurable_inv.comp hψ_meas) dgp.measurable_projZc,
      dgp.P_client_map_projZc i]
  intro i j
  rw [hlaw i, hlaw j]

/-- **Corollary 1, Part 1 (c): Conditional independence `Φ(X) ⊥ (Z_s, E) | Z_c`.** -/
theorem cor1_part1_condIndep
    [StandardBorelSpace (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs))]
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat]
    {Rep : Type} [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    {S_Φ : Set Rep} (head : DiffeoOntoImage (E := Rep) (F := dgp.YHat) S_Φ)
    (Φ : dgp.X → Rep) (hΦ_meas : Measurable Φ) (hψ_meas : Measurable dgp.psi)
    (h_diag_Rep : MeasurableSet {p : Rep × Rep | p.1 ≠ p.2})
    (hΦ_mem : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) ∈ S_Φ)
    (h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head.toFun (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω)) :
    CondIndepFun dgp.mZc_joint dgp.mZc_joint_le
      (fun p => Φ (dgp.projX p.2)) (fun p => (dgp.projZs p.2, p.1)) dgp.P_joint := by
  have hf : Measurable (fun p : Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs) => Φ (dgp.projX p.2)) :=
    hΦ_meas.comp (dgp.measurable_projX.comp measurable_snd)
  have hg : Measurable (fun p : Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs) => (dgp.projZs p.2, p.1)) :=
    (dgp.measurable_projZs.comp measurable_snd).prodMk measurable_fst
  have hf' : Measurable[dgp.mZc_joint]
      (fun p : Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs) => head.invFun (dgp.psi (dgp.projZc p.2))) :=
    (head.measurable_inv.comp hψ_meas).comp (measurable_iff_comap_le.mpr le_rfl)
  rw [condIndepFun_iff _ _ _ _ hf hg]
  exact condExp_inter_of_ae_eq_measurable dgp.mZc_joint dgp.mZc_joint_le hf hg hf'
    (dgp.ae_P_joint_of_forall_client_eq hΦ_meas (head.measurable_inv.comp hψ_meas) h_diag_Rep
      (dgp.cor1_part1_rep_eq head Φ hΦ_mem h_fact))

/-- **Corollary 1, Part 1 (d1): Bayes optimality of `head` on top of `Φ(X)` for general `BregmanLoss`.** -/
theorem cor1_part1_bayes_readout
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat]
    {Rep : Type} [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    {S_Φ : Set Rep} (head : DiffeoOntoImage (E := Rep) (F := dgp.YHat) S_Φ)
    (Φ : dgp.X → Rep) (hψ_meas : Measurable dgp.psi)
    (hΦ_mem : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) ∈ S_Φ)
    (h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head.toFun (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω))
    (r : Rep → dgp.YHat) (hr_meas : Measurable r)
    (hr_int : Integrable (fun zcy : dgp.Zc × dgp.Y =>
      dgp.L.loss ((r ∘ head.invFun ∘ dgp.psi) zcy.1) zcy.2) dgp.P_ZcY)
    (hψ_int : Integrable (fun zcy : dgp.Zc × dgp.Y =>
      dgp.L.loss (dgp.psi zcy.1) zcy.2) dgp.P_ZcY)
    (hr_adm : ∀ᵐ zc ∂dgp.P_Zc, dgp.L.PointwiseAdmissible (dgp.K_Y zc) ((r ∘ head.invFun ∘ dgp.psi) zc)) :
    ∀ i : Fin dgp.K,
      dgp.clientRisk i (r ∘ Φ) - dgp.clientRisk i (head.toFun ∘ Φ) =
        ∫ zc, dgp.L.div (dgp.psi zc) ((r ∘ head.invFun ∘ dgp.psi) zc) ∂dgp.P_Zc ∧
      dgp.clientRisk i (head.toFun ∘ Φ) ≤ dgp.clientRisk i (r ∘ Φ) := by
  intro i
  let g_r : dgp.Zc → dgp.YHat := r ∘ head.invFun ∘ dgp.psi
  have hg_r_meas : Measurable g_r := hr_meas.comp (head.measurable_inv.comp hψ_meas)
  have h_r_eq : dgp.clientRisk i (r ∘ Φ) = dgp.causalRisk g_r := by
    unfold clientRisk risk
    have hae : (fun ω => dgp.L.loss ((r ∘ Φ) (dgp.projX ω)) (dgp.projY ω)) =ᵐ[dgp.P_client i]
        (fun ω => dgp.L.loss (g_r (dgp.projZc ω)) (dgp.projY ω)) := by
      filter_upwards [dgp.cor1_part1_rep_eq head Φ hΦ_mem h_fact i] with ω hω
      simp only [Function.comp_apply, g_r, hω]
    rw [integral_congr_ae hae]
    exact (dgp.lemma1_invariant_bayes).1 (dgp.K_Zs i) g_r
      (dgp.L.loss_measurable.comp ((hg_r_meas.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  have h_head_eq : dgp.clientRisk i (head.toFun ∘ Φ) = dgp.B_c := by
    unfold clientRisk risk B_c
    have hae : (fun ω => dgp.L.loss ((head.toFun ∘ Φ) (dgp.projX ω)) (dgp.projY ω)) =ᵐ[dgp.P_client i]
        (fun ω => dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω)) := by
      filter_upwards [h_fact i] with ω hω
      simp only [Function.comp_apply, hω]
    rw [integral_congr_ae hae]
    exact (dgp.lemma1_invariant_bayes).1 (dgp.K_Zs i) dgp.psi
      (dgp.L.loss_measurable.comp ((hψ_meas.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  rw [h_r_eq, h_head_eq]
  exact (dgp.lemma1_invariant_bayes).2.2.2 g_r hr_int hψ_int hr_adm

/-- **Corollary 1, Part 1 (d2): Conditional expectation readout identity**
`E[Y | Φ(X), E = i] = ψ̂*(Φ(X))` `P_i`-a.s. (expressed via real-valued scalarizations `yVal`, `pVal`,
which specialize to `_root_.id` when `Y = ℝ` and `YHat = ℝ`). -/
theorem cor1_part1_condExp_readout
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat]
    {Rep : Type} [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    {S_Φ : Set Rep} (head : DiffeoOntoImage (E := Rep) (F := dgp.YHat) S_Φ)
    (Φ : dgp.X → Rep) (hΦ_meas : Measurable Φ) (hψ_meas : Measurable dgp.psi)
    (hΦ_mem : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) ∈ S_Φ)
    (h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head.toFun (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω))
    (yVal : dgp.Y → ℝ) (pVal : dgp.YHat → ℝ)
    (hyVal : Measurable yVal) (hpVal : Measurable pVal)
    (hY_int : Integrable (fun zcy : dgp.Zc × dgp.Y => yVal zcy.2) dgp.P_ZcY)
    (hψ_int : Integrable (fun zc => pVal (dgp.psi zc)) dgp.P_Zc)
    (h_mean : ∀ᵐ zc ∂dgp.P_Zc, ∫ y, yVal y ∂(dgp.K_Y zc) = pVal (dgp.psi zc)) :
    ∀ i : Fin dgp.K,
      (dgp.P_client i)[fun ω => yVal (dgp.projY ω) |
        MeasurableSpace.comap (fun ω => Φ (dgp.projX ω)) inferInstance] =ᵐ[dgp.P_client i]
        fun ω => pVal (head.toFun (Φ (dgp.projX ω))) := by
  intro i
  have hmΦ : MeasurableSpace.comap (fun ω => Φ (dgp.projX ω)) inferInstance ≤
      (inferInstance : MeasurableSpace ((dgp.Zc × dgp.Y) × dgp.Zs)) :=
    (hΦ_meas.comp dgp.measurable_projX).comap_le
  let f : ((dgp.Zc × dgp.Y) × dgp.Zs) → ℝ := fun ω => yVal (dgp.projY ω)
  let g : ((dgp.Zc × dgp.Y) × dgp.Zs) → ℝ := fun ω => pVal (head.toFun (Φ (dgp.projX ω)))
  have hf_int : Integrable f (dgp.P_client i) := by
    have hmap : ((dgp.P_client i).map Prod.fst) = dgp.P_ZcY :=
      dgp.compProd_fst_marginal (dgp.K_Zs i)
    exact (integrable_map_measure (hyVal.comp measurable_snd).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hmap ▸ hY_int)
  have hg_ae_psi : g =ᵐ[dgp.P_client i] fun ω => pVal (dgp.psi (dgp.projZc ω)) := by
    filter_upwards [h_fact i] with ω hω
    simp only [g, hω]
  have hg_int : Integrable g (dgp.P_client i) := by
    have hmap := dgp.P_client_map_projZc i
    have hpsi_int' : Integrable (fun ω => pVal (dgp.psi (dgp.projZc ω))) (dgp.P_client i) :=
      (integrable_map_measure (hpVal.comp hψ_meas).aestronglyMeasurable
        dgp.measurable_projZc.aemeasurable).mp (hmap ▸ hψ_int)
    exact hpsi_int'.congr hg_ae_psi.symm
  have hg_meas_mΦ : Measurable[MeasurableSpace.comap (fun ω => Φ (dgp.projX ω)) inferInstance] g :=
    hpVal.comp (head.measurable_to.comp (measurable_iff_comap_le.mpr le_rfl))
  have hg_aesm : AEStronglyMeasurable[MeasurableSpace.comap (fun ω => Φ (dgp.projX ω)) inferInstance]
      g (dgp.P_client i) :=
    hg_meas_mΦ.stronglyMeasurable.aestronglyMeasurable
  have hg_eq : ∀ s : Set ((dgp.Zc × dgp.Y) × dgp.Zs),
      MeasurableSet[MeasurableSpace.comap (fun ω => Φ (dgp.projX ω)) inferInstance] s →
      dgp.P_client i s < ⊤ →
      ∫ ω in s, g ω ∂(dgp.P_client i) = ∫ ω in s, f ω ∂(dgp.P_client i) := by
    rintro s ⟨t, ht, rfl⟩ _
    let A : Set dgp.Zc := (head.invFun ∘ dgp.psi) ⁻¹' t
    have hA : MeasurableSet A := (head.measurable_inv.comp hψ_meas) ht
    let s' : Set ((dgp.Zc × dgp.Y) × dgp.Zs) := dgp.projZc ⁻¹' A
    have hs'_meas : MeasurableSet s' := dgp.measurable_projZc hA
    have hs_eq : ((fun ω => Φ (dgp.projX ω)) ⁻¹' t) =ᵐ[dgp.P_client i] s' := by
      filter_upwards [dgp.cor1_part1_rep_eq head Φ hΦ_mem h_fact i] with ω hω
      simp only [Set.mem_preimage, s', A, Function.comp_apply, hω]
    have h_lhs : ∫ ω in (fun ω => Φ (dgp.projX ω)) ⁻¹' t, g ω ∂(dgp.P_client i) =
        ∫ zc in A, pVal (dgp.psi zc) ∂dgp.P_Zc := by
      rw [setIntegral_congr_set hs_eq]
      have h_congr : ∫ ω in s', g ω ∂(dgp.P_client i) =
          ∫ ω in s', pVal (dgp.psi (dgp.projZc ω)) ∂(dgp.P_client i) := by
        refine setIntegral_congr_ae hs'_meas ?_
        filter_upwards [h_fact i] with ω hω _
        simp only [g, hω]
      rw [h_congr, ← integral_indicator hs'_meas]
      have h_ind : s'.indicator (fun ω => pVal (dgp.psi (dgp.projZc ω))) =
          fun ω => (A.indicator (fun zc => pVal (dgp.psi zc))) (dgp.projZc ω) := by
        ext ω
        by_cases hω : dgp.projZc ω ∈ A <;> simp [s', hω]
      have h_map1 := integral_map (μ := dgp.P_client i) dgp.measurable_projZc.aemeasurable
        ((hpVal.comp hψ_meas).indicator hA).aestronglyMeasurable
      rw [h_ind]
      change (∫ ω, (A.indicator (pVal ∘ dgp.psi)) (dgp.projZc ω) ∂(dgp.P_client i)) = _
      rw [← h_map1, dgp.P_client_map_projZc i, integral_indicator hA]
      rfl
    have h_rhs : ∫ ω in (fun ω => Φ (dgp.projX ω)) ⁻¹' t, f ω ∂(dgp.P_client i) =
        ∫ zc in A, pVal (dgp.psi zc) ∂dgp.P_Zc := by
      rw [setIntegral_congr_set hs_eq, ← integral_indicator hs'_meas]
      have h_ind_fst : s'.indicator f =
          fun ω => ((A ×ˢ Set.univ).indicator (fun zcy : dgp.Zc × dgp.Y => yVal zcy.2)) ω.1 := by
        ext ω
        by_cases hω : ω.1.1 ∈ A <;> simp [s', f, projZc, projY, hω]
      have hA_prod : MeasurableSet (A ×ˢ (Set.univ : Set dgp.Y)) := hA.prod MeasurableSet.univ
      have h_map2 := integral_map (μ := dgp.P_client i) measurable_fst.aemeasurable
        ((hyVal.comp measurable_snd).indicator hA_prod).aestronglyMeasurable
      rw [h_ind_fst]
      change (∫ ω, ((A ×ˢ Set.univ).indicator (yVal ∘ Prod.snd)) ω.1
        ∂(dgp.P_client i)) = _
      have hfst : (dgp.P_client i).map Prod.fst = dgp.P_ZcY :=
        dgp.compProd_fst_marginal (dgp.K_Zs i)
      rw [← h_map2, hfst]
      have h_int_ind : Integrable ((A ×ˢ (Set.univ : Set dgp.Y)).indicator
          (fun zcy : dgp.Zc × dgp.Y => yVal zcy.2)) dgp.P_ZcY :=
        hY_int.indicator hA_prod
      change ∫ y, (A ×ˢ Set.univ).indicator (fun zcy : dgp.Zc × dgp.Y => yVal zcy.2) y
        ∂(dgp.P_Zc.compProd dgp.K_Y) = _
      rw [Measure.integral_compProd h_int_ind]
      have h_inner : ∀ zc : dgp.Zc,
          (∫ y, (A ×ˢ (Set.univ : Set dgp.Y)).indicator (fun zcy => yVal zcy.2) (zc, y) ∂(dgp.K_Y zc)) =
            A.indicator (fun zc => ∫ y, yVal y ∂(dgp.K_Y zc)) zc := by
        intro zc
        by_cases hzc : zc ∈ A
        · simp [hzc]
        · simp [hzc]
      simp_rw [h_inner]
      have h_congr_mean : (fun zc => A.indicator (fun zc => ∫ y, yVal y ∂(dgp.K_Y zc)) zc) =ᵐ[dgp.P_Zc]
          A.indicator (fun zc => pVal (dgp.psi zc)) := by
        filter_upwards [h_mean] with zc hzc
        by_cases h : zc ∈ A <;> simp [h, hzc]
      rw [integral_congr_ae h_congr_mean, integral_indicator hA]
    rw [h_lhs, h_rhs]
  exact (@ae_eq_condExp_of_forall_setIntegral_eq _ _
    (MeasurableSpace.comap (fun ω => Φ (dgp.projX ω)) inferInstance) inferInstance
    (dgp.P_client i) _ _ _ hmΦ _ f g hf_int (fun _ _ _ => hg_int.integrableOn) hg_eq hg_aesm).symm

/-- **Corollary 1, Part 2: Complete representation.**
Under DGP-4' (`mech : DiffeoOntoImage (measureSupport dgp.P_Zc)` agreeing with `psi` on `supp(Z_c)`),
`Z_c = ψ⁻¹(ψ̂*(Φ(X)))` `P_i`-a.s. for every `i`. -/
theorem cor1_part2_complete
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat]
    [SecondCountableTopology dgp.Zc] [OpensMeasurableSpace dgp.Zc]
    {Rep : Type} (head_fn : Rep → dgp.YHat) (Φ : dgp.X → Rep)
    (mech : DiffeoOntoImage (E := dgp.Zc) (F := dgp.YHat) (measureSupport dgp.P_Zc))
    (hmech_eq : ∀ zc ∈ measureSupport dgp.P_Zc, mech.toFun zc = dgp.psi zc)
    (h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head_fn (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω)) :
    ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      dgp.projZc ω = mech.invFun (head_fn (Φ (dgp.projX ω))) := by
  intro i
  filter_upwards [dgp.ae_projZc_mem_measureSupport i, h_fact i] with ω hsupp hfac
  rw [hfac, ← hmech_eq _ hsupp, mech.left_inv _ hsupp]

/-- **Corollary 1, Part 3: Block identification.**
Under Assumption 2, DGP-4', and closedness of `head.toFun '' S_Φ`, `Z_c` is block-identified by `Φ`
with `κ := (ψ̂*)⁻¹ ∘ ψ` and inverse `κ⁻¹ = ψ⁻¹ ∘ ψ̂*`. -/
theorem cor1_part3_block_identification
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat] [OpensMeasurableSpace dgp.YHat]
    [SecondCountableTopology dgp.Zc] [OpensMeasurableSpace dgp.Zc]
    {Rep : Type} [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    {S_Φ : Set Rep} (head : DiffeoOntoImage (E := Rep) (F := dgp.YHat) S_Φ)
    (h_closed : IsClosed (head.toFun '' S_Φ))
    (mech : DiffeoOntoImage (E := dgp.Zc) (F := dgp.YHat) (measureSupport dgp.P_Zc))
    (hmech_eq : ∀ zc ∈ measureSupport dgp.P_Zc, mech.toFun zc = dgp.psi zc)
    (hψ_meas : Measurable dgp.psi)
    (Φ : dgp.X → Rep)
    (hΦ_mem : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) ∈ S_Φ)
    (h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head.toFun (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω)) :
    (∃ κ : DiffeoOntoImage (E := dgp.Zc) (F := Rep) (measureSupport dgp.P_Zc),
      κ.toFun = head.invFun ∘ mech.toFun ∧
      κ.invFun = mech.invFun ∘ head.toFun ∧
      ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) = κ.toFun (dgp.projZc ω)) ∧
    dgp.BlockIdentifiable Φ := by
  let i₀ : Fin dgp.K := ⟨0, dgp.hK⟩
  let B : Set dgp.Zc := {zc | dgp.psi zc ∈ head.toFun '' S_Φ}
  have hB_meas : MeasurableSet B := h_closed.measurableSet.preimage hψ_meas
  have hB_ae : ∀ᵐ zc ∂dgp.P_Zc, zc ∈ B := by
    have h_pre_ae : ∀ᵐ ω ∂(dgp.P_client i₀), dgp.projZc ω ∈ B := by
      filter_upwards [hΦ_mem i₀, h_fact i₀] with ω hmem hfac
      exact ⟨Φ (dgp.projX ω), hmem, hfac⟩
    rw [ae_iff, show {a | a ∉ B} = Bᶜ from rfl, ← dgp.P_client_map_projZc i₀,
      Measure.map_apply dgp.measurable_projZc hB_meas.compl]
    exact ae_iff.mp h_pre_ae
  let S_c : Set dgp.Zc := measureSupport dgp.P_Zc
  let A : Set dgp.Zc := B ∩ S_c
  have hA_ae : ∀ᵐ zc ∂dgp.P_Zc, zc ∈ A := hB_ae.and (ae_mem_measureSupport dgp.P_Zc)
  have hSc_clos : S_c ⊆ closure A := measureSupport_subset_closure_of_ae hA_ae
  have hsub : mech.toFun '' S_c ⊆ head.toFun '' S_Φ := by
    rintro _ ⟨zc, hzc, rfl⟩
    have hzc_clos : zc ∈ closure A := hSc_clos hzc
    have : (nhdsWithin zc A).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzc_clos
    have h_tend : Tendsto mech.toFun (nhdsWithin zc A) (nhds (mech.toFun zc)) :=
      (mech.continuousOn_to zc hzc).mono_left (nhdsWithin_mono zc Set.inter_subset_right)
    have h_mem_clos : mech.toFun zc ∈ closure (mech.toFun '' A) :=
      mem_closure_of_tendsto h_tend (eventually_nhdsWithin_of_forall fun z' hz' => ⟨z', hz', rfl⟩)
    have h_img_sub : mech.toFun '' A ⊆ head.toFun '' S_Φ := by
      rintro _ ⟨z', ⟨hz'B, hz'Sc⟩, rfl⟩
      rw [hmech_eq z' hz'Sc]
      exact hz'B
    rw [← h_closed.closure_eq]
    exact closure_mono h_img_sub h_mem_clos
  let κ : DiffeoOntoImage (E := dgp.Zc) (F := Rep) S_c :=
    DiffeoOntoImage.leftCancel mech head hsub
  have hκ_ae : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      Φ (dgp.projX ω) = κ.toFun (dgp.projZc ω) := by
    intro i
    filter_upwards [dgp.cor1_part1_rep_eq head Φ hΦ_mem h_fact i,
      dgp.ae_projZc_mem_measureSupport i] with ω h1 hsupp
    rw [h1]
    dsimp [κ, DiffeoOntoImage.leftCancel]
    rw [hmech_eq _ hsupp]
  exact ⟨⟨κ, rfl, rfl, hκ_ae⟩, ⟨κ, hκ_ae⟩⟩

/-- **Corollary 1 (`cor:block_identification`: From Causal Predictions to Causal Representations).**
Combines Parts 1, 2, and 3 into a single theorem statement. -/
theorem cor1_block_identification
    [StandardBorelSpace (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs))]
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat] [OpensMeasurableSpace dgp.YHat]
    [SecondCountableTopology dgp.Zc] [OpensMeasurableSpace dgp.Zc]
    {Rep : Type} [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    {S_Φ : Set Rep} (head : DiffeoOntoImage (E := Rep) (F := dgp.YHat) S_Φ)
    (h_closed : IsClosed (head.toFun '' S_Φ))
    (mech : DiffeoOntoImage (E := dgp.Zc) (F := dgp.YHat) (measureSupport dgp.P_Zc))
    (hmech_eq : ∀ zc ∈ measureSupport dgp.P_Zc, mech.toFun zc = dgp.psi zc)
    (Φ : dgp.X → Rep) (hΦ_meas : Measurable Φ) (hψ_meas : Measurable dgp.psi)
    (h_diag_Rep : MeasurableSet {p : Rep × Rep | p.1 ≠ p.2})
    (hΦ_mem : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) ∈ S_Φ)
    (h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head.toFun (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω)) :
    (∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      Φ (dgp.projX ω) = head.invFun (dgp.psi (dgp.projZc ω))) ∧
    (∀ i j : Fin dgp.K,
      (dgp.P_client i).map (fun ω => Φ (dgp.projX ω)) =
        (dgp.P_client j).map (fun ω => Φ (dgp.projX ω))) ∧
    CondIndepFun dgp.mZc_joint dgp.mZc_joint_le
      (fun p => Φ (dgp.projX p.2)) (fun p => (dgp.projZs p.2, p.1)) dgp.P_joint ∧
    (∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      dgp.projZc ω = mech.invFun (head.toFun (Φ (dgp.projX ω)))) ∧
    dgp.BlockIdentifiable Φ := by
  refine ⟨dgp.cor1_part1_rep_eq head Φ hΦ_mem h_fact,
    dgp.cor1_part1_same_law head Φ hψ_meas hΦ_mem h_fact,
    dgp.cor1_part1_condIndep head Φ hΦ_meas hψ_meas h_diag_Rep hΦ_mem h_fact,
    dgp.cor1_part2_complete head.toFun Φ mech hmech_eq h_fact,
    (dgp.cor1_part3_block_identification head h_closed mech hmech_eq hψ_meas Φ hΦ_mem h_fact).2⟩

/-- **End-to-end R2 chain (`Theorem 6 → Corollary 1`)**:
For any cluster point `h_star` of `h_μ` decomposing as `head.toFun ∘ Φ`, Theorem 6 yields the
causal factorization identity, and Corollary 1 yields spurious-freeness, completeness, and
block-identifiability of `Φ`. -/
theorem thm6_cor1_end_to_end
    [StandardBorelSpace (Fin dgp.K × ((dgp.Zc × dgp.Y) × dgp.Zs))]
    [NormedAddCommGroup dgp.YHat] [NormedSpace ℝ dgp.YHat] [OpensMeasurableSpace dgp.YHat]
    [SecondCountableTopology dgp.Zc] [OpensMeasurableSpace dgp.Zc]
    {H : Type*} [TopologicalSpace H]
    (ℋ : Set H) (hℋ_comp : IsCompact ℋ)
    (eval : H → dgp.X → dgp.YHat)
    (hR_cont : ∀ i : Fin dgp.K, ContinuousOn (fun h => dgp.clientRisk i (eval h)) ℋ)
    (h_c : H) (hhc_mem : h_c ∈ ℋ)
    (hhc_risk : ∀ i : Fin dgp.K, dgp.clientRisk i (eval h_c) = dgp.B_c)
    {R_min : ℝ} (hR_lb : ∀ h ∈ ℋ, R_min ≤ Common.clientMean (fun i => dgp.clientRisk i (eval h)))
    (μ_seq : ℕ → ℝ) (hμ_pos : ∀ n, 0 < μ_seq n) (hμ_tend : Tendsto μ_seq atTop (nhds 0))
    (h_seq : ℕ → H) (hh_mem : ∀ n, h_seq n ∈ ℋ)
    (hh_min : ∀ n, IsMinOn (vrexPrimal (fun i h => dgp.clientRisk i (eval h)) (μ_seq n)) ℋ (h_seq n))
    (h_star : H) (hh_star_mem : h_star ∈ ℋ)
    (h_clus : ClusterPt h_star (Filter.map h_seq atTop))
    (hψ_meas : Measurable dgp.psi)
    (h_diag : MeasurableSet {p : dgp.YHat × dgp.YHat | p.1 ≠ p.2})
    (h_int_client : ∀ i : Fin dgp.K,
      Integrable (fun ω => dgp.L.loss (eval h_star (dgp.projX ω)) (dgp.projY ω)) (dgp.P_client i))
    (h_int_Q : Integrable (fun ω => dgp.L.loss (eval h_star (dgp.projX ω)) (dgp.projY ω)) dgp.Q_circ)
    (hψ_int_Q : Integrable (fun ω => dgp.L.loss (dgp.psi (dgp.projZc ω)) (dgp.projY ω)) dgp.Q_circ)
    (hdiv_int_Q : Integrable (fun ω => dgp.L.div (dgp.psi (dgp.projZc ω)) (eval h_star (dgp.projX ω)))
      dgp.Q_circ)
    (hadm_Q : ∀ᵐ zc ∂dgp.P_Zc, ∀ᵐ zs ∂(dgp.K_Q zc),
      dgp.L.PointwiseAdmissible (dgp.K_Y zc) (eval h_star (dgp.mix.toFun (zc, zs))))
    {Rep : Type} [NormedAddCommGroup Rep] [NormedSpace ℝ Rep] [MeasurableSpace Rep]
    {S_Φ : Set Rep} (head : DiffeoOntoImage (E := Rep) (F := dgp.YHat) S_Φ)
    (h_closed : IsClosed (head.toFun '' S_Φ))
    (mech : DiffeoOntoImage (E := dgp.Zc) (F := dgp.YHat) (measureSupport dgp.P_Zc))
    (hmech_eq : ∀ zc ∈ measureSupport dgp.P_Zc, mech.toFun zc = dgp.psi zc)
    (Φ : dgp.X → Rep) (hΦ_meas : Measurable Φ)
    (h_diag_Rep : MeasurableSet {p : Rep × Rep | p.1 ≠ p.2})
    (h_decomp : eval h_star = head.toFun ∘ Φ)
    (hΦ_mem : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i), Φ (dgp.projX ω) ∈ S_Φ) :
    (∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      Φ (dgp.projX ω) = head.invFun (dgp.psi (dgp.projZc ω))) ∧
    (∀ i j : Fin dgp.K,
      (dgp.P_client i).map (fun ω => Φ (dgp.projX ω)) =
        (dgp.P_client j).map (fun ω => Φ (dgp.projX ω))) ∧
    CondIndepFun dgp.mZc_joint dgp.mZc_joint_le
      (fun p => Φ (dgp.projX p.2)) (fun p => (dgp.projZs p.2, p.1)) dgp.P_joint ∧
    (∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      dgp.projZc ω = mech.invFun (head.toFun (Φ (dgp.projX ω)))) ∧
    dgp.BlockIdentifiable Φ := by
  have hh_meas : Measurable (eval h_star) := by
    rw [h_decomp]
    exact head.measurable_to.comp hΦ_meas
  have hthm6 := dgp.thm6_causal_factorization ℋ hℋ_comp eval hR_cont h_c hhc_mem hhc_risk
    hR_lb μ_seq hμ_pos hμ_tend h_seq hh_mem hh_min h_star hh_star_mem h_clus
    hh_meas hψ_meas h_diag h_int_client h_int_Q hψ_int_Q hdiv_int_Q hadm_Q
  have h_fact : ∀ i : Fin dgp.K, ∀ᵐ ω ∂(dgp.P_client i),
      head.toFun (Φ (dgp.projX ω)) = dgp.psi (dgp.projZc ω) := by
    intro i
    simpa [h_decomp] using hthm6.1 i
  exact dgp.cor1_block_identification head h_closed mech hmech_eq Φ hΦ_meas hψ_meas h_diag_Rep
    hΦ_mem h_fact

end Definition1AndCorollary1

end FedigDGP

section NonVacuityWitness

/-- Concrete 2-client `FedigDGP` instance with `squaredErrorLoss`, `Zc = Zs = Y = YHat = ℝ`,
`X = ℝ × ℝ`, `P_Zc = δ₀`, `K_Y zc = δ_{zc}`, `K_Zs 0 = δ₀`, `K_Zs 1 = δ₁`, `λ° = (1/2, 1/2)`.
Serves as the R2 non-vacuity witness. -/
noncomputable def r2Witness : FedigDGP where
  K := 2
  hK := by decide
  Zc := ℝ
  Zs := ℝ
  X := ℝ × ℝ
  Y := ℝ
  YHat := ℝ
  L := squaredErrorLoss
  P_Zc := Measure.dirac (0 : ℝ)
  hP_Zc := inferInstance
  K_Y := Kernel.deterministic _root_.id measurable_id
  hK_Y := inferInstance
  K_Zs := fun i =>
    if i.1 = 0 then Kernel.const _ (Measure.dirac (0 : ℝ))
    else Kernel.const _ (Measure.dirac (1 : ℝ))
  hK_Zs := fun i => by
    split_ifs <;> infer_instance
  lam_circ := ![((1 : ℝ) / 2), ((1 : ℝ) / 2)]
  hlam_sum := by
    simp [Fin.sum_univ_two]
    norm_num
  K_Q := Kernel.const _ (((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ)) +
    ((1 / 2 : ENNReal) • Measure.dirac (1 : ℝ)))
  hK_Q := by
    have : IsProbabilityMeasure (((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ)) +
        ((1 / 2 : ENNReal) • Measure.dirac (1 : ℝ))) := by
      refine ⟨?_⟩
      simp [add_apply, smul_apply, smul_eq_mul, measure_univ, ENNReal.inv_two_add_inv_two]
    infer_instance
  hK_Q_affine := fun zcy s hs => by
    have h0 : max (-(![((1 : ℝ) / 2), ((1 : ℝ) / 2)] 0)) 0 = 0 := by norm_num
    have h1 : max (-(![((1 : ℝ) / 2), ((1 : ℝ) / 2)] 1)) 0 = 0 := by norm_num
    have h0' : max (![((1 : ℝ) / 2), ((1 : ℝ) / 2)] 0) 0 = 1 / 2 := by norm_num
    have h1' : max (![((1 : ℝ) / 2), ((1 : ℝ) / 2)] 1) 0 = 1 / 2 := by norm_num
    simp only [Fin.sum_univ_two, h0, h1, h0', h1', ENNReal.ofReal_zero, zero_mul, add_zero]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [Kernel.const_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hhalf]
    simp [Kernel.const_apply]
  hK_Zs_ac := fun i => Filter.Eventually.of_forall fun _ => by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 => ?_
    rw [Kernel.const_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hs0
    have hhalf_ne : (1 / 2 : ENNReal) ≠ 0 := by norm_num
    have h01 : Measure.dirac (0 : ℝ) s = 0 ∧ Measure.dirac (1 : ℝ) s = 0 := by
      have hadd := add_eq_zero.mp hs0
      exact ⟨(mul_eq_zero.mp hadd.1).resolve_left hhalf_ne,
        (mul_eq_zero.mp hadd.2).resolve_left hhalf_ne⟩
    fin_cases i
    · simpa [Kernel.const_apply] using h01.1
    · simpa [Kernel.const_apply] using h01.2
  mix := DiffeoOntoImage.id Set.univ

lemma r2Witness_psi (zc : ℝ) : r2Witness.psi zc = zc := by
  unfold FedigDGP.psi
  dsimp [r2Witness, squaredErrorLoss]
  erw [Kernel.deterministic_apply]
  simp

end NonVacuityWitness

end FedigLean.Causal
