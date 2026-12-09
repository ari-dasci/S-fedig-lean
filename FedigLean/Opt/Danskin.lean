module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Danskin's Theorem (Theorem 1, `th:danskin`)

This file proves Danskin's theorem for a function `φ : E → α → ℝ` maximized over a compact
set `U : Set α` with a unique maximizer `u x₀` at `x₀`:
1. `danskin_maximizer_tendsto`: `u x → u x₀` as `x → x₀`.
2. `danskin_hasFDerivAt`: `HasFDerivAt (fun x => φ x (u x)) (D x₀ (u x₀)) x₀`.
3. `danskin_hasGradientAt` / `danskin_gradient`: gradient version for inner product spaces.
-/

@[expose] public section

namespace FedigLean.Opt

open Filter Topology

section MaximizerContinuity

/-- If `φ : E → α → ℝ` is jointly continuous, `U` is compact, `u x ∈ U` maximizes `φ x ·`
over `U`, and `u x₀` is the unique maximizer at `x₀`, then `u x → u x₀` as `x → x₀`. -/
lemma danskin_maximizer_tendsto {E α : Type*} [TopologicalSpace E] [TopologicalSpace α]
    {U : Set α} (hU : IsCompact U) {φ : E → α → ℝ}
    (hφ : Continuous (Function.uncurry φ))
    {u : E → α} (hu_mem : ∀ x, u x ∈ U) (hu_max : ∀ x, ∀ v ∈ U, φ x v ≤ φ x (u x))
    {x₀ : E} (huniq : ∀ v ∈ U, φ x₀ v = φ x₀ (u x₀) → v = u x₀) :
    Tendsto u (nhds x₀) (nhds (u x₀)) := by
  rw [(nhds_basis_opens (u x₀)).tendsto_right_iff]
  rintro V ⟨hu_V, hV_open⟩
  let K : Set α := U ∩ Vᶜ
  have hK_compact : IsCompact K := hU.inter_right hV_open.isClosed_compl
  by_cases hK_empty : K = ∅
  · refine Eventually.of_forall fun x => ?_
    by_contra hx_notV
    have hmem : u x ∈ K := ⟨hu_mem x, hx_notV⟩
    rw [hK_empty] at hmem
    exact hmem
  · have hK_ne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hK_empty
    have hφ_x₀ : Continuous (fun v => φ x₀ v) :=
      hφ.comp (Continuous.prodMk_right x₀)
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hφ_x₀.continuousOn
    have hv₀_lt : φ x₀ v₀ < φ x₀ (u x₀) := by
      have hle : φ x₀ v₀ ≤ φ x₀ (u x₀) := hu_max x₀ v₀ hv₀_mem.1
      refine lt_of_le_of_ne hle fun heq => ?_
      have heq_u : v₀ = u x₀ := huniq v₀ hv₀_mem.1 heq
      exact hv₀_mem.2 (heq_u ▸ hu_V)
    let m : ℝ := (φ x₀ (u x₀) + φ x₀ v₀) / 2
    have hm_lt_max : m < φ x₀ (u x₀) := by dsimp [m]; linarith
    have hmaxK_lt_m : ∀ v ∈ K, φ x₀ v < m := fun v hv => by
      have h1 : φ x₀ v ≤ φ x₀ v₀ := hv₀_max hv
      have h2 : φ x₀ v₀ < m := by dsimp [m]; linarith
      exact lt_of_le_of_lt h1 h2
    have hcover : ∀ v ∈ K, ∃ W : Set E, ∃ O : Set α,
        x₀ ∈ W ∧ IsOpen W ∧ v ∈ O ∧ IsOpen O ∧
          ∀ x ∈ W, ∀ w ∈ O, φ x w < m := by
      intro v hv
      have hcont_at : ContinuousAt (Function.uncurry φ) (x₀, v) := hφ.continuousAt
      have hopen : IsOpen ((Function.uncurry φ) ⁻¹' Set.Iio m) :=
        isOpen_Iio.preimage hφ
      have hmem_pair : (x₀, v) ∈ (Function.uncurry φ) ⁻¹' Set.Iio m := hmaxK_lt_m v hv
      obtain ⟨W, O, hW_open, hO_open, hx₀_W, hv_O, hsub⟩ :=
        isOpen_prod_iff.mp hopen x₀ v hmem_pair
      exact ⟨W, O, hx₀_W, hW_open, hv_O, hO_open, fun x hx w hw => hsub (Set.mk_mem_prod hx hw)⟩
    choose W O hW_mem hW_open hO_mem hO_open hWO_lt using hcover
    obtain ⟨t, ht_sub⟩ := hK_compact.elim_finite_subcover
      (fun v : K => O v.1 v.2)
      (fun v => hO_open v.1 v.2)
      (fun v hv => Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hO_mem v hv⟩)
    let W_inter : Set E := ⋂ v ∈ t, W v.1 v.2
    have hW_nhds : W_inter ∈ nhds x₀ := by
      refine (Filter.biInter_finset_mem t).mpr fun v _ => ?_
      exact (hW_open v.1 v.2).mem_nhds (hW_mem v.1 v.2)
    have hu₀_nhds : {x : E | m < φ x (u x₀)} ∈ nhds x₀ := by
      have hcont_u₀ : Continuous (fun x => φ x (u x₀)) :=
        hφ.comp (Continuous.prodMk_left (u x₀))
      exact isOpen_Ioi.preimage hcont_u₀ |>.mem_nhds hm_lt_max
    filter_upwards [Filter.inter_mem hW_nhds hu₀_nhds] with x ⟨hx_W, hx_gt⟩
    by_contra hx_notV
    have hx_K : u x ∈ K := ⟨hu_mem x, hx_notV⟩
    have hx_cov := ht_sub hx_K
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    rcases hx_cov with ⟨v, hv_t, hu_O⟩
    have hx_Wv : x ∈ W v.1 v.2 := (Set.mem_iInter₂.mp hx_W) v hv_t
    have hlt_m : φ x (u x) < m := hWO_lt v.1 v.2 x hx_Wv (u x) hu_O
    have hle_max : m < φ x (u x) := lt_of_lt_of_le hx_gt (hu_max x (u x₀) (hu_mem x₀))
    exact lt_asymm hlt_m hle_max

end MaximizerContinuity

section Differentiability

/-- Danskin's theorem (Fréchet derivative form): if `U` is compact, `φ` is continuous,
`x ↦ φ x v` has derivative `D x v` for all `v ∈ U`, `(x, v) ↦ D x v` is continuous at
`(x₀, u x₀)`, and `u x₀` is the unique maximizer at `x₀`, then `x ↦ φ x (u x)` has
Fréchet derivative `D x₀ (u x₀)` at `x₀`. -/
theorem danskin_hasFDerivAt {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace α]
    {U : Set α} (hU : IsCompact U)
    {φ : E → α → ℝ} (hφ : Continuous (Function.uncurry φ))
    {D : E → α → (E →L[ℝ] ℝ)}
    (hderiv : ∀ x, ∀ v ∈ U, HasFDerivAt (fun y => φ y v) (D x v) x)
    {u : E → α} (hu_mem : ∀ x, u x ∈ U)
    (hu_max : ∀ x, ∀ v ∈ U, φ x v ≤ φ x (u x))
    {x₀ : E} (huniq : ∀ v ∈ U, φ x₀ v = φ x₀ (u x₀) → v = u x₀)
    (hD_cont : ContinuousAt (Function.uncurry D) (x₀, u x₀)) :
    HasFDerivAt (fun x => φ x (u x)) (D x₀ (u x₀)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have htend : Tendsto u (nhds x₀) (nhds (u x₀)) :=
    danskin_maximizer_tendsto hU hφ hu_mem hu_max huniq
  -- Lower bound from differentiability at u x₀
  have hderiv_u₀ : HasFDerivAt (fun y => φ y (u x₀)) (D x₀ (u x₀)) x₀ :=
    hderiv x₀ (u x₀) (hu_mem x₀)
  have hlower_x : ∀ᶠ x in nhds x₀,
      -(ε * ‖x - x₀‖) ≤ φ x (u x₀) - φ x₀ (u x₀) - D x₀ (u x₀) (x - x₀) := by
    have hlo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hderiv_u₀)) hε
    have hshift : Tendsto (fun x : E => x - x₀) (nhds x₀) (nhds 0) := by
      simpa [sub_self] using (tendsto_id : Tendsto id (nhds x₀) (nhds x₀)).sub (tendsto_const_nhds (x := x₀))
    filter_upwards [hshift hlo] with x hx
    change ‖φ (x₀ + (x - x₀)) (u x₀) - φ x₀ (u x₀) - (D x₀ (u x₀)) (x - x₀)‖ ≤ ε * ‖x - x₀‖ at hx
    rw [add_sub_cancel] at hx
    have habs := neg_le_abs (φ x (u x₀) - φ x₀ (u x₀) - D x₀ (u x₀) (x - x₀))
    rw [Real.norm_eq_abs] at hx
    linarith
  -- Continuity of D at (x₀, u x₀) gives δ > 0 and open V ∋ u x₀
  have hD_nhds : (Function.uncurry D) ⁻¹' Metric.closedBall (D x₀ (u x₀)) ε ∈
      nhds (x₀, u x₀) :=
    hD_cont.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε)
  rw [nhds_prod_eq] at hD_nhds
  obtain ⟨S₁, hS₁, S₂, hS₂, hS_sub⟩ := Filter.mem_prod_iff.mp hD_nhds
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hS₁
  have h_u_S₂ : ∀ᶠ x in nhds x₀, u x ∈ S₂ := htend hS₂
  have h_ball : ∀ᶠ x in nhds x₀, x ∈ Metric.ball x₀ δ := Metric.ball_mem_nhds x₀ hδ_pos
  have hbound_x : ∀ᶠ x in nhds x₀,
      ‖φ x (u x) - φ x₀ (u x₀) - D x₀ (u x₀) (x - x₀)‖ ≤ ε * ‖x - x₀‖ := by
    filter_upwards [hlower_x, h_u_S₂, h_ball] with x hx_lo hx_S₂ hx_ball
    have hx_ge : -(ε * ‖x - x₀‖) ≤ φ x (u x) - φ x₀ (u x₀) - D x₀ (u x₀) (x - x₀) := by
      have hmax_x : φ x (u x₀) ≤ φ x (u x) := hu_max x (u x₀) (hu_mem x₀)
      linarith
    have hx_le : φ x (u x) - φ x₀ (u x₀) - D x₀ (u x₀) (x - x₀) ≤ ε * ‖x - x₀‖ := by
      have hmax_x₀ : φ x₀ (u x) ≤ φ x₀ (u x₀) := hu_max x₀ (u x) (hu_mem x)
      let g : E → ℝ := fun y => φ y (u x) - D x₀ (u x₀) y
      have hg_deriv : ∀ y ∈ Metric.ball x₀ δ,
          HasFDerivWithinAt g (D y (u x) - D x₀ (u x₀)) (Metric.ball x₀ δ) y := by
        intro y _
        have hd1 : HasFDerivAt (fun z => φ z (u x)) (D y (u x)) y := hderiv y (u x) (hu_mem x)
        have hd2 : HasFDerivAt (fun z => D x₀ (u x₀) z) (D x₀ (u x₀)) y :=
          (D x₀ (u x₀)).hasFDerivAt
        exact (hd1.sub hd2).hasFDerivWithinAt
      have hg_bound : ∀ y ∈ Metric.ball x₀ δ, ‖D y (u x) - D x₀ (u x₀)‖ ≤ ε := by
        intro y hy
        have hy_S₁ : y ∈ S₁ := hball_sub hy
        have hmem := hS_sub (Set.mk_mem_prod hy_S₁ hx_S₂)
        rw [Set.mem_preimage, Function.uncurry_apply_pair, Metric.mem_closedBall, dist_eq_norm] at hmem
        exact hmem
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        hg_deriv hg_bound (convex_ball x₀ δ) (Metric.mem_ball_self hδ_pos) hx_ball
      have hdiff_eq : g x - g x₀ = φ x (u x) - φ x₀ (u x) - D x₀ (u x₀) (x - x₀) := by
        dsimp [g]
        rw [map_sub]
        ring
      rw [hdiff_eq] at hmvt
      have hle_abs := le_abs_self (φ x (u x) - φ x₀ (u x) - D x₀ (u x₀) (x - x₀))
      rw [Real.norm_eq_abs] at hmvt
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx_ge, hx_le⟩
  -- Convert eventually in nhds x₀ to eventually in nhds 0 under y ↦ x₀ + y
  have hshift_back : Tendsto (fun y : E => x₀ + y) (nhds 0) (nhds x₀) := by
    simpa [add_zero] using tendsto_const_nhds.add (tendsto_id : Tendsto id (nhds (0 : E)) (nhds 0))
  filter_upwards [hshift_back hbound_x] with y hy
  simpa using hy

/-- Danskin's theorem (gradient form) for a complete real inner product space `E`. -/
theorem danskin_hasGradientAt {E α : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace α]
    {U : Set α} (hU : IsCompact U)
    {φ : E → α → ℝ} (hφ : Continuous (Function.uncurry φ))
    {g : E → α → E}
    (hgrad : ∀ x, ∀ v ∈ U, HasGradientAt (fun y => φ y v) (g x v) x)
    {u : E → α} (hu_mem : ∀ x, u x ∈ U)
    (hu_max : ∀ x, ∀ v ∈ U, φ x v ≤ φ x (u x))
    {x₀ : E} (huniq : ∀ v ∈ U, φ x₀ v = φ x₀ (u x₀) → v = u x₀)
    (hg_cont : ContinuousAt (Function.uncurry g) (x₀, u x₀)) :
    HasGradientAt (fun x => φ x (u x)) (g x₀ (u x₀)) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let D : E → α → (E →L[ℝ] ℝ) := fun x v => (InnerProductSpace.toDual ℝ E) (g x v)
  have hderiv : ∀ x, ∀ v ∈ U, HasFDerivAt (fun y => φ y v) (D x v) x := fun x v hv =>
    (hasGradientAt_iff_hasFDerivAt).mp (hgrad x v hv)
  have hD_cont : ContinuousAt (Function.uncurry D) (x₀, u x₀) := by
    have hcomp : Function.uncurry D =
        (InnerProductSpace.toDual ℝ E : E → (E →L[ℝ] ℝ)) ∘ Function.uncurry g := rfl
    rw [hcomp]
    exact (InnerProductSpace.toDual ℝ E).continuous.continuousAt.comp hg_cont
  exact danskin_hasFDerivAt hU hφ hderiv hu_mem hu_max huniq hD_cont

/-- `gradient` equation version of Danskin's theorem (`th:danskin`). -/
theorem danskin_gradient {E α : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace α]
    {U : Set α} (hU : IsCompact U)
    {φ : E → α → ℝ} (hφ : Continuous (Function.uncurry φ))
    {g : E → α → E}
    (hgrad : ∀ x, ∀ v ∈ U, HasGradientAt (fun y => φ y v) (g x v) x)
    {u : E → α} (hu_mem : ∀ x, u x ∈ U)
    (hu_max : ∀ x, ∀ v ∈ U, φ x v ≤ φ x (u x))
    {x₀ : E} (huniq : ∀ v ∈ U, φ x₀ v = φ x₀ (u x₀) → v = u x₀)
    (hg_cont : ContinuousAt (Function.uncurry g) (x₀, u x₀)) :
    gradient (fun x => φ x (u x)) x₀ = g x₀ (u x₀) :=
  (danskin_hasGradientAt hU hφ hgrad hu_mem hu_max huniq hg_cont).gradient

end Differentiability

end FedigLean.Opt
