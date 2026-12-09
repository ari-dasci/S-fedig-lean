module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Strictly Proper / Bregman Loss Interface and Squared Error Instance

This file defines the `BregmanLoss` structure over measurable spaces `YHat` and `Y`
(polymorphic over sub-σ-algebras `m ≤ m₀`), including both conditional-expectation
Bregman decomposition (`bregman_decomp`) and pointwise Bayes-act decomposition
(`pointwise_bregman`), and proves that `squaredErrorLoss` (`(yHat - y)^2`) satisfies all
`BregmanLoss` axioms (non-vacuity witness for R3).
-/

@[expose] public section

namespace FedigLean.Causal

open MeasureTheory

/-- A strictly proper loss whose Bayes act is a conditional predictor `condExpPred m Q Y`,
satisfying both `bregman_decomp` and `pointwise_bregman`. -/
structure BregmanLoss (YHat Y : Type*) [MeasurableSpace YHat] [MeasurableSpace Y] where
  /-- Pointwise loss `L(yHat, y)`. -/
  loss : YHat → Y → ℝ
  /-- Associated Bregman divergence `D_L(p, q)`. -/
  div : YHat → YHat → ℝ
  /-- Joint measurability of `loss`. -/
  loss_measurable : Measurable (Function.uncurry loss)
  /-- Joint measurability of `div`. -/
  div_measurable : Measurable (Function.uncurry div)
  /-- Nonnegativity of `D_L`. -/
  div_nonneg : ∀ p q, 0 ≤ div p q
  /-- Definiteness of `D_L`: `D_L(p, q) = 0 ↔ p = q`. -/
  div_eq_zero_iff : ∀ p q, div p q = 0 ↔ p = q
  /-- Admissibility predicate (e.g., `L²` integrability) for a predictor `g` under `(Q, Y)`. -/
  Admissible : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω → (Ω → Y) → (Ω → YHat) → Prop
  /-- Conditional Bayes predictor given sub-σ-algebra `m`. -/
  condExpPred : ∀ {Ω : Type} (_m : MeasurableSpace Ω) {_m₀ : MeasurableSpace Ω},
    Measure Ω → (Ω → Y) → (Ω → YHat)
  /-- `condExpPred m Q Y` is `m`-measurable. -/
  condExpPred_measurable : ∀ {Ω : Type} {m _m₀ : MeasurableSpace Ω}
    (Q : Measure Ω) (Y : Ω → Y), Measurable[m] (condExpPred m Q Y)
  /-- Loss is integrable for admissible predictors. -/
  loss_integrable : ∀ {Ω : Type} {_m₀ : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : Ω → Y) (g : Ω → YHat), Admissible Q Y g → Integrable (fun ω => loss (g ω) (Y ω)) Q
  /-- Divergence is integrable for pairs of admissible predictors. -/
  div_integrable : ∀ {Ω : Type} {_m₀ : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : Ω → Y) (g₁ g₂ : Ω → YHat),
    Admissible Q Y g₁ → Admissible Q Y g₂ → Integrable (fun ω => div (g₁ ω) (g₂ ω)) Q
  /-- Bregman excess-risk decomposition for `m`-measurable admissible predictors `g`. -/
  bregman_decomp : ∀ {Ω : Type} {m m₀ : MeasurableSpace Ω} (_hm : m ≤ m₀)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (Y : Ω → Y) (g : Ω → YHat),
    Measurable[m] g → Admissible Q Y g → Admissible Q Y (condExpPred m Q Y) →
    (∫ ω, loss (g ω) (Y ω) ∂Q) - (∫ ω, loss (condExpPred m Q Y ω) (Y ω) ∂Q) =
      ∫ ω, div (condExpPred m Q Y ω) (g ω) ∂Q
  /-- Pointwise Bayes act of a distribution `μ` on `Y`. -/
  bayesAct : Measure Y → YHat
  /-- Pointwise admissibility predicate for `(μ, yHat)`. -/
  PointwiseAdmissible : Measure Y → YHat → Prop
  /-- Pointwise Bregman decomposition on a probability measure `μ : Measure Y`. -/
  pointwise_bregman : ∀ (μ : Measure Y) [IsProbabilityMeasure μ] (yHat : YHat),
    PointwiseAdmissible μ yHat →
    (∫ y, loss yHat y ∂μ) - (∫ y, loss (bayesAct μ) y ∂μ) = div (bayesAct μ) yHat

/-- Concrete instance of `BregmanLoss`: squared error `(yHat - y)^2` with `L²` admissibility,
conditional expectation `Q[Y | m]`, and pointwise mean `∫ y, y ∂μ`. -/
noncomputable def squaredErrorLoss : BregmanLoss ℝ ℝ where
  loss yHat y := (yHat - y) ^ 2
  div p q := (p - q) ^ 2
  loss_measurable := (measurable_fst.sub measurable_snd).pow_const 2
  div_measurable := (measurable_fst.sub measurable_snd).pow_const 2
  div_nonneg p q := sq_nonneg (p - q)
  div_eq_zero_iff p q := by rw [sq_eq_zero_iff, sub_eq_zero]
  Admissible Q Y g := MemLp Y 2 Q ∧ MemLp g 2 Q
  condExpPred := fun {Ω} m {_m₀} Q Y => Q[Y | m]
  condExpPred_measurable := fun {_Ω _m _m₀} _Q _Y => stronglyMeasurable_condExp.measurable
  loss_integrable := fun {_Ω _m₀} _Q _ _Y _g h => (h.2.sub h.1).integrable_sq
  div_integrable := fun {_Ω _m₀} _Q _ _Y _g₁ _g₂ h₁ h₂ => (h₁.2.sub h₂.2).integrable_sq
  bregman_decomp := fun {Ω m m₀} hm Q _ Y g hg_meas hg_adm hη_adm => by
    let η : Ω → ℝ := Q[Y | m]
    have hY2 : MemLp Y 2 Q := hg_adm.1
    have hg2 : MemLp g 2 Q := hg_adm.2
    have hη2 : MemLp η 2 Q := hη_adm.2
    have hY1 : Integrable Y Q := hY2.integrable (by norm_num)
    have hg_sub_η2 : MemLp (fun ω => g ω - η ω) 2 Q := hg2.sub hη2
    have h_int_mul_Y : Integrable (fun ω => (g ω - η ω) * Y ω) Q :=
      hg_sub_η2.integrable_mul hY2
    have h_int_mul_η : Integrable (fun ω => (g ω - η ω) * η ω) Q :=
      hg_sub_η2.integrable_mul hη2
    have h_sm : StronglyMeasurable[m] (fun ω => g ω - η ω) :=
      hg_meas.stronglyMeasurable.sub stronglyMeasurable_condExp
    have hce : Q[(fun ω => (g ω - η ω) * Y ω) | m] =ᵐ[Q]
        fun ω => (g ω - η ω) * η ω :=
      condExp_mul_of_stronglyMeasurable_left h_sm h_int_mul_Y hY1
    have hint_eq : ∫ ω, (g ω - η ω) * Y ω ∂Q = ∫ ω, (g ω - η ω) * η ω ∂Q := by
      calc ∫ ω, (g ω - η ω) * Y ω ∂Q
          = ∫ ω, Q[(fun ω => (g ω - η ω) * Y ω) | m] ω ∂Q := (integral_condExp hm).symm
        _ = ∫ ω, (g ω - η ω) * η ω ∂Q := integral_congr_ae hce
    have h_ortho : ∫ ω, 2 * ((g ω - η ω) * (η ω - Y ω)) ∂Q = 0 := by
      have h_sub_eq : (fun ω => 2 * ((g ω - η ω) * (η ω - Y ω))) =
          fun ω => 2 * ((g ω - η ω) * η ω - (g ω - η ω) * Y ω) := by
        ext ω; ring
      rw [h_sub_eq, integral_const_mul, integral_sub h_int_mul_η h_int_mul_Y, hint_eq, sub_self,
        mul_zero]
    have h_alg : (fun ω => (g ω - Y ω) ^ 2 - (η ω - Y ω) ^ 2) =
        fun ω => (η ω - g ω) ^ 2 + 2 * ((g ω - η ω) * (η ω - Y ω)) := by
      ext ω; ring
    have h_int_loss_g : Integrable (fun ω => (g ω - Y ω) ^ 2) Q := (hg2.sub hY2).integrable_sq
    have h_int_loss_η : Integrable (fun ω => (η ω - Y ω) ^ 2) Q := (hη2.sub hY2).integrable_sq
    have h_int_div : Integrable (fun ω => (η ω - g ω) ^ 2) Q := (hη2.sub hg2).integrable_sq
    have h_int_cross : Integrable (fun ω => 2 * ((g ω - η ω) * (η ω - Y ω))) Q :=
      ((h_int_mul_η.sub h_int_mul_Y).const_mul 2).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
    rw [← integral_sub h_int_loss_g h_int_loss_η, h_alg, integral_add h_int_div h_int_cross,
      h_ortho, add_zero]
  bayesAct := fun μ => ∫ y, y ∂μ
  PointwiseAdmissible := fun μ _ => MemLp (id : ℝ → ℝ) 2 μ
  pointwise_bregman := fun μ _ yHat hadm => by
    let c : ℝ := ∫ y, y ∂μ
    have hid2 : MemLp (id : ℝ → ℝ) 2 μ := hadm
    have hid1 : Integrable (id : ℝ → ℝ) μ := hid2.integrable (by norm_num)
    have hc2 : MemLp (fun _ : ℝ => c) 2 μ := memLp_const c
    have hyHat2 : MemLp (fun _ : ℝ => yHat) 2 μ := memLp_const yHat
    have h_int1 : Integrable (fun y => (yHat - y) ^ 2) μ := (hyHat2.sub hid2).integrable_sq
    have h_int2 : Integrable (fun y => (c - y) ^ 2) μ := (hc2.sub hid2).integrable_sq
    have h_int_const : Integrable (fun _ : ℝ => (c - yHat) ^ 2) μ := integrable_const _
    have h_int_cross : Integrable (fun y => 2 * (yHat - c) * (c - y)) μ :=
      ((integrable_const c).sub hid1).const_mul (2 * (yHat - c)) |>.congr
        (Filter.Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply, id_eq])
    have h_alg : (fun y => (yHat - y) ^ 2 - (c - y) ^ 2) =
        fun y => (c - yHat) ^ 2 + 2 * (yHat - c) * (c - y) := by
      ext y; ring
    have h_cross_zero : ∫ y, 2 * (yHat - c) * (c - y) ∂μ = 0 := by
      have h_eq : (fun y => 2 * (yHat - c) * (c - y)) =
          fun y => (2 * (yHat - c)) * (c - y) := rfl
      have hsub : ∫ y, c - y ∂μ = (∫ _ : ℝ, c ∂μ) - ∫ y, y ∂μ :=
        integral_sub (integrable_const c) hid1
      rw [h_eq, integral_const_mul, hsub, integral_const, smul_eq_mul]
      simp [c]
    rw [← integral_sub h_int1 h_int2, h_alg, integral_add h_int_const h_int_cross, h_cross_zero,
      add_zero, integral_const, smul_eq_mul]
    simp [c]

end FedigLean.Causal
