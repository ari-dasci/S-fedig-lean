module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Monoid

/-!
# Shifted / Extended Simplex and Euclidean Projection

This file defines the extended simplex
`Δ_K(lam_min) = { lam : EuclideanSpace ℝ (Fin K) | ∑ i, lam i = 1 ∧ ∀ i, lam_min ≤ lam i }`,
proves its basic topological and geometric properties (nonemptiness, convexity, closedness,
compactness, coordinate upper bound, and `ℓ₁`-norm bound), and constructs the 1-Lipschitz
Euclidean projection onto it.
-/

@[expose] public section

namespace FedigLean.Common

open scoped BigOperators

section Definitions

/-- The extended simplex `Δ_K(lam_min)` in `EuclideanSpace ℝ (Fin K)`. -/
def extendedSimplex (K : ℕ) (lam_min : ℝ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {lam | (∑ i : Fin K, lam i) = 1 ∧ ∀ i : Fin K, lam_min ≤ lam i}

/-- Relative interior of the extended simplex `Δ_K(lam_min)`. -/
def inRelIntExtendedSimplex (K : ℕ) (lam_min : ℝ) (lam : EuclideanSpace ℝ (Fin K)) : Prop :=
  (∑ i : Fin K, lam i) = 1 ∧ ∀ i : Fin K, lam_min < lam i

lemma mem_extendedSimplex_iff {K : ℕ} {lam_min : ℝ} {lam : EuclideanSpace ℝ (Fin K)} :
    lam ∈ extendedSimplex K lam_min ↔ (∑ i : Fin K, lam i) = 1 ∧ ∀ i : Fin K, lam_min ≤ lam i :=
  Iff.rfl

lemma inRelIntExtendedSimplex_subset {K : ℕ} {lam_min : ℝ} {lam : EuclideanSpace ℝ (Fin K)}
    (h : inRelIntExtendedSimplex K lam_min lam) : lam ∈ extendedSimplex K lam_min :=
  ⟨h.1, fun i => le_of_lt (h.2 i)⟩

end Definitions

section Geometry

lemma extendedSimplex_nonempty {K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 1 / (K : ℝ)) :
    (extendedSimplex K lam_min).Nonempty := by
  let u : EuclideanSpace ℝ (Fin K) := (WithLp.equiv 2 (Fin K → ℝ)).symm (fun _ => 1 / (K : ℝ))
  refine ⟨u, ?_, ?_⟩
  · have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
    simp [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKne]
  · intro i
    simpa [u] using hmin

lemma extendedSimplex_convex (K : ℕ) (lam_min : ℝ) : Convex ℝ (extendedSimplex K lam_min) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1, hy.1, mul_one, hab]
  · intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc lam_min = (a + b) * lam_min := by rw [hab, one_mul]
      _ = a * lam_min + b * lam_min := add_mul a b lam_min
      _ ≤ a * x i + b * y i := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
          (mul_le_mul_of_nonneg_left (hy.2 i) hb)

lemma extendedSimplex_isClosed (K : ℕ) (lam_min : ℝ) : IsClosed (extendedSimplex K lam_min) := by
  have hsum : IsClosed {lam : EuclideanSpace ℝ (Fin K) | (∑ i : Fin K, lam i) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hcoord : IsClosed {lam : EuclideanSpace ℝ (Fin K) | ∀ i : Fin K, lam_min ≤ lam i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  exact hsum.inter hcoord

lemma extendedSimplex_coord_le {K : ℕ} {lam_min : ℝ} (_hmin : lam_min ≤ 0)
    {lam : EuclideanSpace ℝ (Fin K)} (hlam : lam ∈ extendedSimplex K lam_min) (i : Fin K) :
    lam i ≤ 1 - ((K : ℝ) - 1) * lam_min := by
  have hsplit : lam i + ∑ j ∈ Finset.univ.erase i, lam j = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hlam.1
  have hsum_lb : ((K : ℝ) - 1) * lam_min ≤ ∑ j ∈ Finset.univ.erase i, lam j := by
    have hcard : (Finset.univ.erase i : Finset (Fin K)).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hle : ∑ _j ∈ Finset.univ.erase i, lam_min ≤ ∑ j ∈ Finset.univ.erase i, lam j :=
      Finset.sum_le_sum fun j _ => hlam.2 j
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hle
    by_cases hK : K = 0
    · exact Fin.elim0 (hK ▸ i)
    · have hK1 : 1 ≤ K := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hK)
      rwa [Nat.cast_sub hK1, Nat.cast_one] at hle
  linarith

lemma extendedSimplex_isCompact {K : ℕ} {lam_min : ℝ} (_hK : 0 < K) (hmin : lam_min ≤ 0) :
    IsCompact (extendedSimplex K lam_min) := by
  refine Metric.isCompact_of_isClosed_isBounded (extendedSimplex_isClosed K lam_min) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin K))]
  let B : ℝ := max |lam_min| |1 - ((K : ℝ) - 1) * lam_min|
  refine ⟨Real.sqrt (K : ℝ) * B, fun lam hlam => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hB_nonneg : 0 ≤ B := le_max_of_le_left (abs_nonneg _)
  have hcoord : ∀ i : Fin K, |lam i| ≤ B := fun i => by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -B ≤ -|lam_min| := neg_le_neg (le_max_left _ _)
      have h2 : -|lam_min| ≤ lam_min := neg_abs_le _
      linarith [hlam.2 i]
    · have h1 : lam i ≤ 1 - ((K : ℝ) - 1) * lam_min := extendedSimplex_coord_le hmin hlam i
      have h2 : 1 - ((K : ℝ) - 1) * lam_min ≤ |1 - ((K : ℝ) - 1) * lam_min| := le_abs_self _
      exact le_trans (le_trans h1 h2) (le_max_right _ _)
  have hsq : ‖lam‖ ^ 2 ≤ (Real.sqrt (K : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin K, ‖lam i‖ ^ 2
        = ∑ i : Fin K, |lam i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin K, B ^ 2 := Finset.sum_le_sum fun i _ =>
          sq_le_sq' (by linarith [abs_nonneg (lam i), hcoord i]) (hcoord i)
      _ = (K : ℝ) * B ^ 2 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt (K : ℝ) * B) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  have hnonneg : 0 ≤ Real.sqrt (K : ℝ) * B := mul_nonneg (Real.sqrt_nonneg _) hB_nonneg
  exact le_of_sq_le_sq hsq hnonneg

lemma extendedSimplex_l1_bound {K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {lam : EuclideanSpace ℝ (Fin K)} (hlam : lam ∈ extendedSimplex K lam_min) :
    ∑ i : Fin K, |lam i| ≤ 1 + 2 * ((K : ℝ) - 1) * |lam_min| := by
  have hpos_exists : ∃ i₀ : Fin K, 0 < lam i₀ := by
    by_contra hnone
    push Not at hnone
    have hsum_le : ∑ i : Fin K, lam i ≤ 0 := Finset.sum_nonpos fun i _ => hnone i
    linarith [hlam.1]
  rcases hpos_exists with ⟨i₀, hi₀⟩
  have habs_eq : ∀ x : ℝ, |x| = x + 2 * max (-x) 0 := fun x => by
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    · rw [abs_of_nonneg hx, max_eq_right (neg_nonpos.mpr hx)]; ring
  have hsum_abs : ∑ i : Fin K, |lam i| = 1 + 2 * ∑ i : Fin K, max (-lam i) 0 := by
    simp_rw [habs_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hlam.1]
  rw [hsum_abs]
  have hmax_i₀ : max (-lam i₀) 0 = 0 := max_eq_right (neg_nonpos.mpr (le_of_lt hi₀))
  have hsum_neg : ∑ i : Fin K, max (-lam i) 0 ≤ ((K : ℝ) - 1) * |lam_min| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hmax_i₀, zero_add]
    have hle : ∑ i ∈ Finset.univ.erase i₀, max (-lam i) 0 ≤
        ∑ _i ∈ Finset.univ.erase i₀, |lam_min| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [max_le_iff]
      refine ⟨?_, abs_nonneg _⟩
      have h1 : -lam i ≤ -lam_min := neg_le_neg (hlam.2 i)
      have h2 : -lam_min = |lam_min| := (abs_of_nonpos hmin).symm
      linarith
    have hcard : (Finset.univ.erase i₀ : Finset (Fin K)).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hle
    have hK1 : 1 ≤ K := hK
    rwa [Nat.cast_sub hK1, Nat.cast_one] at hle
  linarith

end Geometry

section Projection

lemma exists_proj_extendedSimplex {K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (x : EuclideanSpace ℝ (Fin K)) :
    ∃ p ∈ extendedSimplex K lam_min, ∀ q ∈ extendedSimplex K lam_min, ‖x - p‖ ≤ ‖x - q‖ := by
  have hne : (extendedSimplex K lam_min).Nonempty :=
    extendedSimplex_nonempty hK (le_trans hmin (by positivity))
  have hcomp : IsCompact (extendedSimplex K lam_min) := extendedSimplex_isCompact hK hmin
  have hcont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin K) => ‖x - q‖) (extendedSimplex K lam_min) :=
    (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨p, hp, hmin_on⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨p, hp, fun q hq => hmin_on hq⟩

lemma proj_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x p : E} (hp : p ∈ S)
    (hmin : ∀ q ∈ S, ‖x - p‖ ≤ ‖x - q‖) :
    ∀ q ∈ S, @inner ℝ E _ (x - p) (q - p) ≤ 0 := by
  intro q hq
  by_contra hpos
  push Not at hpos
  have hnorm_diff : ‖q - p‖ ^ 2 > 0 := by
    have hne : q - p ≠ 0 := by
      intro h0
      rw [h0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  let t : ℝ := min 1 ((@inner ℝ E _ (x - p) (q - p)) / ‖q - p‖ ^ 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hnorm_diff)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_bound : t * ‖q - p‖ ^ 2 ≤ @inner ℝ E _ (x - p) (q - p) := by
    have := min_le_right (1 : ℝ) ((@inner ℝ E _ (x - p) (q - p)) / ‖q - p‖ ^ 2)
    exact (le_div_iff₀ hnorm_diff).mp this
  let qt : E := (1 - t) • p + t • q
  have hqt : qt ∈ S := hS hp hq (sub_nonneg.mpr ht_le_one) (le_of_lt ht_pos) (sub_add_cancel 1 t)
  have hdiff : x - qt = (x - p) - t • (q - p) := by
    dsimp [qt]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hsq_le : ‖x - p‖ ^ 2 ≤ ‖x - qt‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - p), norm_nonneg (x - qt)]) (hmin qt hqt)
  have hsq_exp : ‖x - qt‖ ^ 2 =
      ‖x - p‖ ^ 2 - 2 * t * @inner ℝ E _ (x - p) (q - p) + t ^ 2 * ‖q - p‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
    ring
  rw [hsq_exp] at hsq_le
  have hlt : t ^ 2 * ‖q - p‖ ^ 2 < 2 * t * @inner ℝ E _ (x - p) (q - p) := by
    have h1 : t ^ 2 * ‖q - p‖ ^ 2 = t * (t * ‖q - p‖ ^ 2) := by ring
    have h2 : t * (t * ‖q - p‖ ^ 2) ≤ t * @inner ℝ E _ (x - p) (q - p) :=
      mul_le_mul_of_nonneg_left ht_bound (le_of_lt ht_pos)
    linarith [mul_pos ht_pos hpos]
  linarith

lemma proj_dist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x₁ x₂ p₁ p₂ : E}
    (hp₁ : p₁ ∈ S) (hmin₁ : ∀ q ∈ S, ‖x₁ - p₁‖ ≤ ‖x₁ - q‖)
    (hp₂ : p₂ ∈ S) (hmin₂ : ∀ q ∈ S, ‖x₂ - p₂‖ ≤ ‖x₂ - q‖) :
    ‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖ := by
  have h1 : @inner ℝ E _ (x₁ - p₁) (p₂ - p₁) ≤ 0 := proj_inner_le hS hp₁ hmin₁ p₂ hp₂
  have h2 : @inner ℝ E _ (x₂ - p₂) (p₁ - p₂) ≤ 0 := proj_inner_le hS hp₂ hmin₂ p₁ hp₁
  have hsum : @inner ℝ E _ (p₁ - p₂) (p₁ - p₂) ≤ @inner ℝ E _ (x₁ - x₂) (p₁ - p₂) := by
    have hid : @inner ℝ E _ (x₁ - p₁) (p₂ - p₁) + @inner ℝ E _ (x₂ - p₂) (p₁ - p₂) =
        @inner ℝ E _ (p₁ - p₂) (p₁ - p₂) - @inner ℝ E _ (x₁ - x₂) (p₁ - p₂) := by
      rw [show p₂ - p₁ = -(p₁ - p₂) from by abel, inner_neg_right, ← inner_neg_left, ← inner_add_left]
      have hvec : -(x₁ - p₁) + (x₂ - p₂) = (p₁ - p₂) - (x₁ - x₂) := by abel
      rw [hvec, inner_sub_left]
    linarith
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖p₁ - p₂‖ := by
    rw [real_inner_self_eq_norm_sq] at hsum
    exact le_trans hsum (real_inner_le_norm (x₁ - x₂) (p₁ - p₂))
  by_cases hp : p₁ - p₂ = 0
  · rw [hp, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr hp
    exact le_of_mul_le_mul_right (by linarith [sq (‖p₁ - p₂‖)]) hpos

lemma proj_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x p₁ p₂ : E}
    (hp₁ : p₁ ∈ S) (hmin₁ : ∀ q ∈ S, ‖x - p₁‖ ≤ ‖x - q‖)
    (hp₂ : p₂ ∈ S) (hmin₂ : ∀ q ∈ S, ‖x - p₂‖ ≤ ‖x - q‖) :
    p₁ = p₂ := by
  have h := proj_dist_le hS hp₁ hmin₁ hp₂ hmin₂
  rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- Euclidean projection onto `extendedSimplex K lam_min`. -/
noncomputable def projExtendedSimplex {K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  Classical.choose (exists_proj_extendedSimplex hK hmin x)

lemma projExtendedSimplex_mem {K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (x : EuclideanSpace ℝ (Fin K)) :
    projExtendedSimplex hK hmin x ∈ extendedSimplex K lam_min :=
  (Classical.choose_spec (exists_proj_extendedSimplex hK hmin x)).1

lemma projExtendedSimplex_min {K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    (x : EuclideanSpace ℝ (Fin K)) :
    ∀ q ∈ extendedSimplex K lam_min, ‖x - projExtendedSimplex hK hmin x‖ ≤ ‖x - q‖ :=
  (Classical.choose_spec (exists_proj_extendedSimplex hK hmin x)).2

lemma projExtendedSimplex_eq_of_min {K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0)
    {x p : EuclideanSpace ℝ (Fin K)} (hp : p ∈ extendedSimplex K lam_min)
    (hmin_p : ∀ q ∈ extendedSimplex K lam_min, ‖x - p‖ ≤ ‖x - q‖) :
    projExtendedSimplex hK hmin x = p :=
  proj_unique (extendedSimplex_convex K lam_min)
    (projExtendedSimplex_mem hK hmin x) (projExtendedSimplex_min hK hmin x) hp hmin_p

lemma projExtendedSimplex_lipschitz {K : ℕ} {lam_min : ℝ} (hK : 0 < K) (hmin : lam_min ≤ 0) :
    LipschitzWith 1 (projExtendedSimplex hK hmin) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact proj_dist_le (extendedSimplex_convex K lam_min)
    (projExtendedSimplex_mem hK hmin x₁) (projExtendedSimplex_min hK hmin x₁)
    (projExtendedSimplex_mem hK hmin x₂) (projExtendedSimplex_min hK hmin x₂)

end Projection

end FedigLean.Common
