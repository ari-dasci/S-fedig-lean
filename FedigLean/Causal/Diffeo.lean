module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Diffeomorphisms onto Their Image (`DiffeoOntoImage`)

This file defines `DiffeoOntoImage S` for a smooth map `toFun : E → F` on `S : Set E`
with smooth inverse `invFun : F → E` on `toFun '' S` and global measurability of both maps,
along with composition, left-cancellation (`κ := (ψ̂*)⁻¹ ∘ ψ` for Corollary 1),
σ-algebra `comap` invariance, and `ContinuousLinearEquiv` instances.
-/

@[expose] public section

namespace FedigLean.Causal

open MeasureTheory

/-- A smooth map `toFun : E → F` on `S : Set E` that is a diffeomorphism onto its image
`toFun '' S`, packaged with a global measurable inverse `invFun : F → E`. -/
structure DiffeoOntoImage {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (S : Set E) where
  toFun : E → F
  invFun : F → E
  left_inv : ∀ x ∈ S, invFun (toFun x) = x
  smooth_to : ContDiffOn ℝ ⊤ toFun S
  smooth_inv : ContDiffOn ℝ ⊤ invFun (toFun '' S)
  measurable_to : Measurable toFun
  measurable_inv : Measurable invFun

namespace DiffeoOntoImage

section Basic

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]

lemma right_inv {S : Set E} (f : DiffeoOntoImage (E := E) (F := F) S)
    {y : F} (hy : y ∈ f.toFun '' S) : f.toFun (f.invFun y) = y := by
  rcases hy with ⟨x, hx, rfl⟩
  rw [f.left_inv x hx]

lemma invFun_mem {S : Set E} (f : DiffeoOntoImage (E := E) (F := F) S)
    {y : F} (hy : y ∈ f.toFun '' S) : f.invFun y ∈ S := by
  rcases hy with ⟨x, hx, rfl⟩
  rw [f.left_inv x hx]
  exact hx

lemma injOn {S : Set E} (f : DiffeoOntoImage (E := E) (F := F) S) :
    Set.InjOn f.toFun S := by
  intro x₁ hx₁ x₂ hx₂ heq
  calc x₁ = f.invFun (f.toFun x₁) := (f.left_inv x₁ hx₁).symm
    _ = f.invFun (f.toFun x₂) := by rw [heq]
    _ = x₂ := f.left_inv x₂ hx₂

lemma injective_of_univ (f : DiffeoOntoImage (E := E) (F := F) Set.univ) :
    Function.Injective f.toFun := fun x₁ x₂ heq =>
  f.injOn (Set.mem_univ x₁) (Set.mem_univ x₂) heq

lemma continuousOn_to {S : Set E} (f : DiffeoOntoImage (E := E) (F := F) S) :
    ContinuousOn f.toFun S :=
  f.smooth_to.continuousOn

lemma continuousOn_inv {S : Set E} (f : DiffeoOntoImage (E := E) (F := F) S) :
    ContinuousOn f.invFun (f.toFun '' S) :=
  f.smooth_inv.continuousOn

end Basic

section SigmaAlgebra

lemma comap_eq_self {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [mE : MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [mF : MeasurableSpace F]
    (f : DiffeoOntoImage (E := E) (F := F) Set.univ) :
    MeasurableSpace.comap f.toFun mF = mE := by
  refine le_antisymm f.measurable_to.comap_le ?_
  intro s hs
  refine ⟨f.invFun ⁻¹' s, f.measurable_inv hs, ?_⟩
  ext x
  simp [f.left_inv x (Set.mem_univ x)]

end SigmaAlgebra

section Combinators

/-- Identity diffeomorphism on `S : Set E`. -/
def id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (S : Set E) : DiffeoOntoImage (E := E) (F := E) S where
  toFun := _root_.id
  invFun := _root_.id
  left_inv _ _ := rfl
  smooth_to := contDiffOn_id
  smooth_inv := contDiffOn_id
  measurable_to := measurable_id
  measurable_inv := measurable_id

/-- Composition of two diffeomorphisms onto their images. -/
def comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    {S : Set E} {T : Set F}
    (g : DiffeoOntoImage (E := F) (F := G) T)
    (f : DiffeoOntoImage (E := E) (F := F) S)
    (hsub : f.toFun '' S ⊆ T) :
    DiffeoOntoImage (E := E) (F := G) S where
  toFun := g.toFun ∘ f.toFun
  invFun := f.invFun ∘ g.invFun
  left_inv x hx := by
    dsimp [Function.comp_def]
    rw [g.left_inv (f.toFun x) (hsub ⟨x, hx, rfl⟩), f.left_inv x hx]
  smooth_to := ContDiffOn.comp g.smooth_to f.smooth_to (fun _ hx => hsub ⟨_, hx, rfl⟩)
  smooth_inv := by
    have himg : (g.toFun ∘ f.toFun) '' S ⊆ g.toFun '' T := by
      rintro z ⟨x, hx, rfl⟩
      exact ⟨f.toFun x, hsub ⟨x, hx, rfl⟩, rfl⟩
    refine ContDiffOn.comp f.smooth_inv (g.smooth_inv.mono himg) ?_
    rintro y ⟨x, hx, rfl⟩
    dsimp [Function.comp_def]
    rw [g.left_inv (f.toFun x) (hsub ⟨x, hx, rfl⟩)]
    exact ⟨x, hx, rfl⟩
  measurable_to := g.measurable_to.comp f.measurable_to
  measurable_inv := f.measurable_inv.comp g.measurable_inv

/-- Left-cancellation diffeomorphism `κ := f⁻¹ ∘ g` when `g '' S_c ⊆ f '' S_Φ`.
Used in Corollary 1 Part 3 (`κ := (ψ̂*)⁻¹ ∘ ψ`). -/
def leftCancel {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    {S_c : Set E} {S_Φ : Set F}
    (g : DiffeoOntoImage (E := E) (F := G) S_c)
    (f : DiffeoOntoImage (E := F) (F := G) S_Φ)
    (hsub : g.toFun '' S_c ⊆ f.toFun '' S_Φ) :
    DiffeoOntoImage (E := E) (F := F) S_c where
  toFun := f.invFun ∘ g.toFun
  invFun := g.invFun ∘ f.toFun
  left_inv x hx := by
    dsimp [Function.comp_def]
    rw [f.right_inv (hsub ⟨x, hx, rfl⟩), g.left_inv x hx]
  smooth_to := ContDiffOn.comp (f.smooth_inv.mono hsub) g.smooth_to (fun _ hx => ⟨_, hx, rfl⟩)
  smooth_inv := by
    have himg1 : (f.invFun ∘ g.toFun) '' S_c ⊆ S_Φ := by
      rintro y ⟨x, hx, rfl⟩
      exact f.invFun_mem (hsub ⟨x, hx, rfl⟩)
    have himg2 : Set.MapsTo f.toFun ((f.invFun ∘ g.toFun) '' S_c) (g.toFun '' S_c) := by
      rintro y ⟨x, hx, rfl⟩
      dsimp [Function.comp_def]
      rw [f.right_inv (hsub ⟨x, hx, rfl⟩)]
      exact ⟨x, hx, rfl⟩
    exact ContDiffOn.comp g.smooth_inv (f.smooth_to.mono himg1) himg2
  measurable_to := f.measurable_inv.comp g.measurable_to
  measurable_inv := g.measurable_inv.comp f.measurable_to

/-- Every `ContinuousLinearEquiv` over `ℝ` between Borel spaces is a `DiffeoOntoImage`. -/
def ofContinuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (S : Set E) : DiffeoOntoImage (E := E) (F := F) S where
  toFun := e
  invFun := e.symm
  left_inv x _ := e.symm_apply_apply x
  smooth_to := e.contDiff.contDiffOn
  smooth_inv := e.symm.contDiff.contDiffOn
  measurable_to := e.continuous.measurable
  measurable_inv := e.symm.continuous.measurable

end Combinators

end DiffeoOntoImage

end FedigLean.Causal
