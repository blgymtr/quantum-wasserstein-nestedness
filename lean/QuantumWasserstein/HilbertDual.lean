/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import QuantumWasserstein.DiagonalCalculus

/-! The continuous dual, with its Riesz inner product and transpose. -/

set_option autoImplicit false

namespace QuantumWasserstein

open InnerProductSpace
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

/-- The orders are reversed in the Riesz expression because Riesz is conjugate-linear. -/
instance hilbertDualInnerProduct : InnerProductSpace ℂ (StrongDual ℂ H) where
  inner f g := inner ℂ ((toDual ℂ H).symm g) ((toDual ℂ H).symm f)
  norm_sq_eq_re_inner f := by
    change ‖f‖ ^ 2 = RCLike.re (inner ℂ ((toDual ℂ H).symm f) ((toDual ℂ H).symm f))
    simp only [inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  conj_inner_symm f g := inner_conj_symm _ _
  add_left f g h := by
    change inner ℂ ((toDual ℂ H).symm h) ((toDual ℂ H).symm (f+g)) = _
    rw [map_add, inner_add_right]
  smul_left f g c := by
    change inner ℂ ((toDual ℂ H).symm g) ((toDual ℂ H).symm (c • f)) = _
    rw [map_smulₛₗ, inner_smul_right]

/-- Transpose by precomposition on the continuous dual. -/
def opTranspose (a : H →L[ℂ] H) : StrongDual ℂ H →L[ℂ] StrongDual ℂ H :=
  (compL ℂ H H ℂ).flip a

omit [CompleteSpace H] in
@[simp] theorem opTranspose_apply (a : H →L[ℂ] H) (f : StrongDual ℂ H) (x : H) :
    opTranspose a f x = f (a x) := rfl

theorem opTranspose_selfAdjoint {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (opTranspose a) := by
  have h (f : StrongDual ℂ H) :
      (toDual ℂ H).symm (opTranspose a f) = a ((toDual ℂ H).symm f) := by
    apply ext_inner_right ℂ
    intro x
    rw [toDual_symm_apply, opTranspose_apply, ← toDual_symm_apply (x := a x)]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha) _ _).symm
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change inner ℂ ((toDual ℂ H).symm g) ((toDual ℂ H).symm (opTranspose a f)) =
    inner ℂ ((toDual ℂ H).symm (opTranspose a g)) ((toDual ℂ H).symm f)
  rw [h f, h g]
  exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha) _ _).symm

omit [CompleteSpace H] in
theorem opTranspose_diagonal {ι : Type*} [Fintype ι] (P : ι → H →L[ℂ] H) (x : ι → ℝ) :
    opTranspose (diagonal P x) = diagonal (fun i => opTranspose (P i)) x := by
  ext1 f
  ext1 v
  simp [diagonal, Complex.real_smul, map_sum]

theorem ProjectionResolution.transpose {ι : Type*} [Fintype ι] {P : ι → H →L[ℂ] H}
    (hP : ProjectionResolution P) : ProjectionResolution (fun i => opTranspose (P i)) := by
  refine ⟨fun i => opTranspose_selfAdjoint (hP.star_eq i), ?_, ?_, ?_⟩
  · intro i
    ext1 f
    ext1 x
    change f ((P i * P i) x) = f (P i x)
    rw [hP.idempotent]
  · intro i j hij
    ext1 f
    ext1 x
    change f ((P j * P i) x) = 0
    rw [hP.orthogonal j i hij.symm, zero_apply, map_zero]
  · ext1 f
    ext1 x
    simp only [ContinuousLinearMap.sum_apply, opTranspose_apply]
    change (∑ i, f (P i x)) = f x
    rw [← map_sum, ← ContinuousLinearMap.sum_apply, hP.total]
    rfl

end
end QuantumWasserstein
