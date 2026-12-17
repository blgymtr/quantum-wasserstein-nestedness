/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.LinearAlgebra.Lagrange

/-! Real functional calculus on a finite resolution of the identity. -/

set_option autoImplicit false

namespace QuantumWasserstein
open scoped BigOperators

variable {ι A : Type*} [Fintype ι] [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]

/-- The equations for a finite orthogonal projection resolution of 1. -/
structure ProjectionResolution (P : ι → A) : Prop where
  star_eq : ∀ i, star (P i) = P i
  idempotent : ∀ i, P i * P i = P i
  orthogonal : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ i, P i = 1

noncomputable section

def diagonal (P : ι → A) (x : ι → ℝ) : A := ∑ i, x i • P i

def diagonalStarAlgHom {P : ι → A} (hP : ProjectionResolution P) : (ι → ℝ) →⋆ₐ[ℝ] A where
  toFun := diagonal P
  map_one' := by simpa [diagonal] using hP.total
  map_zero' := by simp [diagonal]
  map_add' x y := by simp [diagonal, add_smul, Finset.sum_add_distrib]
  map_mul' x y := by
    classical
    unfold diagonal
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp [hP.idempotent, smul_smul, mul_comm]
    · intro j _ hji
      simp [hP.orthogonal i j hji.symm]
    · simp
  commutes' c := by simp [diagonal, ← Finset.smul_sum, hP.total, Algebra.algebraMap_eq_smul_one]
  map_star' x := by simp [diagonal, star_sum, star_smul, hP.star_eq]

theorem continuous_diagonalStarAlgHom {P : ι → A} (hP : ProjectionResolution P) :
    Continuous (diagonalStarAlgHom hP) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

variable [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- Evaluation of every continuous real function in the same diagonal algebra. -/
theorem cfc_diagonal {P : ι → A} (hP : ProjectionResolution P) {f : ℝ → ℝ}
    (_hf : Continuous f) (x : ι → ℝ) :
    cfc f (diagonal P x) = diagonal P fun i => f (x i) := by
  classical
  let φ := diagonalStarAlgHom hP
  let s := Finset.univ.image x
  let g := Lagrange.interpolate s (fun r : ℝ => r) f
  have hg (i : ι) : g.eval (x i) = f (x i) :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id (↑s : Set ℝ))
      (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have h₁ : IsSelfAdjoint x := by show star x = x; ext; simp
  have h₂ : IsSelfAdjoint (φ x) := h₁.map φ
  have hs : spectrum ℝ (φ x) ⊆ Set.range x := by
    refine (AlgHom.spectrum_apply_subset φ.toAlgHom x).trans ?_
    rw [Pi.spectrum_eq]
    intro r hr
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
    have hspec : spectrum ℝ (x i) = {x i} := by
      simpa using (spectrum.scalar_eq (A := ℝ) (x i))
    exact ⟨i, (Set.mem_singleton_iff.mp (hspec ▸ hi)).symm⟩
  change cfc f (φ x) = φ (fun i => f (x i))
  rw [show cfc f (φ x) = cfc g.eval (φ x) from
    cfc_congr fun r hr => by obtain ⟨i, rfl⟩ := hs hr; exact (hg i).symm,
    cfc_polynomial _ _ h₂, Polynomial.aeval_algHom_apply φ x g]
  congr 1
  ext i
  rw [Polynomial.aeval_pi_apply₂]
  exact hg i

end
end QuantumWasserstein
