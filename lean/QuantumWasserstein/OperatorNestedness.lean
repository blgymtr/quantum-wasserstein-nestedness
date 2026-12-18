/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.DiagonalCalculus
import QuantumWasserstein.Nestedness

/-! Powered differences for two commuting projection resolutions. -/

set_option autoImplicit false

namespace QuantumWasserstein
open scoped BigOperators

variable {ι A : Type*} [Fintype ι] [NormedRing A] [StarRing A]
  [NormedAlgebra ℝ A] [StarModule ℝ A]

noncomputable section

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
/-- The joint resolution, obtained by multiplying commuting projections. -/
theorem ProjectionResolution.joint {P Q : ι → A}
    (hP : ProjectionResolution P) (hQ : ProjectionResolution Q)
    (comm : ∀ i j, Commute (P i) (Q j)) :
    ProjectionResolution (fun ij : ι × ι => P ij.1 * Q ij.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨i,j⟩
    simp only [star_mul, hP.star_eq, hQ.star_eq]
    exact (comm i j).eq.symm
  · intro ⟨i,j⟩
    change (P i * Q j) * (P i * Q j) = P i * Q j
    calc
      _ = (P i * P i) * (Q j * Q j) := by
        rw [mul_assoc, ← mul_assoc (Q j), ← (comm i j).eq]
        simp only [mul_assoc]
      _ = _ := by rw [hP.idempotent, hQ.idempotent]
  · intro ⟨i,j⟩ ⟨k,l⟩ h
    change (P i * Q j) * (P k * Q l) = 0
    have he : (P i * Q j) * (P k * Q l) = (P i * P k) * (Q j * Q l) := by
      rw [mul_assoc, ← mul_assoc (Q j), ← (comm k j).eq]
      simp only [mul_assoc]
    rw [he]
    by_cases hik : i = k
    · have hjl : j ≠ l := fun h' => h (Prod.ext hik h')
      rw [hQ.orthogonal j l hjl, mul_zero]
    · rw [hP.orthogonal i k hik, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hQ.total, mul_one, hP.total]

omit [StarModule ℝ A] in
private theorem diagonal_difference {P Q : ι → A}
    (hP : ProjectionResolution P) (hQ : ProjectionResolution Q) (x : ι → ℝ) :
    diagonal P x - diagonal Q x =
      diagonal (fun ij : ι × ι => P ij.1 * Q ij.2) (fun ij => x ij.1 - x ij.2) := by
  have hP' : ∀ j, ∑ i, P i * (x j • Q j) = x j • Q j := by
    intro j
    rw [← Finset.sum_mul, hP.total, one_mul]
  unfold diagonal
  rw [Fintype.sum_prod_type]
  simp only [sub_smul, Finset.sum_sub_distrib]
  congr 1
  · simp only [← smul_mul_assoc, ← Finset.mul_sum, hQ.total, mul_one]
  · simp only [← mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [hP']

variable [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- The real functional calculus of the signed operator difference. -/
def poweredDifference (P Q : ι → A) (p : ℝ) (x : ι → ℝ) : A :=
  cfc (fun t : ℝ => |t| ^ p) (diagonal P x - diagonal Q x)

/-- The powered operator cost is the spectral coefficient formula. -/
theorem poweredDifference_eq_spectralCost {P Q : ι → A}
    (hP : ProjectionResolution P) (hQ : ProjectionResolution Q)
    (comm : ∀ i j, Commute (P i) (Q j)) {p : ℝ} (hp : 0 < p) (x : ι → ℝ) :
    poweredDifference P Q p x = spectralCost (fun i j => P i * Q j) p x := by
  unfold poweredDifference
  have hc : Continuous (fun t : ℝ => |t| ^ p) :=
    (Real.continuous_rpow_const hp.le).comp continuous_abs
  rw [diagonal_difference hP hQ x, cfc_diagonal (hP.joint hQ comm) hc]
  unfold diagonal spectralCost linePower
  rw [Fintype.sum_prod_type]

/-- The finite-exponent operator identity for commuting resolutions in any
real normed star algebra equipped with the self-adjoint functional calculus. -/
theorem poweredDifference_decompose {n : ℕ} {P Q : Fin n → A}
    (hP : ProjectionResolution P) (hQ : ProjectionResolution Q)
    (comm : ∀ i j, Commute (P i) (Q j)) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (x : Fin n → ℝ)
    (hx : InLineCone q (linePower p x)) :
    ∃ m : ℕ, ∃ z : Fin m → Fin n → ℝ,
      poweredDifference P Q p x = ∑ k, poweredDifference P Q q (z k) := by
  simp_rw [poweredDifference_eq_spectralCost hP hQ comm hp,
    poweredDifference_eq_spectralCost hP hQ comm hq]
  exact finiteSpectralReduction (fun i j => P i * Q j) p q hq x hx

end
end QuantumWasserstein
