/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.StarOrder
import QuantumWasserstein.FiniteSpectrum
import QuantumWasserstein.HilbertDual
import QuantumWasserstein.HilbertTensor

/-! Quantum costs on H tensor its continuous dual. -/

set_option autoImplicit false

namespace QuantumWasserstein
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
open scoped BigOperators
open ContinuousLinearMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The signed difference before the absolute-value power. -/
def signedDifference (a : H →L[ℂ] H) :
    HilbertTensor H (StrongDual ℂ H) →L[ℂ] HilbertTensor H (StrongDual ℂ H) :=
  tensorOperator a 1 - tensorOperator 1 (opTranspose a)

/-- The scalar function used in the real continuous functional calculus is
t ↦ |t|^p, i.e. the powered absolute difference. -/
def quantumCost (p : ℝ) (a : H →L[ℂ] H) :
    HilbertTensor H (StrongDual ℂ H) →L[ℂ] HilbertTensor H (StrongDual ℂ H) :=
  cfc (fun t : ℝ => |t| ^ p) (signedDifference a)

/-- The observables occurring in the finite-exponent definition. -/
def IsObservable (a : H →L[ℂ] H) : Prop := IsSelfAdjoint a ∧ (spectrum ℂ a).Finite

theorem IsObservable.realSpectrum {a : H →L[ℂ] H} (ha : IsObservable a) :
    (spectrum ℝ a).Finite :=
  ha.1.spectrumRestricts.image ▸ ha.2.image _

theorem isObservable_of_realSpectrum {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (hf : (spectrum ℝ a).Finite) : IsObservable a :=
  ⟨ha, ha.spectrumRestricts.algebraMap_image ▸ hf.image _⟩

theorem diagonal_observable {ι : Type*} [Fintype ι] {P : ι → H →L[ℂ] H}
    (hP : ProjectionResolution P) (x : ι → ℝ) : IsObservable (diagonal P x) :=
  isObservable_of_realSpectrum
    ((show IsSelfAdjoint x by show star x = x; ext; simp).map (diagonalStarAlgHom hP))
    (diagonal_finiteSpectrum hP x)

theorem quantumCost_diagonal {ι : Type*} [Fintype ι] (P : ι → H →L[ℂ] H)
    (p : ℝ) (x : ι → ℝ) :
    quantumCost p (diagonal P x) = poweredDifference
      (fun i => tensorOperator (P i) 1)
      (fun i => tensorOperator 1 (opTranspose (P i))) p x := by
  unfold quantumCost poweredDifference signedDifference
  rw [opTranspose_diagonal, tensorOperator_diagonal_left, tensorOperator_diagonal_right]

/-- Each finite-spectrum self-adjoint powered difference has an exact finite
decomposition into higher-power differences of finite-spectrum observables. -/
theorem quantumCost_decompose (a : H →L[ℂ] H) (ha : IsObservable a)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : ∀ n (x : Fin n → ℝ), InLineCone q (linePower p x)) :
    ∃ m : ℕ, ∃ b : Fin m → H →L[ℂ] H,
      (∀ k, IsObservable (b k)) ∧ quantumCost p a = ∑ k, quantumCost q (b k) := by
  obtain ⟨n, x, P, hP, rfl⟩ := finiteSpectrum_resolution a ha.1 ha.realSpectrum
  obtain ⟨m, z, hz⟩ := hilbertTensor_decompose hP hP.transpose hp hq x (hc n x)
  exact ⟨m, fun k => diagonal P (z k), fun k => diagonal_observable hP (z k), by
    simp_rw [quantumCost_diagonal]
    exact hz⟩

theorem quantumCost_nonneg {p : ℝ} (a : H →L[ℂ] H) : 0 ≤ quantumCost p a := by
  unfold quantumCost
  exact cfc_nonneg (fun t _ => Real.rpow_nonneg (abs_nonneg t) _)

end
end QuantumWasserstein
