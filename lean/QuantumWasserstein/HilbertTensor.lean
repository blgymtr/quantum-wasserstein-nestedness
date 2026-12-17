/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QuantumWasserstein.OperatorNestedness

/-! Realize the two commuting resolutions on the completed Hilbert tensor product. -/

set_option autoImplicit false

namespace QuantumWasserstein
open scoped TensorProduct
open UniformSpace.Completion
open ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The Hilbert tensor product is the completion of the algebraic tensor product
with its tensor-product inner product. -/
abbrev HilbertTensor (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  UniformSpace.Completion (H ⊗[ℂ] K)

local notation "T" => HilbertTensor H K
local notation "End" E => E →L[ℂ] E

noncomputable section

/-- Use the C*-algebra functional calculus for operators on the completed
tensor product. The explicit instance avoids a search through all
possible norm and star structures on the completion. -/
instance hilbertTensorCFC : ContinuousFunctionalCalculus ℝ (End T) IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ (End T) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus (A := End T)
  exact IsSelfAdjoint.instContinuousFunctionalCalculus (A := End T)

def tensorOperator (a : End H) (b : End K) : End T :=
  (toComplL.comp (TensorProduct.mapL a b)).fromCompletion

omit [CompleteSpace H] [CompleteSpace K] in
theorem tensorOperator_tmul (a : End H) (b : End K) (x : H) (y : K) :
    tensorOperator a b (↑(x ⊗ₜ[ℂ] y) : T) = (↑(a x ⊗ₜ[ℂ] b y) : T) := by
  simp [tensorOperator]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem tensorEnd_ext {a b : End T}
    (h : ∀ x : H, ∀ y : K, a (↑(x ⊗ₜ[ℂ] y) : T) = b (↑(x ⊗ₜ[ℂ] y) : T)) : a = b := by
  ext1 z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq a.continuous b.continuous) ?_
  intro z
  refine TensorProduct.inductionOn (motive := fun z => a (↑z : T) = b (↑z : T)) z ?_ ?_
  · exact h
  · intro u v hu hv
    simp [hu, hv, coe_add]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem tensorOperator_mul (a c : End H) (b d : End K) :
    tensorOperator a b * tensorOperator c d = tensorOperator (a*c) (b*d) := by
  apply tensorEnd_ext
  intro x y
  simp [tensorOperator_tmul]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem tensorOperator_one : tensorOperator (1 : End H) (1 : End K) = 1 := by
  apply tensorEnd_ext
  intro x y
  simp [tensorOperator_tmul]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem tensorOperator_zero_left (b : End K) : tensorOperator (0 : End H) b = 0 := by
  apply tensorEnd_ext
  intro x y
  simp [tensorOperator_tmul]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem tensorOperator_zero_right (a : End H) : tensorOperator a (0 : End K) = 0 := by
  apply tensorEnd_ext
  intro x y
  simp [tensorOperator_tmul]

private theorem tensorOperator_sum_left {ι : Type*} (s : Finset ι) (a : ι → End H) (b : End K) :
    tensorOperator (∑ i ∈ s, a i) b = ∑ i ∈ s, tensorOperator (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorOperator_zero_left]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    apply tensorEnd_ext
    intro x y
    simp [tensorOperator_tmul, TensorProduct.add_tmul, coe_add]

private theorem tensorOperator_sum_right {ι : Type*} (s : Finset ι) (a : End H) (b : ι → End K) :
    tensorOperator a (∑ i ∈ s, b i) = ∑ i ∈ s, tensorOperator a (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorOperator_zero_right]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    apply tensorEnd_ext
    intro x y
    simp [tensorOperator_tmul, TensorProduct.tmul_add, coe_add]

private theorem tensorOperator_selfAdjoint {a : End H} {b : End K}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (tensorOperator a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at ha hb ⊢
  intro u v
  let F := tensorOperator a b
  change inner ℂ (F u) v = inner ℂ u (F v)
  refine UniformSpace.Completion.induction_on₂ u v (isClosed_eq ?_ ?_) ?_
  · exact F.continuous.fst'.inner continuous_snd
  · exact continuous_fst.inner F.continuous.snd'
  intro u v
  refine TensorProduct.inductionOn (motive := fun u => inner ℂ (F (↑u : T)) (↑v : T) =
    inner ℂ (↑u : T) (F (↑v : T))) u ?_ ?_
  · intro x y
    refine TensorProduct.inductionOn (motive := fun v => inner ℂ (F (↑(x ⊗ₜ[ℂ] y) : T)) (↑v : T) =
      inner ℂ (↑(x ⊗ₜ[ℂ] y) : T) (F (↑v : T))) v ?_ ?_
    · intro z w
      simp only [F, tensorOperator_tmul, UniformSpace.Completion.inner_coe,
        TensorProduct.inner_tmul]
      exact congrArg₂ (· * ·) (ha x z) (hb y w)
    · intro v v' hv hv'
      simp [coe_add, inner_add_right, hv, hv']
  · intro u u' hu hu'
    simp [coe_add, inner_add_left, hu, hu']

theorem tensorOperator_diagonal_left {ι : Type*} [Fintype ι] (P : ι → End H)
    (x : ι → ℝ) (b : End K) :
    tensorOperator (diagonal P x) b = diagonal (fun i => tensorOperator (P i) b) x := by
  rw [diagonal, tensorOperator_sum_left, diagonal]
  apply Finset.sum_congr rfl
  intro i _
  apply tensorEnd_ext
  intro u v
  change tensorOperator (x i • P i) b _ = x i • tensorOperator (P i) b _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (x i) (P i)]
  simp only [smul_apply, tensorOperator_tmul]
  rw [← TensorProduct.smul_tmul', coe_smul]
  rfl

theorem tensorOperator_diagonal_right {ι : Type*} [Fintype ι] (a : End H)
    (Q : ι → End K) (x : ι → ℝ) :
    tensorOperator a (diagonal Q x) = diagonal (fun i => tensorOperator a (Q i)) x := by
  rw [diagonal, tensorOperator_sum_right, diagonal]
  apply Finset.sum_congr rfl
  intro i _
  apply tensorEnd_ext
  intro u v
  change tensorOperator a (x i • Q i) _ = x i • tensorOperator a (Q i) _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (x i) (Q i)]
  simp only [smul_apply, tensorOperator_tmul, TensorProduct.tmul_smul, coe_smul]
  rfl

theorem leftTensor_resolution {ι : Type*} [Fintype ι] {P : ι → End H}
    (hP : ProjectionResolution P) :
    ProjectionResolution (fun i => tensorOperator (P i) (1 : End K)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact tensorOperator_selfAdjoint (hP.star_eq i) (show IsSelfAdjoint (1 : _ →L[ℂ] _) from star_one _)
  · intro i
    rw [tensorOperator_mul, hP.idempotent, one_mul]
  · intro i j h
    rw [tensorOperator_mul, hP.orthogonal i j h, tensorOperator_zero_left]
  · rw [← tensorOperator_sum_left, hP.total, tensorOperator_one]

theorem rightTensor_resolution {ι : Type*} [Fintype ι] {Q : ι → End K}
    (hQ : ProjectionResolution Q) :
    ProjectionResolution (fun i => tensorOperator (1 : End H) (Q i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact tensorOperator_selfAdjoint (show IsSelfAdjoint (1 : _ →L[ℂ] _) from star_one _) (hQ.star_eq i)
  · intro i
    rw [tensorOperator_mul, hQ.idempotent, one_mul]
  · intro i j h
    rw [tensorOperator_mul, hQ.orthogonal i j h, tensorOperator_zero_right]
  · rw [← tensorOperator_sum_right, hQ.total, tensorOperator_one]

theorem tensorOperator_commute (a : End H) (b : End K) :
    Commute (tensorOperator a (1 : End K)) (tensorOperator (1 : End H) b) := by
  show _ * _ = _ * _
  rw [tensorOperator_mul, tensorOperator_mul, one_mul, mul_one, mul_one, one_mul]

/-- Finite-exponent nestedness on a completed Hilbert tensor product for
any finite resolutions on the two factors, with common spectral labels. -/
theorem hilbertTensor_decompose {n : ℕ} {P : Fin n → End H} {Q : Fin n → End K}
    (hP : ProjectionResolution P) (hQ : ProjectionResolution Q)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : Fin n → ℝ)
    (hx : InLineCone q (linePower p x)) :
    let L := fun i => tensorOperator (P i) (1 : End K)
    let R := fun i => tensorOperator (1 : End H) (Q i)
    ∃ m : ℕ, ∃ z : Fin m → Fin n → ℝ,
      poweredDifference L R p x = ∑ k, poweredDifference L R q (z k) :=
  poweredDifference_decompose (leftTensor_resolution hP) (rightTensor_resolution hQ)
    (fun i j => tensorOperator_commute (P i) (Q j)) hp hq x hx

end
end QuantumWasserstein
