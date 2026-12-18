/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Module

/-!
# Powered line semimetrics and the finite spectral reduction

This is the finite coefficient formulation in Section 2 of the note.
Both orientations and zero diagonal entries are retained in the kernel.
All witnesses are finite; no closure is built into cone membership.
-/

set_option autoImplicit false

namespace QuantumWasserstein
open scoped BigOperators
noncomputable section

def linePower {ι : Type*} (q : ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  |x i - x j| ^ q

def InLineCone {ι : Type*} (q : ℝ) (D : ι → ι → ℝ) : Prop :=
  ∃ m : ℕ, ∃ w : Fin m → ℝ, ∃ z : Fin m → ι → ℝ,
    (∀ k, 0 ≤ w k) ∧ ∀ i j, D i j = ∑ k, w k * linePower q (z k) i j

theorem InLineCone.pullback {ι κ : Type*} {q : ℝ} {D : ι → ι → ℝ}
    (h : InLineCone q D) (f : κ → ι) :
    InLineCone q (fun i j => D (f i) (f j)) := by
  obtain ⟨m, w, z, hw, hz⟩ := h
  exact ⟨m, w, fun k i => z k (f i), hw, fun i j => hz (f i) (f j)⟩

theorem linePower_mem_self {ι : Type*} (q : ℝ) (x : ι → ℝ) :
    InLineCone q (linePower q x) := by
  refine ⟨1, fun _ => 1, fun _ => x, fun _ => zero_le_one, ?_⟩
  intro i j
  simp

theorem linePower_scale {ι : Type*} {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (x : ι → ℝ) (i j : ι) :
    linePower q (fun i => c ^ q⁻¹ * x i) i j = c * linePower q x i j := by
  unfold linePower
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc _), Real.mul_rpow
    (Real.rpow_nonneg hc _) (abs_nonneg _), ← Real.rpow_mul hc,
    inv_mul_cancel₀ hq.ne', Real.rpow_one]

/-- Homogeneity absorbs every nonnegative cone coefficient into a line label. -/
theorem InLineCone.exists_unweighted {ι : Type*} {q : ℝ} {D : ι → ι → ℝ}
    (h : InLineCone q D) (hq : 0 < q) :
    ∃ m : ℕ, ∃ z : Fin m → ι → ℝ, ∀ i j, D i j = ∑ k, linePower q (z k) i j := by
  obtain ⟨m, w, z, hw, hz⟩ := h
  refine ⟨m, fun k i => (w k) ^ q⁻¹ * z k i, fun i j => ?_⟩
  rw [hz i j]
  exact Finset.sum_congr rfl fun k _ => (linePower_scale hq (hw k) (z k) i j).symm

section Spectral
variable {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]

/-- Given a fixed family of joint spectral projections, assemble the
corresponding powered cost. The operator functional-calculus identity
identifying that family is separate from this finite assembly lemma. -/
def spectralCost (P : ι → ι → E) (p : ℝ) (x : ι → ℝ) : E :=
  ∑ i, ∑ j, linePower p x i j • P i j

theorem finiteSpectralReduction (P : ι → ι → E) (p q : ℝ) (hq : 0 < q)
    (x : ι → ℝ) (hx : InLineCone q (linePower p x)) :
    ∃ m : ℕ, ∃ z : Fin m → ι → ℝ, spectralCost P p x = ∑ k, spectralCost P q (z k) := by
  obtain ⟨m, z, hz⟩ := hx.exists_unweighted hq
  refine ⟨m, z, ?_⟩
  unfold spectralCost
  simp_rw [hz, Finset.sum_smul]
  calc
    _ = ∑ i : ι, ∑ k : Fin m, ∑ j : ι, linePower q (z k) i j • P i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end Spectral
end
end QuantumWasserstein
