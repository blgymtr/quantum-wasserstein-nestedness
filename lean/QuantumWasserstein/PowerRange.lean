/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import QuantumWasserstein.ClosedCone
import QuantumWasserstein.RampIntegral

/-! For 1 < p < q the ramp integral takes values in the finite line cone. -/

set_option autoImplicit false

namespace QuantumWasserstein
open MeasureTheory Set

private theorem integral_mem_lineCone {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {q : ℝ} (hq : 0 < q) {f : α → ι → ι → ℝ}
    (hf : Integrable f μ) (h : ∀ x, f x ∈ lineCone q) :
    (∫ x, f x ∂μ) ∈ lineCone q := by
  by_contra hn
  obtain ⟨L, u, hu, hL⟩ :=
    geometric_hahn_banach_closed_point (convex_lineCone q) (isClosed_lineCone hq) hn
  have hu0 : 0 < u := by simpa using hu 0 (zero_mem_lineCone q)
  have hsign (x : α) : L (f x) ≤ 0 := by
    by_contra! hx
    have ha : 0 ≤ u / L (f x) := div_nonneg hu0.le hx.le
    have hc := hu _ (smul_mem_lineCone ha (h x))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx.ne'] at hc
    exact lt_irrefl _ hc
  have hh : (∫ x, L (f x) ∂μ) ≤ 0 := integral_nonpos hsign
  rw [L.integral_comp_comm hf] at hh
  exact (not_lt_of_ge hh) (hu0.trans hL)

/-- The higher-power range of the paper's classical nestedness theorem. -/
theorem superunit_mem_lineCone {n : ℕ} {p q : ℝ} (hp : 1 < p) (hpq : p < q)
    (x : Fin n → ℝ) : InLineCone q (linePower p x) := by
  have hq : 0 < q := by linarith
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  let f : ℝ × ℝ → Fin n → Fin n → ℝ := fun v i j => rampKernel p q (x i) (x j) v
  have hi (i j : Fin n) : Integrable (fun v => f v i j) μ :=
    (rampKernel_integral hp hpq (x i) (x j)).1
  have hI : Integrable f μ := Integrable.of_eval fun i => Integrable.of_eval (hi i)
  have hf (v : ℝ × ℝ) : f v ∈ lineCone q :=
    smul_mem_lineCone (Real.rpow_nonneg (abs_nonneg v.1) _) (linePower_mem_self q
      (fun i => ramp v.2 v.1 (x i)))
  have he : (∫ v, f v ∂μ) = rampConstant p q • linePower p x := by
    ext i j
    rw [eval_integral (fun i => Integrable.of_eval (hi i)) i, eval_integral (hi i) j]
    exact (rampKernel_integral hp hpq (x i) (x j)).2
  have hC := integral_mem_lineCone hq hI hf
  rw [he] at hC
  have hpos := rampConstant_pos hp hpq
  change linePower p x ∈ lineCone q
  simpa only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using
    smul_mem_lineCone (inv_nonneg.mpr hpos.le) hC

end QuantumWasserstein
