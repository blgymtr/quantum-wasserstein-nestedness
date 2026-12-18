/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.Mellin

/-! Center integration for the clipped ramp. -/

set_option autoImplicit false

namespace QuantumWasserstein
open MeasureTheory Set

noncomputable section

/-- The clipped ramp used in the paper. -/
def clip (t : ℝ) : ℝ := min 1 (max 0 t)

theorem continuous_clip : Continuous clip :=
  continuous_const.min (continuous_const.max continuous_id)

theorem monotone_clip : Monotone clip := fun _ _ h =>
  min_le_min_left 1 (max_le_max_left 0 h)

private theorem clip_zero {t : ℝ} (h : t ≤ 0) : clip t = 0 := by
  simp [clip, max_eq_left h]

private theorem clip_one {t : ℝ} (h : 1 ≤ t) : clip t = 1 := by
  rw [clip, max_eq_right (by linarith), min_eq_left h]

private theorem clip_mid {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : clip t = t := by
  rw [clip, max_eq_right h₀, min_eq_right h₁]

def rampDiff (q t u : ℝ) : ℝ := (clip (u + t) - clip u) ^ q

theorem continuous_rampDiff {q t : ℝ} (hq : 0 < q) : Continuous (rampDiff q t) :=
  (Real.continuous_rpow_const hq.le).comp
    ((continuous_clip.comp (continuous_id.add continuous_const)).sub continuous_clip)

private theorem rampDiff_zero_off {q t u : ℝ} (hq : 0 < q) (ht : 0 ≤ t)
    (hu : u ∉ Ioc (-t) 1) : rampDiff q t u = 0 := by
  change ¬ (-t < u ∧ u ≤ 1) at hu
  rcases le_or_gt u (-t) with h | h
  · have h₁ : u + t ≤ 0 := by linarith
    have h₂ : u ≤ 0 := by linarith
    simp [rampDiff, clip_zero h₁, clip_zero h₂, Real.zero_rpow hq.ne']
  · have h₁ : 1 < u := lt_of_not_ge fun h₁ => hu ⟨h, h₁⟩
    have h₂ : 1 ≤ u + t := by linarith
    simp [rampDiff, clip_one h₁.le, clip_one h₂, Real.zero_rpow hq.ne']

theorem integrable_rampDiff {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    Integrable (rampDiff q t) := by
  have h := (continuous_rampDiff (t := t) hq).integrableOn_Icc
    (μ := volume) (a := -t) (b := (1 : ℝ))
  have h' : IntegrableOn (rampDiff q t) (Ioc (-t) 1) :=
    h.mono_set Ioc_subset_Icc_self
  rw [← integrable_indicator_iff measurableSet_Ioc] at h'
  refine h'.congr ?_
  exact Filter.Eventually.of_forall fun u => by
    by_cases hu : u ∈ Ioc (-t) (1 : ℝ)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, rampDiff_zero_off hq ht hu]

private theorem int_rpow_zero {q a : ℝ} (hq : 0 < q) :
    (∫ u in (0 : ℝ)..a, u ^ q) = a ^ (q + 1) / (q + 1) := by
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero]

/-- The normalized center integral is exactly the piecewise ramp profile. -/
theorem rampDiff_integral {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    (∫ u : ℝ, rampDiff q t u) = rampProfile q t := by
  have hT : -t ≤ 1 := by linarith
  have hwhole : (∫ u : ℝ, rampDiff q t u) =
      ∫ u in -t..1, rampDiff q t u := by
    rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      by_cases hu : u ∈ Ioc (-t) (1 : ℝ)
      · rw [indicator_of_mem hu]
      · rw [indicator_of_notMem hu, rampDiff_zero_off hq ht hu]
  rw [hwhole, rampProfile]
  have hi (a b : ℝ) := (continuous_rampDiff (t := t) hq).intervalIntegrable (μ := volume) a b
  by_cases ht1 : t ≤ 1
  · rw [ite_eq_left ht1, ← intervalIntegral.integral_add_adjacent_intervals (hi (-t) (1-t)) (hi (1-t) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-t) 0) (hi 0 (1-t))]
    have hL : (∫ u in -t..0, rampDiff q t u) =
        ∫ u in -t..0, (u+t)^q := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith : -t ≤ 0)] at hu
      simp [rampDiff, clip_zero hu.2, clip_mid (by linarith [hu.1] : 0 ≤ u+t)
        (by linarith [hu.2] : u+t ≤ 1)]
    have hM : (∫ u in (0 : ℝ)..(1-t), rampDiff q t u) =
        ∫ _u in (0 : ℝ)..(1-t), t^q := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith : 0 ≤ 1-t)] at hu
      rw [rampDiff, clip_mid (by linarith [hu.1] : 0 ≤ u+t) (by linarith [hu.2] : u+t ≤ 1),
        clip_mid hu.1 (by linarith [hu.2] : u ≤ 1)]
      congr 1
      ring
    have hR : (∫ u in (1-t)..(1 : ℝ), rampDiff q t u) =
        ∫ u in (1-t)..(1 : ℝ), (1-u)^q := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith : 1-t ≤ 1)] at hu
      rw [rampDiff, clip_one (by linarith [hu.1] : 1 ≤ u+t), clip_mid (by linarith [hu.1] : 0 ≤ u) hu.2]
    rw [hL, hM, hR, intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ q) t,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ q) 1,
      intervalIntegral.integral_const]
    simp only [neg_add_cancel, zero_add, sub_self, sub_sub_cancel, sub_zero, smul_eq_mul]
    rw [int_rpow_zero hq, Real.rpow_add' ht (by linarith : q + 1 ≠ 0), Real.rpow_one]
    field_simp [show q + 1 ≠ 0 by linarith]; ring
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    rw [ite_eq_right ht1, ← intervalIntegral.integral_add_adjacent_intervals (hi (-t) 0) (hi 0 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-t) (1-t)) (hi (1-t) 0)]
    have hL : (∫ u in -t..(1-t), rampDiff q t u) =
        ∫ u in -t..(1-t), (u+t)^q := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith : -t ≤ 1-t)] at hu
      simp [rampDiff, clip_zero (by linarith [hu.2] : u ≤ 0),
        clip_mid (by linarith [hu.1] : 0 ≤ u+t) (by linarith [hu.2] : u+t ≤ 1)]
    have hM : (∫ u in (1-t)..(0 : ℝ), rampDiff q t u) =
        ∫ _u in (1-t)..(0 : ℝ), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith : 1-t ≤ 0)] at hu
      simp [rampDiff, clip_one (by linarith [hu.1] : 1 ≤ u+t), clip_zero hu.2]
    have hR : (∫ u in (0 : ℝ)..1, rampDiff q t u) =
        ∫ u in (0 : ℝ)..1, (1-u)^q := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      rw [rampDiff, clip_one (by linarith [hu.1] : 1 ≤ u+t), clip_mid hu.1 hu.2]
    rw [hL, hM, hR, intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ q) t,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ q) 1,
      intervalIntegral.integral_const]
    simp only [neg_add_cancel, sub_add_cancel, sub_self, sub_zero, smul_eq_mul, mul_one]
    rw [int_rpow_zero hq, Real.one_rpow]
    field_simp [show q + 1 ≠ 0 by linarith]; ring

end
end QuantumWasserstein
