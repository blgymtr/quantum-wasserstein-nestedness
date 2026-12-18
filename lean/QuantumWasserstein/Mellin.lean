/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Mellin integrals

The cut integral here starts after the paper's inner center-length
computation, with inner length 2 * min(delta, w).
-/

set_option autoImplicit false

namespace QuantumWasserstein
open MeasureTheory Set

noncomputable section

private theorem cut_left {p delta : ℝ} {w : ℝ} (hw : w ∈ Ioc 0 delta) :
    2 * min delta w * w ^ (p - 2) = 2 * w ^ (p - 1) := by
  have h : w * w ^ (p - 2) = w ^ (p - 1) := calc
    _ = w ^ (1 : ℝ) * w ^ (p - 2) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hw.1, show (1 : ℝ) + (p - 2) = p - 1 by ring]
  rw [min_eq_right hw.2, mul_assoc, h]

private theorem cut_right {p delta : ℝ} {w : ℝ} (hw : w ∈ Ioi delta) :
    2 * min delta w * w ^ (p - 2) = (2 * delta) * w ^ (p - 2) := by
  rw [min_eq_left hw.le]

/-- The outer integration in the paper's interval-cut identity. -/
theorem cutMellin (p delta : ℝ) (hp : 0 < p) (hp1 : p < 1) (hd : 0 < delta) :
    (∫ w in Ioi (0 : ℝ), 2 * min delta w * w ^ (p - 2)) =
      2 * delta ^ p / (p * (1 - p)) := by
  have hL : IntegrableOn (fun w : ℝ => 2 * w ^ (p - 1)) (Ioc 0 delta) := by
    have hi : IntervalIntegrable (fun w : ℝ => w ^ (p - 1)) volume 0 delta :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)
    exact (hi.1).const_mul 2
  have hR : IntegrableOn (fun w : ℝ => (2 * delta) * w ^ (p - 2)) (Ioi delta) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : p - 2 < -1) hd).const_mul _
  have hLc : IntegrableOn (fun w : ℝ => 2 * min delta w * w ^ (p - 2)) (Ioc 0 delta) :=
    hL.congr_fun (fun w hw => (cut_left hw).symm) measurableSet_Ioc
  have hRc : IntegrableOn (fun w : ℝ => 2 * min delta w * w ^ (p - 2)) (Ioi delta) :=
    hR.congr_fun (fun w hw => (cut_right hw).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hd.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hLc hRc]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun _ hw => cut_left hw),
    setIntegral_congr_fun measurableSet_Ioi (fun _ hw => cut_right hw)]
  rw [← intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < p - 1)), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : p - 2 < -1) hd]
  have h₁ : p - 1 + 1 = p := by ring
  have h₂ : p - 2 + 1 = p - 1 := by ring
  rw [h₁, h₂, Real.zero_rpow hp.ne', sub_zero]
  have hpow : delta * delta ^ (p - 1) = delta ^ p := by
    calc
      _ = delta ^ (1 : ℝ) * delta ^ (p - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hd, show (1 : ℝ) + (p - 1) = p by ring]
  calc
    _ = 2 * (delta ^ p / p) - 2 * (delta * delta ^ (p - 1)) / (p - 1) := by ring
    _ = _ := by
      rw [hpow]
      field_simp [hp.ne', ne_of_lt (sub_neg.mpr hp1), ne_of_gt (sub_pos.mpr hp1)]; ring


theorem cutMellin_integrable (p delta : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < delta) :
    IntegrableOn (fun w : ℝ => 2 * min delta w * w ^ (p - 2)) (Ioi 0) := by
  have hL : IntegrableOn (fun w : ℝ => 2 * w ^ (p - 1)) (Ioc 0 delta) := by
    have hi : IntervalIntegrable (fun w : ℝ => w ^ (p - 1)) volume 0 delta :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)
    exact hi.1.const_mul 2
  have hR : IntegrableOn (fun w : ℝ => (2 * delta) * w ^ (p - 2)) (Ioi delta) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : p - 2 < -1) hd).const_mul _
  rw [← Ioc_union_Ioi_eq_Ioi hd.le]
  exact (hL.congr_fun (fun _ hw => (cut_left hw).symm) measurableSet_Ioc).union
    (hR.congr_fun (fun _ hw => (cut_right hw).symm) measurableSet_Ioi)

/-- The constant in the ramp formula after the scalar antiderivatives. -/
def rampConstant (p q : ℝ) : ℝ :=
  1 / (q - p) - (q - 1) / ((q + 1) * (q - p + 1)) +
    1 / (p - 1) - (q - 1) / ((q + 1) * p)

theorem rampConstant_pos {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    0 < rampConstant p q := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < q + 1 := by linarith
  have ha : 0 < q - p := sub_pos.mpr hpq
  have hb : 0 < q - p + 1 := by linarith
  have hc : 0 < p - 1 := sub_pos.mpr hp
  have he : rampConstant p q =
      1 / ((q - p) * (q - p + 1)) + 2 / ((q + 1) * (q - p + 1)) +
      1 / (p * (p - 1)) + 2 / ((q + 1) * p) := by
    unfold rampConstant
    field_simp [hp0.ne', hq.ne', ha.ne', hb.ne', hc.ne']; ring
  rw [he]
  positivity


/-- The two branches of the paper's ramp profile (used only for t > 0). -/
def rampProfile (q t : ℝ) : ℝ :=
  if t ≤ 1 then t ^ q - (q - 1) / (q + 1) * t ^ (q + 1)
  else t - (q - 1) / (q + 1)

private theorem ramp_left (p q t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ^ (-p - 1) * rampProfile q t =
      t ^ (q - p - 1) - (q - 1) / (q + 1) * t ^ (q - p) := by
  have h₁ : t ^ (-p - 1) * t ^ q = t ^ (q - p - 1) := by
    rw [← Real.rpow_add ht.1]
    congr 1
    ring
  have h₂ : t ^ (-p - 1) * t ^ (q + 1) = t ^ (q - p) := by
    rw [← Real.rpow_add ht.1]
    congr 1
    ring
  rw [rampProfile, ite_eq_left ht.2, mul_sub, mul_left_comm _ ((q - 1) / (q + 1)), h₁, h₂]

private theorem ramp_right (p q t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
    t ^ (-p - 1) * rampProfile q t =
      t ^ (-p) - (q - 1) / (q + 1) * t ^ (-p - 1) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have h₁ : t ^ (-p - 1) * t = t ^ (-p) := calc
    _ = t ^ (-p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add ht0, sub_add_cancel]
  rw [rampProfile, ite_eq_right (not_le_of_gt ht), mul_sub, h₁, mul_comm _ ((q - 1) / (q + 1))]

/-- Integrability of the normalized outer ramp profile. -/
theorem rampMellin_integrable (p q : ℝ) (hp : 1 < p) (hpq : p < q) :
    IntegrableOn (fun t => t ^ (-p - 1) * rampProfile q t) (Ioi 0) := by
  let c : ℝ := (q - 1) / (q + 1)
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (q - p - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - p - 1)
  have h2 : IntervalIntegrable (fun t : ℝ => t ^ (q - p)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - p)
  have h3 : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one
  have h4 : IntegrableOn (fun t : ℝ => t ^ (-p - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -p - 1 < -1) zero_lt_one
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact ((h1.1.sub (h2.1.const_mul c)).congr_fun
      (fun t ht => (ramp_left p q t ht).symm) measurableSet_Ioc).union
    ((h3.sub (h4.const_mul c)).congr_fun
      (fun t ht => (ramp_right p q t ht).symm) measurableSet_Ioi)

/-- Evaluation of the paper's scalar integral I(p,q). -/
theorem rampMellin (p q : ℝ) (hp : 1 < p) (hpq : p < q) :
    (∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * rampProfile q t) = rampConstant p q := by
  let c : ℝ := (q - 1) / (q + 1)
  have h₁ : IntervalIntegrable (fun t : ℝ => t ^ (q - p - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - p - 1)
  have h₂ : IntervalIntegrable (fun t : ℝ => t ^ (q - p)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - p)
  have h₃ : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one
  have h₄ : IntegrableOn (fun t : ℝ => t ^ (-p - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -p - 1 < -1) zero_lt_one
  have hL : IntegrableOn (fun t : ℝ => t ^ (-p - 1) * rampProfile q t) (Ioc 0 1) :=
    (h₁.1.sub (h₂.1.const_mul c)).congr_fun (fun t ht => (ramp_left p q t ht).symm)
      measurableSet_Ioc
  have hR : IntegrableOn (fun t : ℝ => t ^ (-p - 1) * rampProfile q t) (Ioi 1) :=
    (h₃.sub (h₄.const_mul c)).congr_fun (fun t ht => (ramp_right p q t ht).symm)
      measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hL hR,
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => ramp_left p q t ht),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => ramp_right p q t ht),
    ← intervalIntegral.integral_of_le zero_le_one]
  change (∫ t in 0..1, t ^ (q - p - 1) - c * t ^ (q - p)) +
    (∫ t in Ioi (1 : ℝ), t ^ (-p) - c * t ^ (-p - 1)) = _
  rw [intervalIntegral.integral_sub h₁ (h₂.const_mul c),
    intervalIntegral.integral_const_mul, integral_sub h₃ (h₄.const_mul c),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one,
    integral_Ioi_rpow_of_lt (by linarith : -p - 1 < -1) zero_lt_one,
    integral_rpow (Or.inl (by linarith : -1 < q - p - 1)),
    integral_rpow (Or.inl (by linarith : -1 < q - p))]
  rw [sub_add_cancel, sub_add_cancel]
  simp only [Real.one_rpow, Real.zero_rpow (sub_ne_zero.mpr hpq.ne'),
    Real.zero_rpow (by linarith : q - p + 1 ≠ 0), sub_zero]
  unfold rampConstant
  dsimp [c]
  field_simp [hp.ne', sub_ne_zero.mpr hp.ne', sub_ne_zero.mpr hpq.ne',
    (by linarith : q + 1 ≠ 0), (by linarith : q - p + 1 ≠ 0),
    (by linarith : -p + 1 ≠ 0), (by linarith : -p ≠ 0)]; ring


end
end QuantumWasserstein
