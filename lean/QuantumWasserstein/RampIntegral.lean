/-
SPDX-License-Identifier: MIT
-/
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import QuantumWasserstein.RampProfile

/-! The two change-of-variable arguments and the integrable ramp kernel. -/

set_option autoImplicit false

namespace QuantumWasserstein
open Set MeasureTheory

noncomputable section

def ramp (c w x : ℝ) : ℝ := clip ((x - c) / w)

def rampKernel (p q x y : ℝ) (v : ℝ × ℝ) : ℝ :=
  |v.1| ^ (p - 2) * |ramp v.2 v.1 x - ramp v.2 v.1 y| ^ q

private theorem center_change {q x y w : ℝ} (hq : 0 < q) (hxy : x ≤ y) (hw : 0 < w) :
    Integrable (fun c => |ramp c w x - ramp c w y| ^ q) ∧
    (∫ c : ℝ, |ramp c w x - ramp c w y| ^ q) = w * rampProfile q ((y-x)/w) := by
  let f : ℝ → ℝ := fun u => x - w * u
  let g : ℝ → ℝ := fun c => |ramp c w x - ramp c w y| ^ q
  have hf' (u : ℝ) (_ : u ∈ (univ : Set ℝ)) : HasDerivWithinAt f (-w) univ u := by
    exact ((hasDerivAt_const u x).sub ((hasDerivAt_id u).const_mul w)).hasDerivWithinAt.congr_deriv (by simp)
  have hf : InjOn f univ := by
    intro a _ b _ hab
    dsimp [f] at hab
    exact mul_left_cancel₀ hw.ne' (by linarith)
  have him : f '' univ = univ := by
    ext c
    simp only [mem_univ, iff_true]
    refine ⟨(x-c)/w, mem_univ _, ?_⟩
    dsimp [f]
    field_simp [hw.ne']; ring
  have he (u : ℝ) : |-w| • g (f u) = w * rampDiff q ((y-x)/w) u := by
    have h₁ : (x - f u) / w = u := by dsimp [f]; field_simp [hw.ne']; ring
    have h₂ : (y - f u) / w = u + (y-x)/w := by dsimp [f]; field_simp [hw.ne']; ring
    have hδ := div_nonneg (sub_nonneg.mpr hxy) hw.le
    have hm : clip u ≤ clip (u + (y-x)/w) := monotone_clip (by linarith)
    simp only [abs_neg, abs_of_pos hw, smul_eq_mul, g, ramp, h₁, h₂, rampDiff]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm)]
  have ht := div_nonneg (sub_nonneg.mpr hxy) hw.le
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hf' hf g
  have hI := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hf' hf g
  simp only [him, integrableOn_univ, Measure.restrict_univ, he] at hi hI
  refine ⟨hi.2 ((integrable_rampDiff hq ht).const_mul w), ?_⟩
  change (∫ c : ℝ, g c) = _
  rw [hI, integral_const_mul, rampDiff_integral hq ht]

private theorem width_change {p q d : ℝ} (hp : 1 < p) (hpq : p < q) (hd : 0 < d) :
    IntegrableOn (fun w => w ^ (p - 1) * rampProfile q (d/w)) (Ioi 0) ∧
    (∫ w in Ioi (0 : ℝ), w ^ (p - 1) * rampProfile q (d/w)) =
      rampConstant p q * d ^ p := by
  let f : ℝ → ℝ := fun t => d / t
  let g : ℝ → ℝ := fun w => w ^ (p - 1) * rampProfile q (d/w)
  have hf' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (d * (-(t ^ 2)⁻¹)) (Ioi 0) t := by
    simpa only [f, div_eq_mul_inv] using
      ((hasDerivAt_inv (show 0 < t from ht).ne').const_mul d).hasDerivWithinAt
  have hinv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : f (f t) = t := by
    dsimp [f]
    field_simp [hd.ne', (show 0 < t from ht).ne']
  have him : f '' Ioi (0 : ℝ) = Ioi 0 := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos hd ht
    · intro hw
      exact ⟨f w, div_pos hd hw, hinv w hw⟩
  have hf : InjOn f (Ioi (0 : ℝ)) := by
    intro t ht s hs h
    exact (hinv t ht).symm.trans ((congrArg f h).trans (hinv s hs))
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      |d * (-(t ^ 2)⁻¹)| • g (f t) = d ^ p * (t ^ (-p-1) * rampProfile q t) := by
    have ht' : 0 < t := ht
    change |d * (-(t ^ 2)⁻¹)| * ((d/t) ^ (p-1) * rampProfile q (f (f t))) = _
    rw [hinv t ht, abs_mul, abs_of_pos hd, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)), div_eq_mul_inv,
      Real.mul_rpow hd.le (inv_nonneg.mpr ht'.le), ← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_natCast t 2, ← Real.rpow_neg ht'.le]
    have hd' : d * d ^ (p-1) = d ^ p := by
      calc
        _ = d ^ (1 : ℝ) * d ^ (p-1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hd, show 1 + (p-1) = p by ring]
    have ht'' : t ^ (-(2 : ℝ)) * t ^ (-(p-1)) = t ^ (-p-1) := by
      rw [← Real.rpow_add ht']
      congr 1
      ring
    simp only [Nat.cast_ofNat]
    calc
      _ = (d * d ^ (p-1)) * ((t ^ (-(2 : ℝ)) * t ^ (-(p-1))) * rampProfile q t) := by ring
      _ = _ := by rw [hd', ht'']
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hf g
  have hI := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hf g
  rw [him] at hi hI
  refine ⟨hi.2 (IntegrableOn.congr_fun ((rampMellin_integrable p q hp hpq).const_mul (d ^ p))
    (fun t ht => (he t ht).symm) measurableSet_Ioi), ?_⟩
  change (∫ w in Ioi (0 : ℝ), g w) = _
  rw [hI, setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    rampMellin p q hp hpq, mul_comm]

/-- Exact pairwise integral with both integrability and its value. -/
theorem rampKernel_integral {p q : ℝ} (hp : 1 < p) (hpq : p < q) (x y : ℝ) :
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod volume
    Integrable (rampKernel p q x y) μ ∧
      (∫ v, rampKernel p q x y v ∂μ) = rampConstant p q * |x-y| ^ p := by
  dsimp only
  have hq : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  wlog hxy : x ≤ y generalizing x y
  · have hs : rampKernel p q y x = rampKernel p q x y := by
      funext v
      unfold rampKernel
      rw [abs_sub_comm]
    rw [abs_sub_comm x y]
    exact hs ▸ this y x (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · have he : rampKernel p q x x = 0 := by
      funext v
      simp [rampKernel, Real.zero_rpow hq.ne']
    simp [he, Real.zero_rpow hp0.ne']
  have ht (w : ℝ) (hw : w ∈ Ioi (0 : ℝ)) :
    Integrable (fun c => rampKernel p q x y (w,c)) ∧
      (∫ c, rampKernel p q x y (w,c)) = w ^ (p-1) * rampProfile q ((y-x)/w) := by
    have hw' : 0 < w := hw
    obtain ⟨hi, hv⟩ := center_change hq hxy hw'
    refine ⟨hi.const_mul (|w| ^ (p-2)), ?_⟩
    rw [show (fun c => rampKernel p q x y (w,c)) =
      (fun c => |w| ^ (p-2) * |ramp c w x - ramp c w y| ^ q) from rfl,
      abs_of_pos hw', integral_const_mul, hv, ← mul_assoc]
    congr 1
    calc
      _ = w ^ (p-2) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hw', show p-2+1=p-1 by ring]
  obtain ⟨hi, hv⟩ := width_change hp hpq (sub_pos.mpr hlt)
  have hm : Measurable (rampKernel p q x y) := by unfold rampKernel ramp clip; fun_prop
  have hN (v : ℝ × ℝ) : ‖rampKernel p q x y v‖ = rampKernel p q x y v := by
    exact Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hK : Integrable (rampKernel p q x y) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun w hw => (ht w hw).1
    · simp_rw [hN]
      exact IntegrableOn.congr_fun hi (fun w hw => (ht w hw).2.symm) measurableSet_Ioi
  refine ⟨hK, ?_⟩
  rw [integral_prod _ hK, setIntegral_congr_fun measurableSet_Ioi (fun w hw => (ht w hw).2),
    hv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]

end
end QuantumWasserstein
