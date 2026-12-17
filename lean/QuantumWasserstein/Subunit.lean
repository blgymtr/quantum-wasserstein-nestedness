/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.CutIdentity
import QuantumWasserstein.LineCone
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Subunit exponents from finitely many cut patterns

A fixed finite tuple sees only finitely many binary interval-cut patterns.
Integrating the weights of these patterns gives actual finite cone
membership, rather than only membership in a closure.
-/

set_option autoImplicit false

namespace QuantumWasserstein
open MeasureTheory Set
open scoped symmDiff BigOperators ENNReal Classical

noncomputable section

private def inside (x : ℝ) : Set (ℝ × ℝ) :=
  {z | x - z.1 < z.2 ∧ z.2 ≤ x}

private theorem measurable_inside (x : ℝ) : MeasurableSet (inside x) :=
  (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)

private def cutMeasure (p : ℝ) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod volume).withDensity
    (fun z => ENNReal.ofReal (Real.exp (Real.log z.1 * (p - 2))))

private theorem cutMeasure_pair_ordered (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    {x y : ℝ} (hxy : x < y) :
    cutMeasure p (inside x ∆ inside y) =
      ENNReal.ofReal (2 * (y - x) ^ p / (p * (1 - p))) := by
  let A := inside x ∆ inside y
  have hA : MeasurableSet A := (measurable_inside x).symmDiff (measurable_inside y)
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (Real.log z.1 * (p - 2)))) :=
    (Real.continuous_exp.measurable.comp
      ((Real.measurable_log.comp measurable_fst).mul measurable_const)).ennreal_ofReal
  unfold cutMeasure
  rw [withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hm.indicator hA).aemeasurable]
  have hinner (w : ℝ) : (∫⁻ c, A.indicator
      (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (Real.log z.1 * (p - 2)))) (w, c)) =
      ENNReal.ofReal (Real.exp (Real.log w * (p - 2))) * volume (Ioc (x - w) x ∆ Ioc (y - w) y) := by
    change (∫⁻ c, (Ioc (x - w) x ∆ Ioc (y - w) y).indicator
      (fun _ => ENNReal.ofReal (Real.exp (Real.log w * (p - 2)))) c) = _
    rw [lintegral_indicator (measurableSet_Ioc.symmDiff measurableSet_Ioc),
      setLIntegral_const]
  simp_rw [hinner]
  have hd : 0 < y - x := sub_pos.mpr hxy
  calc
    _ = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (2 * min (y - x) w * w ^ (p - 2)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hb : volume (Ioc (x - w) x ∆ Ioc (y - w) y) ≠ ∞ :=
        ne_of_lt <| lt_of_le_of_lt (measure_mono symmDiff_subset_union)
          (lt_of_le_of_lt (measure_union_le (Ioc (x - w) x) (Ioc (y - w) y))
            (ENNReal.add_lt_top.mpr ⟨by simp [Real.volume_Ioc], by simp [Real.volume_Ioc]⟩))
      rw [← ENNReal.ofReal_toReal hb, intervalCut_center_length hxy.le hw.le,
        ← Real.rpow_def_of_pos (show 0 < w from hw),
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) (le_min hd.le hw.le)), mul_comm]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (cutMellin_integrable p _ hp hp1 hd)]
      · rw [cutMellin p _ hp hp1 hd]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        exact mul_nonneg (mul_nonneg (by norm_num) (le_min hd.le hw.le))
          (Real.rpow_nonneg hw.le _)

private theorem cutMeasure_pair (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (x y : ℝ) :
    cutMeasure p (inside x ∆ inside y) =
      ENNReal.ofReal (2 * linePower p id x y / (p * (1 - p))) := by
  rcases lt_trichotomy x y with h | h | h
  · simpa [linePower, abs_of_nonpos (sub_nonpos.mpr h.le)] using
      cutMeasure_pair_ordered p hp hp1 h
  · subst y
    simp [linePower, Real.zero_rpow hp.ne']
  · rw [symmDiff_comm]
    simpa [linePower, abs_of_nonneg (sub_nonneg.mpr h.le)] using
      cutMeasure_pair_ordered p hp hp1 h


private def pattern {n : ℕ} (x : Fin n → ℝ) (b : Finset (Fin n)) :
    Set (ℝ × ℝ) :=
  {z | ∀ i, z ∈ inside (x i) ↔ i ∈ b}

private theorem measurable_pattern {n : ℕ} (x : Fin n → ℝ) (b : Finset (Fin n)) :
    MeasurableSet (pattern x b) := by
  classical
  have he : pattern x b = ⋂ i : Fin n,
      (if i ∈ b then inside (x i) else (inside (x i))ᶜ) := by
    ext z
    simp only [pattern, mem_ofPred_eq, mem_iInter]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ b <;> simp [hi]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ b
  · simpa [hi] using measurable_inside (x i)
  · simpa [hi] using (measurable_inside (x i)).compl

private theorem pattern_disjoint {n : ℕ} (x : Fin n → ℝ) :
    (Set.univ : Set (Finset (Fin n))).PairwiseDisjoint (pattern x) := by
  classical
  intro a _ b _ hab
  apply Set.disjoint_left.mpr
  intro z ha hb
  change (∀ i, z ∈ inside (x i) ↔ i ∈ a) at ha
  change (∀ i, z ∈ inside (x i) ↔ i ∈ b) at hb
  apply hab
  ext i
  exact (ha i).symm.trans (hb i)

private def separates {n : ℕ} (i j : Fin n) (b : Finset (Fin n)) : Prop :=
  (i ∈ b ∧ j ∉ b) ∨ (j ∈ b ∧ i ∉ b)

private theorem pair_partition {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    inside (x i) ∆ inside (x j) =
      ⋃ b ∈ (Finset.univ.filter (separates i j)), pattern x b := by
  classical
  ext z
  simp only [mem_symmDiff, mem_iUnion]
  constructor
  · intro h
    let b := Finset.univ.filter (fun k => z ∈ inside (x k))
    have hb (k : Fin n) : k ∈ b ↔ z ∈ inside (x k) := by simp [b]
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun k => (hb k).symm⟩
    simpa only [separates, hb] using h
  · rintro ⟨b, hb, hz⟩
    change (∀ k, z ∈ inside (x k) ↔ k ∈ b) at hz
    rw [hz i, hz j]
    exact (Finset.mem_filter.mp hb).2

/-- The classical theorem for 0 < p < 1 and every positive output power.
The measure of each finite cut pattern is used as its coefficient. -/
theorem subunit_mem_lineCone {n : ℕ} {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (x : Fin n → ℝ) : InLineCone q (linePower p x) := by
  classical
  let μ := cutMeasure p
  let e := (Fintype.equivFin (Finset (Fin n))).symm
  let c : ℝ := p * (1 - p) / 2
  let w (b : Finset (Fin n)) : ℝ := c * (μ (pattern x b)).toReal
  let z (b : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ b then 1 else 0
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨Fintype.card (Finset (Fin n)), w ∘ e, z ∘ e,
    fun _ => mul_nonneg hc.le ENNReal.toReal_nonneg, ?_⟩
  intro i j
  let J := Finset.univ.filter (separates i j)
  have hm : μ (inside (x i) ∆ inside (x j)) =
      ∑ b ∈ J, μ (pattern x b) := by
    rw [pair_partition]
    exact measure_biUnion_finset
      (fun a _ b _ hab => pattern_disjoint x (Set.mem_univ a) (Set.mem_univ b) hab) (fun b _ => measurable_pattern x b)
  have hfin (b : Finset (Fin n)) (hb : b ∈ J) : μ (pattern x b) ≠ ∞ := by
    apply ne_of_lt
    have hsub : pattern x b ⊆ inside (x i) ∆ inside (x j) := by
      rw [pair_partition]
      exact subset_iUnion_of_subset b (subset_iUnion_of_subset hb (Set.Subset.rfl))
    exact (measure_mono hsub).trans_lt (by rw [cutMeasure_pair p hp hp1]; exact ENNReal.ofReal_lt_top)
  have hmass : ∑ b ∈ J, (μ (pattern x b)).toReal =
      2 * linePower p x i j / (p * (1-p)) := by
    rw [← ENNReal.toReal_sum hfin, ← hm, cutMeasure_pair p hp hp1,
      ENNReal.toReal_ofReal (by unfold linePower; positivity)]
    rfl
  have hbit (b : Finset (Fin n)) :
      linePower q (z b) i j = if separates i j b then 1 else 0 := by
    by_cases hi : i ∈ b <;> by_cases hj : j ∈ b <;>
      simp [linePower, z, separates, hi, hj, Real.zero_rpow hq.ne']
  calc
    linePower p x i j = c * (∑ b ∈ J, (μ (pattern x b)).toReal) := by
      rw [hmass]
      dsimp [c]
      field_simp [hp.ne', (sub_pos.mpr hp1).ne']
    _ = ∑ b : Finset (Fin n), w b * linePower q (z b) i j := by
      rw [Finset.mul_sum]
      symm
      simp_rw [hbit, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite]
      simp [J, w]
    _ = _ := (Equiv.sum_comp e (fun b => w b * linePower q (z b) i j)).symm


end
end QuantumWasserstein
