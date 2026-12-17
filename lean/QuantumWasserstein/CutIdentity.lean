/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.Mellin
import Mathlib.Data.Set.SymmDiff

/-! The paper's interval-cut identity, with both integrations. -/

set_option autoImplicit false

namespace QuantumWasserstein
open MeasureTheory Set
open scoped symmDiff

noncomputable section

private theorem separated_symmDiff {a b c d : ℝ} (hbc : b ≤ c) :
    Ioc a b ∆ Ioc c d = Ioc a b ∪ Ioc c d := by
  ext z
  simp only [mem_symmDiff, mem_union, mem_Ioc]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨ha, hb⟩ | ⟨hc, hd⟩)
    · exact Or.inl ⟨⟨ha, hb⟩, fun H => not_lt_of_ge (hb.trans hbc) H.1⟩
    · exact Or.inr ⟨⟨hc, hd⟩, fun H => not_lt_of_ge (H.2.trans hbc) hc⟩

private theorem overlapping_symmDiff {a b c d : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) :
    Ioc a c ∆ Ioc b d = Ioc a b ∪ Ioc c d := by
  ext z
  simp only [mem_symmDiff, mem_union, mem_Ioc]
  constructor
  · rintro (⟨⟨ha, hc⟩, hbd⟩ | ⟨⟨hb, hd⟩, hac⟩)
    · exact Or.inl ⟨ha, le_of_not_gt (fun h => hbd ⟨h, hc.trans hcd⟩)⟩
    · exact Or.inr ⟨lt_of_not_ge (fun h => hac ⟨hab.trans_lt hb, h⟩), hd⟩
  · rintro (⟨ha, hb⟩ | ⟨hc, hd⟩)
    · exact Or.inl ⟨⟨ha, hb.trans hbc⟩, fun H => not_lt_of_ge hb H.1⟩
    · exact Or.inr ⟨⟨hbc.trans_lt hc, hd⟩, fun H => not_lt_of_ge H.2 hc⟩

private theorem length_union {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (volume (Ioc a b ∪ Ioc c d)).toReal = (b - a) + (d - c) := by
  have hd : Disjoint (Ioc a b) (Ioc c d) := by
    apply Set.disjoint_left.mpr
    exact fun _ hx hy => not_lt_of_ge (hx.2.trans hbc) hy.1
  rw [measure_union hd measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]
  exact ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))

/-- Centers whose interval contains exactly one point have length
twice the smaller of the width and the point separation. -/
theorem intervalCut_center_length {x y w : ℝ} (hxy : x ≤ y) (hw : 0 ≤ w) :
    (volume (Ioc (x - w) x ∆ Ioc (y - w) y)).toReal = 2 * min (y - x) w := by
  by_cases h : w ≤ y - x
  · have hx : x ≤ y - w := by linarith
    rw [separated_symmDiff hx, length_union (sub_le_self _ hw) hx (sub_le_self _ hw),
      min_eq_right h]
    ring
  · have hy : y - w ≤ x := by linarith
    rw [overlapping_symmDiff (sub_le_sub_right hxy w) hy hxy,
      length_union (sub_le_sub_right hxy w) hy hxy, min_eq_left (le_of_not_ge h)]
    ring

/-- The original half-open interval indicator at a given point. -/
def intervalCut (c w x : ℝ) : ℝ := (Ico c (c + w)).indicator (fun _ => 1) x

theorem intervalCut_center_integral {x y w : ℝ} (hxy : x ≤ y) (hw : 0 ≤ w) :
    (∫ c : ℝ, |intervalCut c w y - intervalCut c w x|) = 2 * min (y - x) w := by
  let S := Ioc (x - w) x ∆ Ioc (y - w) y
  have hx (c : ℝ) : x ∈ Ico c (c + w) ↔ c ∈ Ioc (x - w) x := by
    simp only [mem_Ico, mem_Ioc]
    constructor <;> intro h
    · exact ⟨by linarith [h.2], h.1⟩
    · exact ⟨h.2, by linarith [h.1]⟩
  have hy (c : ℝ) : y ∈ Ico c (c + w) ↔ c ∈ Ioc (y - w) y := by
    simp only [mem_Ico, mem_Ioc]
    constructor <;> intro h
    · exact ⟨by linarith [h.2], h.1⟩
    · exact ⟨h.2, by linarith [h.1]⟩
  have hpoint (c : ℝ) : |intervalCut c w y - intervalCut c w x| =
      S.indicator (fun _ => 1) c := by
    by_cases h₁ : c ∈ Ioc (x - w) x <;> by_cases h₂ : c ∈ Ioc (y - w) y <;>
      simp [intervalCut, Set.indicator, hx c, hy c, S, mem_symmDiff, h₁, h₂]
  simp_rw [hpoint]
  rw [integral_indicator (measurableSet_Ioc.symmDiff measurableSet_Ioc), setIntegral_const]
  simpa [S, Measure.real] using intervalCut_center_length hxy hw

/-- Iterated Lebesgue integral in the interval-cut lemma of the note. -/
theorem intervalCut_identity {p x y : ℝ} (hp : 0 < p) (hp1 : p < 1) (hxy : x < y) :
    (∫ w in Ioi (0 : ℝ), (∫ c : ℝ, |intervalCut c w y - intervalCut c w x|) *
      w ^ (p - 2)) = 2 * (y - x) ^ p / (p * (1 - p)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun w hw => congrArg (fun t : ℝ => t * w ^ (p - 2))
      (intervalCut_center_integral hxy.le hw.le))]
  exact cutMellin p (y - x) hp hp1 (sub_pos.mpr hxy)

end
end QuantumWasserstein
