/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.LineCone
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Sort

/-! The finite threshold-cut proof for the endpoint p = 1. -/

set_option autoImplicit false

namespace QuantumWasserstein
open scoped BigOperators

noncomputable section

private def cut {n : ℕ} (k : ℕ) (i : Fin n) : ℝ :=
  if k < i.val then 1 else 0

private def extended {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then x ⟨k, h⟩ else 0

private def gap {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k + 1 < n then extended x (k + 1) - extended x k else 0

private theorem gap_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (k : ℕ) :
    0 ≤ gap x k := by
  unfold gap
  split
  next h =>
    have hk : k < n := by omega
    simp only [extended, dite_eq_left h, dite_eq_left hk]
    exact sub_nonneg.mpr (hx (show (⟨k, hk⟩ : Fin n) ≤ ⟨k + 1, h⟩ by
      exact Nat.le_succ _))
  next => exact le_rfl

private theorem sum_thresholds {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ k : Fin n, gap x k.val * cut k.val i) = x i - extended x 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => gap x k * cut k i)]
  calc
    _ = ∑ k ∈ Finset.range i.val, gap x k * cut k i := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr i.isLt.le)
      intro k _ hk
      have hki : ¬ k < i.val := fun h => hk (Finset.mem_range.mpr h)
      simp [cut, hki]
    _ = ∑ k ∈ Finset.range i.val, (extended x (k + 1) - extended x k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hn : k + 1 < n := by have := i.isLt; omega
      simp [gap, cut, hk, hn]
    _ = _ := by rw [Finset.sum_range_sub]; simp [extended, i.isLt]

private theorem cut_distance {n : ℕ} {q : ℝ} (hq : 0 < q)
    (k : ℕ) {i j : Fin n} (hij : i ≤ j) :
    linePower q (cut k) i j = cut k j - cut k i := by
  have hval : i.val ≤ j.val := hij
  by_cases hi : k < i.val
  · have hj : k < j.val := lt_of_lt_of_le hi hval
    simp [linePower, cut, hi, hj, Real.zero_rpow hq.ne']
  · by_cases hj : k < j.val
    · simp [linePower, cut, hi, hj]
    · simp [linePower, cut, hi, hj, Real.zero_rpow hq.ne']

private theorem sorted_one_mem {n : ℕ} {q : ℝ} (hq : 0 < q)
    (x : Fin n → ℝ) (hx : Monotone x) : InLineCone q (linePower 1 x) := by
  refine ⟨n, fun k => gap x k.val, fun k => cut k.val, fun k => gap_nonneg hx k.val, ?_⟩
  have ordered (i j : Fin n) (hij : i ≤ j) :
      linePower 1 x i j = ∑ k : Fin n, gap x k.val * linePower q (cut k.val) i j := by
    simp_rw [cut_distance hq _ hij, mul_sub]
    rw [Finset.sum_sub_distrib, sum_thresholds, sum_thresholds]
    simp [linePower, abs_of_nonpos (sub_nonpos.mpr (hx hij))]
  intro i j
  rcases le_total i j with h | h
  · exact ordered i j h
  · simpa only [linePower, abs_sub_comm (x j) (x i),
      abs_sub_comm (cut _ j) (cut _ i)] using ordered j i h

/-- Section 3, classical theorem at p = 1: all positive output powers. -/
theorem one_mem_lineCone {n : ℕ} {q : ℝ} (hq : 0 < q)
    (x : Fin n → ℝ) : InLineCone q (linePower 1 x) := by
  let e := Tuple.sort x
  have h := sorted_one_mem hq (x ∘ e) (Tuple.monotone_sort x)
  change InLineCone q (fun i j => |x i - x j| ^ (1 : ℝ))
  simpa only [linePower, Function.comp_apply, Equiv.apply_symm_apply] using h.pullback e.symm

end
end QuantumWasserstein
