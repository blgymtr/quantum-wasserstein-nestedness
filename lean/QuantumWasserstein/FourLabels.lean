/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.LineCone
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The exact four-label witness from the paper's example. -/

set_option autoImplicit false

namespace QuantumWasserstein
open scoped BigOperators

noncomputable section

def fourLabelWeights : Fin 6 → ℝ :=
  ![(259 : ℝ) / 3060, 7 / 1020, 1 / 9, 2 / 21, 193 / 21420, 9 / 340]

def fourLabelWitnesses : Fin 6 → Fin 4 → ℝ :=
  ![![0, 0, 1, 3], ![0, 1, 0, 3], ![0, 1, 2, 3],
    ![0, 1, 3, 3], ![0, 2, 3, 3], ![0, 3, 2, 3]]

/-- The six-term representation for the 2-cost of the labels 0,1,2,3. -/
theorem fourLabel_exact (i j : Fin 4) :
    linePower (2 : ℝ) (fun k : Fin 4 => (k.val : ℝ)) i j =
      ∑ l : Fin 6, fourLabelWeights l * linePower (3 : ℝ) (fourLabelWitnesses l) i j := by
  simp only [linePower, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, fourLabelWeights, fourLabelWitnesses]

theorem fourLabel_mem_lineCone :
    InLineCone (3 : ℝ) (linePower (2 : ℝ) (fun k : Fin 4 => (k.val : ℝ))) := by
  refine ⟨6, fourLabelWeights, fourLabelWitnesses, ?_, fourLabel_exact⟩
  intro l
  fin_cases l <;> norm_num [fourLabelWeights]

end
end QuantumWasserstein
