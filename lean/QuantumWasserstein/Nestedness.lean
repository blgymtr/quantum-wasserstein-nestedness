/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.PowerRange
import QuantumWasserstein.Subunit
import QuantumWasserstein.ThresholdCuts

/-! The full finite classical theorem and its spectral assembly. -/

set_option autoImplicit false

namespace QuantumWasserstein

/-- The statement of the paper's classical theorem for finite powers. -/
def ClassicalNestedness : Prop :=
  ∀ (n : ℕ) (p q : ℝ), 0 < p → p ≤ q →
    ∀ x : Fin n → ℝ, InLineCone q (linePower p x)

/-- For 0 < p ≤ 1 the cut proofs work for every positive target power,
even without p ≤ q. -/
theorem nonunit_mem_lineCone {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (x : Fin n → ℝ) :
    InLineCone q (linePower p x) := by
  rcases lt_or_eq_of_le hp1 with h | rfl
  · exact subunit_mem_lineCone hp h hq x
  · exact one_mem_lineCone hq x

/-- The corresponding finite spectral coefficient identity. The caller
supplies the spectral projection family in the common eigenbasis. -/
theorem nonunit_finite_spectral {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Fin n → Fin n → E) {p q : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (x : Fin n → ℝ) :
    ∃ m : ℕ, ∃ z : Fin m → Fin n → ℝ,
      spectralCost P p x = ∑ k, spectralCost P q (z k) :=
  finiteSpectralReduction P p q hq x (nonunit_mem_lineCone hp hp1 hq x)

/-- The paper's classical nestedness theorem for all finite positive powers. -/
theorem classicalNestedness : ClassicalNestedness := by
  intro n p q hp hpq x
  rcases lt_or_eq_of_le hpq with h | rfl
  · by_cases hp1 : p ≤ 1
    · exact nonunit_mem_lineCone hp hp1 (hp.trans h) x
    · exact superunit_mem_lineCone (lt_of_not_ge hp1) h x
  · exact linePower_mem_self p x

/-- The full finite-power identity on a supplied joint spectral family. -/
theorem nested_finite_spectral {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Fin n → Fin n → E) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (x : Fin n → ℝ) :
    ∃ m : ℕ, ∃ z : Fin m → Fin n → ℝ,
      spectralCost P p x = ∑ k, spectralCost P q (z k) :=
  finiteSpectralReduction P p q (hp.trans_le hpq) x (classicalNestedness n p q hp hpq x)

end QuantumWasserstein
