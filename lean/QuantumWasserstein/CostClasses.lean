/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.QuantumCost

/-! Finite sets of observables and the operator-norm endpoint. -/

set_option autoImplicit false

namespace QuantumWasserstein
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
open scoped BigOperators TensorProduct
open ContinuousLinearMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Obs" => H →L[ℂ] H
local notation "Cost" => HilbertTensor H (StrongDual ℂ H) →L[ℂ] HilbertTensor H (StrongDual ℂ H)

private theorem diagonal_add_const {ι : Type*} [Fintype ι] {P : ι → Obs}
    (hP : ProjectionResolution P) (x : ι → ℝ) (r : ℝ) :
    diagonal P (fun i => x i + r) = diagonal P x + r • (1 : Obs) := by
  simp only [diagonal, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hP.total]

private theorem quantumCost_shift (a : Obs) (ha : IsObservable a)
    {p : ℝ} (hp : 0 < p) (r : ℝ) :
    IsObservable (a + r • (1 : Obs)) ∧ quantumCost p (a + r • (1 : Obs)) = quantumCost p a := by
  obtain ⟨n, x, P, hP, rfl⟩ := finiteSpectrum_resolution a ha.1 ha.realSpectrum
  rw [← diagonal_add_const hP x r]
  refine ⟨diagonal_observable hP _, ?_⟩
  have hL := leftTensor_resolution (K := StrongDual ℂ H) hP
  have hR := rightTensor_resolution (H := H) hP.transpose
  have hC (i j : Fin n) := tensorOperator_commute (P i) (opTranspose (P j))
  simp_rw [quantumCost_diagonal, poweredDifference_eq_spectralCost hL hR hC hp]
  simp only [spectralCost, linePower, add_sub_add_right_eq_sub]

/-- The paper's finite-exponent class uses finite sets, not lists, of observables. -/
def costClass (p : ℝ) : Set Cost :=
  {C | ∃ s : Finset Obs, (∀ a ∈ s, IsObservable a) ∧ C = ∑ a ∈ s, quantumCost p a}

/-- Arbitrary finite indexed sums can be represented by a finite set of
distinct observables: add different scalar identities on repeated inputs. -/
theorem sum_mem_costClass {ι : Type*} (s : Finset ι) (a : ι → Obs)
    {p : ℝ} (hp : 0 < p) (ha : ∀ i ∈ s, IsObservable (a i)) :
    (∑ i ∈ s, quantumCost p (a i)) ∈ costClass p := by
  classical
  cases subsingleton_or_nontrivial H with
  | inl h =>
    let := h
    have hz (a : Obs) : quantumCost p a = 0 := by
      have he : signedDifference a = 0 := by
        let : Subsingleton (H ⊗[ℂ] StrongDual ℂ H) := inferInstance
        ext1 z
        refine UniformSpace.Completion.induction_on z
          (isClosed_eq (signedDifference a).continuous (0 : Cost).continuous) ?_
        intro z
        rw [Subsingleton.elim z 0, UniformSpace.Completion.coe_zero, map_zero, map_zero]
      simp [quantumCost, he, Real.zero_rpow hp.ne']
    simp only [hz, Finset.sum_const_zero]
    exact ⟨∅, by simp, by simp⟩
  | inr h =>
    let := h
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t, ht, he⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      have hinj : Function.Injective (fun r : ℝ => a i + r • (1 : Obs)) := by
        intro r z h
        have hh : r • (1 : Obs) = z • (1 : Obs) := add_left_cancel h
        exact smul_left_injective ℝ (one_ne_zero : (1 : Obs) ≠ 0) hh
      have hf : (Set.range (fun r : ℝ => a i + r • (1 : Obs))).Infinite :=
        Set.infinite_range_of_injective hinj
      obtain ⟨b, ⟨r, rfl⟩, hb⟩ := hf.exists_notMem_finset t
      obtain ⟨hb', hcost⟩ := quantumCost_shift (a i) (ha i (Finset.mem_insert_self _ _)) hp r
      refine ⟨insert (a i + r • (1 : Obs)) t, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hb'
        · exact ht j hj
      · rw [Finset.sum_insert hi, Finset.sum_insert hb, hcost, he]

theorem zero_mem_costClass (p : ℝ) : (0 : Cost) ∈ costClass p := ⟨∅, by simp⟩

theorem add_mem_costClass {p : ℝ} (hp : 0 < p) {C D : Cost}
    (hC : C ∈ costClass p) (hD : D ∈ costClass p) : C + D ∈ costClass p := by
  classical
  obtain ⟨s, hs, rfl⟩ := hC
  obtain ⟨t, ht, rfl⟩ := hD
  have h := sum_mem_costClass (s.disjSum t) (Sum.elim id id) hp (by
    intro j hj
    cases j with
    | inl a => exact hs a (Finset.inl_mem_disjSum.mp hj)
    | inr a => exact ht a (Finset.inr_mem_disjSum.mp hj))
  simpa [Finset.sum_disjSum] using h

/-- The finite-exponent inclusion, with the original finite sets of observables. -/
theorem costClass_of_classical {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : ∀ n (x : Fin n → ℝ), InLineCone q (linePower p x)) :
    costClass (H := H) p ⊆ costClass q := by
  classical
  rintro C ⟨s, hs, rfl⟩
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (zero_mem_costClass (H := H) q)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨m, b, hb, he⟩ := quantumCost_decompose a (hs a (Finset.mem_insert_self _ _)) hp hq hc
    rw [he]
    exact add_mem_costClass hq (sum_mem_costClass Finset.univ b hq (fun i _ => hb i))
      (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)))

theorem costClass_nested {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    costClass (H := H) p ⊆ costClass q :=
  costClass_of_classical hp (hp.trans_le hpq) fun n x => classicalNestedness n p q hp hpq x

/-- All subunit positive powers give the same quantum cost class. -/
theorem costClass_eq_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    costClass (H := H) p = costClass 1 :=
  Set.Subset.antisymm (costClass_nested hp hp1)
    (costClass_of_classical zero_lt_one hp fun _ x => nonunit_mem_lineCone zero_lt_one le_rfl hp x)

/-- The operator-norm limit class in Bunth–Pitrik–Titkos–Virosztek,
arXiv:2501.08066v3, equation (28). -/
def costClassInfinity : Set Cost :=
  {C | 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℝ, ∀ q ≥ p₀,
    ∃ D ∈ costClass q, ‖C - D‖ ≤ ε}

/-- The infinity endpoint follows with a constant approximating operator. -/
theorem costClass_le_infinity {p : ℝ} (hp : 0 < p) :
    costClass (H := H) p ⊆ costClassInfinity := by
  intro C hC
  refine ⟨?_, fun ε hε => ⟨p, fun q hq => ⟨C, costClass_nested hp hq hC, ?_⟩⟩⟩
  · obtain ⟨s, _, rfl⟩ := hC
    exact Finset.sum_nonneg fun a _ => quantumCost_nonneg a
  · have hnorm : ‖C - C‖ = 0 := by
      rw [sub_self]
      exact (ContinuousLinearMap.opNorm_zero : ‖(0 : Cost)‖ = 0)
    rw [hnorm]
    exact hε.le

end
end QuantumWasserstein
