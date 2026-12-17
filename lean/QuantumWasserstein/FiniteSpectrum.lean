/-
SPDX-License-Identifier: MIT
-/
import QuantumWasserstein.DiagonalCalculus

/-! A finite-spectrum self-adjoint element supplies its finite projection resolution. -/

set_option autoImplicit false

namespace QuantumWasserstein
open scoped BigOperators

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [StarModule ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

noncomputable section

omit [StarModule ℝ A] in
theorem finiteSpectrum_resolution (a : A) (ha : IsSelfAdjoint a)
    (hfin : (spectrum ℝ a).Finite) :
    ∃ n : ℕ, ∃ x : Fin n → ℝ, ∃ P : Fin n → A,
      ProjectionResolution P ∧ a = diagonal P x := by
  classical
  let := hfin.fintype
  let n := Fintype.card (spectrum ℝ a)
  let e : Fin n ≃ spectrum ℝ a := (Fintype.equivFin (spectrum ℝ a)).symm
  let x : Fin n → ℝ := fun i => (e i : ℝ)
  have hx : Function.Injective x := fun _ _ H => e.injective (Subtype.ext H)
  let f : Fin n → ℝ → ℝ := fun i t => if t = x i then 1 else 0
  let P : Fin n → A := fun i => cfc (f i) a
  have hsum (g : Fin n → ℝ) (t : ℝ) (ht : t ∈ spectrum ℝ a) :
      ∑ i, g i * f i t = g (e.symm ⟨t,ht⟩) := by
    let j := e.symm ⟨t,ht⟩
    have h : x j = t := congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩)
    rw [Finset.sum_eq_single j]
    · simp [f, h, j]
    · intro i _ hij
      have hn : t ≠ x i := fun h' => hij (hx (h'.symm.trans h.symm))
      simp [f, hn]
    · simp
  refine ⟨n, x, P, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    simpa [P] using (cfc_star (f i) a).symm
  · intro i
    change cfc (f i) a * cfc (f i) a = _
    rw [← cfc_mul _ _ _ (hfin.continuousOn _) (hfin.continuousOn _)]
    refine cfc_congr fun t _ => ?_
    by_cases ht : t = x i <;> simp [f, ht]
  · intro i j hij
    change cfc (f i) a * cfc (f j) a = 0
    rw [← cfc_mul _ _ _ (hfin.continuousOn _) (hfin.continuousOn _), ← cfc_zero ℝ a]
    refine cfc_congr fun t _ => ?_
    by_cases ht : t = x i
    · have hn : t ≠ x j := fun h => hij (hx (ht.symm.trans h))
      simp [f, hn]
    · simp [f, ht]
  · change (∑ i, cfc (f i) a) = _
    rw [← cfc_sum_univ f a (fun i => hfin.continuousOn (f i)), ← cfc_one ℝ a ha]
    exact cfc_congr fun t ht => by simpa using hsum (fun _ => 1) t ht
  · unfold diagonal P
    have hcoeff (i : Fin n) : x i • cfc (f i) a = cfc (fun t => x i * f i t) a := by
      exact (cfc_const_mul _ _ _ (hfin.continuousOn _)).symm
    simp_rw [hcoeff]
    rw [← cfc_sum_univ _ a (fun i => hfin.continuousOn _)]
    calc
      a = cfc id a := (cfc_id ℝ a ha).symm
      _ = _ := cfc_congr fun t ht => by
        have he : x (e.symm ⟨t, ht⟩) = t := congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩)
        simpa only [Finset.sum_apply, he, id_eq] using (hsum x t ht).symm

omit [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- Conversely, a finite diagonal resolution has finite real spectrum. -/
theorem diagonal_finiteSpectrum {ι : Type*} [Fintype ι] {P : ι → A}
    (hP : ProjectionResolution P) (x : ι → ℝ) :
    (spectrum ℝ (diagonal P x)).Finite := by
  apply (Set.finite_range x).subset
  refine (AlgHom.spectrum_apply_subset (diagonalStarAlgHom hP).toAlgHom x).trans ?_
  rw [Pi.spectrum_eq]
  intro r hr
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
  have hspec : spectrum ℝ (x i) = {x i} := by
    simpa using (spectrum.scalar_eq (A := ℝ) (x i))
  exact ⟨i, (Set.mem_singleton_iff.mp (hspec ▸ hi)).symm⟩

end
end QuantumWasserstein
