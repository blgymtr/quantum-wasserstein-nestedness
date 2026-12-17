/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Instances.Real.Lemmas

/-! Compactness of the convex hull in finite dimension. -/

open scoped BigOperators
open Set

set_option autoImplicit false

theorem IsCompact.convexHull_real_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [convexHull_empty]
    exact isCompact_empty
  let N := Module.finrank ℝ E + 1
  let F : (Fin N → ℝ) × (Fin N → E) → E := fun (w, z) => ∑ i, w i • z i
  let W : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  let T : Set ((Fin N → ℝ) × (Fin N → E)) :=
    W ×ˢ Set.pi Set.univ (fun _ => s)
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have hW : IsCompact W := by
    refine (isCompact_univ_pi (fun _ : Fin N => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ ?_
    · have he : W = (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          {w : Fin N → ℝ | ∑ i, w i = 1} := by ext; simp [W]
      rw [he]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · intro w hw i _
      exact ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
  have hT : IsCompact T := hW.prod (isCompact_univ_pi fun _ => hs)
  have he : F '' T = convexHull ℝ s := by
    ext y
    constructor
    · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
        (fun i => hz i (mem_univ i)) rfl
    · intro hy
      obtain ⟨ι, hι, z, w, hz, hInd, hw, hsum, hval⟩ :=
        eq_pos_convex_span_of_mem_convexHull hy
      let e := Fintype.equivFin ι
      let m := Fintype.card ι
      have hm : m ≤ N := hInd.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let d := N - m
      have hd : m + d = N := Nat.add_sub_of_le hm
      have hw' : ∑ i : Fin m, w (e.symm i) = 1 := (e.symm.sum_comp w).trans hsum
      have hz' : ∑ i : Fin m, w (e.symm i) • z (e.symm i) = y :=
        (e.symm.sum_comp (fun i => w i • z i)).trans hval
      let w' : Fin (m + d) → ℝ := Fin.addCases (w ∘ e.symm) (fun _ => 0)
      let z' : Fin (m + d) → E := Fin.addCases (z ∘ e.symm) (fun _ => b)
      let a := finCongr hd
      refine ⟨(w' ∘ a.symm, z' ∘ a.symm), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        change 0 ≤ w' (a.symm i)
        refine Fin.addCases (m := m) (n := d) (motive := fun j => 0 ≤ w' j) ?_ ?_ (a.symm i)
        · intro j
          simpa [w'] using (hw (e.symm j)).le
        · intro j
          simp [w']
      · change (∑ i, w' (a.symm i)) = 1
        rw [a.symm.sum_comp w', Fin.sum_univ_add]
        simpa [w'] using hw'
      · intro i _
        change z' (a.symm i) ∈ s
        refine Fin.addCases (m := m) (n := d) (motive := fun j => z' j ∈ s) ?_ ?_ (a.symm i)
        · intro j
          simpa [z'] using hz (mem_range_self (e.symm j))
        · intro j
          simpa [z'] using hb
      · change (∑ i, w' (a.symm i) • z' (a.symm i)) = y
        rw [a.symm.sum_comp (fun j => w' j • z' j), Fin.sum_univ_add]
        simpa [w', z'] using hz'
  rw [← he]
  exact hT.image hF
