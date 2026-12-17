/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Maps.Proper.Basic
import QuantumWasserstein.LineCone
import QuantumWasserstein.Mathlib.Analysis.Convex.CompactHull

/-! A compact base for the finite powered line cone. -/

set_option autoImplicit false

namespace QuantumWasserstein
open Set
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The cone, in the space of ordered-pair coordinates. -/
def lineCone (q : ℝ) : Set (ι → ι → ℝ) := {v | InLineCone q v}

omit [Fintype ι] in
theorem zero_mem_lineCone (q : ℝ) : (0 : ι → ι → ℝ) ∈ lineCone q := by
  exact ⟨0, Fin.elim0, Fin.elim0, (fun k => k.elim0), by simp⟩

omit [Fintype ι] in
theorem add_mem_lineCone {q : ℝ} {x y : ι → ι → ℝ}
    (hx : x ∈ lineCone q) (hy : y ∈ lineCone q) : x + y ∈ lineCone q := by
  obtain ⟨m, w, z, hw, hz⟩ := hx
  obtain ⟨n, W, Z, hW, hZ⟩ := hy
  refine ⟨m+n, Fin.addCases w W, Fin.addCases z Z, ?_, ?_⟩
  · refine Fin.addCases (motive := fun i => (0 : ℝ) ≤ Fin.addCases w W i) ?_ ?_
    · simpa using hw
    · simpa using hW
  · intro i j
    rw [Pi.add_apply, Pi.add_apply, hz, hZ, Fin.sum_univ_add]
    simp

omit [Fintype ι] in
theorem smul_mem_lineCone {q a : ℝ} {x : ι → ι → ℝ}
    (ha : 0 ≤ a) (hx : x ∈ lineCone q) : a • x ∈ lineCone q := by
  obtain ⟨m, w, z, hw, hz⟩ := hx
  refine ⟨m, fun k => a * w k, z, fun k => mul_nonneg ha (hw k), ?_⟩
  intro i j
  change a * x i j = _
  simp only [hz, Finset.mul_sum, mul_assoc]

omit [Fintype ι] in
theorem convex_lineCone (q : ℝ) : Convex ℝ (lineCone (ι := ι) q) := by
  intro x hx y hy a b ha hb _
  exact add_mem_lineCone (smul_mem_lineCone ha hx) (smul_mem_lineCone hb hy)

private def mass (v : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, v i j

private def labels : Set (ι → ℝ) :=
  Set.pi univ (fun _ => Icc 0 1) ∩
    ⋃ i : ι, ⋃ j : ι, {z | z i = 0 ∧ z j = 1}

private theorem labels_compact : IsCompact (labels (ι := ι)) := by
  classical
  refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  exact (isClosed_eq (continuous_apply i) continuous_const).inter
    (isClosed_eq (continuous_apply j) continuous_const)

private theorem mass_pos {q : ℝ} {z : ι → ℝ} (hz : z ∈ labels) :
    0 < mass (linePower q z) := by
  obtain ⟨i, j, hi, hj⟩ : ∃ i j, z i = 0 ∧ z j = 1 := by
    simpa only [mem_iUnion, mem_ofPred_eq] using hz.2
  have hn (i j : ι) : 0 ≤ linePower q z i j := Real.rpow_nonneg (abs_nonneg _) _
  have he : linePower q z i j = 1 := by simp [linePower, hi, hj]
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hn i j)
  refine ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hn i j) ?_⟩
  exact ⟨j, Finset.mem_univ _, by simp [he]⟩

private def normalized (q : ℝ) (z : ι → ℝ) : ι → ι → ℝ :=
  (mass (linePower q z))⁻¹ • linePower q z

private def generators (q : ℝ) : Set (ι → ι → ℝ) := insert 0 (normalized q '' labels)

private theorem generators_compact {q : ℝ} (hq : 0 < q) :
    IsCompact (generators (ι := ι) q) := by
  have h (i j : ι) : Continuous (fun z : ι → ℝ => linePower q z i j) :=
    (Real.continuous_rpow_const hq.le).comp
      ((continuous_apply i).sub (continuous_apply j)).abs
  have hm : Continuous (fun z : ι → ℝ => mass (linePower q z)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => h i j
  refine (labels_compact.image_of_continuousOn ?_).insert 0
  exact (hm.continuousOn.inv₀ fun z hz => (mass_pos hz).ne').smul
    (continuous_pi fun i => continuous_pi fun j => h i j).continuousOn

private theorem generator_factor {q : ℝ} (hq : 0 < q) (z : ι → ℝ) :
    ∃ b ∈ generators q, 0 ≤ mass (linePower q z) ∧
      linePower q z = mass (linePower q z) • b := by
  classical
  by_cases hz : ∀ i j, z i = z j
  · refine ⟨0, mem_insert _ _, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Real.rpow_nonneg (abs_nonneg _) _
    · ext i j
      simp [linePower, hz i j, Real.zero_rpow hq.ne']
  · push Not at hz
    obtain ⟨i, j, hij⟩ := hz
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ _⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image _ z hne
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image _ z hne
    have hab : z a < z b := by
      by_contra! hn
      have h₁ := ha i (Finset.mem_univ i)
      have h₂ := hb i (Finset.mem_univ i)
      have h₃ := ha j (Finset.mem_univ j)
      have h₄ := hb j (Finset.mem_univ j)
      exact hij (by linarith)
    let d := z b - z a
    have hd : 0 < d := sub_pos.mpr hab
    let u : ι → ℝ := fun k => (z k - z a) / d
    have hu : u ∈ labels := by
      refine ⟨?_, ?_⟩
      · intro k _
        exact ⟨div_nonneg (sub_nonneg.mpr (ha k (Finset.mem_univ _))) hd.le,
          (div_le_iff₀ hd).2 (by simpa [d] using sub_le_sub_right (hb k (Finset.mem_univ k)) (z a))⟩
      · exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, by simp [u, d, hd.ne']⟩⟩
    have hdu : linePower q z = d ^ q • linePower q u := by
      ext k l
      have he : z k - z l = d * (u k - u l) := by dsimp [u]; field_simp [hd.ne']; ring
      change |z k - z l| ^ q = d ^ q * |u k - u l| ^ q
      rw [he, abs_mul, abs_of_pos hd, Real.mul_rpow hd.le (abs_nonneg _)]
    refine ⟨normalized q u, mem_insert_of_mem _ ⟨u, hu, rfl⟩, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Real.rpow_nonneg (abs_nonneg _) _
    · rw [hdu]
      have hm : mass (d ^ q • linePower q u) = d ^ q * mass (linePower q u) := by
        simp only [mass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [hm, normalized, mul_smul, smul_inv_smul₀ (mass_pos hu).ne']

private theorem generators_subset_cone {q : ℝ} :
    generators (ι := ι) q ⊆ lineCone q := by
  rintro v (rfl | ⟨z, hz, rfl⟩)
  · exact zero_mem_lineCone q
  · exact smul_mem_lineCone (inv_nonneg.mpr (mass_pos hz).le) (linePower_mem_self q z)

private theorem cone_eq_base {q : ℝ} (hq : 0 < q) (x : ι → ι → ℝ) :
    x ∈ lineCone q ↔ 0 ≤ mass x ∧
      ∃ b ∈ convexHull ℝ (generators q), x = mass x • b := by
  classical
  constructor
  · intro hx
    obtain ⟨m, w, z, hw, hz⟩ := hx
    choose b hb hn he using fun k : Fin m => generator_factor hq (z k)
    have heq : x = ∑ k, (w k * mass (linePower q (z k))) • b k := by
      ext i j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hz]
      apply Finset.sum_congr rfl
      intro k _
      rw [congrFun (congrFun (he k) i) j]
      simp [mul_assoc]
    let v : Fin m → ℝ := fun k => w k * mass (linePower q (z k))
    have hv (k : Fin m) : 0 ≤ v k := mul_nonneg (hw k) (hn k)
    have hm : mass x = ∑ k, v k := by
      simp only [mass, hz]
      calc
        _ = ∑ i, ∑ k, ∑ j, w k * linePower q (z k) i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, w k * linePower q (z k) i j := Finset.sum_comm
        _ = _ := by simp only [v, mass, Finset.mul_sum]
    have h : 0 ≤ ∑ k, v k := Finset.sum_nonneg fun k _ => hv k
    refine ⟨hm.symm ▸ h, ?_⟩
    by_cases h0 : mass x = 0
    · refine ⟨0, subset_convexHull ℝ _ (mem_insert _ _), ?_⟩
      have hzero (k : Fin m) : v k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hv k).1 (hm ▸ h0) k (Finset.mem_univ _)
      rw [h0, zero_smul, heq]
      change (∑ k, v k • b k) = 0
      simp [hzero]
    · let c : Fin m → ℝ := fun k => (mass x)⁻¹ * v k
      have hmpos : 0 < mass x := lt_of_le_of_ne (hm.symm ▸ h) (Ne.symm h0)
      refine ⟨∑ k, c k • b k, mem_convexHull_of_exists_fintype c b
        (fun k => mul_nonneg (inv_nonneg.mpr hmpos.le) (hv k)) ?_ hb rfl, ?_⟩
      · simp only [c, ← Finset.mul_sum, ← hm, inv_mul_cancel₀ h0]
      · rw [Finset.smul_sum]
        refine heq.trans ?_
        apply Finset.sum_congr rfl
        intro k _
        rw [smul_smul]
        have hc : mass x * c k = v k := by
          rw [show c k = (mass x)⁻¹ * v k from rfl, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
        rw [hc]
  · rintro ⟨hn, b, hb, he⟩
    exact he.symm ▸ smul_mem_lineCone hn (convexHull_min (generators_subset_cone) (convex_lineCone q) hb)

/-- In the finite coordinate space, limits do not enlarge the line cone. -/
theorem isClosed_lineCone {q : ℝ} (hq : 0 < q) : IsClosed (lineCone (ι := ι) q) := by
  let B := convexHull ℝ (generators (ι := ι) q)
  have hB : IsCompact B := (generators_compact hq).convexHull_real_finrank
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have hM : Continuous (mass (ι := ι)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_apply j).comp (continuous_apply i)
  let T : Set (B × (ι → ι → ℝ)) :=
    {u | 0 ≤ mass u.2 ∧ u.2 = mass u.2 • (u.1 : ι → ι → ℝ)}
  have hT : IsClosed T :=
    (isClosed_le continuous_const (hM.comp continuous_snd)).inter
      (isClosed_eq continuous_snd ((hM.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)))
  have he : Prod.snd '' T = lineCone (ι := ι) q := by
    ext x
    rw [cone_eq_base hq]
    constructor
    · rintro ⟨⟨b, v⟩, ⟨hv, he⟩, rfl⟩
      exact ⟨hv, b, b.property, he⟩
    · rintro ⟨hx, b, hb, he⟩
      exact ⟨(⟨b, hb⟩, x), ⟨hx, he⟩, rfl⟩
  rw [← he]
  exact isClosedMap_snd_of_compactSpace _ hT

end
end QuantumWasserstein
