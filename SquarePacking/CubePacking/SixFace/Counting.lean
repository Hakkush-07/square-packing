module

public import SquarePacking.CubePacking.Sections.Basic

/-! # Volume in the six boundary layers of a cube

A point belongs to at most two of the three pairs of layers unless all three
coordinates lie near an endpoint. The eight corner boxes have volume `(2s)^3`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking.SixFace

/-- The two outer intervals in one coordinate. -/
def ends (k s : ℝ) : Set ℝ := Ico 0 s ∪ Ioc (k - s) k

/-- The two opposite layers perpendicular to axis `i`, inside the reference cube. -/
def band (k s : ℝ) (i : Fin 3) : Set Point3 :=
  univ.pi fun j => if j = i then ends k s else Icc 0 k

private theorem measurableSet_ends (k s : ℝ) : MeasurableSet (ends k s) :=
  measurableSet_Ico.union measurableSet_Ioc

theorem measurableSet_band (k s : ℝ) (i : Fin 3) : MeasurableSet (band k s i) := by
  apply MeasurableSet.univ_pi
  intro j
  by_cases h : j = i <;> simp [h, measurableSet_ends, measurableSet_Icc]

private theorem volume_ends {k s : ℝ} (hs : 0 ≤ s) (hk : 2 * s ≤ k) :
    volume (ends k s) = ENNReal.ofReal (2 * s) := by
  have hd : Disjoint (Ico (0 : ℝ) s) (Ioc (k - s) k) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    linarith [hp.2, hq.1]
  rw [ends, measure_union hd measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    sub_zero, sub_sub_cancel, ← ENNReal.ofReal_add hs hs, two_mul]

private theorem mem_ends_iff {k s u : ℝ} (hu : u ∈ Icc 0 k) :
    u ∈ ends k s ↔ u < s ∨ k - s < u := by
  constructor
  · rintro (h | h)
    exacts [Or.inl h.2, Or.inr h.1]
  · rintro (h | h)
    exacts [Or.inl ⟨hu.1, h⟩, Or.inr ⟨h, hu.2⟩]

theorem mem_band_iff {k s : ℝ} {i : Fin 3} {p : Point3} (hp : p ∈ container k) :
    p ∈ band k s i ↔ p i < s ∨ k - s < p i := by
  rw [← mem_ends_iff (show p i ∈ Icc 0 k from ⟨hp.1 i, hp.2 i⟩)]
  constructor
  · intro h
    simpa [band] using (h i (mem_univ i))
  · intro h j _
    by_cases hj : j = i
    · subst j; simpa using h
    · simpa [hj] using (show p j ∈ Icc 0 k from ⟨hp.1 j, hp.2 j⟩)

theorem band_subset_container {k s : ℝ} (hs : 0 ≤ s) (hk : 2 * s ≤ k) (i : Fin 3) :
    band k s i ⊆ container k := by
  intro p hp
  have h (j : Fin 3) : p j ∈ Icc 0 k := by
    have hj := hp j (mem_univ j)
    by_cases he : j = i
    · simp only [ite_eq_left he] at hj
      rcases hj with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
    · simpa only [ite_eq_right he] using hj
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

theorem volumeReal_band {k s : ℝ} (hs : 0 ≤ s) (hk : 2 * s ≤ k) (i : Fin 3) :
    volume.real (band k s i) = 2 * s * k ^ 2 := by
  have hk₀ : 0 ≤ k := by linarith
  rw [measureReal_def, band, volume_pi_pi, Fin.prod_univ_three]
  fin_cases i <;>
    simp [Real.volume_Icc, volume_ends hs hk, ENNReal.toReal_ofReal, hs, hk₀] <;> ring

/-- The unused volume in the three pairs of wall layers is at most twice the
unused volume in the container plus the volume of its eight corners. -/
theorem sum_band_inter_le {k s : ℝ} (hs : 0 ≤ s) (hk : 2 * s ≤ k)
    {U : Set Point3} (hU : U ⊆ container k) (hm : MeasurableSet U) :
    (∑ i : Fin 3, volume.real (U ∩ band k s i)) ≤ 2 * volume.real U + (2 * s) ^ 3 := by
  let A := fun i : Fin 3 => U ∩ band k s i
  let corners : Set Point3 := univ.pi fun _ => ends k s
  have hK : volume (container k) ≠ ∞ := by rw [volume_container]; finiteness
  have hUf : volume U ≠ ∞ := measure_ne_top_of_subset hU hK
  have finite {S : Set Point3} (h : S ⊆ U) : volume S ≠ ∞ := measure_ne_top_of_subset h hUf
  have inU (i : Fin 3) : A i ⊆ U := inter_subset_left
  have measurable (i : Fin 3) : MeasurableSet (A i) := hm.inter (measurableSet_band k s i)
  have cornerVol : volume corners = ENNReal.ofReal (2 * s) ^ 3 := by
    simp [corners, volume_pi_pi, volume_ends hs hk]
  have cornerSub : (A 0 ∩ A 1) ∩ A 2 ⊆ corners := by
    rintro p ⟨⟨h₀, h₁⟩, h₂⟩ i _
    have edge (j : Fin 3) (hj : p ∈ A j) : p j ∈ ends k s := by
      simpa [band] using hj.2 j (mem_univ j)
    fin_cases i <;> first | exact edge 0 h₀ | exact edge 1 h₁ | exact edge 2 h₂
  have htriple := measureReal_mono (μ := volume) cornerSub (by rw [cornerVol]; finiteness)
  rw [measureReal_def (s := corners), cornerVol, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * s)] at htriple
  have hAB : A 0 ∩ A 1 ⊆ U := inter_subset_left.trans (inU 0)
  have h₁ := measureReal_union_add_inter (μ := volume) (s := A 0) (measurable 1)
    (finite (inU 0)) (finite (inU 1))
  have h₂ := measureReal_union_add_inter (μ := volume) (s := A 0 ∩ A 1) (measurable 2)
    (finite hAB) (finite (inU 2))
  have h₃ := measureReal_mono (μ := volume) (union_subset (inU 0) (inU 1)) hUf
  have h₄ := measureReal_mono (μ := volume) (union_subset hAB (inU 2)) hUf
  change (∑ i : Fin 3, volume.real (A i)) ≤ _
  rw [Fin.sum_univ_three]
  linarith only [h₁, h₂, h₃, h₄, htriple]

/-- The tiles must account for the volume of the six layers after deducting
twice the total waste and the eight corner boxes. -/
theorem occupied_band_lower {ι : Type*} [Fintype ι] {k s : ℝ} (hs : 0 ≤ s) (hk : 2 * s ≤ k)
    (Q : ι → UnitCube) (hK : ∀ a, (Q a).closedTile ⊆ container k)
    (hd : Pairwise fun a b => Disjoint (Q a).closedTile (Q b).closedTile) :
    6 * s * k ^ 2 - 2 * (k ^ 3 - Fintype.card ι) - (2 * s) ^ 3 ≤
      ∑ i : Fin 3, ∑ a, volume.real ((Q a).closedTile ∩ band k s i) := by
  let O := ⋃ a, (Q a).closedTile
  let U := container k \ O
  have hkind : 0 ≤ k := by linarith
  have finiteK : volume (container k) ≠ ∞ := by rw [volume_container]; finiteness
  have hO : O ⊆ container k := iUnion_subset hK
  have mO : MeasurableSet O := MeasurableSet.iUnion fun a => (Q a).isClosed_closedTile.measurableSet
  have volO : volume.real O = Fintype.card ι := by
    rw [show O = _ from rfl, measureReal_iUnion_fintype hd
      (fun a => (Q a).isClosed_closedTile.measurableSet) (fun a => by simp)]
    simp [measureReal_def]
  have volU : volume.real U = k ^ 3 - Fintype.card ι := by
    have h := measureReal_sdiff_add_inter (μ := volume) (s := container k) mO finiteK
    rw [inter_eq_right.mpr hO, volO] at h
    change volume.real U + ↑(Fintype.card ι) = _ at h
    rw [measureReal_def (s := container k), volume_container, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hkind] at h
    linarith only [h]
  have split (i : Fin 3) : volume.real (U ∩ band k s i) +
      (∑ a, volume.real ((Q a).closedTile ∩ band k s i)) = 2 * s * k ^ 2 := by
    let B := band k s i
    have hB : B ⊆ container k := band_subset_container hs hk i
    have hunused : U ∩ B = B \ O := by
      ext p
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hB h.1, h.2⟩, h.1⟩⟩
    have hcovered : B ∩ O = ⋃ a, (Q a).closedTile ∩ B := by
      rw [inter_comm B, iUnion_inter]
    have h := measureReal_sdiff_add_inter (μ := volume) (s := B) mO
      (measure_ne_top_of_subset hB finiteK)
    rw [← hunused, hcovered, measureReal_iUnion_fintype
      (fun a b hab => (hd hab).mono inter_subset_left inter_subset_left)
      (fun a => (Q a).isClosed_closedTile.measurableSet.inter (measurableSet_band k s i))
      (fun a => measure_ne_top_of_subset inter_subset_left (by simp))] at h
    exact h.trans (volumeReal_band hs hk i)
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => split i)
  rw [Finset.sum_add_distrib] at sum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at sum
  have corner := sum_band_inter_le hs hk (show U ⊆ container k from sdiff_subset)
    (measurableSet_Icc.diff mO)
  rw [volU] at corner
  linarith only [sum, corner]

end SquarePacking.CubePacking.SixFace
