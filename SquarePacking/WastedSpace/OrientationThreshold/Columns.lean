module

public import SquarePacking.WastedSpace.OrientationThreshold.Flux
public import SquarePacking.WastedSpace.Chords.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inclination and multiplicity in grid columns
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open Chords

variable {n : ℕ} {a : ℝ} (P : Packing (Fin n) a a)

private def band (x : ℤ) := Icc ((x:ℝ)-1) ((x:ℝ)+2)

private theorem band_size (x : ℤ) : volume.real (band x) = 3 := by
  rw [band,Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

private theorem band_mem {z t : ℝ} (h : |z - t| ≤ 501 / 1000) : z ∈ band ⌊t⌋ :=
  ⟨by linarith [(abs_le.mp h).1,Int.floor_le t],
    by linarith [(abs_le.mp h).2,Int.lt_floor_add_one t]⟩

private theorem strip_bound (s : Finset (Fin n)) (x : ℤ) {Y : Set ℝ}
    (sub : ∀ i ∈ s, (P.tile i).openTile ⊆ band x ×ˢ Y)
    {H : ℝ → ℝ} (int : IntegrableOn H Y) (pos : ∀ y, 0 ≤ H y)
    (w : Fin n → ℝ) (le : ∀ i ∈ s, ∀ p ∈ (P.tile i).openTile, w i ≤ H p.2) :
    ∑ i ∈ s, w i ≤ 3 * ∫ y in Y, H y := by
  let g (z : Point) := (1:ℝ) * H z.2
  have ig : IntegrableOn g (band x ×ˢ Y) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).mul_prod int
  have eq : (∫ p in band x ×ˢ Y, g p) = 3 * ∫ y in Y, H y := by
    rw [Measure.volume_eq_prod,setIntegral_prod_mul (fun _ => (1:ℝ)) H,setIntegral_const,
      smul_eq_mul,mul_one,band_size]
  have inc : (⋃ i ∈ s, (P.tile i).openTile) ⊆ band x ×ˢ Y :=
    iUnion₂_subset sub
  rw [← eq]
  apply le_trans _ (setIntegral_mono_set ig (ae_of_all _ fun p =>
    mul_nonneg zero_le_one (pos p.2)) (ae_of_all _ fun _ => @inc _))
  rw [integral_biUnion_finset s (fun i _ => (P.tile i).isOpen_openTile.measurableSet)
    (fun _ _ _ _ h => P.disjoint h) (fun i h => ig.mono_set (sub i h))]
  refine Finset.sum_le_sum fun i h => ?_
  have m := setIntegral_mono_on (integrableOn_const (C := w i) (by simp))
    (ig.mono_set (sub i h)) (P.tile i).isOpen_openTile.measurableSet (fun p hp => by
      simpa [g] using le i h p hp)
  simpa [setIntegral_const,measureReal_def] using m

def cluster (x y : ℤ) := Finset.univ.filter fun i =>
  col (P.tile i) = x ∧ row (P.tile i) = y

theorem cluster_le (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) (x y : ℤ) :
    ((cluster P x y).card : ℝ) ≤ 9 := by
  have sub : ∀ i ∈ cluster P x y, (P.tile i).openTile ⊆ band x ×ˢ band y := by
    intro i hi z hz
    obtain ⟨e,f⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨a,b⟩ := outer (small i) ((P.tile i).openTile_subset_closedTile hz)
    rw [← e,← f]
    exact ⟨band_mem a,band_mem b⟩
  have h := strip_bound P _ x sub (H := fun _ => 1)
    (integrableOn_const measure_Icc_lt_top.ne) (fun _ => zero_le_one)
    (fun _ => 1) (fun _ _ _ _ => le_rfl)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,setIntegral_const,smul_eq_mul,band_size] at h
  linarith

theorem column_budget :
    ∃ C > (0:ℝ), ∀ {n : ℕ} {a : ℝ} (P : Packing (Fin n) a a), 0 ≤ a →
      (∀ i, (P.tile i).inclination ≤ 1 / 1000) → ∀ x : ℤ,
      ∑ i ∈ Finset.univ.filter (fun i => col (P.tile i) = x),
        (P.tile i).inclination ≤ C * P.waste := by
  obtain ⟨C,hC,proj⟩ := exists_projection
  refine ⟨3*C,by positivity,?_⟩
  intro n a P ha small x
  obtain ⟨H,_,int,pos,le,mass⟩ := proj P ha 0 (by norm_num)
  let s := Finset.univ.filter (fun i => col (P.tile i) = x)
  have sub : ∀ i ∈ s, (P.tile i).openTile ⊆ band x ×ˢ univ := by
    intro i hi z hz
    rw [← (Finset.mem_filter.mp hi).2]
    exact ⟨band_mem (outer (small i) ((P.tile i).openTile_subset_closedTile hz)).1,mem_univ _⟩
  apply (strip_bound P s x sub int.integrableOn pos (fun i => (P.tile i).inclination)
    (fun i _ p hp => le i p.2 ⟨p.1,by simpa [cut,shear] using hp⟩)).trans
  rw [setIntegral_univ,mul_assoc]
  exact mul_le_mul_of_nonneg_left mass (by norm_num)

end SquarePacking.WastedSpace.OrientationThreshold
