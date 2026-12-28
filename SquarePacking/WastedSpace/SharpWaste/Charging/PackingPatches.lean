module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SectionDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual patches in the two section coordinates

The reflection sign chooses the direction of continuation.
All integrals of uncovered area use the original packing.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {a r t ρ A C δ s : ℝ} {d : TransportDirection}

def transverse (tile : ι → UnitSquare) (d : TransportDirection) (s : ℝ) (i : ι) :=
  s * (d.physical.symm (tile i).center).1

def level (tile : ι → UnitSquare) (d : TransportDirection) (i : ι) :=
  (d.physical.symm (tile i).center).2

def lineCost (tile : ι → UnitSquare) (δ C : ℝ) (d : TransportDirection) (s t x : ℝ) :=
  density tile δ C (d.physical (s * x, t))

theorem Controls.patches (control : Controls tile δ C) (hc : 1 ≤ C)
    (dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (sign : |s| = 1) (D : SectionFee (lineCost tile δ C d s t) a r ρ A)
    (small : A / (ρ / 2) < δ) :
    Patches (transverse tile d s) (level tile d) a r t ρ (lineCost tile δ C d s t) := by
  intro i hx hy
  let z := (tile i).center
  let x := transverse tile d s i
  let H := lineCost tile δ C d s t
  let h := fee H ρ x
  have tiny : h < δ := (D.fee_le hx).trans_lt small
  have pr := D.pos
  obtain ⟨u, hu, lowest⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc x (x + ρ / 2)).Nonempty from ⟨x, le_rfl, by linarith⟩) D.cont.continuousOn
  have paid : H u ≤ h := fee_dominates D.cont pr (fun _ hw => lowest hw)
  have nh := (D.nn _).trans paid
  let q := d.physical (s * u, t)
  have close : dist z q ≤ 1 := by
    rw [← d.physical.symm.dist_map, show q = d.physical (s * u, t) from rfl,
      LinearIsometryEquiv.symm_apply_apply, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    refine ⟨?_, hy⟩
    have sq : s ^ 2 = 1 := by rw [← sq_abs, sign, one_pow]
    have eq : s * x = (d.physical.symm z).1 := by
      change s * (s * _) = _
      rw [← mul_assoc, ← pow_two, sq, one_mul]
    rw [← eq, ← mul_sub, abs_mul, sign, one_mul]
    exact abs_le.mpr ⟨by linarith [hu.2, D.narrow], by linarith [hu.1]⟩
  have near (p : Point) (hp : p ∈ box z 3) : dist p q ≤ 5 := by
    have b : dist p z ≤ 3 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    exact (dist_triangle _ z _).trans (by linarith)
  have angle (j) (p) (hp : p ∈ box z 3) (hj : p ∈ (tile j).closedTile) :
      (tile j).inclination ≤ h := by
    by_contra! bad
    exact (lt_min bad tiny).not_ge ((control q p (near p hp) j hj).trans paid)
  have holes : volume (box z 3 ∩ (⋃ i, (tile i).closedTile)ᶜ) ≤ ENNReal.ofReal h := by
    have le : buffer tile q ≤ h := by
      apply le_trans _ paid
      exact (le_mul_of_one_le_left (buffer_nonneg tile q) hc).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal le)
    rw [buffer, ENNReal.ofReal_toReal (localWaste_ne_top _ _ _)]
    exact measure_mono (inter_subset_inter (fun p hp => (shift_disk (near p hp)).2.2) Subset.rfl)
  have P := packing_patch z dis nh angle holes
  let G := fun j => (tile j).inclination ≤ h
  have center (j) (mem : (tile j).center ∈ box z 3) : G j :=
    angle j _ mem ((tile j).openTile_subset_closedTile (tile j).center_mem_openTile)
  refine ⟨G, ?_, center i (by exact ⟨⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩,
    ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩⟩), ?_⟩
  · unfold transverse
    simp only [← mul_sub]
    cases d
    · exact P.horizontal sign
    · exact P.swap.horizontal sign
  intro j xx yy
  unfold transverse at xx
  rw [← mul_sub, abs_mul, sign, one_mul] at xx
  have dist' : dist (tile j).center z ≤ 2 := by
    rw [← d.physical.symm.dist_map, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨xx, yy⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at dist'
  exact center j ⟨⟨by linarith [dist'.1], by linarith [dist'.1]⟩,
    ⟨by linarith [dist'.2], by linarith [dist'.2]⟩⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
