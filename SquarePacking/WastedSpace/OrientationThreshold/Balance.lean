module

public import SquarePacking.WastedSpace.OrientationThreshold.Test
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation on the board for bounded cell weights
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open GridTile

variable {n k : ℕ} {a ε B : ℝ} {T : Table}

def mirror (P : Packing (Fin n) a a) : Packing (Fin n) a a where
  tile i := (P.tile i).swapAxes
  contained i := by
    rw [UnitSquare.closedTile_swapAxes]
    intro p hp
    exact ⟨(P.contained i hp).2,(P.contained i hp).1⟩
  disjoint i j h := by
    dsimp only
    rw [UnitSquare.openTile_swapAxes,UnitSquare.openTile_swapAxes]
    exact Disjoint.preimage _ (P.disjoint h)

@[simp] theorem swap_inclination (q : UnitSquare) : q.swapAxes.inclination = q.inclination := by
  simp [UnitSquare.inclination_eq_orientationDist,UnitSquare.swapAxes,
    orientationDist,orientation,dist_zero_right]

theorem mirror_waste (P : Packing (Fin n) a a) :
    AboveInt.nonSlitWaste (mirror P) ε = AboveInt.nonSlitWaste P ε := by
  have e : (mirror P).uncovered \ AboveInt.slitSet ε =
      Prod.swap ⁻¹' (P.uncovered \ AboveInt.slitSet ε) := by
    ext z
    simp only [Packing.uncovered,mirror,UnitSquare.closedTile_swapAxes,mem_sdiff,
      mem_iUnion,mem_preimage,rect,mem_prod,AboveInt.slitSet,mem_ofPred_eq,
      Prod.fst_swap,Prod.snd_swap]
    tauto
  rw [AboveInt.nonSlitWaste,AboveInt.nonSlitWaste,e,measureReal_def,measureReal_def,
    Measure.volume_eq_prod,Measure.measurePreserving_swap.measure_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding]

open Classical in
def offEnergy (P : Packing (Fin n) a a) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => offGridCenter (P.tile i)), (P.tile i).inclination ^ 2

theorem off_nn (P : Packing (Fin n) a a) : 0 ≤ offEnergy P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mirror_off (P : Packing (Fin n) a a) : offEnergy (mirror P) = offEnergy P := by
  have eq (q : UnitSquare) : offGridCenter q.swapAxes ↔ offGridCenter q := or_comm
  classical
  simp only [offEnergy,Finset.sum_filter,mirror,swap_inclination,eq]

theorem board_bound (P : Packing (Fin n) (k + ε) (k + ε))
    (he : 0 < ε) (ht : ε ≤ 1 / 1000) (bd : ∀ i j, |T i j| ≤ B) :
    |∑ i, ∫ z in (P.tile i).closedTile, sample T z| ≤ B * AboveInt.nonSlitWaste P ε := by
  have fin : volume (rect (k + ε) (k + ε)) < ⊤ := by
    rw [Packing.volume_rect (by positivity)]; exact ENNReal.ofReal_lt_top
  have eq := integral_uncovered_eq_sub_tiles P (int_sample fin bd)
  rw [board_sample bd k he ht,zero_sub] at eq
  have m : MeasurableSet (AboveInt.slitSet ε) :=
    (measurableSet_lt (measurable_fract.comp measurable_fst) measurable_const).union
      (measurableSet_lt (measurable_fract.comp measurable_snd) measurable_const)
  have e : (AboveInt.slitSet ε)ᶜ.indicator (sample T) = sample T := by
    funext z
    by_cases h : z ∈ AboveInt.slitSet ε
    · simp [h,sample_slit T ht h]
    simp [h]
  rw [← e,setIntegral_indicator m.compl,← Set.sdiff_eq, e] at eq
  rw [← abs_neg,← eq,← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const_ae
    (lt_of_le_of_lt (measure_mono (sdiff_subset.trans sdiff_subset)) fin)
    (ae_of_all _ fun _ => abs_sample bd _)

def col (q : UnitSquare) := ⌊q.center.1⌋
def row (q : UnitSquare) := ⌊q.center.2⌋

def charge (q : UnitSquare) := ∫ z in q.closedTile, left z - right z

theorem charge_bound (P : Packing (Fin n) a a)
    (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) (bd : ∀ i j, |T i j| ≤ B) :
    |∑ i, charge (P.tile i) * T (col (P.tile i)) (row (P.tile i))| ≤ B * (2*offEnergy P) := by
  classical
  rw [offEnergy,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  let q := P.tile i
  by_cases near : offGridCenter q
  · have diff : |charge q| ≤ 2*q.inclination^2 := by
      rw [charge,left,right,integral_sub (int_probe _ _) (int_probe _ _)]
      have l := abs_le.mp (probe_mass (by norm_num : (0:ℝ) ≤ 7 / 100) (by norm_num) q)
      have r := abs_le.mp (probe_mass (by norm_num : (0:ℝ) ≤ 92 / 100) (by norm_num) q)
      rw [abs_le]
      constructor <;> linarith
    rw [ite_eq_left near,abs_mul,mul_comm]
    exact mul_le_mul (bd ..) diff (abs_nonneg _) ((abs_nonneg _).trans (bd 0 0))
  · have z : charge q = 0 := by
      simpa [sample,charge] using sample_zero (T := fun _ _ => 1) (B := 1)
        (by simp) (small i) near
    rw [ite_eq_right near,z]
    simp

end SquarePacking.WastedSpace.OrientationThreshold
