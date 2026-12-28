module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LowBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low derivative on unbounded horizontal and vertical bands -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Typical ThreeAngles Spans.Joint FourAngles Filter

/-- The low slope keeps both low inclinations and deletes the high one
under the near-equality tilt bounds. The estimate is uniform in the
location of the band, even when the band cuts the boundary of the board. -/
theorem band_derivative {r H ε : ℝ} (hr : 0 < r) (hu : r < 1) (ph : 0 ≤ H) (pe : 0 < ε) :
    ∃ σ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∀ (j : Bool) (c : ℝ), velocityMass P.pinwheelCompletion
          (slopeWeight (4 * optimizer r / L ^ (2 / 5 : ℝ))) (axis j)
          {z | |z.1 - c| ≤ H * L ^ (4 / 5 : ℝ)} ≤ ENNReal.ofReal (ε * L ^ (3 / 5 : ℝ)) := by
  obtain ⟨σ,ps,test⟩ := low_bands hr hu ph pe
  refine ⟨σ,ps,?_⟩
  filter_upwards [test] with k good
  intro L n P three waste j c
  let x := rootScale L
  have nl : 0 ≤ L := by unfold L; positivity
  have width : L ^ (4 / 5 : ℝ) = x ^ 24 := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast nl]
    norm_num
  have scale : L ^ (3 / 5 : ℝ) = x ^ 18 := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast nl]
    norm_num
  have cut : 4 * optimizer r / L ^ (2 / 5 : ℝ) = 2 * (2 * optimizer r / x ^ 12) := by
    have t : L ^ (2 / 5 : ℝ) = x ^ 12 := by
      unfold x rootScale
      rw [← Real.rpow_mul_natCast nl]
      norm_num
    rw [t]
    ring
  let Y := fun m : ℕ => {z : Point | |z.1 - c| ≤ H * x ^ 24} ∩ {z | ‖z‖ ≤ (m : ℝ)}
  have increasing : Monotone Y := by
    intro i m le z hz
    exact ⟨hz.1,(show ‖z‖ ≤ (i : ℝ) from hz.2).trans (Nat.cast_le.mpr le)⟩
  have directed : Directed (· ⊆ ·) Y := increasing.directed_le
  have eq : {z : Point | |z.1 - c| ≤ H * x ^ 24} = ⋃ m, Y m := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun _ => inter_subset_left)
    obtain ⟨m,hm⟩ := exists_nat_ge ‖z‖
    exact mem_iUnion.mpr ⟨m,hz,hm⟩
  rw [cut,width,scale,eq,velocityMass,setLIntegral_iUnion_of_directed _ directed]
  refine iSup_le fun m => good P three waste j m c (Y m) ?_ (fun _ h => h.2) (fun _ h => h.1)
  exact (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

end SquarePacking.WastedSpace.SharpWaste.Gap
