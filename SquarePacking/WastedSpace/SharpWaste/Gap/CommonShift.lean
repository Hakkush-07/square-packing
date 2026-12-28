module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ShiftCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One displacement for short coarse widths and failed fine observations -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- Keep different scales for the two counts. A small but fixed
proportion of short starts must not contaminate a vanishing allowance
for missing blocks. -/
theorem common_shift (I : Finset ℕ) (a : ℝ) {q A B : ℝ} (nz : q ≠ 0)
    {U V : Set ℝ} (mu : MeasurableSet U) (mv : MeasurableSet V) (pa : 0 < A) (pb : 0 < B)
    (cu : volume U ≤ ENNReal.ofReal A) (cv : volume V ≤ ENNReal.ofReal B) :
    ∃ z ∈ Ioc a (a + |q|), |q| * (markedBlocks I q U z).card ≤ 2 * A ∧
      |q| * (markedBlocks I q V z).card ≤ 2 * B := by
  let J := Ioc a (a + |q|)
  let N := fun U z => ((markedBlocks I q U z).card : ℝ)
  have pq := abs_pos.mpr nz
  have size : volume.real J = |q| := by
    rw [Real.volume_real_Ioc_of_le (by linarith : a ≤ a + |q|),add_sub_cancel_left]
  have fin : volume J ≠ ∞ := measure_Ioc_lt_top.ne
  have ne : volume J ≠ 0 := (measureReal_ne_zero_iff fin).mp (size.symm ▸ pq).ne'
  obtain ⟨iu,u⟩ := shift_count I q a mu (ne_top_of_le_ne_top ENNReal.ofReal_ne_top cu)
  obtain ⟨iv,v⟩ := shift_count I q a mv (ne_top_of_le_ne_top ENNReal.ofReal_ne_top cv)
  have ua : (∫ z in J, N U z) ≤ A := u.trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top cu).trans_eq (ENNReal.toReal_ofReal pa.le))
  have vb : (∫ z in J, N V z) ≤ B := v.trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top cv).trans_eq (ENNReal.toReal_ofReal pb.le))
  obtain ⟨z,hz,ok⟩ := exists_le_setAverage ne fin ((iu.const_mul B).add (iv.const_mul A))
  rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul,size,le_div_iff₀ pq,
    integral_add' (iu.const_mul B) (iv.const_mul A),integral_const_mul,integral_const_mul] at ok
  have good : (B * N U z + A * N V z) * |q| ≤ B * A + A * B :=
    ok.trans (add_le_add (mul_le_mul_of_nonneg_left ua pb.le)
      (mul_le_mul_of_nonneg_left vb pa.le))
  have nn (W) : 0 ≤ N W z := Nat.cast_nonneg _
  refine ⟨z,hz,?_,?_⟩
  · change |q| * N U z ≤ _
    apply le_of_mul_le_mul_left _ pb
    linarith only [good,mul_nonneg (mul_nonneg pa.le (nn V)) pq.le]
  change |q| * N V z ≤ _
  apply le_of_mul_le_mul_left _ pa
  linarith only [good,mul_nonneg (mul_nonneg pb.le (nn U)) pq.le]

end SquarePacking.WastedSpace.SharpWaste.Gap
