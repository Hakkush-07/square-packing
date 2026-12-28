module

public import SquarePacking.WastedSpace.SharpWaste.WindowDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting holes near a moving interval

Every point up to distance sixty from the tube sees a full unit
square of it in a radius-two-hundred disk. This includes points
at either time endpoint or along either wall.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

def sweptRegion (F : TransverseFlow v t₀) (a b l r : ℝ) : Set Point :=
  {z | z.2 ∈ Icc l r ∧ z.1 ∈ Icc (F.position z.2 a) (F.position z.2 b)}

theorem measurable_sweptRegion (F : TransverseFlow v t₀) (a b l r : ℝ) :
    MeasurableSet (sweptRegion F a b l r) :=
  (measurableSet_Icc.preimage measurable_snd).inter
    ((measurableSet_le ((F.continuous_trajectory a).measurable.comp measurable_snd)
      measurable_fst).inter (measurableSet_le measurable_fst
        ((F.continuous_trajectory b).measurable.comp measurable_snd)))

private theorem room_for_unit {a b x : ℝ} (wide : a + 3 ≤ b) (hx : x ∈ Icc a b) :
    ∃ c, a + 1 ≤ c ∧ c + 2 ≤ b ∧ ∀ y ∈ Icc c (c + 1), |y - x| ≤ 2 := by
  refine ⟨max (a + 1) (x - 2), le_max_left ..,
    by rw [← le_sub_iff_add_le]; exact max_le (by linarith) (by linarith [hx.2]), ?_⟩
  intro y hy
  have lo := le_max_right (a + 1) (x - 2)
  have hi : max (a + 1) (x - 2) ≤ x + 1 := max_le (by linarith [hx.1]) (by linarith)
  exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem buffer_unit (F : TransverseFlow v t₀) (speed : ∀ p, ‖v p‖ ≤ 1)
    {a b l r : ℝ} (time : l + 2 ≤ r)
    (wide : ∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b)
    {z p : Point} (hz : z ∈ sweptRegion F a b l r) (hp : p ∈ disk z 60) :
    1 ≤ localWaste (sweptRegion F a b l r) 200 p := by
  obtain ⟨c, ca, cb, near⟩ := room_for_unit (wide z.2 hz.1) hz.2
  let u := max l (z.2 - 1)
  have lo : l ≤ u := le_max_left ..
  have hi : u ≤ z.2 := max_le hz.1.1 (by linarith)
  have top : u ≤ r - 1 := max_le (by linarith) (by linarith [hz.1.2])
  have bot : z.2 - 1 ≤ u := le_max_right ..
  let Q := Icc c (c + 1) ×ˢ Icc u (u + 1)
  have size : volume Q = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp
  rw [← size]
  apply measure_mono
  intro q hq
  have hq' : |q.2 - z.2| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have shift (x) : |F.position q.2 x - F.position z.2 x| ≤ 1 := by
    have lip := (F.lipschitz_trajectory (L := 1) (by simpa using speed) x).dist_le_mul q.2 z.2
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      lip.trans (show (↑(1 : NNReal) : ℝ) * dist q.2 z.2 ≤ 1 by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hq')
  constructor
  · let e := Complex.equivRealProdCLM.symm
    change dist (e q) (e p) < 200
    have h : dist (e z) (e p) < 60 := mem_disk_comm.mp hp
    have h' : dist (e q) (e z) ≤ 3 := by
      rw [dist_eq_norm]
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      change |q.1 - z.1| + |q.2 - z.2| ≤ 3
      linarith [near q.1 hq.1]
    exact (dist_triangle _ (e z) _).trans_lt (by linarith)
  · exact ⟨⟨lo.trans hq.2.1, by linarith [hq.2.2]⟩,
      by linarith [hq.1.1, (abs_le.mp (shift a)).2],
      by linarith [hq.1.2, (abs_le.mp (shift b)).1]⟩

end SquarePacking.WastedSpace.SharpWaste
