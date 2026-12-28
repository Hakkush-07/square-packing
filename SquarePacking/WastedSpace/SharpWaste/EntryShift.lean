module

public import SquarePacking.WastedSpace.SharpWaste.RegularLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Control of the two entering margins

An exterior reference label stays fixed. The integrated Jacobian
bound therefore controls absolute displacement even on bad paths.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem entry_shift {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection)
    {s r : ℝ} (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    {D} (budget : EntryBudget P.pinwheelCompletion δ d F r D)
    {t : ℝ} (ht : t ∈ Icc s r) (x : ℝ) : |F.position t x - x| ≤ ∫ y, D y := by
  let v := d.sectionVelocity (capVelocity P.pinwheelCompletion δ)
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨_, _, flow⟩ := packing_flow
  have hv : ContDiff ℝ 1 v := (flow _ hd hp hs d).1
  have speed (p) : ‖v p‖ ≤ 1 := by
    have low := ((field_regular hd hp hs).2.2 (d.physical p)).2.trans
      (by linarith [Real.pi_le_four] : 2 * δ ≤ 1)
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using low
  let y := min x (-1 - (t - s))
  have zero (u) (hu : u ∈ Icc s t) : v (F.position u y, u) = 0 := by
    have h := (F.lipschitz_trajectory (L := 1) speed y).dist_le_mul u s
    rw [F.initial, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1),
      NNReal.coe_one, one_mul] at h
    have out : F.position u y ≤ -1 := by
      linarith [(abs_le.mp h).2, hu.2, show y ≤ -1 - (t - s) from min_le_right ..]
    cases d with
    | vertical => exact neg_eq_zero.mpr (empty_entry P hl hp hs .horizontal out u).2
    | horizontal => exact (empty_entry P hl hp hs .vertical out u).2
  have cv : Continuous (fun u => v (F.position u y, u)) :=
    hv.continuous.comp ((F.continuous_trajectory y).prodMk continuous_id')
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => F.velocity u y)
    (cv.intervalIntegrable (μ := volume) s t)
  rw [F.initial, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_zero_of_forall_eq_zero zero] at eq
  have w := budget.width hv (show y ≤ x from min_le_left ..) ht
  rw [sub_eq_zero.mp eq.symm, show F.position t x - y - (x - y) = F.position t x - x by ring] at w
  exact w.trans (setIntegral_le_integral budget.integrable (ae_of_all _ budget.nonneg))

end SquarePacking.WastedSpace.SharpWaste
