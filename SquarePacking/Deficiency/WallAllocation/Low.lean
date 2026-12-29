module

public import SquarePacking.Deficiency.WallAllocation.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Select a low-tilt height using the assigned half-plane

Keep the price in extended reals. A finite bound at the chosen
height alone suffices, including when the limiting low budget is zero. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ W ν y t p : ℝ} {I : Finset ℤ}

def ticket (Q : ↥I → Tube tile δ) (R : ↥I → Work) (W ν y t z : ℝ) :=
  cellValue W (fun i _ => lowCell (Q i) (R i) ν y t) z +
    2 * ENNReal.ofReal (cellValue W (fun i _ => (Q i).floor / (Q i).M) z)

theorem low_integral {n : ℕ} {L l r U Y e α β K J A ρ ξ D b γ : ℝ}
    {P : Packing (Fin n) L L} {dir : TransportDirection}
    {F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {Q : ↥I → Tube P.pinwheelCompletion δ} (R : ↥I → Work)
    (grid : Grid F r W U Y e α β K J A ρ ξ D b γ I Q)
    (hl : 0 ≤ L) (pw : 0 < W) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (ν y t : ℝ) (S : Set ℝ) :
    (∫⁻ z in S, ticket Q R W ν y t z) ≤ low Q R W ν y t S +
      2 * ENNReal.ofReal (2 * ξ * ((diskArea 200).toReal * P.waste)) := by
  unfold ticket
  rw [lintegral_add_left (cell_measurable (fun _ => measurable_const)),
    lintegral_const_mul' _ _ (by norm_num)]
  exact add_le_add le_rfl (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
    (WallPeaks.floor_bound grid hl pw sg nf)) _)

theorem low_peak {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {Q : ↥I → Tube P.pinwheelCompletion δ} {R : ↥I → Work}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pw : 0 < W)
    (nv : 0 ≤ ν) (np : 0 ≤ p) {i : ↥I} {z : ℝ}
    (basic : (Q i).Basic) (zero : (Q i).slope = 0) (mem : z ∈ labels W i)
    (cost : ticket Q R W ν (-5) (L + 5) z ≤ ENNReal.ofReal (2 * p))
    {x : ℝ} (hx : x ∈ Icc (-5) (L + 5)) : min (uncut (Q i) (R i) x) ν ≤ p := by
  have nf := div_nonneg basic.floor basic.weight.pos.le
  let f := fun t => min ((Q i).clipped (R i) t) ν
  have out (t) (h : t ≤ -2 ∨ L + 2 ≤ t) : f t = 0 := by
    unfold f
    rw [Tube.clipped, Tube.patched_zero hl hp hs h,
      zero, sub_zero, abs_zero, cut, max_eq_right (sub_nonpos.mpr nf), min_eq_left nv]
  have k := peak_bound (f := f) hx (out _ (Or.inl (by norm_num))) (out _ (Or.inr (by linarith)))
  rw [ticket, cell_eval pw _ mem, cell_eval pw _ mem] at cost
  have price := (add_le_add k (le_refl (2 * ENNReal.ofReal ((Q i).floor / (Q i).M)))).trans cost
  have nn : 0 ≤ f x := le_min (le_max_right _ _) nv
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff
    (by positivity)] at price
  have le : min (uncut (Q i) (R i) x) ν ≤ f x + (Q i).floor / (Q i).M := by
    rw [← sub_le_iff_le_add]
    refine le_min ?_ ((sub_le_self _ nf).trans (min_le_right ..))
    exact (sub_le_sub (min_le_left _ _) le_rfl).trans (le_max_left ..)
  linarith only [le, price]

/-- Intersect the good labels with any additional height conditions,
including the ordered covering, before choosing the split. -/
theorem select_height {g : ℝ → ℝ≥0∞} {J S : Set ℝ} {H : ℝ≥0∞}
    (mJ : MeasurableSet J) (sub : J ⊆ S) (bound : (∫⁻ z in S, g z) ≤ H)
    (room : H < ENNReal.ofReal (2 * p) * volume J) :
    ∃ z ∈ J, g z ≤ ENNReal.ofReal (2 * p) := by
  by_contra! fail
  have h : (∫⁻ _ in J, ENNReal.ofReal (2 * p)) ≤ H :=
    (setLIntegral_mono' mJ (fun z hz => (fail z hz).le)).trans
      ((lintegral_mono_set sub).trans bound)
  rw [setLIntegral_const] at h
  exact room.not_ge h

end SquarePacking.Deficiency.WallAllocation
