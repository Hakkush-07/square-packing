module

public import SquarePacking.WastedSpace.SharpWaste.PathResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The capped fields on an incoming section

Only upright tiles can meet the smoothing disk before time minus
one, in either coordinate system.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem empty_entry {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection) {s : ℝ}
    (h : s ≤ -1) (y : ℝ) :
    let p := d.physical (y, s)
    capField P.pinwheelCompletion δ p = 0 ∧ capVelocity P.pinwheelCompletion δ p = 0 := by
  intro p
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have zero (g : UnitSquare → ℝ) (hg : ∀ q, q.inclination = 0 → g q = 0) :
      smoothComponent tile g p = 0 := by
    have eq : smoothComponent tile g p =
        ∫ x, tileField tile (g ∘ tile) x * angleKernel (p - x) := rfl
    rw [eq]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro x
    by_cases hx : angleKernel (p - x) = 0
    · exact mul_eq_zero_of_right _ hx
    apply mul_eq_zero_of_left
    by_cases mem : ∃ i, x ∈ (tile i).openTile
    · obtain ⟨i, hi⟩ := mem
      rw [tileField_of_mem tile hd _ hi]
      apply hg
      by_contra hn
      have box := P.pinwheelCompletion_tilted i hn hi
      let c := Complex.equivRealProdCLM.symm
      have hn' : dist (c x) (c p) < 1 / 200 := angleKernel_support p hx
      rw [dist_eq_norm] at hn'
      have hy := (Complex.abs_im_le_norm _).trans_lt hn'
      have hx' := (Complex.abs_re_le_norm _).trans_lt hn'
      change |x.1 - p.1| < 1 / 200 at hx'
      change |x.2 - p.2| < 1 / 200 at hy
      cases d with
      | vertical =>
        change |x.2 - s| < _ at hy
        linarith [(abs_lt.mp hy).2, box.2.1]
      | horizontal =>
        change |x.1 - s| < _ at hx'
        linarith [(abs_lt.mp hx').2, box.1.1]
    exact tileField_of_outside tile _ (not_exists.mp mem)
  have ce (q : UnitSquare) (hq : q.inclination = 0) : capVector δ q = 0 :=
    norm_eq_zero.mp ((norm_capVector hp hs _).trans (by rw [hq, min_eq_left hp.le]))
  exact ⟨Complex.ext (zero _ fun q hq => congrArg Complex.re (ce q hq))
    (zero _ fun q hq => congrArg Complex.im (ce q hq)), zero _ fun q hq => by
      simpa only [hq, min_eq_left hp.le, mul_zero, abs_nonpos_iff] using
        slopeWeight_le_cap hp hs q⟩

end SquarePacking.WastedSpace.SharpWaste
