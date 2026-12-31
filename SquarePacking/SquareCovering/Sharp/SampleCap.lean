module

public import SquarePacking.SquareCovering.Sharp.OneColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A bound on the entire sampled column also caps the interpolated means -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a b x u y H p J E T η A ε σ Δ ρ : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {S : Set ℝ} {w : ℝ → ℝ} {right : Bool}

variable {K W Z Y B μ κ α e : ℝ} {I : Finset ℤ} {Q : ↥I → WindowProfile}
    {V : Set ℝ} {ends : Bool → ℝ}

open WastedSpace.SharpWaste.Charging

theorem near_column (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (env : ∀ y, envelope t (a, y) ≤ T) (small : T ≤ δ)
    (near : |u - a| ≤ 1 / 4) (y : ℝ) : |signedTilt t L δ (u, y)| ≤ T := by
  rw [← sub_zero (signedTilt ..)]
  apply average_close (abs_signedCap_le hp.le)
  intro z hz
  obtain ⟨i, hit, eq⟩ := owner_hit c hl z
  have h : (complete t L i).inclination ≤ T := by
    refine (envelope_dominates hit ?_).trans (env y)
    apply (dist_triangle z (u, y) (a, y)).trans
    have d : dist ((u, y) : Point) (a, y) ≤ 1 / 4 := by
      simpa [Prod.dist_eq, Real.dist_eq] using near
    linarith [near_box (disk_subset_box _ _ hz)]
  rw [eq] at h
  rw [raw, signedCap_eq hs (h.trans small), sub_zero]
  exact (UnitSquare.abs_signedAngle _).trans_le h

theorem WindowProfile.Fits.sample_cap {P : WindowProfile} {l : ℝ}
    (fit : P.Fits F l b s r) (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (env : ∀ y, envelope t (a, y) ≤ T) (small : T ≤ δ) (limit : T ≤ μ) :
    P.clipped F l a ≤ μ := by
  have nt := (envelope_bounds t _).1.trans (env 0)
  have bound (v : ℝ) (near : |v - a| ≤ 1 / 4) : P.rawError F l 0 v ≤ T := by
    let f := fun z => component t L δ .horizontal (F.position v l + z, v)
    have cf : Continuous f := (smooth_component t L hp .horizontal).continuous.comp
      ((continuous_const.add continuous_id').prodMk continuous_const)
    apply fit.weight.error cf
    intro z _
    rw [sub_zero]
    exact near_column c hl hp hs env small near _
  apply max_le _ (nt.trans limit)
  refine (sub_le_self _ (div_nonneg fit.nonneg fit.weight.pos.le)).trans (le_trans ?_ limit)
  unfold uncut patched
  split
  case isFalse => exact bound _ (by norm_num)
  case isTrue h =>
    let x := h.choose - 1 / 8
    let y := h.choose + 1 / 8
    have left : x ≤ a := h.choose_spec.2.1
    have right : a ≤ y := h.choose_spec.2.2
    have len : y - x = 1 / 4 := by unfold y x; ring
    have q : (a - x) / (y - x) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr left) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
    apply (add_le_add (mul_le_mul_of_nonneg_left
      (bound x (abs_le.mpr ⟨by linarith, by linarith⟩)) (sub_nonneg.mpr q.2))
      (mul_le_mul_of_nonneg_left (bound y (abs_le.mpr ⟨by linarith, by linarith⟩)) q.1)).trans
    exact le_of_eq (by ring)

end SquarePacking.SquareCovering.Sharp
