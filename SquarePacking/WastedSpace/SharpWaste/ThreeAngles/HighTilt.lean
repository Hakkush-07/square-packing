module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Charges
public import SquarePacking.WastedSpace.TiltScales.ThreeOrientations
import Mathlib.Tactic.Linarith

/-! # All three inclinations in a nearly sharp three-orientation packing

This is an implication for individual packings on sufficiently large boards.
No existence of a sharp sequence with three orientations is assumed.
-/

@[expose] public section
noncomputable section

open Filter Real

namespace SquarePacking.WastedSpace

open SharpWaste.Spans SharpWaste.ThreeAngles FourAngles
open scoped Topology

/-- Almost sharp waste forces the three signed orientations to have
distinct inclinations. On the middle scale the first converges to zero
and the second to the optimizer. The third has its own leading constant. -/
theorem three_orientation_sharp_tilts {r η : ℝ} (hr : 0 < r) (hu : r < 1) (pe : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let v := L ^ (1 / 5 : ℝ)
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + ε) * L ^ (3 / 5 : ℝ) →
        ∃ i j z, (P.tile i).inclination < (P.tile j).inclination ∧
          (P.tile j).inclination < (P.tile z).inclination ∧
          (∀ q, orientation (P.tile q).angle = orientation (P.tile i).angle ∨
            orientation (P.tile q).angle = orientation (P.tile j).angle ∨
            orientation (P.tile q).angle = orientation (P.tile z).angle) ∧
          (P.tile i).inclination * v ^ 2 < η ∧
          |(P.tile j).inclination * v ^ 2 - optimizer r| < η ∧
          |(P.tile z).inclination * v - √(2 * optimizer r)| < η := by
  have pos : 0 < coefficientAt r := mul_pos (by norm_num) (optimizer_pos hu)
  obtain ⟨l,pl,h,_,X,_,classify⟩ := three_orientation_population
    (show 0 < coefficientAt r + 1 by positivity) (lt_min hr (sub_pos.mpr hu))
  let τ := min η (optimizer r / 2)
  have pt : 0 < τ := lt_min pe (half_pos (optimizer_pos hu))
  have pη : τ ≤ η := min_le_left ..
  have pa : τ ≤ optimizer r / 2 := min_le_right ..
  have ready := sharp_charges hr hu pl pt h h
  obtain ⟨ε,ep,small,run⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    (((ge_mem_nhds zero_lt_one : Set.Iic (1 : ℝ) ∈ 𝓝 0).filter_mono
      nhdsWithin_le_nhds).and ready)).exists
  change ε ≤ 1 at small
  have grow : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  have size := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).comp grow
  have slow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp grow
  refine ⟨ε,ep,?_⟩
  filter_upwards [run,grow.eventually (eventually_ge_atTop 1),
    size.eventually (eventually_ge_atTop X),slow.eventually (eventually_gt_atTop (h / τ)),
    size.eventually (eventually_gt_atTop ((optimizer r + τ) / l))]
      with k check large big left right
  intro L v n P three low
  have eq : v ^ 3 = L ^ (3 / 5 : ℝ) := by
    unfold v
    rw [← Real.rpow_mul_natCast (zero_le_one.trans large)]
    norm_num [L]
  have w : P.waste ≤ (coefficientAt r + 1) * v ^ 3 := by
    rw [eq]
    exact low.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl small)
      (Real.rpow_nonneg (zero_le_one.trans large) _))
  obtain ⟨i,j,z,ij,jz,cover,upright,_,mid,lower,upper,_⟩ := classify P large big
    (Chords.integerDistance_add hr.le hu).ge w three
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,test⟩ := check P low
  have all (q) : (P.tile q).inclination ≤ (P.tile j).inclination ∨
      (P.tile q).inclination = (P.tile z).inclination := by
    rcases cover q with e | e | e
    · exact .inl ((Chords.same_inclination e).le.trans ij.le)
    · exact .inl (Chords.same_inclination e).le
    exact .inr (Chords.same_inclination e)
  have high : HighAt P h ((P.tile z).inclination * v) := by
    intro q
    rcases all q with a | a
    · exact .inl ((mul_le_mul_of_nonneg_right a (sq_nonneg v)).trans mid)
    exact .inr (congrArg (· * v) a)
  have hl : 0 < L := zero_lt_one.trans_le large
  have lowTilt : (P.tile i).inclination * v ^ 2 < τ := by
    have split : v ^ 2 * L ^ (1 / 10 : ℝ) = √L := by
      unfold v
      rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl,Real.sqrt_eq_rpow]
      norm_num
    apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hl.le (1 / 10))
    rw [mul_assoc,split]
    exact upright.trans_lt ((div_lt_iff₀' pt).mp left)
  have highTilt : optimizer r + τ < (P.tile z).inclination * v ^ 2 := by
    rw [sq,← mul_assoc]
    exact ((div_lt_iff₀' pl).mp right).trans_le
      (mul_le_mul_of_nonneg_right lower (Real.rpow_nonneg hl.le _))
  obtain ⟨charge,q,hit⟩ := test _ ⟨lower,upper⟩ high
  refine ⟨i,j,z,ij,jz,cover,lowTilt.trans_le pη,?_,charge.1.trans_le pη⟩
  rcases cover q with e|e|e <;> rw [Chords.same_inclination e] at hit
  · linarith only [lowTilt,pa,(abs_lt.mp hit).1]
  · exact hit.trans_le pη
  linarith only [highTilt,(abs_lt.mp hit).2]

/-- For fixed fractional part, a sufficiently small excess over the sharp
coefficient forces the scaled maximum inclination within any given tolerance
of √(2a). The three orientations can be chosen afresh on each board. -/
theorem three_orientation_high_tilt {r η : ℝ} (hr : 0 < r) (hu : r < 1) (pe : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + ε) * L ^ (3 / 5 : ℝ) →
        ∃ i, (∀ j, (P.tile j).inclination ≤ (P.tile i).inclination) ∧
          |(P.tile i).inclination * L ^ (1 / 5 : ℝ) - √(2 * optimizer r)| < η := by
  obtain ⟨ε,pos,run⟩ := three_orientation_sharp_tilts hr hu pe
  refine ⟨ε,pos,?_⟩
  filter_upwards [run] with k check
  intro L n P three low
  obtain ⟨i,j,z,ij,jz,cover,_,_,large⟩ := check P three low
  refine ⟨z,fun q => ?_,large⟩
  rcases cover q with e|e|e <;> rw [Chords.same_inclination e]
  · exact (ij.trans jz).le
  exact jz.le

end SquarePacking.WastedSpace
