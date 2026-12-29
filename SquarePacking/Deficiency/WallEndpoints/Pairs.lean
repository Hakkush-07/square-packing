module

public import SquarePacking.Deficiency.WallEndpoints.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two large tilts along a wall span

Apply the separated-pair estimate after putting the board in row
coordinates. This avoids locating an intersection of crossing flows. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

open Spans

variable {n : ℕ} {L δ l r y p u Y a k ε : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {D : ℝ → ℝ} {S : Set Point}

/-- The hypotheses at an individual endpoint are on the starting
height and the tilt band. The shift may have either sign. -/
theorem two_large_tilts (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (pu : 0 < u) (su : u ≤ 1 / 2) (py : 0 < Y) (pe : 0 < ε)
    (budget : EntryBudget P.pinwheelCompletion δ d F r D)
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)))
    (hy : y ∈ Icc l r) (pp : 0 < p) (sp : p ≤ 1 / (u ^ 2) ^ 2)
    (limit : let q := fun z => ‖capField (sectionBoard P (across d)).pinwheelCompletion δ z‖
             PairLimit q (fun z => q z ∈ Icc (a * u ^ 2) (k * u ^ 2) ∧
               horizontalFlat (sectionBoard P (across d)).pinwheelCompletion Y (u ^ 2) (a / 3) z)
               (2 / (u ^ 2) ^ 2) (ENNReal.ofReal (ε / 6 * P.waste / (u ^ 2) ^ 2)))
    (ms : MeasurableSet S) {h : ℝ} (ph : |h| ≤ p)
    (pad : ∀ z ∈ S, Icc (z.1 - 10 * Y / u ^ 2) (z.1 + 10 * Y / u ^ 2) ⊆ Icc l r)
    (first : ∀ z ∈ S, Good F D r y p u Y (a / 3) z.2)
    (second : ∀ z ∈ S, Good F D r y p u Y (a / 3) (z.2 + h)) :
    let g := magnitude P.pinwheelCompletion δ (across d)
    let X := flight F y id
    let Z := flight F y (fun t => t + h)
    (∀ z ∈ S, g (X z) ∈ Icc (a * u ^ 2) (k * u ^ 2) ∧
      g (Z z) ∈ Icc (a * u ^ 2) (k * u ^ 2)) →
    (∫⁻ z in S, ENNReal.ofReal |g (Z z) - g (X z)|) ≤
      ENNReal.ofReal (ε * P.waste / (u ^ 2) ^ 2) := by
  intro g X Z band
  have time (z) (hz : z ∈ S) : z.1 ∈ Icc l r :=
    pad z hz ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  have fst := shift_marginal budget hv hy pu su ms 0
    (fun z hz => ⟨time z hz, by rw [add_zero]; exact (first z hz).1⟩)
  rw [show (fun z : ℝ => z + 0) = id by ext; simp] at fst
  have snd := shift_marginal budget hv hy pu su ms h
    (fun z hz => ⟨time z hz, (second z hz).1⟩)
  let Q := sectionBoard P (across d)
  have mq := (field_regular (Q.pinwheelCompletion_disjoint hl hl) hp hs).1.norm.measurable
  have result := push_pair (A := univ) (D := 2 / (u ^ 2) ^ 2)
    (q := fun z => ‖capField Q.pinwheelCompletion δ z‖)
    (valid := fun z => ‖capField Q.pinwheelCompletion δ z‖ ∈ Icc (a * u ^ 2) (k * u ^ 2) ∧
      horizontalFlat Q.pinwheelCompletion Y (u ^ 2) (a / 3) z)
    (loss := ENNReal.ofReal (ε / 6 * P.waste / (u ^ 2) ^ 2))
    limit mq (flight_measurable hv measurable_id)
    (flight_measurable hv (measurable_id'.add_const h)) fst snd
    (coords_volume L (across d)) ((coords_injective ..).comp (flight_injective ..)) (by
      rw [Measure.restrict_univ]
      filter_upwards [ae_restrict_mem ms] with z hz
      have gap := coords_spacing (L := L) (across d) (x := X z) (y := Z z) rfl
      unfold Q
      refine ⟨⟨?_, (first z hz).2 _ (pad z hz)⟩,
        ⟨?_, (second z hz).2 _ (pad z hz)⟩, gap.1, gap.2.trans_le ?_⟩
      · rw [coords_cap]
        exact (band z hz).1
      · rw [coords_cap]
        exact (band z hz).2
      exact ((first z hz).spacing budget hv hy pp su ph (time z hz)).2.trans
        ((mul_le_mul_of_nonneg_left sp (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)))
  rw [Measure.restrict_univ] at result
  unfold Q at result
  simp_rw [coords_cap] at result
  apply result.trans
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have nw := P.waste_nonneg hl hl
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 2 * (1 + 4 * u) ≤ 6 by linarith) (by positivity : 0 ≤ ε / 6 * P.waste / (u ^ 2) ^ 2))
  exact le_of_eq (by ring)

end SquarePacking.Deficiency.WallEndpoints
