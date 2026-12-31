module

public import SquarePacking.SquareCovering.Rigidity.Current.TileEquation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport after restricting each full current to its assigned piece -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

open Fourier

variable {n m : ℕ} {t : Fin n → UnitSquare} {d : TransportDirection} {L A : ℝ}

def weight (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) :=
  cut m ∘ angle t L d

def adjust (M : Point → ℝ) (p : Point) := M p - 1

def mix (B M : Point → ℝ) (U : Point → ℂ) (p : Point) :=
  B p • U p - modulate (B * M) p

def axial (U : Point → ℂ) (M : Point → ℝ) (L : ℝ) (p : Point) :=
  (U p - wall L p) - modulate (adjust M) p

def forcing (H M : Point → ℝ) (U : Point → ℂ) (L : ℝ) (p : Point) :=
  (mix H M U p + targetWave L p) + modulate (adjust M) p

theorem angle_off (t : Fin n → UnitSquare) (d : TransportDirection) {p : Point}
    (e : p ∉ rect L L) : angle t L d p = 0 :=
  ownerAngle_off (fun h => e ((physical_rect ..).mp h))

private theorem tile_components (hm : 4 ≤ (m : ℝ)) (d : TransportDirection)
    (i : Fin n) (p : Point) (e : d.physical p ∈ owned t L i) :
    let q := d.sectionTile (t i)
    let w := mask m (t i)
    let B := velocity t L m d
    let M := weight t L m d
    let U := field t L m d
    axial U M L p = alongTile q w p ∧ mix B M U p = crossTile q w p ∧
      forcing (rate ∘ B) M U L p = forceTile q w p := by
  intro q w B M U
  have inside := (physical_rect d L p).mp (owned_subset t L i e).1
  have a : angle t L d p = (t i).angle := ownerAngle_eq e
  have eq : U p = (w : ℂ) * value q 1 p := by
    unfold U
    rw [on_owner m d e, carrier, d.physical.symm_apply_apply]
  have em : M p = w := by unfold M weight; rw [Function.comp_apply, a, cut_tile]
  have ex : B p = slope m d (t i).angle := by unfold B velocity; rw [Function.comp_apply, a]
  have g : gridPhase p.2 = wave p := rfl
  simp only [axial, mix, forcing, modulate, adjust, Pi.mul_apply, Function.comp_apply,
    eq, em, ex, targetWave, indicator_of_mem inside, wall_inside inside, alongTile,
    crossTile, forceTile, value, source, g, one_mul, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]
  by_cases hw : w = 0
  · simp [hw]
  have s : slope m d (t i).angle * Real.cos q.angle = -Real.sin q.angle := by
    have ca : |q.angle| ≤ Real.pi / 4 :=
      (d.abs_sectionTile_angle _).le.trans (t i).inclination_le
    have hp : 0 < Real.cos q.angle := Real.cos_pos_of_mem_Ioo (abs_lt.mp
      (ca.trans_lt (by linarith [Real.pi_pos])))
    rw [slope_active d hm (t i) hw, neg_mul]
    change -(Real.tan q.angle * _) = _
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hp.ne']
  have v : (slope m d (t i).angle : ℂ) * ↑(Real.cos q.angle) = -↑(Real.sin q.angle) := by
    exact_mod_cast s
  have r : (rate (slope m d (t i).angle) : ℂ) * ↑(Real.cos q.angle) =
      1 - ↑(Real.cos q.angle) := by exact_mod_cast rate_active d hm (t i) hw
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (w : ℂ) * jump q p * v
  · linear_combination (w : ℂ) * jump q p * r

theorem owner_equation (hl : 0 ≤ L) (c : Covers t (rect L L)) (d : TransportDirection)
    (hm : 4 ≤ (m : ℝ)) (hx : Tap (gradient d m (1, 0)) m A)
    (hy : Tap (gradient d m (0, 1)) m A) :
    let U := field t L m d
    let M := weight t L m d
    let B := velocity t L m d
    Cost (fun z => act (gradient d m (0, 1)) (axial U M L) z +
        act (gradient d m (1, 0)) (mix B M U) z +
        frequency 1 * act (profile d m) (forcing (rate ∘ B) M U L) z)
      ((4 * A + 5 * ‖frequency 1‖) * (n - L ^ 2)) := by
  intro U M B
  let q (i : Fin n) := d.sectionTile (t i)
  let w (i : Fin n) := mask m (t i)
  let Y i := alongTile (q i) (w i)
  let X i := crossTile (q i) (w i)
  let S i := forceTile (q i) (w i)
  have outside (p : Point) (hp : p ∉ rect L L) : U p = wall L p ∧ M p = 1 ∧ B p = 0 := by
    simp [U, field, hp, M, weight, B, velocity, angle_off t d hp, slope_zero,
      cut, orientationDist]
  have y := discard c hl d hy Y (fun _ => along_cont ..) (by norm_num : (0 : ℝ) ≤ 2)
    (fun i => along_bound _ (mask_range ..)) (axial U M L)
    (fun p hp => by
      obtain ⟨a, b, _⟩ := outside p hp
      simp [axial, a, modulate, adjust, b])
    (fun i p e => (tile_components hm d i p e).1)
  have x := discard c hl d hx X (fun _ => cross_cont ..) (by norm_num : (0 : ℝ) ≤ 2)
    (fun i => cross_bound _ (mask_range ..)) (mix B M U)
    (fun p hp => by simp [mix, modulate, (outside p hp).2.2])
    (fun i p e => (tile_components hm d i p e).2.1)
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  have s := discard c hl d (profile_tap d mp) S (fun _ => force_cont ..)
    (by norm_num : (0 : ℝ) ≤ 5) (fun i => force_bound _ (mask_range ..))
    (forcing (rate ∘ B) M U L)
    (fun p hp => by
      obtain ⟨_, b, u⟩ := outside p hp
      simp [forcing, mix, u, rate, targetWave, hp, modulate, adjust, b])
    (fun i p e => (tile_components hm d i p e).2.2)
  have eq (z : Point) :
      pieceSum t d (gradient d m (0, 1)) Y z + pieceSum t d (gradient d m (1, 0)) X z +
      frequency 1 * pieceSum t d (profile d m) S z = 0 := by
    rw [pieceSum, pieceSum, pieceSum, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => tile_eq d m z (q i) (w i)
  have bill := ((y.add x).add (s.mul (frequency 1))).mul (-1)
  rw [norm_neg, norm_one] at bill
  apply (bill.mono (by linarith only)).congr
  intro z
  linear_combination -(eq z)

end Current

end Rigidity

end SquarePacking.SquareCovering
