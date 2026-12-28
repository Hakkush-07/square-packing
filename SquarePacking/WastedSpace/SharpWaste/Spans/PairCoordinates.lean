module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PairPush
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two angle functions in row coordinates

After rotating the row into a horizontal one, each point of a
pair has the original magnitude and the same time coordinate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)

theorem flight_injective {v : Point → ℝ} {s : ℝ}
    (F : TransverseFlow v s) (y : ℝ) : Function.Injective (flight F y id) := by
  rintro ⟨t,z⟩ ⟨t',z'⟩ eq
  obtain rfl : t = t' := congrArg Prod.fst eq
  have h : F.position t (F.label (z,y)) = F.position t (F.label (z',y)) := congrArg Prod.snd eq
  have k := congrArg (F.position y) ((F.bijective t).injective h)
  have a : F.position y (F.label (z,y)) = z := F.position_label (z,y)
  have b : F.position y (F.label (z',y)) = z' := F.position_label (z',y)
  rw [a,b] at k
  rw [k]

theorem coords_injective (d : TransportDirection) (L : ℝ) : Function.Injective (coords L d) := by
  cases d
  · exact Function.injective_id
  rintro ⟨t,z⟩ ⟨t',z'⟩ eq
  simpa [coords] using eq

def alongAngle (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (y : ℝ) (Y : ℝ → ℝ) (z : Point) := pathAngle f y (Y z.2) z.1

theorem flight_angle (Y : ℝ → ℝ) (z : Point) :
    magnitude P.pinwheelCompletion δ (across d) (flight f.flow y Y z) =
      alongAngle f y Y z := cross_magnitude ..

theorem coords_angle (Y : ℝ → ℝ) (z : Point) :
    ‖capField (sectionBoard P (across d)).pinwheelCompletion δ
      (coords L (across d) (flight f.flow y Y z))‖ = alongAngle f y Y z := by
  rw [coords_cap]
  exact flight_angle _ _

def lineFactor : ℝ := Classical.choose packing_lines

theorem lineFactor_pos : 0 < lineFactor := (Classical.choose_spec packing_lines).1

namespace ComparisonLine

include c

theorem angle_measurable {Y : ℝ → ℝ} (my : Measurable Y) :
    Measurable (alongAngle f y Y) := by
  have hd := P.pinwheelCompletion_disjoint (c.inner.1.trans c.inner.2) (c.inner.1.trans c.inner.2)
  have hs : δ ≤ Real.pi / 8 := by
    have h := c.small
    unfold slopeCutoffAngle at h
    linarith [Real.pi_pos]
  exact ((field_regular hd c.pos hs).1.norm.measurable.comp d.physical.continuous.measurable).comp
    (measurable_swap.comp (flight_measurable c.paths.smooth my))

theorem inside_time (right : Bool) : spanInterval L y right ⊆ Icc (-5) (L+5) := by
  have a : 0 ≤ L := c.inner.1.trans c.inner.2
  apply uIcc_subset_Icc ⟨by linarith [c.inner.1],by linarith [c.inner.2]⟩
  cases right
  · exact ⟨le_rfl,by change -5 ≤ L + 5; linarith⟩
  exact ⟨by change -5 ≤ L + 5; linarith,le_rfl⟩

theorem pair_difference (right : Bool) :
    (∫⁻ z, ENNReal.ofReal |alongAngle f y (second d u right p) z - alongAngle f y id z|
        ∂pathMeasure (spanInterval L y right) G) ≤
      ENNReal.ofReal (18 * lineFactor * p * P.waste) := by
  obtain ⟨pc,lines⟩ := Classical.choose_spec packing_lines
  have hl := c.inner.1.trans c.inner.2
  have hs : δ ≤ Real.pi / 8 := by
    have h := c.small
    unfold slopeCutoffAngle at h
    linarith [Real.pi_pos]
  obtain ⟨w,mw,area,_,ctrl⟩ := lines P hl c.pos hs (across d)
  have bound := c.paths.angle_difference (c.launch right) c.sample c.peak c.step
    (by linarith [c.large]) measurableSet_uIcc (c.room right) mw ctrl
  unfold lineFactor
  simp_rw [flight_angle] at bound
  apply (bound.trans (mul_le_mul_right area _)).trans
  rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) c.step.le)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end ComparisonLine

end SquarePacking.WastedSpace.SharpWaste.Spans
