module

public import SquarePacking.Deficiency.WallAllocation.Integral
public import SquarePacking.Deficiency.WallAllocation.Transfer
public import SquarePacking.Deficiency.WallEndpoints.Coverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exclusion for all caps and substrips

Apply the straight W17 estimate before selecting columns. The same
exceptional set works for both sides of the cut and all cap levels. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Filter Spans Charging PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ W : ℝ} {I : Finset ℤ}

theorem straight_measurable {g : Point → ℝ} (cg : Continuous g)
    {Q : Tube tile δ} {T : Work} (cp : Continuous (uncut Q T)) :
    Measurable (fun x => pathLoss g Q T (fun _ => x)) := by
  unfold pathLoss
  exact (show Measurable (fun p : Point => ENNReal.ofReal |g p - uncut Q T p.2|) from
    ((cg.sub (cp.comp continuous_snd)).abs.measurable.ennreal_ofReal)).lintegral_prod_right'

theorem continuous_profile {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {Q : Tube P.pinwheelCompletion δ} {T : Work} {ρ η B : ℝ}
    (hl : 0 ≤ L) (hp : 0 < δ) (data : MovingWindows.Selected Q T ρ η B) :
    Continuous (uncut Q T) := by
  have cf := sectionAngle_smooth (P.pinwheelCompletion_disjoint hl hl) hp Q.d
  have cm : Continuous Q.mean := continuous_wallMean _ _ data.weight.toSectionWeight cf.continuous
  exact continuous_patched data.slabs.separated (cm.sub continuous_const).abs

theorem exclude {Q : ↥I → Tube tile δ} {R : ↥I → Work} {g : Point → ℝ}
    (cg : Continuous g) (cp : ∀ i, Continuous (uncut (Q i) (R i)))
    (pw : 0 < W) (H : ℝ) :
    ∃ X : Set ℝ, MeasurableSet X ∧ ENNReal.ofReal H * volume X ≤ straightError W Q R g ∧
      ∀ x ∉ X, ∀ i : ↥I, x ∈ labels W i → pathLoss g (Q i) (R i) (fun _ => x) ≤
        ENNReal.ofReal H := by
  let loss := fun i x => pathLoss g (Q i) (R i) (fun _ => x)
  have m (i) : Measurable (loss i) := straight_measurable cg (cp i)
  let X := {x | ENNReal.ofReal H ≤ cellValue W loss x}
  refine ⟨X, measurableSet_le measurable_const (cell_measurable m), ?_, ?_⟩
  · exact (mul_meas_ge_le_lintegral (cell_measurable m) _).trans_eq (cell_integral m)
  · intro x hx i hi
    have bound : cellValue W loss x < ENNReal.ofReal H := not_le.mp hx
    rw [cell_eval pw loss hi] at bound
    exact bound.le

open WallEndpoints (left right label_scales horizon)

/-- The excluded width is at most the uncovered width plus the
straight comparison error divided by H. -/
theorem good_columns {Y α τ : ℝ} (big : 10 ≤ Y) (pa : 0 < α) (pt : 0 < τ) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∀ K D : ℝ, ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    let W := E ^ (1 / 8 : ℝ)
    let U := E ^ (1 / 9 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    ∀ {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}, 0 ≤ L → P.waste ≤ E →
    let tile := P.pinwheelCompletion
    let l := left e
    let r := right L e
    ∀ {dir : TransportDirection} {ξ J A ρ b γ η : ℝ} {I : Finset ℤ}
      {Q : ↥I → Tube tile δ} {R : ↥I → Work}
      {F : TransverseFlow (dir.sectionVelocity (capVelocity tile δ)) l},
      Grid F r W U Y e α β K J A ρ ξ D b γ I Q →
      γ ≤ 1 / 10 → profiles Q R l r K ρ η → ∀ H > (0 : ℝ),
      ∃ X : Set ℝ, MeasurableSet X ∧
        volume X ≤ ENNReal.ofReal (τ * (E / e)) +
          (ENNReal.ofReal ((2 * W + 2) * C * ((diskArea 200).toReal * P.waste)) +
            ENNReal.ofReal (V * P.waste ^ 2)) / ENNReal.ofReal H ∧
        ∀ x ∈ Icc 0 L, x ∉ X → ∃ i : ↥I, x ∈ labels W i ∧
          pathLoss (magnitude tile δ dir) (Q i) (R i) (fun _ => x) ≤ ENNReal.ofReal H := by
  obtain ⟨C, V, pc, pv, bound⟩ := WallProfiles.w17
  refine ⟨C, V, pc, pv, fun K D => ?_⟩
  filter_upwards [WallEndpoints.coverage big pa pt, bound K D, label_scales zero_lt_one 1 Y]
    with E cover cmp scale
  intro δ e W U β n L P hl waste tile l r dir ξ J A ρ b γ η I Q R F grid sg data H positive
  obtain ⟨one, hp, cut, _⟩ := scale
  have pw : 0 < W := Real.rpow_pos_of_pos (zero_lt_one.trans_le one) _
  have hs : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at cut
    unfold slopeCutoffAngle at cut
    linarith [Real.pi_pos]
  have cg : Continuous (magnitude tile δ dir) := ((field_regular
    (P.pinwheelCompletion_disjoint hl hl) hp hs).1.comp dir.physical.continuous).norm
  obtain ⟨X, mx, size, hit⟩ := cover P hl waste F l
    (left_mem_Icc.mpr (by linarith [(horizon hl e).2.2.2.1] : left e ≤ right L e))
  obtain ⟨Z, mz, small, good⟩ := exclude cg
    (fun i => continuous_profile hl hp (data i).2.2) pw H
  refine ⟨X ∪ Z, mx.union mz, (measure_union_le ..).trans (add_le_add size ?_), ?_⟩
  · apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr positive).ne')
      (.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact small.trans (cmp hl grid pw sg data).2
  · intro x hx out
    obtain ⟨i, keep⟩ := (hit x hx (fun h => out (.inl h))).1 grid
    have mem := keep l
    rw [strip, (grid.tube i).pos, (grid.tube i).left, (grid.tube i).right,
      move, show F.position l (F.label (x, l)) = x from F.position_label (x, l),
      TransverseFlow.initial, TransverseFlow.initial] at mem
    exact ⟨i, mem, good x (fun h => out (.inr h)) i mem⟩

end SquarePacking.Deficiency.WallAllocation
