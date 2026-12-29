module

public import SquarePacking.Deficiency.WallEndpoints.Marginal
public import SquarePacking.Deficiency.WallEndpoints.LabelScale
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Discarding thin boundary strips and pulling back the exceptional area

The two losses use different measures. Heights are discarded only
once at the starting section. Areas are estimated in time and starting
height, so they can be used directly on the retained pairs. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

open Filter Spans

theorem interior_heights {η : ℝ} (tol : 0 < η) :
    ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → P.waste ≤ E →
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (η * (E / e)) ∧
      ∀ {d : TransportDirection} {l : ℝ}
        (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l),
      ∀ y z : ℝ, z ∈ Icc 0 L \ X → ∀ t : ℝ, move F y t z ∈ Icc 0 L := by
  obtain ⟨C, pc, travel⟩ := uniform_travel
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (4 * C)
  rw [mul_zero] at small
  filter_upwards [label_scales zero_lt_one 1 1, small.eventually (ge_mem_nhds tol)]
    with E sizes rate
  intro δ e n L P hl waste
  obtain ⟨one, hp, hs, _, _, _, _, _, pe, _⟩ := sizes
  have cut : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at hs
    unfold slopeCutoffAngle at hs
    linarith [Real.pi_pos]
  let A := 2 * C * E
  have pos := zero_lt_one.trans_le one
  have nn : 0 ≤ A := by unfold A; positivity
  refine ⟨Icc 0 A ∪ Icc (L - A) L, measurableSet_Icc.union measurableSet_Icc,
    (measure_union_le ..).trans ?_, ?_⟩
  · rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel,
      ← ENNReal.ofReal_add nn nn]
    have h : 4 * C * e ≤ η := by simpa only [e, neg_div] using rate
    apply ENNReal.ofReal_le_ofReal
    unfold A
    unfold e at h
    rw [← mul_div_assoc, le_div_iff₀ pe]
    linarith only [mul_le_mul_of_nonneg_right h pos.le]
  intro d l F y z hz t
  have lo : A < z := lt_of_not_ge fun h => hz.2 (Or.inl ⟨hz.1.1, h⟩)
  have hi : z < L - A := lt_of_not_ge fun h => hz.2 (Or.inr ⟨h, hz.1.2⟩)
  have drift (x) := (travel P hl hp cut F x (F.label (z, y))).trans
    (mul_le_mul_of_nonneg_left waste pc.le)
  have now := drift y
  rw [F.position_label (z, y)] at now
  unfold A at lo hi
  unfold move
  constructor <;> linarith only [lo, hi, abs_le.mp now, abs_le.mp (drift t)]

theorem pull_exception {ι : Type} {tile : ι → UnitSquare} {v : Point → ℝ}
    {δ l r y p u : ℝ} {F : TransverseFlow v l} {D : ℝ → ℝ} {d : TransportDirection}
    (budget : EntryBudget tile δ d F r D) (hv : ContDiff ℝ 1 v)
    (hy : y ∈ Icc l r) (pu : 0 < u) (su : u ≤ 1 / 2)
    {G : Set ℝ} (mg : MeasurableSet G) (safe : ∀ z ∈ G, Safe F D y p u (p * u) z)
    {S : Set Point} (ms : MeasurableSet S) :
    ∃ A : Set Point, MeasurableSet A ∧ volume A ≤ 3 * volume S ∧
      ∀ z ∈ Icc l r ×ˢ G, z ∉ A → flight F y id z ∉ S := by
  have mr : MeasurableSet (Icc l r ×ˢ G) := measurableSet_Icc.prod mg
  have map := shift_marginal budget hv hy pu su mr 0
    (fun z hz => ⟨hz.1, by rw [add_zero]; exact safe _ hz.2⟩)
  rw [show (fun z : ℝ => z + 0) = id by ext; simp] at map
  have mx : Measurable (flight F y id) := flight_measurable hv measurable_id
  refine ⟨flight F y id ⁻¹' S ∩ (Icc l r ×ˢ G), (mx ms).inter mr, ?_,
    fun _ hz out mem => out ⟨mem, hz⟩⟩
  have step := Measure.le_iff.mp map S ms
  rw [Measure.map_apply mx ms, Measure.restrict_apply (mx ms)] at step
  apply step.trans
  change ENNReal.ofReal (1 + 4 * u) * volume S ≤ _
  apply mul_le_mul_left
  exact (ENNReal.ofReal_le_ofReal (by linarith : 1 + 4 * u ≤ 3)).trans_eq (by norm_num)

end SquarePacking.Deficiency.WallEndpoints
