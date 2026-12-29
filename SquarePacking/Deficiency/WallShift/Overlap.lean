module

public import SquarePacking.WastedSpace.SharpWaste.RowTrace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting centers for a signed shift

Reverse the integration order. The two points have 2r − |h| common
centers away from the ends, regardless of the sign of h. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

def overlap (r h t : ℝ) :=
  rowSpan t r ∩ (fun x => x + h) ⁻¹' rowSpan t r

theorem overlap_measurable (r h t : ℝ) : MeasurableSet (overlap r h t) :=
  measurableSet_Icc.inter ((measurable_id'.add_const h) measurableSet_Icc)

private theorem measurable_kernel {f : ℝ → ℝ≥0∞} (mf : Measurable f) (r h : ℝ) :
    Measurable (Function.uncurry (fun t => (overlap r h t).indicator f)) := by
  have m (g : Point → ℝ) (mg : Measurable g) :
      MeasurableSet {p : Point | g p ∈ rowSpan p.1 r} :=
    (measurableSet_le (measurable_fst.sub_const r) mg).inter
      (measurableSet_le mg (measurable_fst.add_const r))
  exact (mf.comp measurable_snd).indicator ((m _ measurable_snd).inter
    (m _ (measurable_snd.add_const h)))

private def centers (r h v : ℝ) :=
  Icc (max v (v + h) - r) (min v (v + h) + r)

private theorem count (r h v : ℝ) : volume (centers r h v) = ENNReal.ofReal (2 * r - |h|) := by
  rw [centers, Real.volume_Icc]
  congr 1
  rcases le_total 0 h with pos | neg
  · rw [abs_of_nonneg pos, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  rw [abs_of_nonpos neg, min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

private theorem common (r h t v : ℝ) : v ∈ overlap r h t ↔ t ∈ centers r h v := by
  change (v ∈ Icc (t - r) (t + r) ∧ v + h ∈ Icc (t - r) (t + r)) ↔ _
  rw [centers, mem_Icc, mem_Icc, mem_Icc]
  conv_rhs =>
    lhs
    rw [sub_le_iff_le_add, max_le_iff]
  conv_rhs =>
    rhs
    rw [← sub_le_iff_le_add, le_min_iff]
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> constructor <;> constructor <;> linarith

theorem double_count {f : ℝ → ℝ≥0∞} (mf : Measurable f) (a b r h : ℝ) :
    ENNReal.ofReal (2 * r - |h|) * (∫⁻ v in Icc (a + r) (b - r), f v) ≤
      ∫⁻ t in Icc a b, ∫⁻ v in overlap r h t, f v := by
  simp_rw [← lintegral_indicator (overlap_measurable r h _)]
  rw [lintegral_lintegral_swap (measurable_kernel mf r h).aemeasurable,
    ← lintegral_const_mul _ mf]
  apply le_trans _ (setLIntegral_le_lintegral (Icc (a + r) (b - r)) _)
  apply setLIntegral_mono' measurableSet_Icc
  intro v hv
  have sub : centers r h v ⊆ Icc a b := Icc_subset_Icc
    (by linarith [hv.1, le_max_left v (v + h)]) (by linarith [hv.2, min_le_left v (v + h)])
  apply le_trans _ (lintegral_mono_set sub)
  rw [← count r h v, mul_comm, ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Icc fun t ht =>
    (indicator_of_mem ((common r h t v).mpr ht) f).symm.le

theorem boundary {f : ℝ → ℝ≥0∞} (bound : ∀ x, f x ≤ 2) {r : ℝ} (a b : ℝ) :
    (∫⁻ v in Icc a b, f v) ≤
      (∫⁻ v in Icc (a + r) (b - r), f v) + ENNReal.ofReal (4 * r) := by
  have side (x y : ℝ) (eq : y - x = r) :
      (∫⁻ v in Icc x y, f v) ≤ 2 * ENNReal.ofReal r := by
    apply (lintegral_mono (μ := volume.restrict (Icc x y)) bound).trans_eq
    rw [setLIntegral_const, Real.volume_Icc, eq]
  have cover : Icc a b ⊆ Icc (a + r) (b - r) ∪ (Icc a (a + r) ∪ Icc (b - r) b) := by
    intro x hx
    rcases le_total x (a + r) with l | l
    · exact Or.inr (Or.inl ⟨hx.1, l⟩)
    rcases le_total x (b - r) with h | h
    · exact Or.inl ⟨l, h⟩
    exact Or.inr (Or.inr ⟨h, hx.2⟩)
  apply (lintegral_mono_set cover).trans
  apply (lintegral_union_le ..).trans
  apply add_le_add le_rfl
  apply (lintegral_union_le ..).trans
  apply (add_le_add (side a (a + r) (by ring)) (side (b - r) b (by ring))).trans_eq
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  ring

end SquarePacking.Deficiency.WallShift
