module

public import SquarePacking.WastedSpace.SharpWaste.WindowEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform bound for the phase error inside a time interval

On good labels, compare any two times in the interval. At a closed
lateral contact use the diameter of the circle. The charge for such a
label is paid only once, even for arbitrarily many contacts.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {v : Point → ℝ} {t₀ : ℝ} {tile : ι → UnitSquare}
  {d : TransportDirection} {G : Set ℝ} {l r : ℝ} {U : Set Point} {C : ℝ}

def correctedPhase (F : TransverseFlow v t₀) (tile : ι → UnitSquare)
    (d : TransportDirection) (f : Point → ℝ) (y t : ℝ) :=
  d.phase tile (F.sectionPath y t) * gridPhase (∫ s in t₀..t, f (F.sectionPath y s))

theorem norm_correctedPhase (F : TransverseFlow v t₀) (tile : ι → UnitSquare)
    (d : TransportDirection) (f : Point → ℝ) (y t : ℝ) :
    ‖correctedPhase F tile d f y t‖ = 1 := by
  rw [correctedPhase, norm_mul, TransportDirection.phase, norm_gridPhase, norm_gridPhase, one_mul]

private theorem local_occupation (F : TransverseFlow v t₀) (W : Point → ℝ≥0∞)
    {y a c : ℝ} (jac : ∀ s ∈ Icc a c, 1 / 2 ≤ F.jacobian s y) :
    (∫⁻ s in Ioc a c, W (F.sectionPath y s)) ≤ 2 * F.weightedCost W y := by
  rw [TransverseFlow.weightedCost, ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply le_trans _ (setLIntegral_le_lintegral (Ioc a c) _)
  apply setLIntegral_mono' measurableSet_Ioc
  intro s hs
  have h : 1 ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (F.jacobian s y) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    exact_mod_cast ENNReal.ofReal_le_ofReal
      (show (1 : ℝ) ≤ 2 * F.jacobian s y by linarith [jac s (Ioc_subset_Icc_self hs)])
  rw [← mul_assoc]
  simpa only [one_mul, TransverseFlow.sectionPath] using mul_le_mul_left h (W (F.sectionPath y s))

theorem interval_residual (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (mg : MeasurableSet G) (jac : ∀ y ∈ G, ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t y)
    (hc : 0 ≤ C) (speed : ∀ p, ‖v p‖ ≤ 1 / 2)
    (small : ∀ y ∈ G, ∀ t ∈ Icc l r, ∀ i, F.sectionPath y t ∈
      (d.sectionTile (tile i)).openTile → (tile i).inclination ≤ slopeCutoffAngle)
    (slope : ∀ y ∈ G, ∀ t ∈ Icc l r, ∀ i, let z := F.sectionPath y t
      z ∈ (d.sectionTile (tile i)).closedTile →
      |-v z - Real.tan (d.sectionTile (tile i)).angle| ≤ C * (localWaste U 10 z).toReal)
    {f : Point → ℝ} (hf : Continuous f) {W : Point → ℝ≥0∞} (mw : Measurable W)
    (gap : ∀ y ∈ G, ∀ s ∈ Icc l r, let z := F.sectionPath y s
      (∀ i, z ∉ (d.sectionTile (tile i)).closedTile) → ENNReal.ofReal |1 + f z| ≤ W z)
    (rate : ∀ y ∈ G, ∀ s ∈ Icc l r, ∀ i, let z := F.sectionPath y s
      z ∈ (d.sectionTile (tile i)).openTile → let θ := (d.sectionTile (tile i)).angle
      ENNReal.ofReal |1 - Real.cos θ - (-v z) * Real.sin θ + f z| ≤ W z) :
    ∃ D : ℝ → ℝ≥0∞, Measurable D ∧
      (∫⁻ y, D y) ≤ 2 * (2 * (ENNReal.ofReal (2 * C) * (diskArea 12 * volume U))) +
        ENNReal.ofReal (2 * Real.pi) * (2 * ∫⁻ p, W p) ∧
      ∀ y ∈ G, ∀ a ∈ Icc l r, ∀ c ∈ Icc l r,
        ‖correctedPhase F tile d f y c - correctedPhase F tile d f y a‖ₑ ≤ D y := by
  let B := lateralContacts F tile d G (Icc l r)
  let A := toMeasurable volume B
  have ma : MeasurableSet A := measurableSet_toMeasurable ..
  have size := window_edge_flux F hv hd mg measurableSet_Icc jac hc slope
  let J := A.indicator (fun _ => (2 : ℝ≥0∞))
  let V := fun y => ENNReal.ofReal (2 * Real.pi) * (2 * F.weightedCost W y)
  have mj : Measurable J := measurable_const.indicator ma
  have mv : Measurable V := measurable_const.mul
    (measurable_const.mul (F.measurable_weightedCost hv mw))
  refine ⟨fun y => J y + V y, mj.add mv, ?_, ?_⟩
  · unfold J V
    rw [lintegral_add_left mj, lintegral_indicator ma, setLIntegral_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞), F.lintegral_weightedCost hv mw,
      show volume A = volume B by exact measure_toMeasurable B]
    exact add_le_add (mul_le_mul_right size _) le_rfl
  intro y hy a ha c hct
  by_cases bad : y ∈ A
  · apply le_trans _ le_self_add
    unfold J
    rw [indicator_of_mem bad, ← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le ..).trans (by norm_num [norm_correctedPhase]))
  apply le_trans _ le_add_self
  have step (a c : ℝ) (ha : a ∈ Icc l r) (hc : c ∈ Icc l r) (ac : a ≤ c) :
      ‖correctedPhase F tile d f y c - correctedPhase F tile d f y a‖ₑ ≤ V y := by
    have sub := Icc_subset_Icc ha.1 hc.2
    have avoid (s) (hs : s ∈ Icc a c) (i) :
        F.sectionPath y s ∉ (d.sectionTile (tile i)).lateralEdges :=
      fun h => bad (subset_toMeasurable volume B ⟨hy, s, sub hs, i, h⟩)
    have cf : Continuous (fun s => f (F.sectionPath y s)) := hf.comp (F.continuous_sectionPath y)
    have h := F.phase_increment_on hd avoid speed (fun s hs => small y hy s (sub hs))
      cf.neg (W := fun s => W (F.sectionPath y s))
      (fun s hs h => by simpa [sub_neg_eq_add] using gap y hy s (sub hs) h)
      (fun s hs i h => by simpa [sub_neg_eq_add] using rate y hy s (sub hs) i h) ac
    have eq : (∫ s in a..c, -(f (F.sectionPath y s))) +
        (∫ s in t₀..c, f (F.sectionPath y s)) = ∫ s in t₀..a, f (F.sectionPath y s) := by
      rw [intervalIntegral.integral_neg]
      have add := intervalIntegral.integral_add_adjacent_intervals
        (cf.intervalIntegrable (μ := volume) t₀ a) (cf.intervalIntegrable a c)
      linarith
    have j := h.trans (mul_le_mul_right (local_occupation F W (fun s hs => jac y hy s (sub hs))) _)
    simp only [Pi.neg_apply] at j
    rw [← ofReal_norm, ← mul_one ‖_ - _‖,
      ← norm_gridPhase (∫ s in t₀..c, f (F.sectionPath y s)), ← norm_mul,
      sub_mul, mul_assoc, ← gridPhase_add, eq, ofReal_norm] at j
    exact j
  rcases le_total a c with h | h
  · exact step a c ha hct h
  rw [← ofReal_norm, norm_sub_rev, ofReal_norm]
  exact step c a hct ha h

end SquarePacking.WastedSpace.SharpWaste
