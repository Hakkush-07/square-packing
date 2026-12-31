module

public import SquarePacking.SquareCovering.Sharp.WindowAngle
public import SquarePacking.SquareCovering.Sharp.Variation
public import SquarePacking.WastedSpace.SharpWaste.SectionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Subtracting the drift of the left wall without a lifetime factor -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ H K s l r a b u : ℝ}
  {d : TransportDirection}

theorem window_distortion_cost (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (ab : a ≤ b) (lr : l ≤ r) :
    windowCost F a b l r (d.sectionVelocity (speed t L δ)) ≤
      40 * kernelVariation * K * Restart.swept F (density t L 200 ∘ d.physical) a b l r :=
  cost_from_density F ab lr (flow c hl h hp hs d).1
    ((continuous_density t L 200).comp d.physical.continuous)
    fun p _ => window_rate c hl hk h hp hs d p

theorem window_label_mass (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection)
    {v : Point → ℝ} (F : TransverseFlow v s) (cv : ContDiff ℝ 1 v)
    {y : ℝ} (hy : y ∈ Icc a b) (lr : l ≤ r) :
    (∫ x in Icc a y, labelMass F (density t L 12 ∘ d.physical) l r x) ≤
      Restart.swept F (density t L 200 ∘ d.physical) a b l r := by
  have cw (u) := (continuous_density t L u).comp d.physical.continuous
  rw [(label_mass F cv (cw 12) a y lr).2, Restart.swept, Restart.swept,
    intervalIntegral.integral_of_le lr, intervalIntegral.integral_of_le lr,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  apply integral_mono (continuous_swept F (cw 12) hy.1).integrableOn_Icc
    (continuous_swept F (cw 200) (hy.1.trans hy.2)).integrableOn_Icc
  intro z
  have cc (u) := ((cw u).comp (continuous_id'.prodMk (continuous_const (y := z)))).integrableOn_Icc
    (a := F.position z a) (b := F.position z y) (μ := volume)
  apply (integral_mono (cc 12) (cc 200) (fun _ => density_mono t L (by norm_num) _)).trans
  apply setIntegral_mono_set ((cw 200).comp
      (continuous_id'.prodMk (continuous_const (y := z)))).integrableOn_Icc
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  exact Eventually.of_forall (Icc_subset_Icc le_rfl ((F.strictMono_position z).monotone hy.2))

/-- The capped source is only continuous at the cutoff. Use its integrated
variation bound directly, also on intervals that meet that level. -/
theorem window_drift (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (hh : 0 ≤ H) (cap : H ≤ slopeCutoffAngle)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (anchor : s ∈ Icc l r) (hu : u ∈ Icc l r) {y : ℝ} (hy : y ∈ Icc a b) (σ : ℝ) :
    let q := sourceIntegral F u (source t L δ H d)
    let B := Restart.swept F (density t L 200 ∘ d.physical) a b l r
    |q y - q a + σ * (F.position u y - y - (F.position u a - a))| ≤
      72 * kernelVariation * K * B * (H + |σ|) := by
  intro q B
  have cv := (flow c hl h hp hs d).1
  have j := variation_nonneg
  have ab := hy.1.trans hy.2
  have lr := anchor.1.trans anchor.2
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b lr
  have move := (position_variation F cv u hy).trans ((tube_le_window F cv ab anchor hu).trans
    (window_distortion_cost c hl hk h hp hs F ab lr))
  have variation := (source_variation c hl hk h hp hs hh cap F hy.1 anchor hu).trans
    (mul_le_mul_of_nonneg_left (window_label_mass t L d F cv hy lr) (by positivity))
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add variation (mul_le_mul_of_nonneg_left move (abs_nonneg σ))).trans
  change 72 * kernelVariation * K * H * B + |σ| * (40 * kernelVariation * K * B) ≤ _
  linarith only [show 0 ≤ kernelVariation * K * B * |σ| by positivity]

end SquarePacking.SquareCovering.Sharp
