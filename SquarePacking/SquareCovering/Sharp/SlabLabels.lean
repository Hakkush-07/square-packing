module

public import SquarePacking.SquareCovering.Sharp.SlabStart
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Half of a moving row, valid simultaneously at every height in the slab -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K T δ e B N M : ℝ}

def slabCap (K T N : ℝ) := 4 * T + 1 + 240 * kernelVariation * K * N

theorem slabCap_pos (hk : 0 ≤ K) (nt : 0 ≤ T) (pn : 0 < N) : 0 < slabCap K T N := by
  have := variation_nonneg
  unfold slabCap
  positivity

/-- The swept integral is measured on a rebased interval. Selecting labels
by this integral avoids a separate exceptional set for each second height. -/
theorem slab_labels (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p)) (nt : 0 ≤ T) (pn : 0 < N)
    (hp : 0 < δ) (small : δ ≤ 1 / 4) (pe : 0 < e) (se : e ≤ 1 / 4)
    (room : slabCap K T N * e ≤ δ / 4) (fit : 1 + B * slabCap K T N ≤ M) (big : 1 ≤ B)
    (p : Point) (start : ∀ y ∈ rowSpan p.1 (1 / e), ‖vector t L δ (y, p.2)‖ ≤ (T + 1) * e ∧
      |speed t L δ (y, p.2)| ≤ (4 * T + 1) * e)
    (F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) p.2) :
    let l := p.2 - B / e ^ 2
    let r := p.2 + B / e ^ 2
    let a := p.1 - 1 / e
    let b := p.1 + 1 / e
    let W := Restart.swept F (density t L 200) a b l r
    W ≤ N →
      (∀ u ∈ Icc l r, F.position u a + 3 ≤ F.position u b) ∧
      ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ rowSpan p.1 (1 / e) ∧ 1 / e ≤ volume.real G ∧
        ∀ u ∈ Icc l r, F.position u '' G ⊆ rowSpan p.1 (M / e) ∧
          ∀ y ∈ G, 1 / 2 ≤ F.jacobian u y ∧
            ‖vector t L δ (F.sectionPath y u)‖ ≤ slabCap K T N * e := by
  intro l r a b W total
  let H := slabCap K T N
  have ph : 0 < H := slabCap_pos hk nt pn
  have low : H * e ≤ 1 / 2 := by unfold H; linarith
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have cv := (flow c hl h hp hs .vertical).1
  have span : 1 ≤ B / e ^ 2 := (one_le_div (by positivity)).mpr (by nlinarith)
  have ab : a ≤ b := by unfold a b; linarith [one_div_pos.mpr pe]
  have anchor : p.2 ∈ Icc l r := by unfold l r; constructor <;> linarith
  have lr := anchor.1.trans anchor.2
  have j := variation_nonneg
  have ctrl := window_distortion_cost c hl hk h hp hs F ab lr
  constructor
  · intro u hu
    have cost := ctrl.trans (mul_le_mul_of_nonneg_left total (by positivity))
    have w := (abs_le.mp ((window_width F cv ab anchor hu).trans cost)).1
    have cap : H ≤ 1 / e := (le_div_iff₀ pe).mpr (by linarith)
    have gap : 4 ≤ 1 / e := (le_div_iff₀ pe).mpr (by linarith)
    have mj : 40 * kernelVariation * K * N ≤ H := by
      unfold H slabCap
      linarith only [nt, show 0 ≤ kernelVariation * K * N by positivity]
    unfold a b at w ⊢
    linarith only [w, gap, cap, mj]
  have cw := continuous_density t L 12
  have charge := (label_mass F cv cw a b lr).2.symm.trans_le
    (window_label_mass t L .vertical F cv (right_mem_Icc.mpr ab) lr)
  obtain ⟨G, mg, sub, size, good⟩ := half_starts F cv cw (fun _ => ENNReal.toReal_nonneg)
    lr pn pe (charge.trans total)
  have est (y) (hy : y ∈ G) (u) (hu : u ∈ Icc l r) :
      1 / 2 ≤ F.jacobian u y ∧ ‖vector t L δ (F.sectionPath y u)‖ ≤ H * e ∧
      |speed t L δ (F.sectionPath y u)| ≤ H * e := by
    obtain ⟨jac, angle, vel⟩ := material c hl hk h hp hs F anchor y hu
    have bd := mul_le_mul_of_nonneg_left (good y hy)
      (by positivity : 0 ≤ 240 * kernelVariation * K)
    let m := 240 * kernelVariation * K * labelMass F (density t L 12) l r y
    have layer : (4 * T + 1) * e + m ≤ H * e := by unfold m H slabCap; linarith only [bd]
    have b' : m ≤ 1 / 2 := by linarith only [layer, low, show 0 ≤ (4 * T + 1) * e by positivity]
    obtain ⟨g₀, f₀⟩ := start y (sub hy)
    have j' : |F.jacobian u y - 1| ≤ m := jac
    have x : ‖vector t L δ (F.sectionPath y u)‖ - ‖vector t L δ (y, p.2)‖ ≤ m :=
      (norm_sub_norm_le ..).trans angle
    have f : |speed t L δ (F.sectionPath y u)| - |speed t L δ (y, p.2)| ≤ m :=
      (abs_sub_abs_le_abs_sub ..).trans vel
    exact ⟨by linarith only [b', (abs_le.mp j').1],
      by linarith only [layer, x, g₀, mul_nonneg nt pe.le], by linarith only [layer, f, f₀]⟩
  refine ⟨G, mg, sub, size, fun u hu => ⟨?_, fun y hy => ⟨(est y hy u hu).1,
    (est y hy u hu).2.1⟩⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  have time : |u - p.2| ≤ B / e ^ 2 := by
    unfold l r at hu
    exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  apply slab_motion F cv pe ph.le fit anchor (sub hy) hu time
  intro z hz
  change |-speed t L δ (F.sectionPath y z)| ≤ _
  rw [abs_neg]
  exact (est y hy z hz).2.2

end SquarePacking.SquareCovering.Sharp
