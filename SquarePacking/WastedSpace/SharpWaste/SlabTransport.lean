module

public import SquarePacking.WastedSpace.SharpWaste.SlabError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport data for any pair in a short vertical slab

The swept cost controls all starting labels together. Use its
average to choose a half-interval and its integral to compare the
good paths. The constant in the cost is independent of the width
of the second trace.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem slab_transport {T N : ℝ} (nt : 0 ≤ T) (pn : 0 < N) :
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ e M B : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → 0 < e → e ≤ 1 / 4 →
      H * e ≤ δ / 2 → 1 + B * H ≤ M → 1 ≤ B →
      let v := TransportDirection.vertical.sectionVelocity (capVelocity tile δ)
      ∀ (p z : Point), z.1 = p.1 → |z.2 - p.2| ≤ B / e ^ 2 →
      (∀ y ∈ rowSpan p.1 (1 / e), ‖capField tile δ (y, p.2)‖ ≤ (T + 1) * e ∧
        |capVelocity tile δ (y, p.2)| ≤ (4 * T + 1) * e) →
      ∀ F : TransverseFlow v p.2,
      let W := Restart.swept F (windowDensity tile) (p.1 - 1 / e) (p.1 + 1 / e)
        (p.2 - B / e ^ 2) (p.2 + B / e ^ 2)
      W ≤ N → RowTransport tile p z M e T (e ^ 2 * (C * W)) := by
  obtain ⟨A, ha, tilt⟩ := path_tilt
  obtain ⟨J, hj, flow⟩ := packing_flow
  obtain ⟨D, hd', drift⟩ := slab_drift
  obtain ⟨R, hr, res⟩ := slab_residual
  let H := 4 * T + 1 + (A + J) * N
  have ph : 0 < H := by unfold H; positivity
  refine ⟨H, R + 4 * Real.pi * D * (H + 2 * T), ph, by positivity, ?_⟩
  intro ι tile hd δ e M B hp hs pe se room fit big v p z same time start F W total
  let a := p.1 - 1 / e
  let b := p.1 + 1 / e
  let l := p.2 - B / e ^ 2
  let r := p.2 + B / e ^ 2
  let w := windowDensity tile
  have cw : Continuous w := continuous_hole_charge _ 200
  have nw (q) : 0 ≤ w q := ENNReal.toReal_nonneg
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨cv, gv, _⟩ := flow tile hd hp hs' .vertical
  have span : 1 ≤ B / e ^ 2 := (one_le_div (by positivity)).mpr (by nlinarith)
  have ab : a ≤ b := by unfold a b; linarith [one_div_pos.mpr pe]
  have dur : l + 2 ≤ r := by unfold l r; linarith
  have anchor : p.2 ∈ Icc l r := by unfold l r; constructor <;> linarith
  have target : z.2 ∈ Icc l r := by
    unfold l r
    constructor <;> linarith [(abs_le.mp time).1, (abs_le.mp time).2]
  have lr := anchor.1.trans anchor.2
  have pos : 0 ≤ W := swept_nonneg F nw a b lr
  have low : H * e ≤ 1 / 2 := by linarith [Real.pi_le_four]
  have wide (u) (hu : u ∈ Icc l r) : F.position u a + 3 ≤ F.position u b := by
    have cost : windowCost F a b l r v ≤ J * N :=
      (cost_from_density F ab lr cv cw (fun q _ => (gv q).trans (mul_le_mul_of_nonneg_left
        (wasteAt_le_windowDensity _ _) hj.le))).trans (mul_le_mul_of_nonneg_left total hj.le)
    have h := (abs_le.mp ((window_width F cv ab anchor hu).trans cost)).1
    have j : J * N ≤ H := by unfold H; linarith [mul_pos ha pn]
    have cap : H ≤ 1 / e := (le_div_iff₀ pe).mpr (by linarith)
    have gap : 4 ≤ 1 / e := (le_div_iff₀ pe).mpr (by linarith)
    unfold a b at *
    linarith only [h, j, cap, gap]
  obtain ⟨G, mg, sub, size, good⟩ := half_starts F cv cw nw lr pn pe total
  have ex : G.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, measureReal_empty] at size
    exact (one_div_pos.mpr pe).not_ge size
  have est := tilt tile hd hp hs' .vertical F (by linarith : l + 1 ≤ r) anchor
  have ctrl (y) (hy : y ∈ G) (u) (hu : u ∈ Icc l r) :
      let q := F.sectionPath y u
      1 / 2 ≤ F.jacobian u y ∧ ‖capField tile δ q‖ ≤ H * e ∧
      |v q| ≤ H * e ∧ ∀ i, q ∈ (tile i).closedTile → (tile i).inclination ≤ δ / 2 := by
    intro q
    have bd : A * labelMass F w l r y ≤ A * (N * e) :=
      mul_le_mul_of_nonneg_left (good y hy) ha.le
    have slack : (4 * T + 1) * e + A * (N * e) ≤ H * e := by
      unfold H
      linarith only [mul_pos (mul_pos hj pn) pe]
    have a' : A * labelMass F w l r y ≤ 1 / 2 :=
      bd.trans ((le_add_of_nonneg_left (by positivity)).trans (slack.trans low))
    have j := (abs_le.mp (((est y).1 u hu).trans a')).1
    obtain ⟨c, f, til⟩ := (est y).2 a' u hu
    obtain ⟨g₀, f₀⟩ := start y (sub hy)
    have layer : ‖capField tile δ (y, p.2)‖ + A * labelMass F w l r y ≤ H * e := by
      linarith only [slack, bd, g₀, mul_nonneg nt pe.le]
    refine ⟨by linarith only [j], ?_, ?_, ?_⟩
    · have d : ‖capField tile δ q‖ - ‖capField tile δ (y, p.2)‖ ≤ A * labelMass F w l r y :=
        (norm_sub_norm_le _ _).trans c
      linarith only [d, layer]
    · change |-capVelocity tile δ q| ≤ H * e
      rw [abs_neg]
      have d : |capVelocity tile δ q| - |capVelocity tile δ (y, p.2)| ≤ A * (N * e) :=
        (abs_sub_abs_le_abs_sub ..).trans (f.trans bd)
      linarith only [d, f₀, slack]
    · intro i hi
      exact (min_le_iff.mp ((til i hi).trans (layer.trans room))).resolve_right (by linarith)
  have jac (y) (hy : y ∈ G) (u) (hu : u ∈ Icc l r) := (ctrl y hy u hu).1
  have img : F.position z.2 '' G ⊆ rowSpan z.1 (M / e) := by
    rw [same]
    rintro _ ⟨y, hy, rfl⟩
    exact slab_motion F cv pe ph.le fit anchor (sub hy) target time
      (fun u hu => (ctrl y hy u hu).2.2.1)
  obtain ⟨X, Q, cmp⟩ := drift tile hd hp hs F anchor target ab (mul_pos ph pe)
    (room.trans (by linarith)) ex sub (fun y hy u hu => (ctrl y hy u hu).2.1)
  obtain ⟨f, ii, nn, mass, err⟩ := res tile hd hp hs F anchor target ab dur wide mg sub jac
    (fun y hy u hu => (ctrl y hy u hu).2.2.2)
  obtain ⟨it, integ⟩ := transport_error pe nt ph.le hd'.le pos sub ii nn mass
  refine ⟨v, F, G, sourceIntegral F z.2 (windowSource tile δ .vertical), _, X, Q, cv, mg,
    sub, size, img, fun y hy => jac y hy _ target, it, ?_,
    mul_le_mul_of_nonneg_left integ (sq_nonneg e)⟩
  intro y hy
  exact add_le_add (err y hy) (mul_le_mul_of_nonneg_left (add_le_add (cmp y hy).2
    (mul_le_mul_of_nonneg_left (cmp y hy).1 (by positivity))) (by positivity))

end SquarePacking.WastedSpace.SharpWaste
