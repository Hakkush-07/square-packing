module

public import SquarePacking.SquareCovering.Sharp.SlabLabels
public import SquarePacking.SquareCovering.Sharp.RowFit
public import SquarePacking.WastedSpace.SharpWaste.SlabError
import all SquarePacking.WastedSpace.SharpWaste.RowPair
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing full phase fits at two dependent heights -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K T δ e B N M : ℝ}

def slabConstant (K T N : ℝ) :=
  (errorCost K).toReal + 4 * Real.pi * (72 * kernelVariation * K) * (slabCap K T N + 2 * T)

theorem slabConstant_nonneg (hk : 0 ≤ K) (nt : 0 ≤ T) (pn : 0 < N) :
    0 ≤ slabConstant K T N := by
  have := slabCap_pos hk nt pn
  have := variation_nonneg
  unfold slabConstant
  positivity

/-- A single swept charge at the first center pays for the transport part
of any pair. Each row pays its own approximation cost, including overlap. -/
theorem slab_fit (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p)) (nt : 0 ≤ T)
    (pn : 0 < N) (hp : 0 < δ) (small : δ ≤ 1 / 4) (pe : 0 < e) (se : e ≤ 1 / 4)
    (room : slabCap K T N * e ≤ δ / 4) (fit : 1 + B * slabCap K T N ≤ M) (big : 1 ≤ B)
    {p z : Point} (same : z.1 = p.1) (time : |z.2 - p.2| ≤ B / e ^ 2)
    (start : ∀ y ∈ rowSpan p.1 (1 / e), ‖vector t L δ (y, p.2)‖ ≤ (T + 1) * e ∧
      |speed t L δ (y, p.2)| ≤ (4 * T + 1) * e)
    (F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) p.2)
    {g j D₁ D₂ : ℝ} (first : RowFit t L p M e T g D₁) (second : RowFit t L z M e T j D₂) :
    let W := Restart.swept F (density t L 200) (p.1 - 1 / e) (p.1 + 1 / e)
      (p.2 - B / e ^ 2) (p.2 + B / e ^ 2)
    W ≤ N → |g - j| ≤ D₁ + D₂ +
      6 * (4 + 32 * T) * (D₁ + 2 * D₂ + e ^ 2 * (slabConstant K T N * W)) := by
  intro W total
  let a := p.1 - 1 / e
  let b := p.1 + 1 / e
  let l := p.2 - B / e ^ 2
  let r := p.2 + B / e ^ 2
  let H := slabCap K T N
  have ph : 0 < H := slabCap_pos hk nt pn
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have cut : H * e ≤ slopeCutoffAngle := by
    unfold slopeCutoffAngle H; linarith [Real.pi_gt_three]
  have span : 1 ≤ B / e ^ 2 := (one_le_div (by positivity)).mpr (by nlinarith)
  have ab : a ≤ b := by unfold a b; linarith [one_div_pos.mpr pe]
  have dur : l + 2 ≤ r := by unfold l r; linarith
  have anchor : p.2 ∈ Icc l r := by unfold l r; constructor <;> linarith
  have target : z.2 ∈ Icc l r := by
    unfold l r
    constructor <;> linarith [(abs_le.mp time).1, (abs_le.mp time).2]
  have nw : 0 ≤ W := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) _ _ (anchor.1.trans anchor.2)
  obtain ⟨wide, G, mg, sub, size, ctrl⟩ :=
    slab_labels c hl hk h nt pn hp small pe se room fit big p start F total
  have vel (q) : ‖TransportDirection.vertical.sectionVelocity (speed t L δ) q‖ ≤ 1 :=
    (velocity_norm t L hp _ q).trans (by linarith)
  obtain ⟨U, mu, area, near⟩ := window_mass t L .vertical F vel ab dur wide
  have jac (y) (hy : y ∈ G) (u) (hu : u ∈ Icc l r) := ((ctrl u hu).2 y hy).1
  obtain ⟨R, _, ir, nr, mass, err⟩ := residual_in c hl opt hk h hp hs small (mul_pos ph pe).le
    room F mg jac (fun y hy u hu => ((ctrl u hu).2 y hy).2) mu nw area
    (fun y hy u hu => near _ ⟨hu, (F.strictMono_position u).monotone.mapsTo_Icc (sub hy)⟩)
  let A := 72 * kernelVariation * K
  have na : 0 ≤ A := by have := variation_nonneg; unfold A; positivity
  obtain ⟨ii, cost⟩ := transport_error pe nt ph.le na nw sub ir nr mass
  have img : F.position z.2 '' G ⊆ rowSpan z.1 (M / e) := by
    rw [same]; exact (ctrl z.2 target).1
  obtain ⟨α, c₁, hc₁, ha, hα, eg, row₁⟩ := first
  obtain ⟨β, c₂, hc₂, hb, hβ, ej, row₂⟩ := second
  have hm : 1 ≤ M := (le_add_of_nonneg_right
    (mul_nonneg (by linarith : 0 ≤ B) ph.le)).trans fit
  have le := div_le_div_of_nonneg_right hm pe.le
  have trace₁ := row₁ G (sub.trans (Icc_subset_Icc (by linarith) (by linarith)))
  let q := sourceIntegral F z.2 (source t L δ (H * e) .vertical)
  have cmp : |Real.sin α - Real.sin β| ≤ 3 * (4 + 32 * T) *
      (D₁ + 2 * D₂ + e ^ 2 * (slabConstant K T N * W)) := by
    apply pair_scale pe (by linarith) (by linarith) hα hβ trace₁ (row₂ _ img)
      (mul_le_mul_of_nonneg_left cost (sq_nonneg e))
    intro d pd sd band
    have sub' : G ⊆ Icc (p.1 - 1 / e) (p.1 - 1 / e + 2 * (1 / e)) := by
      rw [show p.1 - 1 / e + 2 * (1 / e) = p.1 + 1 / e by ring]
      exact sub
    refine pair_transport_bounded F (flow c hl h hp hs .vertical).1 z.2 pd sd band mg sub'
      size ((measure_mono img).trans_lt measure_Icc_lt_top).ne (fun y hy => jac y hy _ target)
      (trace_measurable ..) (trace_norm c hl opt .vertical p.2)
      (trace_measurable ..) (trace_norm c hl opt .vertical z.2)
      hc₁ hc₂ q (F.position z.2 a - a) (q a) ii ?_
    intro y hy
    have path := err y hy p.2 anchor z.2 target
    simp only [tracked, sourceIntegral, intervalIntegral.integral_same, gridPhase_zero, mul_one,
      TransverseFlow.sectionPath, F.initial] at path
    refine add_le_add path (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply (window_drift c hl hk h hp hs (mul_pos ph pe).le cut F anchor target
      (sub hy) (Real.sin β)).trans
    change A * W * (H * e + |Real.sin β|) ≤ A * (H * e) * W + 2 * T * e * (A * W)
    linarith only [mul_le_mul_of_nonneg_left hβ (mul_nonneg na nw)]
  have gap := (abs_abs_sub_abs_le_abs_sub α β).trans ((angle_from_sine ha hb).trans
    (mul_le_mul_of_nonneg_left cmp (by norm_num)))
  rw [abs_sub_comm] at ej
  linarith only [abs_sub_le g |α| j, abs_sub_le |α| |β| j, eg, ej, gap]

end SquarePacking.SquareCovering.Sharp
