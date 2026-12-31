module

public import SquarePacking.SquareCovering.Sharp.PhaseLocal
public import SquarePacking.SquareCovering.Sharp.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The interior phase derivative with the multiplicity correction -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

def phaseFactor := 2 * Real.pi * (localCount 1).toReal

theorem phaseFactor_nonneg : 0 ≤ phaseFactor := by unfold phaseFactor; positivity

/-- The local mass pays the per-tile errors. A second term is needed
only where two distinct tile interiors meet. -/
def charge (t : Fin n → UnitSquare) (L K : ℝ) (p : Point) :=
  1440 * K * density t L 12 p + 2 * (exceptional t L).indicator (1 : Point → ℝ) p

theorem charge_nonneg (t : Fin n → UnitSquare) (L : ℝ) (hk : 0 ≤ K) (p : Point) :
    0 ≤ charge t L K p :=
  add_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => zero_le_one) _))

private theorem derivative_norm {g : ℝ → ℝ} {u a : ℝ} (h : HasDerivAt g a u) :
    ‖deriv (fun x => gridPhase (g x)) u‖ = 2 * Real.pi * |a| := by
  rw [(hasDerivAt_gridPhase h).deriv]
  simp [abs_of_pos Real.pi_pos]

private theorem background (hl : 0 ≤ L) {p : Point}
    (a : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))) (ne : a.Nonempty)
    (inside : ∀ i ∈ a, p ∈ (complete t L i).openTile) {z : ℂ} (hz : ‖z‖ ≤ 2 * Real.pi * 2) :
    ‖(a.card - 1 : ℂ) * z‖ ≤ a.card * (2 * Real.pi *
      (2 * (exceptional t L).indicator (1 : Point → ℝ) p)) := by
  by_cases bad : p ∈ exceptional t L
  · have ha : (1 : ℝ) ≤ a.card := by exact_mod_cast Finset.card_pos.mpr ne
    rw [indicator_of_mem bad, Pi.one_apply, mul_one, norm_mul,
      show (a.card - 1 : ℂ) = ((a.card - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha)]
    exact mul_le_mul (by linarith) hz (norm_nonneg _) (by positivity)
  obtain ⟨i, hi⟩ := ne
  have single : a = {i} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    exact ⟨hi, fun j hj => by
      by_contra h
      exact bad (complete_overlaps t hl h ⟨inside j hj, inside i hi⟩)⟩
  simp [single, bad]

theorem phase_derivative (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (hh : 0 ≤ H) (hd : H ≤ δ / 4)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (y u : ℝ) {V : ℝ → ℝ}
    (dv : HasDerivAt V (source t L δ H d (F.sectionPath y u)) u)
    (active : ‖vector t L δ (d.physical (F.sectionPath y u))‖ ≤ H)
    (reg : ∀ i, F.sectionPath y u ∈ (d.sectionTile (complete t L i)).closedTile →
      F.sectionPath y u ∈ (d.sectionTile (complete t L i)).openTile) :
    let z := fun x => fullPhase d (complete t L) (F.sectionPath y x) * gridPhase (V x)
    DifferentiableAt ℝ z u ∧ ‖deriv z u‖ ≤
      phaseFactor * charge t L K (d.physical (F.sectionPath y u)) := by
  intro z
  let path := F.sectionPath y
  let p := d.physical (path u)
  let v := d.sectionVelocity (speed t L δ)
  let q := d.sectionTile ∘ complete t L
  obtain ⟨a, card, mem⟩ := incident c hl opt p
  have inside (i) (hi : i ∈ a) : p ∈ (complete t L i).openTile := by
    have hit : path u ∈ (d.sectionTile (complete t L i)).closedTile := by
      rw [d.closedTile_sectionTile]; exact (mem i).mp hi
    have j := reg i hit
    rw [d.openTile_sectionTile] at j
    exact j
  let f i x := gridPhase ((q i).verticalLift (path x) + V x)
  let g x := gridPhase (x + V x)
  have eq : z =ᶠ[𝓝 u] fun x => (∑ i ∈ a, f i x) - (a.card - 1 : ℂ) * g x := by
    have cp := (d.physical.continuous.comp (F.continuous_sectionPath y)).tendsto u
    filter_upwards [cp.eventually (stable_incidence c hl opt mem inside)] with x hx
    change fullPhase d (complete t L) (path x) * gridPhase (V x) = _
    rw [phase_balance a hx, sub_mul, Finset.sum_mul, mul_assoc]
    simp only [f, g, q, Function.comp_apply, gridPhase_add, UnitSquare.verticalPhase]
    rfl
  let B := 1440 * K * density t L 12 p
  have one (i) (hi : i ∈ a) : DifferentiableAt ℝ (f i) u ∧
      ‖deriv (f i) u‖ ≤ 2 * Real.pi * B := by
    have e := ((q i).hasDerivAt_verticalLift (f := -v (path u))
      (by simpa only [neg_neg, path, TransverseFlow.sectionPath] using F.velocity u y)).add dv
    refine ⟨(hasDerivAt_gridPhase e).differentiableAt, (derivative_norm e).trans_le ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (tile_rate c hl h hp hs hd active ((mem i).mp hi)).trans_eq (by dsimp [B]; ring)
  have dg := (hasDerivAt_id' u).add dv
  have bg : ‖deriv g u‖ ≤ 2 * Real.pi * 2 := by
    apply (derivative_norm dg).trans_le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have top : H ≤ 1 := by linarith [Real.pi_le_four]
    have b := source_bounds t L δ hh top d (F.sectionPath y u)
    exact abs_le.mpr ⟨by linarith [b.1], by linarith [b.2, pow_le_one₀ hh top (n := 2)]⟩
  have dz := (HasDerivAt.fun_sum (A := f) (u := a) fun i hi =>
    (one i hi).1.hasDerivAt).sub (((hasDerivAt_gridPhase dg).differentiableAt.hasDerivAt).const_mul
      (a.card - 1 : ℂ))
  have dz' := dz.congr_of_eventuallyEq eq
  refine ⟨dz'.differentiableAt, ?_⟩
  rw [dz'.deriv]
  obtain ⟨j, hj, _⟩ := c.label hl p
  have bg' := background hl a ⟨j, (mem j).mpr hj⟩ inside bg
  have card' : (a.card : ℝ) ≤ (localCount 1).toReal := by
    simpa using ENNReal.toReal_mono (localCount_ne_top _) card
  apply (norm_sub_le ..).trans
  apply (add_le_add ((norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => (one i hi).2)) bg').trans
  rw [Finset.sum_const, nsmul_eq_mul]
  change _ ≤ phaseFactor * charge t L K p
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left card' (by positivity : 0 ≤ 2 * Real.pi)) (charge_nonneg t L hk p))
  unfold B charge
  exact le_of_eq (by ring)

end SquarePacking.SquareCovering.Sharp
