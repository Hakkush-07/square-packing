module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling the phase change at the two high ends of a gap -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

open scoped Interval

variable {β m w pad radius W err : ℝ} {k' : ℕ}

def acrossVariation (β pad m w : ℝ) (i : ℕ) :=
  ∫⁻ z in Msh.across pad m w i, meanTurn (physicalTurns (f true).flow
    (f false).flow (phaseSource P β δ) (Msh.labelsAt i) (Msh.labelsAt (i + 1))) (offsetPairs w) z

theorem across_anchor_width (hx : 1 ≤ x) (ne : 0 ≤ η) (nt : 0 ≤ τ)
    (pad m w : ℝ) (i : ℕ) (hi : i ∈ Msh.gaps) :
    volume (Msh.across pad m w i) ≤ ENNReal.ofReal ((η + 2 * τ) * x ^ 24) := by
  have pos := zero_lt_one.trans_le hx
  have sub : Msh.across pad m w i ⊆ (Msh.intervals i).run side := fun _ hz => hz.1.1.1
  have idx := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  apply ((measure_mono sub).trans (((Msh.matched i idx.le).1 side).1.trans
    (add_le_add (ENNReal.ofReal_le_ofReal (((Msh.retained i).2.2.1 side).2)) le_rfl))).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 12 ≤ 24)) nt]

/-- Both endpoint readings may be high. Charge their entire width in
the variation inequality, then use the two exit bounds. -/
theorem across_drift {sign H θ ε : ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (size : L = x ^ 30) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (str : StripControl P (f false).flow x y sign H θ ε)
    (thin : Thin Msh.gaps Msh.gapStart Msh.gapEnd x H θ)
    (outward : ∀ z ∈ insideSpan L y side, sign * (z - y) ≤ 0)
    (nh : 0 ≤ H) (nm : 0 ≤ m) (pw : 0 < w)
    (hx : 1 ≤ x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (lower : √(2 * a) / 2 ≤ p * x ^ 6) (tilt : p * x ^ 6 ≤ 2 * √(2 * a))
    (pg : 0 < g) (pk : 0 < stride) (pd : 0 < d)
    (pb : 0 < b) (sb : b ≤ 1) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (ne : 0 ≤ ε) (na : 0 ≤ η) (nt : 0 ≤ τ)
    (low : lowPrice a (128 * S + 1) ε (η + 2 * τ) x d ≤ b)
    (large : 25600 * √(2 * a) * (128 * S + 1) ≤ b * x ^ 6)
    (flux : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24)) :
    (∑ i ∈ Msh.gaps, Msh.acrossVariation β pad m w i) ≤
      ENNReal.ofReal (3 * b ^ 3 * x ^ 24) := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let A := Msh.across pad m w
  let X := fun i => windowPoints w (A i)
  have px := zero_lt_one.trans_le hx
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have ma (i) : MeasurableSet (A i) := Msh.across_measurable pair ..
  have mx (i) : MeasurableSet (X i) := windowPoints_measurable (ma i) pw.le
  have path (i z) (hz : leafX F G (c i) z ∈ X i)
      (u) (hu : u ∈ uIoc (leafTime F G (c i) z) (leafTime F G (c (i + 1)) z)) :
      ‖(F.sectionPath z u).swap‖ ≤ L ∧ sign * (F.position u z - y) ≤ H * x ^ 12 := by
    obtain ⟨inBox,here⟩ := Msh.across_path ready hl hs eq shape hy nm pw.le i z hz u
      (uIoc_subset_uIcc hu)
    refine ⟨?_,(outward _ here).trans (by positivity)⟩
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨(abs_of_nonneg inBox.2.1).trans_le inBox.2.2,
      (abs_of_nonneg inBox.1.1).trans_le inBox.1.2⟩
  let := pair_probability pw
  have cost := Msh.missing_variation str thin shape hl hs ne
    (by rwa [eq] : |β| * x ^ 6 ≤ 2 * √(2 * a)) L
  have drift := gap_drift pair shape hl hs (separated_chain Msh.ordered Msh.gaps)
    (offsetPairs w) (offset_support pw) (fun i _ => ma i) (fun i _ => mx i)
    (fun _ _ z hz t ht => ⟨z,hz,t,ht,rfl⟩) (Msh.missing_measurable sign H L)
    (fun i hi z hz t ht => Msh.missing_cover pair nh hi z t ht (path i z hz t ht).1
      (path i z hz t ht).2) cost
    (e := fun i => volume (X i))
    (f := fun i => volume (carryX F G (c i) (c (i + 1)) '' X i))
    (fun _ _ => off_selected ..) (fun _ _ => off_selected ..)
  rw [eq] at drift
  have small : p ≤ π := by
    unfold slopeCutoffAngle at hs
    linarith [shape.2.2.1,pi_pos]
  have sub : Msh.gaps ⊆ Finset.range Msh.nodes.m := Finset.sdiff_subset
  have count : (Msh.gaps.card : ℝ) ≤ Msh.nodes.m :=
    Nat.cast_le.mpr ((Finset.card_le_card sub).trans_eq (Finset.card_range _))
  have many : (Msh.gaps.card : ℝ) ≤ 2 * a * (128 * S + 1) * d * x ^ 12 := by
    apply (count.trans (Msh.fine_count px pk pd)).trans
    gcongr
    linarith
  have points (i) (_ : i ∈ Msh.gaps) : volume (X i) ≤ ENNReal.ofReal (x ^ 30) := by
    have board : X i ⊆ Icc 0 L := by
      have sub := (Msh.across_points pair hy nm pw.le pad i).1.trans sdiff_subset
      cases side
      · exact sub.trans ((Msh.intervals i).below.trans (Icc_subset_Icc le_rfl hy.2))
      exact sub.trans ((Msh.intervals i).above.trans (Icc_subset_Icc hy.1 le_rfl))
    apply (measure_mono board).trans
    rw [Real.volume_Icc,sub_zero,size]
  have ends := Msh.across_ends pair hy nm pw.le pad px pa ps pp small lower pg pb sb flux
  have price := gap_end_price (D := 0) pa (by positivity : 0 < 128 * S + 1) px pp small pb sb
    tilt (by rw [mul_zero]; exact zero_le)
  rw [add_zero] at price
  have fg : (1 : ℝ≥0∞) ≤ g := by exact_mod_cast pg
  exact drift.trans (gap_drift_price pa (by positivity) ne (by positivity) px pp tilt window
    many (Msh.across_anchor_width hx na nt pad m w) points
    ((le_mul_of_one_le_left zero_le fg).trans flux)
    ((mul_le_mul_right ends _).trans price) low large)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
