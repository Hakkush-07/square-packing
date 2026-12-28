module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceGains
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The excess of incoming width over one block allowance -/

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

theorem gain_eq (pair : TransversePair (f true).flow (f false).flow)
    (i : ℕ) (flux : (∫⁻ z, leafFlux (f true).flow (f false).flow (Msh.labelsAt i)
      (Msh.labelsAt (i + 1)) z) ≠ ∞) :
    ENNReal.ofReal (1 - cos p) * (∫⁻ z in arrivals Msh.onSide i,
      leafJac (f true).flow (f false).flow (Msh.labelsAt i) z) =
        ENNReal.ofReal (Msh.mesh.step i).gain := by
  let c := Msh.labelsAt
  let U := (Msh.intervals (i + 1)).run side
  have fin : volume U ≠ ∞ := by
    cases side
    · exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Msh.intervals _).below)
    exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Msh.intervals _).above)
  have endMass : leafMass (f true).flow (f false).flow (c (i + 1)) U ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) fin)
      (pair.mass_upper _ ((Msh.intervals _).interval side).measurableSet)
  have valid : (∫⁻ z in arrivals Msh.onSide i,
      leafJac (f true).flow (f false).flow (c i) z) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨endMass,flux⟩)
      ((lintegral_mono_set sdiff_subset).trans
        (pair.transport_cost (c i) (c (i + 1)) (Msh.onSide (i + 1))))
  rw [(Msh.actual.2.1 i).1,ENNReal.ofReal_mul (sub_nonneg.mpr (cos_le_one p))]
  exact congrArg (ENNReal.ofReal (1 - cos p) * ·) (ENNReal.ofReal_toReal valid).symm

/-- Charge the worst excess over all terminal portions just once. The
whole block is one choice, and a shorter portion has a smaller base cost. -/
def excess (i : ℕ) :=
  ⨆ j : ℕ, ⨆ _ : j ≤ g, Msh.incoming (i + g - j) (i + g) -
    ENNReal.ofReal (16 * (j / (d : ℝ)) * x ^ 12 / a)

theorem tail_gain (i : ℕ) {j : ℕ} (hj : j ≤ g) :
    Msh.incoming (i + g - j) (i + g) ≤
      Msh.excess i + ENNReal.ofReal (16 * (j / (d : ℝ)) * x ^ 12 / a) :=
  tsub_le_iff_right.mp (le_iSup₂_of_le j hj le_rfl)

theorem excess_bound (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (pk : 0 < stride) (pd : 0 < d)
    (pp : 0 < p) (small : p ≤ π) (tilt : √(2 * a) / 2 ≤ p * x ^ 6)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≠ ∞)
    {i : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) :
    let K := ENNReal.ofReal (1 - cos p)
    K * Msh.excess i ≤ ∑ j ∈ Finset.range g,
      (ENNReal.ofReal ((Msh.mesh.step (i + j)).cost + (Msh.mesh.step (i + j)).error) +
        K * ∫⁻ z, leafFlux (f true).flow (f false).flow (Msh.labelsAt (i + j))
          (Msh.labelsAt (i + j + 1)) z) := by
  intro K
  let c := Msh.labelsAt
  let Z := fun i => ∫⁻ z, leafFlux (f true).flow (f false).flow (c i) (c (i + 1)) z
  have paid := pair.leaf_flux_sum (separated_chain Msh.ordered Msh.timed)
  have raw : a ≤ 16 * (1 - cos p) * x ^ 12 := by
    linarith only [pow_le_pow_left₀ (by positivity) tilt 2,
      sq_sqrt (by positivity : 0 ≤ 2 * a),
      mul_le_mul_of_nonneg_right (turn_lower pp small) (pow_nonneg px.le 12)]
  unfold excess
  simp only [ENNReal.mul_iSup]
  apply iSup₂_le
  intro n hn
  let t := n / (d : ℝ)
  have pb : 0 ≤ t := by unfold t; positivity
  have base : ENNReal.ofReal t ≤ K * ENNReal.ofReal (16 * t * x ^ 12 / a) := by
    unfold K
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (cos_le_one p))]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc,le_div_iff₀ pa]
    linarith only [mul_le_mul_of_nonneg_left raw pb]
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have pe : 0 ≤ 1 / (d : ℝ) := by positivity
  let bill := fun j => ENNReal.ofReal ((Msh.mesh.step j).cost + (Msh.mesh.step j).error) + K * Z j
  have full : (∑ j ∈ Finset.Ico i (i + g), bill j) = ∑ j ∈ Finset.range g, bill (i + j) := by
    rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  have cut : i ≤ i + g - n := by omega
  have sub : Finset.Ico (i + g - n) (i + g) ⊆ Finset.Ico i (i + g) :=
    Finset.Ico_subset_Ico_left cut
  apply le_trans _ ((Finset.sum_le_sum_of_subset (f := bill) sub).trans_eq full)
  have sum : ∑ _ ∈ Finset.Ico (i + g - n) (i + g), ENNReal.ofReal (1 / (d : ℝ)) =
      ENNReal.ofReal t := by
    unfold t
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => pe),Finset.sum_const,
      Nat.card_Ico,show i + g - (i + g - n) = n by omega,nsmul_eq_mul,← mul_div_assoc,mul_one]
  rw [ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top),tsub_le_iff_right,
    incoming,Finset.mul_sum]
  apply le_trans _ (add_le_add le_rfl base)
  rw [← sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have tick : j ∈ Msh.timed := by
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp (sub hj)
    simpa only [BandMesh.timed,Nat.add_sub_of_le lo] using
      ((Msh.nodes.whole_block hi).2 (j-i) (by omega)).1
  have ok : Z j ≠ ∞ := ne_top_of_le_ne_top flux
    ((Finset.single_le_sum (f := Z) (fun _ _ => zero_le) tick).trans paid)
  rw [mul_add,Msh.gain_eq pair _ ok,add_right_comm _ (_ * Z j)]
  refine add_le_add ?_ le_rfl
  let s := Msh.mesh.step j
  have time : s.duration ≤ 1 / (d : ℝ) := by unfold Step.duration; split <;> linarith
  rw [← ENNReal.ofReal_add (add_nonneg s.nonneg s.tolerance) pe]
  exact ENNReal.ofReal_le_ofReal (by linarith only [time,s.gain_le (by positivity)])

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
