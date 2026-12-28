module

public import SquarePacking.WastedSpace.BelowInteger.BandScales
public import SquarePacking.WastedSpace.BelowInteger.EndLimit
import SquarePacking.WastedSpace.Transition.Upper
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relative upper bound below the next integer

The two bands have a common pitch. The transfer through the end
packings allows the number of tile orientations to grow.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

open FourAngles

/-- The factor 2 comes from the two long stacks. Each of the four ends
contributes at most b/(6√2) in the limit, for any b > 2√2. -/
theorem Optimal.upper {L Δ : ι → ℝ} {k : ι → ℕ} (h : Optimal l L Δ t)
    (side : ∀ᶠ i in l, L i = k i - Δ i) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ i in l, minimumWaste (L i) ≤ (1 + ε) * (10 / 3) * (L i * t i ^ 4) := by
  let S := fun i => bandWidth (L i) (Δ i) (t i ^ 4)
  let b := (2 + ε) * Real.sqrt 2
  have pb : 2 * Real.sqrt 2 < b :=
    mul_lt_mul_of_pos_right (lt_add_of_pos_right _ pe) (by positivity)
  have lim := ((h.small.pow 4).const_add 2).add (h.width.const_mul (4 * b))
  rw [zero_pow (by decide : 4 ≠ 0),add_zero] at lim
  have cap : 2 + 4 * b * (1 / (6 * Real.sqrt 2)) < (1 + ε) * (10 / 3) := by
    unfold b
    have p : 0 < Real.sqrt 2 := by positivity
    field_simp
    linarith only [pe]
  have small : Tendsto (fun i => t i ^ 4) l (𝓝 0) := by simpa using h.small.pow 4
  have eq : ∀ᶠ i in l, S i = bandWidth (L i) (Δ i) (t i ^ 4) :=
    Eventually.of_forall fun _ => rfl
  have s := h.scales eq
  filter_upwards [h.sizes,s.sizes,side,h.room,h.space eq,s.ends pb,
    small.eventually_lt_const zero_lt_one,lim.eventually_lt_const cap]
      with i hi hs hl room space ends hz cost
  obtain ⟨pl,pd,_,pt,_⟩ := hi
  obtain ⟨ps,_,pp,_⟩ := hs
  apply (two_bands (k i) pd (by positivity : 0 < t i ^ 4) hz.le
    (by unfold layer; positivity) hl room rfl space ends).trans
  apply (div_le_iff₀ (by positivity)).mp
  apply le_trans _ cost.le
  apply le_of_eq
  unfold reference
  field_simp
  ring

/-- A free number of orientations suffices down to a shortfall Δ with
Δ k^(3/7) → ∞. The error is relative to F(r), which may itself vanish. -/
theorem relative_upper_on {K : ℕ → ℕ} (growK : Tendsto K atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ᶠ i in atTop, r i ∈ Ico (0 : ℝ) 1)
    (apart : Tendsto (fun i => (1 - r i) * (K i : ℝ) ^ (3 / 7 : ℝ)) atTop atTop)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ i in atTop, minimumWaste (K i + r i) ≤
      min (2 * K i * r i + r i ^ 2) ((1 + ε) * coefficientAt (r i) * (K i : ℝ) ^ (3 / 5 : ℝ)) := by
  let L := fun i : ℕ => K i + r i
  let Δ := fun i => 1 - r i
  have grow : Tendsto L atTop atTop := tendsto_atTop_mono' atTop
    (hr.mono fun i hk => le_add_of_nonneg_right hk.1)
      (tendsto_natCast_atTop_atTop.comp growK)
  have pos : ∀ᶠ i in atTop, 0 < Δ i ∧ Δ i ≤ 1 :=
    hr.mono fun i hk => ⟨sub_pos.mpr hk.2,sub_le_self _ hk.1⟩
  have gap : Tendsto (fun i => Δ i * L i ^ (3 / 7 : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ apart
    filter_upwards [hr,pos] with i hk hd
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (le_add_of_nonneg_right hk.1) (by norm_num)) hd.1.le
  have side : ∀ᶠ i in atTop, L i = ((K i + 1 : ℕ) : ℝ) - Δ i :=
    Eventually.of_forall fun i => by unfold L Δ; push_cast; ring
  have up := (optimal grow pos gap).upper side (half_pos pe)
  have ratio : Tendsto (fun i : ℕ => L i / K i) atTop (𝓝 1) := by
    have u := (((tendsto_natCast_atTop_atTop (R := ℝ)).comp growK).const_div_atTop 1).const_add 1
    rw [add_zero] at u
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    · filter_upwards [hr,growK.eventually (eventually_gt_atTop 0)] with i hk pk
      exact (one_le_div (by positivity)).mpr (le_add_of_nonneg_right hk.1)
    filter_upwards [hr,growK.eventually (eventually_gt_atTop 0)] with i hk pk
    unfold L
    rw [add_div,div_self (by positivity : (K i : ℝ) ≠ 0)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hk.2.le (by positivity))
  have slack := (ratio.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 5))).const_mul
    (1 + ε / 2)
  rw [Real.one_rpow,mul_one] at slack
  filter_upwards [hr,pos,up,slack.eventually_lt_const (by linarith : 1 + ε / 2 < 1 + ε),
    growK.eventually (eventually_gt_atTop 0)] with i hk hd bound small pk
  have kp : 0 < (K i : ℝ) := by positivity
  have pl : 0 < L i := kp.trans_le (le_add_of_nonneg_right hk.1)
  refine le_min ((minimumWaste_le_orientationWaste 4 pl.le).trans
    (Transition.grid_bound (K i) hk.1)) (bound.trans ?_)
  rw [normalize pl hd.1]
  rw [Real.div_rpow pl.le kp.le,← mul_div_assoc,div_lt_iff₀ (by positivity)] at small
  have pf := factor_pos hd.1
  unfold coefficientAt
  change _ ≤ (1 + ε) * (10 / 3 * scaleFactor (Δ i) ^ (2 / 5 : ℝ)) * (K i : ℝ) ^ (3 / 5 : ℝ)
  linarith only [mul_le_mul_of_nonneg_left small.le
    (by positivity : 0 ≤ 10 / 3 * scaleFactor (Δ i) ^ (2 / 5 : ℝ))]

theorem relative_upper {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, r k ∈ Ico (0 : ℝ) 1)
    (apart : Tendsto (fun k => (1 - r k) * (k : ℝ) ^ (3 / 7 : ℝ)) atTop atTop)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop, minimumWaste (k + r k) ≤
      min (2 * k * r k + r k ^ 2) ((1 + ε) * coefficientAt (r k) * (k : ℝ) ^ (3 / 5 : ℝ)) :=
  relative_upper_on tendsto_id hr apart pe

end SquarePacking.WastedSpace.BelowInteger
