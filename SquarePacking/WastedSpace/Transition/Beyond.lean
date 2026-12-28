module

public import SquarePacking.WastedSpace.Transition.FirstExtra
public import SquarePacking.WastedSpace.Transition.FullFraction
import Mathlib.Tactic.Linarith

/-! # The angular cost beyond the transition scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter FourAngles SharpWaste Charging
open scoped Topology

/-- Once almost every line wraps, we can charge the angular cost
against the whole board without setting aside a slit reserve. -/
theorem Paid.lower {k n : ℕ} {r σ : ℝ} {P : Packing (Fin n) (k + r) (k + r)}
    (hk : 1 ≤ k) (hr : 0 ≤ r) (ps : 0 < σ) (paid : Paid P σ) :
    sideCoefficient * (fraction P .horizontal + fraction P .vertical) ≤
      P.waste / (k : ℝ) ^ (3 / 5 : ℝ) + σ := by
  obtain ⟨B,T,U,V,x,y,⟨pay⟩⟩ := paid
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ep : 0 < (k : ℝ) ^ (3 / 5 : ℝ) := by positivity
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have h := joint_charge P hl pay.windows pay.D pay.G pay.slabs pay.smooth pay.δ
    (pay.pos.le.trans pay.long) pay.lengths
  have budget : B + T + U + V ≤ 2 * (P.waste / (k : ℝ) ^ (3 / 5 : ℝ) - 0 + σ) := by
    apply le_of_mul_le_mul_right _ ep
    rw [mul_assoc (2 : ℝ), sub_zero, add_mul _ σ, div_mul_cancel₀ _ ep.ne']
    linarith only [h,pay.charge,mul_pos ps ep]
  simpa only [zero_add] using (angular_bound x.fraction y.fraction x.bulk y.bulk x.cost
    y.cost x.compare y.compare budget).2

/-- Both directions pay the full angular price uniformly for small shifts
whose scaled size exceeds a sufficiently large constant. -/
theorem beyond_lower {ε : ℝ} (pe : 0 < ε) :
    ∃ R a : ℝ, 0 < R ∧ 0 < a ∧ ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ},
    0 ≤ r → r ≤ a → R ≤ r * (k : ℝ) ^ (2 / 5 : ℝ) →
    ∀ P : Packing (Fin n) (k + r) (k + r),
      2 * sideCoefficient ≤ P.waste / (k : ℝ) ^ (3 / 5 : ℝ) + ε := by
  let M := max 1 (2 * sideCoefficient)
  have hm : 1 ≤ M := le_max_left ..
  have am : 2 * sideCoefficient ≤ M := le_max_right ..
  have pc : 0 < sideCoefficient := by unfold sideCoefficient; positivity
  let δ := ε / (4 * sideCoefficient)
  have loss : 4 * sideCoefficient * δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨R,pR,lines⟩ := full_fraction hm (show 0 < δ by unfold δ; positivity)
  obtain ⟨a,pa,pay⟩ := small_selection hm (half_pos pe)
  refine ⟨R,min a (1 / 8),pR,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1, lines, pay] with k hk line pick
  intro n r hr ha size P
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ep : 0 < (k : ℝ) ^ (3 / 5 : ℝ) := by positivity
  by_cases low : P.waste ≤ M * (k : ℝ) ^ (3 / 5 : ℝ)
  · obtain ⟨small,hu⟩ := le_min_iff.mp ha
    have frac := line hr hu size P low
    have paid := pick hr small P (low.trans (mul_le_mul_of_nonneg_right
      (show M ≤ 3 * M by linarith) ep.le))
    have price := mul_le_mul_of_nonneg_left (add_le_add (frac .horizontal)
      (frac .vertical)) pc.le
    linarith only [price,loss,paid.lower hk hr (half_pos pe)]
  · linarith only [am,(lt_div_iff₀ ep).mpr (lt_of_not_ge low),pe]

/-- An extra tile rules out every strictly subcritical shift. Combining
the bounded and unbounded estimates now gives one lower bound, even
when the scaled shifts oscillate across the two ranges. -/
theorem small_extra_lower {ε : ℝ} (pe : 0 < ε) :
    ∃ a > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ},
    k ^ 2 < n → 0 ≤ r → r ≤ a → ∀ P : Packing (Fin n) (k + r) (k + r),
      2 * sideCoefficient ≤ P.waste / (k : ℝ) ^ (3 / 5 : ℝ) + ε := by
  obtain ⟨R,a,_,pa,beyond⟩ := beyond_lower pe
  let M := max 1 (max R (2 * sideCoefficient))
  have hm : 1 ≤ M := le_max_left ..
  have rm : R ≤ M := le_trans (le_max_left ..) (le_max_right ..)
  have am : 2 * sideCoefficient ≤ M := le_trans (le_max_right ..) (le_max_right ..)
  have pq : 0 < ε / 4 := by positivity
  refine ⟨a,pa,?_⟩
  filter_upwards [eventually_ge_atTop 1, beyond, bounded_estimate hm pq,
    exact_grid (sub_lt_self sideCoefficient pq)] with k hk big est grid
  intro n r hn hr ha P
  rcases le_total R (r * (k : ℝ) ^ (2 / 5 : ℝ)) with high | size
  · exact big hr ha high P
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ep : 0 < (k : ℝ) ^ (3 / 5 : ℝ) := by positivity
  have threshold : sideCoefficient - ε / 4 ≤ r * (k : ℝ) ^ (2 / 5 : ℝ) := by
    by_contra! sm
    have h := P.card_le_packingNumber (by positivity) (by positivity)
    rw [Fintype.card_fin,(grid r hr sm.le).1] at h
    exact hn.not_ge h
  by_cases low : P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ)
  · obtain ⟨e⟩ := est hr (size.trans rm) P low
    have cost := (mixed hk hr e).2.1
    linarith only [cost,le_min threshold (sub_le_self sideCoefficient pq.le)]
  · linarith only [am,hm,(lt_div_iff₀ ep).mpr (lt_of_not_ge low),pe]

/-- The limiting plateau beyond the critical scale, for unrestricted
packings and for packings with at most four orientations. -/
theorem beyond_limits {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (small : Tendsto r atTop (𝓝 0))
    (large : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop atTop) :
    Tendsto (fun k => minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop
      (𝓝 (2 * sideCoefficient)) ∧
    Tendsto (fun k => orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop
      (𝓝 (2 * sideCoefficient)) := by
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have bound := (tiny.const_mul 29130).const_add (2 * sideCoefficient)
  rw [mul_zero,add_zero] at bound
  have cmp : ∀ᶠ k in atTop, minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ) ≤
      orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ) := by
    filter_upwards [hr] with k h
    exact div_le_div_of_nonneg_right
      (minimumWaste_le_orientationWaste 4 (by positivity)) (by positivity)
  have lo : ∀ b < 2 * sideCoefficient, ∀ᶠ k in atTop,
      b < minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ) := by
    intro b hb
    obtain ⟨R,a,_,pa,low⟩ := beyond_lower (half_pos (sub_pos.mpr hb))
    filter_upwards [hr,small.eventually_le_const pa,large.eventually (eventually_ge_atTop R),
      low] with k h ha hR cost
    obtain ⟨P⟩ := packingNumber_attained (k + r k) (k + r k)
    have pay := cost h ha hR P
    simp only [Packing.waste,Fintype.card_fin] at pay
    unfold minimumWaste
    linarith only [pay,hb]
  have hi : ∀ b > 2 * sideCoefficient, ∀ᶠ k in atTop,
      orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ) < b := by
    intro b hb
    filter_upwards [eventually_ge_atTop (32 * 512 ^ 20),hr,small.eventually_le_const zero_lt_one,
      bound.eventually_lt_const hb] with k hk h hu up
    apply (upper hk h hu).trans_lt
    refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left
      ((min_le_right ..).trans ?_) (by norm_num : (0 : ℝ) ≤ 2)) _) up
    exact mul_le_of_le_one_right (by unfold sideCoefficient; positivity)
      (Real.rpow_le_one (sub_nonneg.mpr hu) (sub_le_self _ h) (by norm_num))
  exact ⟨tendsto_order.mpr ⟨lo,fun b hb => (cmp.and (hi b hb)).mono fun _ h => h.1.trans_lt h.2⟩,
    tendsto_order.mpr ⟨fun b hb => ((lo b hb).and cmp).mono fun _ h => h.1.trans_le h.2,hi⟩⟩

end SquarePacking.WastedSpace.Transition
