module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OrdinaryDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two phase contributions on surviving and returning windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Spans

/-- Coefficient of b² in the low variation, in units of x²⁴. At fixed b
choose the derivative tolerance ε, then the stride, then the board size.
The stride reduces dη while leaving the fine time 1/d unchanged. -/
def lowPrice (a S ε η x : ℝ) (d : ℕ) :=
  20 * √(2 * a) * ε / a +
    1536 * a * (512 * a ^ 2 * S * d / x ^ 6 + 1 / x ^ 12 + 4 * a * S * d * η)

set_option maxHeartbeats 600000 in
-- Clearing the denominators of the two moment bounds expands several high powers.
theorem low_scale {a S ε η x p b w : ℝ} {d : ℕ} {I : Finset ℕ}
    {A X : ℕ → Set ℝ} {v : Point → ℝ}
    (pa : 0 < a) (ps : 0 < S) (ne : 0 ≤ ε) (na : 0 ≤ η) (px : 0 < x) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (count : (I.card : ℝ) ≤ 2 * a * S * d * x ^ 12)
    (anchors : ∀ i ∈ I, volume (A i) ≤ ENNReal.ofReal (η * x ^ 24))
    (points : ∀ i ∈ I, volume (X i) ≤ ENNReal.ofReal (x ^ 30))
    (flux : (∫⁻ t, lineFlux v t) ≤ ENNReal.ofReal (x ^ 24)) :
    driftPrice v I A X w (4 * p) (4 * p * (48 * √(2*a) * a / x ^ 18))
      (ENNReal.ofReal (10 * √(2*a) * ε * x ^ 12)) 0 ≤
      ENNReal.ofReal (b ^ 2 * lowPrice a S ε η x d * x ^ 24) := by
  have sums {U : ℕ → Set ℝ} {V : ℝ} (bound : ∀ i ∈ I, volume (U i) ≤ ENNReal.ofReal V) :
      ∑ i ∈ I, volume (U i) ≤ ENNReal.ofReal (2 * a * S * d * x ^ 12) * ENNReal.ofReal V := by
    apply (Finset.sum_le_sum bound).trans
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal count) _
  have speed : 2 * (4 * p) ^ 2 ≤ 256 * a / x ^ 12 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [pow_le_pow_left₀ (by positivity) tilt 2,sq_sqrt (by positivity : 0 ≤ 2 * a)]
  have rate : 4 * p * (48 * √(2*a) * a / x ^ 18) ≤ 768 * a ^ 2 / x ^ 24 := by
    have sq := sq_sqrt (by positivity : 0 ≤ 2 * a)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right tilt (sqrt_nonneg (2 * a)),sq]
  unfold driftPrice
  rw [zero_add]
  have move := mul_le_mul' (ENNReal.ofReal_le_ofReal speed) (sums points)
  have first := mul_le_mul' (ENNReal.ofReal_le_ofReal rate) (add_le_add move flux)
  have second := mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left rate (by norm_num : (0 : ℝ) ≤ 2))) (sums anchors)
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal window)
    (add_le_add (add_le_add le_rfl first) second)).trans
  simp (disch := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  unfold lowPrice
  apply le_of_eq
  field_simp
  ring

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid FourAngles

open scoped Interval

namespace BandMesh

variable {pad w radius err W β width ζ : ℝ} {k' : ℕ} {U : Set ℝ}

theorem fine_count (px : 0 < x) (pk : 0 < stride) (pd : 0 < d) :
    (Msh.nodes.m : ℝ) ≤ 2 * a * S * d * x ^ 12 := by
  have c := Msh.count
  rw [show (stride : ℝ) / ((stride * d : ℕ) : ℝ) = 1 / d by push_cast; field_simp,
    ← div_eq_mul_one_div] at c
  exact ((div_le_iff₀ (by positivity)).mp c).trans_eq (by field_simp)

/-- One low-phase bound works for transport in either direction.
Only the wall and cut margins are needed to place the paths. -/
theorem padded_low {r₀ H ε q' D' u' e' : ℝ} {positive : Bool}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (scale : x = rootScale L) (opt : a = optimizer r₀)
    (band : PhaseBand P r₀ H ε β) (hL : 1 ≤ L)
    (clock : ClockBoard P δ p x a r₀ q' D' u' e' positive)
    (small : 4 * p ≤ 1 / x ^ 2) (cover : u - l + 4 * p * L ≤ H * x ^ 24)
    (hy : y ∈ Icc 0 L) (pw : 0 < w)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pk : 0 < stride) (pd : 0 < d)
    (window : w ≤ 2 * b ^ 2 * x ^ 12 / a) (pos : 0 ≤ ε) (na : 0 ≤ η)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24))
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts)
    {V : ℕ → Set ℝ} (keep : ∀ i ∈ I, V i ⊆ Msh.paddedStarts pad w i (i + g)) :
    let low := phaseSource P β (4 * a / x ^ 12)
    (∑ i ∈ I, ∫⁻ z in V i, meanTurn (physicalTurns (f true).flow (f false).flow
      low (Msh.labelsAt i) (Msh.labelsAt (i + g))) (offsetPairs w) z) ≤
      ENNReal.ofReal (b ^ 2 * lowPrice a S ε η x d * x ^ 24) := by
  intro low
  have hl := zero_le_one.trans hL
  have drift := Msh.ordinary_drift ready scale opt band hl clock small cover hy pw sub
  let A := fun i => Msh.paddedStarts pad w i (i + g)
  let X := fun i => windowPoints w (A i)
  have wa (i) (_ : i ∈ I) : volume (A i) ≤ ENNReal.ofReal (η * x ^ 24) := by
    apply le_trans _ (Msh.fixed.2.2 (Msh.labelsAt i))
    exact measure_mono fun _ hz => hz.1.1.1
  have points (i) (_ : i ∈ I) : volume (X i) ≤ ENNReal.ofReal (x ^ 30) := by
    have on : X i ⊆ Icc 0 L := by
      rintro _ ⟨z,hz,t,ht,rfl⟩
      exact ⟨add_nonneg hz.1.1.1.1.1 ht.1, (add_le_add le_rfl ht.2).trans hz.1.1.2.2.2.2⟩
    apply (measure_mono on).trans
    have sideLen : L = x ^ 30 := by rw [scale]; exact (root_laws hL).1
    rw [Real.volume_Icc,sub_zero,sideLen]
  have inc : I ⊆ Finset.range Msh.nodes.m :=
    fun _ hi => (Finset.mem_filter.mp (Finset.mem_filter.mp (sub hi)).1).1
  have cnt : (I.card : ℝ) ≤ Msh.nodes.m :=
    Nat.cast_le.mpr ((Finset.card_le_card inc).trans_eq (Finset.card_range _))
  have count := cnt.trans (Msh.fine_count px pk pd)
  apply le_trans _ (drift.trans (low_scale pa ps pos na px pp tilt window count wa points flux))
  exact Finset.sum_le_sum fun i hi => lintegral_mono_set (keep i hi)

/-- Cubic mean-turn bound for every selection of ordinary blocks, on
surviving and returning windows together. The low and high estimates use
the same observation times, path labels and offsets. -/
theorem ordinary_phase {r₀ H ε q' D' u' e' : ℝ} {positive : Bool}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (scale : x = rootScale L) (opt : a = optimizer r₀)
    (band : PhaseBand P r₀ H ε β) (hL : 1 ≤ L)
    (clock : ClockBoard P δ p x a r₀ q' D' u' e' positive)
    (small : 4 * p ≤ 1 / x ^ 2) (cover : u - l + 4 * p * L ≤ H * x ^ 24)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (pw : 0 < w)
    (hx : 1 ≤ x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g)
    (wide : d * a ≤ x) (large : 2 * (d * a) + 6 ≤ b ^ 3 * x)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1) (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (half : 1 / (d : ℝ) ≤ 1 / 2) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (ne : 0 ≤ ζ) (flux : 24 * g * (∫⁻ t, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t) ≤ ENNReal.ofReal (ζ * x ^ 24))
    (base : Msh.blockHistory ≤ ENNReal.ofReal (2 * ζ * x ^ 36))
    (pos : 0 ≤ ε) (na : 0 ≤ η)
    (cheap : 16 * (a + 1) * ζ ≤ b ^ 3)
    (low : lowPrice a S ε η x d ≤ b)
    (flux' : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24))
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) :
    (∑ i ∈ I, Msh.ordinaryVariation pad w i (binarySource P β (4 * a / x ^ 12))) ≤
      ENNReal.ofReal ((2 + 180 * S) * b ^ 3 * x ^ 24) := by
  have hl := zero_le_one.trans hL
  have px := zero_lt_one.trans_le hx
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have data : |β| = p ∧ PhaseAngles P δ (4 * a / x ^ 12) β := by
    subst x a
    have facts := band clock small
    exact ⟨facts.1,facts.2.1⟩
  have high := Msh.ordinary_estimate ready hl clock.cut.2 data.1 data.2 hy board test step pw
    hx pa ps pp tilt pk pd pg wide large len sb fine half window ne flux base sub
  have drift := Msh.padded_low ready scale opt band hL clock small cover hy pw px pa ps pp
    tilt pk pd window pos na flux' sub (V := fun i => Msh.endOff pad w i (i + g))
    (fun _ _ => sdiff_subset)
  apply high.trans
  apply (add_le_add le_rfl drift).trans
  rw [← ENNReal.ofReal_add (by positivity) (by unfold lowPrice; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [cheap,mul_le_mul_of_nonneg_left low (sq_nonneg b)]) (by positivity)

end BandMesh

/-- The coefficient and clock tests of ordinary_phase are compatible with
the physical cover. Choose the derivative tolerance before the fine mesh.
After fixing d and g, enlarge the stride, then the board. -/
theorem CoverGrid.ordinary_ready {a S B b ε ζ err radius : ℝ} {d : ℕ}
    (pa : 0 < a) (ps : 0 < S) (nw : 0 ≤ B) (pb : 0 < b)
    (deriv : 20 * √(2 * a) * ε / a ≤ b / 4) (pz : 0 < ζ) (pe : 0 < err)
    (pd : 0 < d) (fine : 1 ≤ d * a) (pr : 1 ≤ radius) (g : ℕ) :
    ∃ k : ℕ, ∀ᶠ stride : ℕ in atTop, ∀ᶠ x : ℝ in atTop, ∃ W pad : ℝ,
      let m := stride * d
      let η := 10 * (S + 1) / m
      d * a ≤ x ∧ 2 * (d * a) + 6 ≤ b ^ 3 * x ∧ lowPrice a S ε η x d ≤ b ∧
      25600 * √(2 * a) * S ≤ b * x ^ 6 ∧ η ≤ b ∧
      ∀ {n : ℕ} {L δ p τ : ℝ} (P : Packing (Fin n) L L),
      L = x ^ 30 → 0 < δ → δ ≤ slopeCutoffAngle → 0 < p →
      p * x ^ 6 ≤ 2 * √(2 * a) → τ ∈ Ioc 0 (1 / (m * a)) →
      P.waste ≤ B * x ^ 18 →
      Ready P δ x p a S η τ radius err W pad d k ∧
      24 * g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (ζ * x ^ 24) ∧
      (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24) := by
  obtain ⟨k,grid⟩ := grid_ready pa ps nw pe pd fine pr
  obtain ⟨V,pv,flux⟩ := total_flux
  let C := 1536 * a
  let E := C * (4 * a * S * d) * (10 * (S + 1))
  have grow : Tendsto (fun k : ℕ => ((k * d : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k pd) tendsto_id)
  refine ⟨k,?_⟩
  filter_upwards [grid,eventually_gt_atTop 0,grow.eventually (eventually_ge_atTop (E / (b / 4))),
    grow.eventually (eventually_ge_atTop (10 * (S + 1) / b))] with stride ready pk size narrow
  filter_upwards [ready,eventually_ge_atTop (d * a),
    eventually_ge_atTop ((2 * (d * a) + 6) / b ^ 3),eventually_ge_atTop (C / (b / 4)),
    eventually_ge_atTop (C * (512 * a ^ 2 * S * d) / (b / 4)),eventually_ge_atTop (V * B),
    eventually_ge_atTop (24 * g * (V * B) / ζ),eventually_ge_atTop (25600 * √(2 * a) * S / b)]
    with x cover wide large small close bound tiny extra
  have hx := fine.trans wide
  have px := zero_lt_one.trans_le hx
  have shrink {c e y : ℝ} (he : 0 < e) (hy : 0 < y) (h : c / e ≤ y) : c / y ≤ e :=
    (div_le_iff₀ hy).mpr (((div_le_iff₀ he).mp h).trans_eq (mul_comm ..))
  obtain ⟨W,pad,use⟩ := cover
  refine ⟨W,pad,?_⟩
  intro m η
  refine ⟨wide,((div_le_iff₀ (by positivity)).mp large).trans_eq (mul_comm ..),?_,?_⟩
  · have part := shrink (by positivity : 0 < b / 4) (by unfold m; positivity : 0 < (m : ℝ)) size
    have one := shrink (by positivity) (by positivity : 0 < x ^ 12)
      (small.trans (le_self_pow₀ hx (by decide)))
    have two := shrink (by positivity) (by positivity : 0 < x ^ 6)
      (close.trans (le_self_pow₀ hx (by decide)))
    change _ + C * _ ≤ _
    rw [mul_add,mul_add,← mul_div_assoc,← mul_div_assoc,mul_one]
    have edge : C * (4 * a * S * d * η) ≤ b / 4 := by
      apply le_trans _ part
      unfold E η
      exact le_of_eq (by ring)
    linarith only [deriv,one,two,edge]
  refine ⟨((div_le_iff₀ pb).mp (extra.trans (le_self_pow₀ hx (by decide)))).trans_eq
    (mul_comm ..),shrink pb (by unfold m; positivity) narrow,?_⟩
  intro n L δ p τ P side cut hs pp tilt time mass
  refine ⟨use P side cut hs pp tilt time mass,?_⟩
  have value := (flux P (by rw [side]; positivity) cut
    (by unfold slopeCutoffAngle at hs; linarith [pi_pos]) .vertical).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left mass pv.le))
  have high := (div_le_iff₀ pz).mp (tiny.trans (le_self_pow₀ hx (by decide : 6 ≠ 0)))
  constructor
  · apply (mul_le_mul_right value _).trans
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat (n := 24),
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_le_mul_of_nonneg_right high (pow_nonneg px.le 18)]
  apply value.trans
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right (bound.trans (le_self_pow₀ hx (by decide : 6 ≠ 0)))
    (pow_nonneg px.le 18)]

end SquarePacking.WastedSpace.SharpWaste.Gap
