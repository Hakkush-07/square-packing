module

public import SquarePacking.SquareCovering.Sharp.FloorTests
public import SquarePacking.SquareCovering.Sharp.SelectedPayment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the two integrated floors -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

theorem small_power {c : ℝ} (pc : 0 < c) (k : ℕ) (hk : k ≠ 0) :
    ∀ᶠ x : ℝ in atTop, 1 / x ^ k < c :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)).eventually (gt_mem_nhds pc)

theorem small_product {c : ℝ} (pc : 0 < c) (a : ℝ) (k : ℕ) (hk : k ≠ 0) :
    ∀ᶠ x : ℝ in atTop, a * (1 / x ^ k) < c := by
  simp only [← mul_div_assoc,mul_one]
  exact (tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)).eventually (gt_mem_nhds pc)

def LongTest (K C A δ γ ρ η κ f x : ℝ) :=
  ∀ E ∈ Icc (0 : ℝ) (1 / x ^ 11), paymentTests K C A δ γ ρ η κ E 0 (x ^ 8) 0 0 (f * E)

def ShortTest (K C A δ γ ρ η κ g x N T α : ℝ) :=
  let e := 1 / x ^ 24
  let U := x ^ 8
  ∀ E ∈ Icc 0 (N * (e * U)), ∀ z ∈ Icc 0 (3 * U * ((T + α) * e)),
    ∀ h ∈ Icc (U / 2) (3 * U), ∀ q : ℝ, |q| ≤ T * e →
      paymentTests K C A δ γ ρ η κ E z h q ((2 + 12 * Real.pi) * α * e * (3 * U) ^ 2)
        (g * (e * U))

theorem window_tests {K C A γ ρ η κ N T f g : ℝ}
    (pk : 0 < K) (pc : 0 < C) (pa : 0 < A) (pg : 0 < γ) (sg : γ ≤ 1 / 10)
    (pr : 0 < ρ) (ph : 0 < η) (pu : 0 < κ) (pn : 0 < N) (pt : 0 < T)
    (pf : 0 < f) (pz : 0 < g) :
    ∃ y > (0 : ℝ), ∀ δ ∈ Ioc 0 y, ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ᶠ x : ℝ in atTop,
      LongTest K C A δ γ ρ η κ f x ∧ ShortTest K C A δ γ ρ η κ g x N T α := by
  let R := N + 3 * (T+1)
  have pR : 0 < R := by unfold R; positivity
  obtain ⟨u,lp,long⟩ := floor_tests pk pc pa pg sg pr ph pu one_pos pf
  obtain ⟨v,sp,small⟩ := floor_tests pk pc pa pg sg pr ph pu pR pz
  refine ⟨min u v,lt_min lp sp,?_⟩
  rintro δ ⟨pd,room⟩
  obtain ⟨b,pb,L⟩ := long δ ⟨pd,room.trans (min_le_left ..)⟩
  obtain ⟨a,aa,S⟩ := small δ ⟨pd,room.trans (min_le_right ..)⟩
  let P := 18 * (2+12*Real.pi)
  have pp : 0 < P := by unfold P; positivity
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos sp pp))] with α ha sa wa
  change 0 < α at ha
  have init : α * P ≤ v := (le_div_iff₀ pp).mp wa.le
  filter_upwards [eventually_ge_atTop 2,small_power pb 11 (by decide),
    small_power aa 16 (by decide), (tendsto_pow_atTop (by decide : 8 ≠ 0)).eventually
    (eventually_ge_atTop (20 / γ)), (tendsto_pow_atTop (by decide : 8 ≠ 0)).eventually
    (eventually_ge_atTop (1 / u)), (tendsto_pow_atTop (by decide : 8 ≠ 0)).eventually
    (eventually_ge_atTop (2 / v))] with x hx bl bs size lwide swide
  have px : 0 < x := by linarith
  have wide : 20 ≤ x ^ 8 * γ := (div_le_iff₀ pg).mp size
  constructor
  · intro E he
    have thin : x ^ 8 * E ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (he.2.trans (one_div_le_one_div_of_le
        (by positivity) (power_mono (by linarith) (by decide : 8 ≤ 11))))
    exact L ⟨he.1,he.2.trans bl.le⟩ ⟨he.1,by simp⟩ ⟨le_rfl,by simpa using he.1⟩
      (by linarith only [wide]) ((div_le_iff₀ lp).mp lwide) thin
      (by simpa using he.1) (mul_nonneg lp.le (mul_nonneg (by positivity) he.1))
  unfold ShortTest
  intro e U E hE z hz h wh q hq
  have pe : 0 < e := by unfold e; positivity
  have pw : 0 < U := by unfold U; positivity
  have eq : e * U = 1 / x ^ 16 := by unfold e U; field_simp
  have speed : 3*U*((T+α)*e) ≤ R*(e*U) := by
    rw [show 3*U*((T+α)*e) = 3*(T+α)*(e*U) by ring]
    gcongr
    unfold R; linarith
  have hh : 0 < h := lt_of_lt_of_le (by positivity) wh.1
  refine S ⟨by positivity,eq.trans_le bs.le⟩ ⟨hE.1,hE.2.trans ?_⟩
    ⟨hz.1,hz.2.trans speed⟩ ?_ ?_ ?_ ?_ ?_
  · exact mul_le_mul_of_nonneg_right (by unfold R; linarith) (by positivity)
  · change 20 ≤ U * γ at wide
    linarith only [wide,mul_le_mul_of_nonneg_left wh.1 pg.le]
  · have sz : 2 ≤ U * v := (div_le_iff₀ sp).mp swide
    linarith only [sz,mul_le_mul_of_nonneg_right wh.1 sp.le]
  · apply (mul_le_mul_of_nonneg_right wh.2 (by positivity : 0 ≤ e*U)).trans
    rw [eq,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have high : 3 ≤ x ^ 8 := by
      have bound := pow_le_pow_left₀ (by norm_num) hx 8
      norm_num at bound
      linarith
    rw [show x^16 = x^8*x^8 by ring,one_mul]
    exact mul_le_mul_of_nonneg_right high pw.le
  · apply le_trans _ speed
    exact mul_le_mul wh.2 (hq.trans (mul_le_mul_of_nonneg_right (by linarith) pe.le))
      (abs_nonneg q) (by positivity)
  · unfold P at init
    linarith only [mul_le_mul_of_nonneg_right init (show 0 ≤ e*U^2 by positivity),
      mul_le_mul_of_nonneg_right wh.1 (show 0 ≤ v*e*U by positivity)]

end SquarePacking.SquareCovering.Sharp
