module

public import SquarePacking.WastedSpace.Transition.SafeBoard
import Mathlib.Tactic.Linarith

/-! # Paying for the two wrapped fractions outside the reserved slits -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter SharpWaste.Spans
open scoped Topology

/-- At every bounded critical shift, both r and k r³ vanish uniformly. -/
theorem shift_regime (M : ℝ) {η : ℝ} (hp : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r * (k : ℝ) ^ (2 / 5 : ℝ) ≤ M →
      r ≤ η ∧ (k : ℝ) * r ^ 3 ≤ η := by
  have grow (p : ℝ) (h : 0 < p) :=
    (tendsto_rpow_atTop h).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,
    (grow (2/5) (by norm_num)).eventually (eventually_ge_atTop (M / η)),
    (grow (1/5) (by norm_num)).eventually (eventually_ge_atTop (M ^ 3 / η))]
    with k hk first third
  intro r hr size
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  · exact le_of_mul_le_mul_right (size.trans ((div_le_iff₀' hp).mp first)) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k : ℝ) ^ (1/5 : ℝ))
  have bound := (pow_le_pow_left₀ (by positivity) size 3).trans ((div_le_iff₀' hp).mp third)
  rw [mul_pow,← Real.rpow_mul_natCast pk.le,
    show (2/5 : ℝ) * ↑(3 : ℕ) = 1 + 1/5 by norm_num, Real.rpow_add pk,Real.rpow_one] at bound
  rw [mul_comm (k : ℝ), mul_assoc]
  exact bound

/-- The angular estimate alone does not require a bounded scaled
shift. A small absolute shift suffices when the waste is controlled. -/
theorem small_selection {M σ : ℝ} (hm : 1 ≤ M) (ps : 0 < σ) :
    ∃ a > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r ≤ a →
    ∀ P : Packing (Fin n) (k + r) (k + r), P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ) →
    Paid P σ := by
  obtain ⟨q,a₀,v,pq,pa,pv,run⟩ := angular_board (show 1 ≤ 3 * M by linarith) ps
  obtain ⟨X,large⟩ := eventually_atTop.1 run
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have pos : 0 < min (1 / 4) (min a₀ (σ * v)) := by positivity
  refine ⟨_,pos,?_⟩
  filter_upwards [eventually_ge_atTop 1,safe_slits hm pq,
    grow.eventually (eventually_ge_atTop X)] with k hk safe big
  intro n r h small' P low
  unfold Paid
  intro E
  simp only [le_min_iff] at small'
  obtain ⟨hu,ha,narrow⟩ := small'
  have nk : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have kp := zero_lt_one.trans_le nk
  have ep : 0 < E := by unfold E; positivity
  have pick := large (rootScale (k + r)) (le_trans big
    (Real.rpow_le_rpow kp.le (le_add_of_nonneg_right h) (by norm_num : (0 : ℝ) ≤ 1 / 30)))
    (k := k) (a := r) (n := n)
  let x := rootScale (k + r)
  have hl := nk.trans (le_add_of_nonneg_right h)
  obtain ⟨eq,energy,_⟩ := root_laws hl
  have check : ∀ Q : Packing (Fin n) (x ^ 30) (x ^ 30), Q.waste ≤ 3 * M * x ^ 18 →
      ∀ S : Set Point, SafeBoard Q r x q S → AngularCost Q r x σ v S :=
    pick h ha eq.symm
  have board : x ^ 30 = (k : ℝ) + r := eq.symm
  rw [board] at check
  have le : E ≤ x ^ 18 := (Real.rpow_le_rpow kp.le (le_add_of_nonneg_right h)
    (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans_eq energy
  have w := low.trans (mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ 3 * M))
  obtain ⟨B,T,U,V,one,two,F,δ,bill⟩ := check P w _ (safe h hu P low)
  refine ⟨B,T,U,V,one,two,F.toPayments (δ := δ) narrow ?_⟩
  have amount := (F.bounds (zero_le_one.trans hl) δ).1
  have pay := bill.trans (add_le_add_left (div_le_div_of_nonneg_left amount ep le) σ)
  simpa only [add_mul,div_mul_cancel₀ _ ep.ne'] using mul_le_mul_of_nonneg_right pay ep.le

/-- The contact width can be fixed before the shift is chosen. This
also covers packings with as many tiles as the grid or slightly fewer. -/
theorem bounded_selection {M σ : ℝ} (hm : 1 ≤ M) (ps : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r * (k : ℝ) ^ (2 / 5 : ℝ) ≤ M →
    ∀ P : Packing (Fin n) (k + r) (k + r), P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ) →
    Paid P σ := by
  obtain ⟨a,pa,pay⟩ := small_selection hm ps
  filter_upwards [shift_regime M pa,pay] with k small fit
  intro n r h size P low
  exact fit h (small r h size).1 P low

/-- The two contact families are selected on the same packing. Their
minimum width stays fixed while the shift tends to zero. -/
theorem geometric_selection {r : ℕ → ℝ} {c : ℝ} (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 c)) :
    Selection r := by
  intro σ ps _
  let M := max 1 c + 1
  have hm : 1 ≤ M := by unfold M; linarith only [le_max_left (1 : ℝ) c]
  have cm : c < M := by unfold M; linarith only [le_max_right (1 : ℝ) c]
  filter_upwards [hr, eventually_ge_atTop 1,scale.eventually_le_const cm,
    (shift_zero scale).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    bounded_selection hm ps] with k h hk size hu pay
  intro n extra P
  exact pay h size P (competitive hk h hu (scaled_le hk size) extra P)

end SquarePacking.WastedSpace.Transition
