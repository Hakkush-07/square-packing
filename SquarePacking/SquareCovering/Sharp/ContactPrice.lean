module

public import SquarePacking.SquareCovering.Sharp.OwnerDerivative
public import SquarePacking.SquareCovering.Sharp.WindowProfile
public import SquarePacking.WastedSpace.SharpWaste.Charging.Shares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth variation bound with a loss proportional to the split threshold -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ e M x y : ℝ}
    {d : TransportDirection} {p : Point} {i j : BoardIndex n} {α : Type*}
    {W : Windows α} {G : Family (complete t L) η}

/-- The contact lines have the same integrated mass in either coordinate
frame. Their error is controlled by the local excess of the finite board. -/
def smoothBill (G : Family (complete t L) η) (δ b : ℝ) (d : TransportDirection) (p : Point) :=
  G.density δ d p + b * density t L 200 (d.physical p)

theorem bill_nonneg (G : Family (complete t L) η) (δ : ℝ) {b : ℝ} (nb : 0 ≤ b)
    (d : TransportDirection) (p : Point) : 0 ≤ smoothBill G δ b d p :=
  add_nonneg (integral_nonneg (G.lines_nn δ d p)) (mul_nonneg nb ENNReal.toReal_nonneg)

theorem bill_integral (c : Covers t (rect L L)) (hl : 0 ≤ L) (G : Family (complete t L) η)
    (δ b : ℝ) (d : TransportDirection) :
    Integrable (smoothBill G δ b d) ∧ (∫ p, smoothBill G δ b d p) =
      (∫ p, G.density δ d p) + b * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) := by
  have ig := (G.mass δ d).1
  have id : Integrable (fun p => density t L 200 (d.physical p)) :=
    (physical_volume d).integrable_comp_of_integrable (density_integral c hl 200).1
  refine ⟨ig.add (id.const_mul b), ?_⟩
  unfold smoothBill
  rw [integral_add ig (id.const_mul b), integral_const_mul, integral_physical,
    (density_integral c hl 200).2]

theorem smooth_overlap :
    ∃ B > (0 : ℝ), ∀ {α : Type*} {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ : ℝ}
      {W : Windows α} {G : Family (complete t L) η}, Covers t (rect L L) →
      0 ≤ L → n = number ⊤ L → Accuracy τ ρ η κ → 0 < δ → δ ≤ ρ →
      LongContacts W G ρ → ∀ {d p}, Active W (complete t L) d p ρ η → Quiet t L d p η →
      ∀ v : ℝ, |v| ≤ 2 * δ → |fderiv ℝ (component t L δ d) p (v, 1)| ≤
        smoothBill G δ (B * ρ) d p := by
  obtain ⟨K,hk,ctl⟩ := mass_control
  obtain ⟨M,hm,bd⟩ := rate_bound
  obtain ⟨J,hj,grad⟩ := component_gradient
  let B := M * ((localCount 1).toReal * 4 + 2) * (9 * K) + 2 * J
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro α n t L δ η ρ κ τ W G c hl opt A hp small full d p site q v hv
  have hs : δ ≤ Real.pi / 8 := by linarith [A.narrow,A.small,Real.two_le_pi]
  let r := density t L 200 (d.physical p)
  have nr : 0 ≤ r := ENNReal.toReal_nonneg
  have live (x) (hx : x ∈ side p.1) (i) (hi : meetLine t L d p x i)
      (j) (hj : meetLine t L d p x j) :
      |signedCap δ (complete t L j) - signedCap δ (complete t L i)| ≤ 9 * K * r := by
    obtain ⟨a,ha,ma⟩ := hi.near hx
    obtain ⟨b,hb,mb⟩ := hj.near hx
    have h := (ctl hl c).compare (disk_mono _ (by norm_num : (1 : ℝ) ≤ 4) hb)
      (disk_mono _ (by norm_num) ha) (a := (complete t L j).angle) (b := (complete t L i).angle)
      ⟨j,mb,rfl⟩ ⟨i,ma,rfl⟩
    apply (cap_components_le hp hs _ _).1.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (density_mono t L (by norm_num : (12:ℝ) ≤ 200) _) hk.le))
      (by norm_num)
  have normal := normal_charge c hl opt A hp hm.le bd site q full
    (by positivity : 0 ≤ 9 * K * r) live
  have dr : |fderiv ℝ (component t L δ d) p (v, 0)| ≤ J * r * (2 * ρ) := by
    rw [← Real.norm_eq_abs]
    apply (ContinuousLinearMap.le_opNorm ..).trans
    rw [Prod.norm_mk, norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul (grad c hl hp hs d p) (by linarith) (abs_nonneg _) (by positivity)
  rw [show (v, (1 : ℝ)) = ((v, 0) : Point) + (0, 1) by simp, map_add]
  apply ((abs_add_le ..).trans (add_le_add dr normal)).trans
  change _ ≤ G.density δ d p + B * ρ * r
  unfold B
  linarith only [mul_le_mul_of_nonneg_right (show η ≤ ρ by linarith [A.bounds.1,A.trim])
    (show 0 ≤ M * (9 * K * r) by positivity)]

abbrev CoverTube (t : Fin n → UnitSquare) (L δ : ℝ) :=
  Tube t δ (speed t L δ) (component t L δ)

theorem summed_bill [Fintype α] (c : Covers t (rect L L)) (hl : 0 ≤ L)
    {Q : α → CoverTube t L δ} (dis : Parallel Q)
    (G : Family (complete t L) η) {b : ℝ} (nb : 0 ≤ b) :
    (∑ i, ENNReal.ofReal (∫ p, (Q i).share (smoothBill G δ b) p)) ≤
      ENNReal.ofReal (G.jumps δ + 2 * b * (diskArea 200).toReal * (n - L ^ 2 : ℝ)) := by
  have price := bill_integral c hl G δ b
  have pos (i) (p) : 0 ≤ (Q i).share (smoothBill G δ b) p :=
    indicator_nonneg (fun _ _ => bill_nonneg G _ nb _ _) _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (pos i))]
  apply ENNReal.ofReal_le_ofReal
  apply (dis.shares (bill_nonneg G δ nb) (fun d => (price d).1)).trans_eq
  rw [(price _).2, (price _).2, ← G.two_directions]
  ring

end SquarePacking.SquareCovering.Sharp
