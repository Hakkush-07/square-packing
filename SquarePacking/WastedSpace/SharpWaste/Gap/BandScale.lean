module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LowBand
public import SquarePacking.WastedSpace.SharpWaste.Gap.WasteLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalizing the directional costs by the waste scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {x p q σ S η ζ e w H W M V D θ : ℝ}

def highFactor (S D : ℝ) := (355 + 56 * S) * D

def labelFactor (D H V M : ℝ) := 4 * D ^ 2 * (2 * (H + 10 + V * M) + 1)

theorem mesh_scaled (hx : 1 ≤ x) (pt : 0 < θ) (st : θ ≤ 1) (big : 1 / θ ≤ x)
    (ns : 0 ≤ S) (nh : η ∈ Icc 0 θ) (ne : e ∈ Icc 0 θ) (nz : ζ ∈ Icc 0 θ)
    (pw : 0 < w) (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p)
    (height : p * x ^ 6 ≤ D) :
    fieldLoss x p q w S η e ζ ≤
      ENNReal.ofReal w * ENNReal.ofReal (highFactor S D * θ * x ^ 18) := by
  have px := zero_lt_one.trans_le hx
  have fine : 1 / x ^ 5 ≤ θ := (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀' pt).mp (big.trans (le_self_pow₀ hx (by decide : 5 ≠ 0))))
  have mesh : meshLoss x S η e ζ ≤ (355 + 56 * S) * θ := by
    have last : (4 * S + η) / x ^ 5 ≤ (4 * S + 1) * θ := by
      rw [div_eq_mul_one_div]
      gcongr
      exact nh.2.trans st
    unfold meshLoss
    linarith only [last,nh.2,mul_le_mul_of_nonneg_left ne.2
      (show 0 ≤ 8 + 4 * S by positivity),mul_le_mul_of_nonneg_right nz.2
      (show 0 ≤ S + 1 by positivity)]
  apply (field_loss_bound px pw sep ns nh.1 ⟨ne.1,ne.2.trans st⟩ nz.1).trans
  rw [← ENNReal.ofReal_mul pw.le]
  apply ENNReal.ofReal_le_ofReal
  let c := p - 2 * (q * (1 / x ^ 6))
  have pc : 0 < c := sub_pos.mpr sep
  have bound : c * x ^ 6 ≤ D :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans height
  rw [show (p - 2 * (q * (1 / x ^ 6))) * w * x ^ 24 = c * x ^ 6 * (w * x ^ 18) by
    unfold c; ring]
  apply (mul_le_mul mesh (mul_le_mul_of_nonneg_right bound
    (by positivity : 0 ≤ w * x ^ 18)) (by positivity) (by positivity)).trans_eq
  unfold highFactor
  ring

theorem labels_scaled (hx : 1 ≤ x) (pt : 0 < θ) (big : 1 / θ ≤ x)
    (ns : σ ∈ Icc 0 θ) (nh : 0 ≤ H) (nv : 0 ≤ V) (nm : 0 ≤ M)
    (pp : 0 ≤ p) (height : p * x ^ 6 ≤ D)
    (nw : 0 ≤ W) (waste : W ≤ M * x ^ 18) :
    bandCost x p σ (H * x ^ 24) (V * W) ≤ ENNReal.ofReal (labelFactor D H V M * θ * x ^ 18) := by
  have px := zero_lt_one.trans_le hx
  have size : x ^ 24 ≤ θ * x ^ 30 := by
    have rate := (div_le_iff₀' pt).mp (big.trans (le_self_pow₀ hx (by decide : 6 ≠ 0)))
    linarith only [mul_le_mul_of_nonneg_right rate (pow_nonneg px.le 24)]
  have width : 2 * (H * x ^ 24 + 3 * x ^ 2 + 7 + V * W) ≤
      2 * (H + 10 + V * M) * (θ * x ^ 30) := by
    have lim : W ≤ M * x ^ 24 :=
      waste.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 18 ≤ 24)) nm)
    apply le_trans _ (mul_le_mul_of_nonneg_left size
      (show 0 ≤ 2 * (H + 10 + V * M) by positivity))
    linarith only [mul_le_mul_of_nonneg_left lim nv,one_le_pow₀ (n := 24) hx,
      pow_le_pow_right₀ hx (by decide : 2 ≤ 24)]
  have sn := ns.1
  have sd : σ / 5 ≤ θ := by linarith only [ns.2,pt]
  have sq := pow_le_pow_left₀ (mul_nonneg pp (pow_nonneg px.le 6)) height 2
  unfold bandCost
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity)
    (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  trans 2 / x ^ 12 * (2 * D ^ 2 * (2 * (H + 10 + V * M) * (θ * x ^ 30)) +
    θ * (2 * D ^ 2) * x ^ 30)
  · gcongr
  unfold labelFactor
  exact le_of_eq (by field_simp; ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
