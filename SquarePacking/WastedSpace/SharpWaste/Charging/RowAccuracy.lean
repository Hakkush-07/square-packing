module

public import SquarePacking.WastedSpace.SharpWaste.Charging.RowTotals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit smallness at the clipping floor

B is the error per run, H the integral of the section phase error,
and L a bound on weight increments over three units.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

def rowLoss (B L H D s : ℝ) :=
  L * (4 * B) + 2 * (L * (H + 12 * B + D * |s|) +
    2 * B * (8 * B + 2 * D * |s|) + (D * L + 12 * B) * |s|)

def endpointError (B L δ : ℝ) := (L + 15 * δ) * (2 * B)

def affordable (B L H D s δ ρ κ c : ℝ) :=
  4 * rowLoss B L H D s + 2 * endpointError B L δ ≤ κ * (ρ * c / 4)

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {A : Finset ι} {a b t B ρ h p D M L η δ : ℝ} {i j k : ℤ}
    {f g : ℤ → ι} {w : ℝ → ℝ}

namespace PairRows

variable (P : PairRows tile d a D t B ρ h p i j f g)
    {τ κ : ℝ} (C : Accuracy τ ρ η κ) (tiny : 2 * B ≤ η / 64)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Padded w D M L)
include P C tiny hd W

theorem loss {u v s H : ℝ} (left : u ≤ a + 1) (right : a + D - 1 ≤ v)
    (slow : (v - u) * |s| ≤ 1 / 8) {c : ℂ} (unit : ‖c‖ = 1)
    (fit : (∫ x in Icc u v, sectionError (phaseSection tile d (t + 1 / 2)) c s x) ≤ H) :
    (P.data C tiny hd W).loss (M * s) ≤ rowLoss B L H D s := by
  have nb := P.nonneg
  have sm : 2 * B ≤ 1 / 640 := by linarith [C.bounds.1, C.narrow, C.small]
  obtain ⟨z, cost⟩ := P.lift hd sm left right slow unit fit
  let R := P.data C tiny hd W
  have off (k) (hk : k ∈ R.indices) :
      let T := R.tiles k
      |T.base.center.1 - T.left.center.1 - (1 - p)| ≤ 2 * B ∧
        |T.right.center.1 - T.base.center.1 - p| ≤ 2 * B := by
    simp only [R, data, triple, transverse_center]
    exact ⟨(P.offsets hk).1.offset,(P.offsets hk).2.offset⟩
  have weights : |M - R.massOfWeights| ≤ D * L + 12 * B := by
    apply (P.lower.mass hd W (by linarith)).trans
    linarith only [mul_le_mul_of_nonneg_right P.band.count W.nonneg]
  have ⟨a1,a2⟩ := P.deviation C tiny hd W sm s
  apply ((P.neighbors C tiny hd W).loss_bound (by ring) off z s M).trans
  exact add_le_add (mul_le_mul_of_nonneg_left a1 W.nonneg)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left cost W.nonneg) (mul_le_mul_of_nonneg_left a2 (by positivity)))
      (mul_le_mul_of_nonneg_right weights (abs_nonneg _))) (by norm_num))

end PairRows

/-- A sufficient condition scaled to a common budget β.  Here H ≤ e D β,
D L ≤ K and B, D |s| ≤ R β.  No division by β is needed. -/
theorem affordable_of_bounds {B L H D s δ ρ κ ξ β R e K : ℝ}
    (nb : 0 ≤ B) (nl : 0 ≤ L) (nd : 1 ≤ D) (nbeta : 0 ≤ β) (nr : 0 ≤ R) (np : 0 ≤ δ)
    (ne : 0 ≤ e) (nk : 0 ≤ K) (err : B ≤ R * β)
    (slope : D * |s| ≤ R * β) (phase : H ≤ e * D * β) (wt : D * L ≤ K)
    (target : 300 * (L * R + K * e + R ^ 2 * β + δ * R) ≤ κ * (ρ * ξ / 4)) :
    affordable B L H D s δ ρ κ (ξ * β) := by
  have sl := (le_mul_of_one_le_left (abs_nonneg s) nd).trans slope
  have dl := mul_le_mul_of_nonneg_right slope nl
  have le := mul_le_mul_of_nonneg_right err nl
  have cost : L * H ≤ K * e * β := by
    linarith only [mul_le_mul_of_nonneg_left phase nl,
      mul_le_mul_of_nonneg_right wt (mul_nonneg ne nbeta)]
  have a := mul_le_mul err err nb (by positivity)
  have b := mul_le_mul err slope (mul_nonneg (by linarith) (abs_nonneg s)) (by positivity)
  have c := mul_le_mul err sl (abs_nonneg s) (by positivity)
  unfold affordable rowLoss endpointError
  linarith only [mul_le_mul_of_nonneg_right target nbeta, dl, le, cost, a, b, c,
    mul_le_mul_of_nonneg_left err np, show 0 ≤ L * R * β by positivity,
    show 0 ≤ K * e * β by positivity, show 0 ≤ R ^ 2 * β ^ 2 by positivity,
    show 0 ≤ δ * R * β by positivity]

end SquarePacking.WastedSpace.SharpWaste.Charging
