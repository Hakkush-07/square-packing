module

public import SquarePacking.SquareCovering.Sharp.CoverEndpoint
public import SquarePacking.SquareCovering.Sharp.TraceSample
public import SquarePacking.SquareCovering.Sharp.ReversedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both priced rows and the signed loss of their interface -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

namespace CoverPair

variable {n : ℕ} {tiles : Fin n → UnitSquare} {L δ η ρ κ τ A R a D t B h p M : ℝ}
    {i j : ℤ} {f g : ℤ → BoardIndex n} {d : TransportDirection} {w U : ℝ → ℝ}
    (P : PairRows (complete tiles L) d a D t B ρ h p i j f g)
    (price : BoardPrice tiles L d (a + 2) (a + D - 2) t ρ A U) (paid : rowError A ρ ≤ 2 * B)
    (small : 2 * B ≤ 1 / 640)

include P price paid small in
theorem lower :
    PricedRow tiles L d f (Finset.Icc i j) (fun k => h + k - a) a D (t - 1 / 2) (2 * B)
      (a + 2) (a + D - 2) t ρ A U := by
  refine ⟨P.lower,price,?_,?_,paid⟩
  · intro k hk
    have x := P.band.bounds hk
    constructor <;> linarith [x.1,x.2,abs_le.mp (P.low _ hk).1]
  intro k hk
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (P.low _ hk).2])

include P price paid small in
theorem upper :
    PricedRow tiles L d g (Finset.Icc i j) (fun k => h + k - a) a D (t + 1 / 2) (2 * B)
      (a + 2) (a + D - 2) t ρ A U := by
  have good (k) (hk : k ∈ Finset.Icc i j) := P.high k (Finset.Icc_subset_Icc (by omega) le_rfl hk)
  refine ⟨P.upper,price,?_,?_,paid⟩
  · intro k hk
    have x := P.band.bounds hk
    constructor <;> linarith [x.1,x.2,abs_le.mp (good _ hk).1,P.spacing.1,P.spacing.2,P.pos]
  intro k hk
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (good _ hk).2])

variable (cover : Covers tiles (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)

include P cover hl small in
theorem ordered (quiet : ∀ x ∈ Icc a (a + D), Quiet tiles L d (x, t) η) :
    Ordered (complete tiles L) d f i j η := by
  refine ⟨completed_cover cover hl, ?_⟩
  intro k hk m x v valid
  have y := P.band.bounds hk
  have inwin : transverse (complete tiles L) d 1 (f k) ∈ Icc a (a + D) :=
    ⟨by linarith [y.1,abs_le.mp (P.low _ hk).1], by linarith [y.2,abs_le.mp (P.low _ hk).1]⟩
  apply Quiet.isolated hl (quiet _ inwin) _ valid
  simp only [Contact.nearFace, Contact.low, LinearIsometryEquiv.symm_apply_apply,
    transverse_center,level_center]
  exact ⟨by norm_num,abs_le.mpr (by constructor <;> linarith [abs_le.mp (P.low _ hk).2])⟩

include P price paid small cover hl opt in
theorem lift {u v s H : ℝ}
    (left : u ≤ a + 1) (right : a + D - 1 ≤ v)
    (slow : (v - u) * |s| ≤ 1 / 8) {c : ℂ} (unit : ‖c‖ = 1)
    (fit : (∫ x in Icc u v, sectionError (tracePhase tiles L d (t + 1 / 2)) c s x) ≤ H) :
    ∃ z : ℝ, (∑ k ∈ Finset.Icc i j,
      |Interface.residual z s (d.sectionTile (complete tiles L (g k)))|) ≤
      H + 12 * B + D * |s| := by
  obtain ⟨z, cost⟩ := cover_lift (upper P price paid small) cover hl opt
    (P.samples left right small) slow unit
  refine ⟨z,cost.trans
    (le_trans (add_le_add fit (show _ ≤ 12 * B + D * |s| from ?_)) (by linarith))⟩
  simp only [Function.comp_apply, d.abs_sectionTile_angle]
  apply le_trans (b := ∑ k ∈ Finset.Icc i j, (6 * ((complete tiles L) (g k)).inclination + |s|))
  · apply Finset.sum_le_sum
    intro k _
    have nn := ((complete tiles L) (g k)).inclination_nonneg
    linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four
      (add_nonneg nn (div_nonneg (abs_nonneg s) (by norm_num : (0:ℝ) ≤ 4)))]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith only [P.upper.total, mul_le_mul_of_nonneg_right P.band.count (abs_nonneg s)]

variable (C : Accuracy τ ρ η κ) (tiny : 2 * B ≤ η / 64)
    (O : Ordered (complete tiles L) d f i j η) (W : Padded w D M R)

include P price paid cover hl opt C tiny O W in
theorem loss {u v s H : ℝ} (left : u ≤ a + 1) (right : a + D - 1 ≤ v)
    (slow : (v - u) * |s| ≤ 1 / 8) {c : ℂ} (unit : ‖c‖ = 1)
    (fit : (∫ x in Icc u v, sectionError (tracePhase tiles L d (t + 1 / 2)) c s x) ≤ H) :
    (data P C tiny O W).loss (M * s) ≤ rowLoss B R H D s := by
  have nb := P.nonneg
  have sm : 2 * B ≤ 1 / 640 := by linarith [C.bounds.1, C.narrow, C.small]
  obtain ⟨z, cost⟩ := lift P price paid sm cover hl opt left right slow unit fit
  let V := data P C tiny O W
  have off (k) (hk : k ∈ V.indices) :
      let T := V.tiles k
      |T.base.center.1 - T.left.center.1 - (1 - p)| ≤ 2 * B ∧
        |T.right.center.1 - T.base.center.1 - p| ≤ 2 * B := by
    simp only [V, data, triple, transverse_center]
    exact ⟨(P.offsets hk).1.offset,(P.offsets hk).2.offset⟩
  have weights : |M - V.massOfWeights| ≤ D * R + 12 * B := by
    apply ((lower P price paid sm).mass W (by linarith)).trans
    linarith only [mul_le_mul_of_nonneg_right P.band.count W.nonneg]
  have ⟨a1,a2⟩ := deviation P C tiny O W sm s
  apply ((neighbors P C tiny O W).loss_bound (by ring) off z s M).trans
  exact add_le_add (mul_le_mul_of_nonneg_left a1 W.nonneg)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left cost W.nonneg) (mul_le_mul_of_nonneg_left a2 (by positivity)))
      (mul_le_mul_of_nonneg_right weights (abs_nonneg _))) (by norm_num))

end CoverPair

end SquarePacking.SquareCovering.Sharp
