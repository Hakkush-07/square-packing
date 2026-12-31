module

public import SquarePacking.SquareCovering.Sharp.RetainedGrid
public import SquarePacking.WastedSpace.SharpWaste.Spans.GoodLabel
public import SquarePacking.WastedSpace.SharpWaste.Spans.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Capping a straight covering column by half the low variation -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s a b l r C W u y σ : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    {x A : ℝ} {I : Finset ℤ} {Q : ↥I → WindowProfile}

variable {μ H Z B D X : ℝ}

namespace WindowProfile

def low (Q : WindowProfile) (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (a μ : ℝ) := eVariationOn (fun u => min (Q.clipped F a u) μ) univ

def price (Q : WindowProfile) (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (a μ : ℝ) := (Q.low F a μ).toReal / 2 + Q.floor / Q.M

theorem Fits.price_pos {P : WindowProfile} (fit : P.Fits F a b s r) :
    0 ≤ P.price F a μ :=
  add_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))
    (div_nonneg fit.nonneg fit.weight.pos.le)

theorem Fits.clipped_zero {P : WindowProfile} (fit : P.Fits F a b s r) (hp : 0 < δ)
    (hs : δ ≤ Real.pi / 8) (far : u ≤ -2 ∨ L + 2 ≤ u) : P.clipped F a u = 0 := by
  rw [clipped, exterior hp hs far, sub_zero, abs_zero, cut,
    max_eq_right (sub_nonpos.mpr (div_nonneg fit.nonneg fit.weight.pos.le))]

theorem Fits.cap {P : WindowProfile} (fit : P.Fits F a b s r) (hp : 0 < δ)
    (hs : δ ≤ Real.pi / 8) (fin : P.low F a μ ≠ ⊤) (small : P.price F a μ < μ) (u : ℝ) :
    P.uncut F a 0 u ≤ P.price F a μ := by
  let l := min u (-2)
  let v := max u (L + 2)
  have nu := fit.price_pos.trans small.le
  have zero (y : ℝ) (out : y ≤ -2 ∨ L + 2 ≤ y) : min (P.clipped F a y) μ = 0 := by
    rw [fit.clipped_zero hp hs out, min_eq_left nu]
  have k := Spans.peak_bound (f := fun y => min (P.clipped F a y) μ)
    (show u ∈ Icc l v from ⟨min_le_left .., le_max_left ..⟩)
    (zero l (.inl (min_le_right ..))) (zero v (.inr (le_max_right ..)))
  have w := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    ((k.trans (eVariationOn.mono _ (subset_univ _))).trans_eq
      (ENNReal.ofReal_toReal fin).symm)
  have low' : min (P.clipped F a u) μ ≤ (P.low F a μ).toReal / 2 := by
    linarith only [w]
  have lt := (le_add_of_nonneg_right
    (div_nonneg fit.nonneg fit.weight.pos.le) : (P.low F a μ).toReal / 2 ≤ _).trans_lt small
  have m := (min_le_iff.mp low').resolve_right (not_le.mpr lt)
  exact sub_le_iff_le_add.mp ((le_max_left _ _).trans m)

/-- The high part pays for a peak on either span with its actual endpoints. -/
theorem peak_on {P : WindowProfile} (hx : u ∈ Icc l r)
    (left : P.clipped F a l ≤ μ) (right : P.clipped F a r ≤ μ) :
    ENNReal.ofReal (2 * (P.uncut F a 0 u - (μ + P.floor / P.M))) ≤
      eVariationOn (fun v => cut μ (P.clipped F a v)) (Icc l r) := by
  have k := Spans.peak_bound (f := fun v => cut μ (P.clipped F a v)) hx
    (max_eq_right (sub_nonpos.mpr left)) (max_eq_right (sub_nonpos.mpr right))
  apply le_trans _ k
  apply ENNReal.ofReal_le_ofReal
  have h : P.uncut F a 0 u - P.floor / P.M ≤ P.clipped F a u := le_max_left ..
  linarith only [h, show P.clipped F a u - μ ≤ cut μ (P.clipped F a u) from le_max_left ..]

end WindowProfile

theorem capped_column (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -4) (stop : L + 5 ≤ r) (hl : 0 ≤ L)
    (cover : GridCover F r W Z I) (data : OnGrid F r W Q)
    (pw : 0 < W) (pa : 0 < A) (ph : 0 < H) (lt : A < μ)
    (nx : 0 ≤ X) (nz : 0 ≤ Z) (nb : 0 ≤ B) (nd : 0 ≤ D)
    {E : Set ℝ} (size : volume E ≤ ENNReal.ofReal X)
    (fin : ∀ i, (Q i).low F (edge W i) μ ≠ ⊤)
    (bill : ∑ i, W * (Q i).price F (edge W i) μ ≤ B)
    (approx : gridError F W Q (fun _ y => y) ≤ ENNReal.ofReal D)
    (room : X + Z + (B / A + D / H) < L) :
    ∃ y ∈ Icc 0 L, y ∉ E ∧
      (∫⁻ u in Icc (-2) (L + 2), ENNReal.ofReal (tiltNorm t L δ d (y, u) - A)) ≤
        ENNReal.ofReal H := by
  obtain ⟨Y, vol, hit⟩ := cover.enter (by linarith)
  have total : volume (E ∪ Y) ≤ ENNReal.ofReal (X + Z) := by
    rw [ENNReal.ofReal_add nx nz]
    exact (measure_union_le ..).trans (add_le_add size vol)
  obtain ⟨i, y, board, out, _, price, loss⟩ := good_label pw pa ph (add_nonneg nx nz)
    nb nd total (fun _ hy h => hit _ hy (fun k => h (.inr k)))
    (fun i => (data i).1.price_pos) bill approx room
  have fit := (data i).1
  have cap := fit.cap hp hs (fin i) (price.trans_lt lt)
  refine ⟨y, board, fun h => out (.inl h), ?_⟩
  apply le_trans _ loss
  apply le_trans _ (lintegral_mono_set (show Icc (-2) (L + 2) ⊆
    Icc (Q i).work.first (Q i).work.last from
    Icc_subset_Icc (by linarith [fit.first.2]) (by linarith [fit.last.1])))
  exact lintegral_mono fun u =>
    ENNReal.ofReal_le_ofReal ((sub_le_sub_left ((cap u).trans price) _).trans (le_abs_self _))

end SquarePacking.SquareCovering.Sharp
