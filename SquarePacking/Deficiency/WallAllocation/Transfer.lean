module

public import SquarePacking.Deficiency.WallAllocation.Caps
public import SquarePacking.Deficiency.WallProfiles
public import SquarePacking.Deficiency.LocalEstimates.Profiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the straight W17 error to the limiting cap

At a height with local profile convergence, a violation would persist
on a fixed interval. This forces a positive fraction of d times the
strip width in the straight error. The argument includes a zero cap. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging Filter
open scoped Topology

/-- Excess on any physical substrip is paid by its column's W17 loss. -/
theorem cap_loss {ι : Type} {tile : ι → UnitSquare} {δ ν μ y t d a R A z : ℝ}
    {Q : Tube tile δ} {T : Work} (dir : TransportDirection)
    (basic : Q.Basic) (pd : 0 < d) (fin : middleVariation Q T ν μ y t ≠ ∞)
    (price : cap Q T ν μ d y t ≤ A) (small : ν + d * A < μ)
    (inside : Icc a (a + R) ⊆ Icc y t) (span : Icc y t ⊆ Icc T.first T.last) :
    (∫⁻ x in Icc a (a + R), ENNReal.ofReal (|traceLine tile δ dir z x| - ν - d * A)) ≤
      pathLoss (magnitude tile δ dir) Q T (fun _ => z) := by
  have upper := add_le_add (le_refl ν) (mul_le_mul_of_nonneg_left price pd.le)
  unfold pathLoss
  refine le_trans ?_ (lintegral_mono_set (inside.trans span))
  apply setLIntegral_mono' measurableSet_Icc
  intro x hx
  have control := (bounded basic pd fin (upper.trans_lt small) (inside hx)).trans upper
  have signed : |traceLine tile δ dir z x| ≤ magnitude tile δ dir (z, x) :=
    Complex.abs_re_le_norm (capField tile δ (dir.physical (z, x)))
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (by linarith only [control, signed]) (le_abs_self _)

theorem cap_limit {f : ℕ → ℝ → ℝ} {a R d ν : ℕ → ℝ} {x u A : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (pr : ∀ᶠ n in atTop, 0 < R n)
    (pd : ∀ᶠ n in atTop, 0 < d n) (small : Tendsto (fun n => ν n / d n) atTop (𝓝 0))
    (approx : ∀ ε > (0 : ℝ), ∃ h > (0 : ℝ), ∀ᶠ n in atTop, ∀ y, |y - x| ≤ h →
      |f n (a n + R n * y) / d n - u| ≤ ε)
    (loss : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (∫⁻ t in Icc (a n) (a n + R n), ENNReal.ofReal (|f n t| - ν n - d n * A)) ≤
        ENNReal.ofReal (ε * d n * R n)) :
    |u| ≤ A := by
  by_contra! high
  let ε := (|u| - A) / 4
  have pe : 0 < ε := by unfold ε; linarith
  obtain ⟨h, ph, fit⟩ := approx ε pe
  let r := min h (min x (1 - x))
  have pos : 0 < r := lt_min ph (lt_min hx.1 (sub_pos.mpr hx.2))
  have rh : r ≤ h := min_le_left _ _
  have rx : r ≤ x := (min_le_right _ _).trans (min_le_left ..)
  have ry : r ≤ 1 - x := (min_le_right _ _).trans (min_le_right ..)
  obtain ⟨n, pn, dn, tiny, ok, cost⟩ :=
    (pr.and (pd.and ((small.eventually (gt_mem_nhds pe)).and
      (fit.and (loss (ε * r) (by positivity)))))).exists
  have cut := (div_lt_iff₀ dn).mp tiny
  let J := Icc (a n + R n * (x - r)) (a n + R n * (x + r))
  have contained : J ⊆ Icc (a n) (a n + R n) := by
    apply Icc_subset_Icc
    · exact le_add_of_nonneg_right (mul_nonneg pn.le (sub_nonneg.mpr rx))
    · exact add_le_add le_rfl (mul_le_of_le_one_right pn.le (by linarith only [ry]))
  have hit (t) (ht : t ∈ J) : ε * d n ≤ |f n t| - ν n - d n * A := by
    let y := (t - a n) / R n
    have eq : a n + R n * y = t := by
      unfold y
      rw [mul_div_cancel₀ _ pn.ne']
      ring
    have near : |y - x| ≤ r := by
      rw [abs_le]
      have l : x - r ≤ y := (le_div_iff₀ pn).mpr (by linarith only [ht.1])
      have b : y ≤ x + r := (div_le_iff₀ pn).mpr (by linarith only [ht.2])
      constructor <;> linarith
    have close := ok y (near.trans rh)
    rw [eq] at close
    have gap := (abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans close)).1
    rw [abs_div, abs_of_pos dn] at gap
    have lower : (|u| - ε) * d n ≤ |f n t| :=
      (le_div_iff₀ dn).mp (by linarith only [gap])
    have step : |u| = A + 4 * ε := by unfold ε; ring
    linarith only [lower, cut, congrArg (· * d n) step, mul_pos pe dn]
  have forced : (∫⁻ _ in J, ENNReal.ofReal (ε * d n)) ≤ ENNReal.ofReal (ε * r * d n * R n) := by
    apply le_trans _ ((lintegral_mono_set contained).trans cost)
    exact setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (hit t ht)
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at forced
  linarith only [forced, mul_pos (mul_pos (mul_pos pe pos) dn) pn]

end SquarePacking.Deficiency.WallAllocation
