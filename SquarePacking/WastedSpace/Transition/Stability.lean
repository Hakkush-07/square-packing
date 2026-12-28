module

public import SquarePacking.WastedSpace.Transition.GeometricSelection
import Mathlib.Tactic.Linarith

/-! # Where the uncovered area lies below the transition -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter FourAngles

/-- The mixed estimate is uniform on bounded ranges of scaled shift
and waste. It applies to near-minimizers even if they lose tiles. -/
theorem bounded_estimate {M ε : ℝ} (hm : 1 ≤ M) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r * (k : ℝ) ^ (2 / 5 : ℝ) ≤ M →
    ∀ P : Packing (Fin n) (k + r) (k + r), P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ) →
    Nonempty (Estimate P ε) := by
  obtain ⟨σ,⟨ps,_⟩,est⟩ := estimate_of_paid hm he
  filter_upwards [est,bounded_selection hm ps,shift_regime M (by norm_num : (0 : ℝ) < 1 / 4)]
    with k test pick shift
  intro n r h size P low
  exact test h (shift r h size).1 size P low (pick h size P low)

/-- Below a fixed b < A, a packing whose scaled waste is within δ of
the grid price has at most ε units of scaled waste outside the slits.
The choice of δ is independent of k, r, and the number of tiles. -/
theorem off_slit_stability {b ε : ℝ} (hb : b < sideCoefficient) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ},
    0 ≤ r → r * (k : ℝ) ^ (2 / 5 : ℝ) ≤ b → ∀ P : Packing (Fin n) (k + r) (k + r),
      P.waste / (k : ℝ) ^ (3 / 5 : ℝ) ≤ 2 * (r * (k : ℝ) ^ (2 / 5 : ℝ)) + δ →
      AboveInt.nonSlitWaste P r / (k : ℝ) ^ (3 / 5 : ℝ) ≤ ε := by
  let M := max 1 sideCoefficient
  have hm : 1 ≤ M := le_max_left ..
  have am : sideCoefficient ≤ M := le_max_right ..
  have pm := zero_lt_one.trans_le hm
  have gap := sub_pos.mpr hb
  let δ := min 1 ((sideCoefficient - b) * ε / (3 * M))
  have pd : 0 < δ := by unfold δ; positivity
  have sd : δ ≤ 1 := min_le_left ..
  have fee : 3 * M * δ ≤ (sideCoefficient - b) * ε :=
    (le_div_iff₀' (by positivity : 0 < 3 * M)).mp (min_le_right ..)
  refine ⟨δ,pd,?_⟩
  filter_upwards [eventually_ge_atTop 1, bounded_estimate hm pd] with k hk est
  intro n r hr size P near
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have small := size.trans_lt hb
  have low : P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ) :=
    (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ (3 / 5 : ℝ))).mp
      (near.trans (by linarith only [small,am,hm,sd]))
  obtain ⟨w⟩ := est hr (small.le.trans am) P low
  have stable := (mixed hk hr w).2.2 small near
  apply le_of_mul_le_mul_left _ gap
  have nn : 0 ≤ AboveInt.nonSlitWaste P r / (k : ℝ) ^ (3 / 5 : ℝ) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left size _) nn).trans
    (stable.trans ((mul_le_mul_of_nonneg_right (by linarith only [small,am]) pd.le).trans fee))

/-- In a sequence attaining the subcritical leading price, the
uncovered area outside the periodic slits is o(k^(3/5)). -/
theorem off_slit_limit {r : ℕ → ℝ} {c : ℝ} {n : ℕ → ℕ}
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (nhds c))
    (hc : c < sideCoefficient) (P : ∀ k, Packing (Fin (n k)) (k + r k) (k + r k))
    (near : Tendsto (fun k => (P k).waste / (k : ℝ) ^ (3 / 5 : ℝ)) atTop (nhds (2 * c))) :
    Tendsto (fun k => AboveInt.nonSlitWaste (P k) (r k) / (k : ℝ) ^ (3 / 5 : ℝ))
      atTop (nhds 0) := by
  obtain ⟨b,cb,hb⟩ := exists_between hc
  have price := near.sub (scale.const_mul 2)
  rw [sub_self] at price
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,pδ,close⟩ := off_slit_stability hb (half_pos he)
  filter_upwards [hr,scale.eventually_le_const cb,price.eventually_le_const pδ,close]
    with k h size low stable
  have nn : 0 ≤ AboveInt.nonSlitWaste (P k) (r k) / (k : ℝ) ^ (3 / 5 : ℝ) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  exact (stable h size (P k) (sub_le_iff_le_add'.mp low)).trans_lt (half_lt_self he)

end SquarePacking.WastedSpace.Transition
