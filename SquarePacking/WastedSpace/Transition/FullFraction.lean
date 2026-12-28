module

public import SquarePacking.WastedSpace.Transition.UnwrappedBound
public import SquarePacking.WastedSpace.Transition.LineScale
public import SquarePacking.WastedSpace.Transition.Upper
import Mathlib.Tactic.Linarith

/-! # Almost all lines wrap above the critical range -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter

/-- The lower bound on the scaled shift depends only on the waste
bound and the allowed fraction of unwrapped lines. -/
theorem full_fraction {M ε : ℝ} (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ R > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ},
    0 ≤ r → r ≤ 1 / 8 → R ≤ r * (k : ℝ) ^ (2 / 5 : ℝ) →
    ∀ P : Packing (Fin n) (k + r) (k + r), P.waste ≤ M * (k : ℝ) ^ (3 / 5 : ℝ) →
    ∀ d : TransportDirection, 1 - ε ≤ fraction P d := by
  obtain ⟨C,δ,pc,pd,bound⟩ := unwrapped_bound
  have pm := zero_lt_one.trans_le hm
  let K := 3 * M + (3 * M) ^ 2
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨2 * C * M / ε,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,growth.eventually (eventually_ge_atTop (1 / δ)),
    growth.eventually (eventually_ge_atTop (2 * C * K / ε))] with k hk small big
  intro n r hr hu large P low d
  let y := (k : ℝ) ^ (1 / 15 : ℝ)
  have nk : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have pk := zero_lt_one.trans_le nk
  have hy : 1 ≤ y := Real.one_le_rpow nk (by norm_num)
  have py := zero_lt_one.trans_le hy
  have pr : 0 < r := pos_of_mul_pos_left
    ((by positivity : 0 < 2 * C * M / ε).trans_le large) (by positivity)
  have hp : 0 < (k : ℝ) + r := by positivity
  have dt : 1 / y ^ 5 ≤ δ := (div_le_iff₀ (by positivity : 0 < y ^ 5)).mpr
    ((div_le_iff₀' pd).mp ((show 1 / δ ≤ y from small).trans (le_self_pow₀ hy (by decide))))
  have le := bound hr hu (by positivity) dt P d
  have first : 2 * C * P.waste ≤ ε * k * r := by
    have x := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp large)
      (by positivity : 0 ≤ (k : ℝ) ^ (3 / 5 : ℝ))
    linarith only [x,mul_le_mul_of_nonneg_left low (show 0 ≤ 2 * C by positivity),
      congrArg (fun u : ℝ => ε * u) (grid_scale hk r)]
  have h9 : y ^ 9 = (k : ℝ) ^ (3 / 5 : ℝ) := by
    unfold y
    rw [← Real.rpow_mul_natCast pk.le]; norm_num
  have h15 : y ^ 15 = (k : ℝ) := by
    unfold y
    rw [← Real.rpow_mul_natCast pk.le]; norm_num
  rw [← h9] at low
  have loss := mask_width_cost hm hy (P.waste_nonneg hp.le hp.le)
    (low.trans (mul_le_mul_of_nonneg_right (by linarith : M ≤ 3 * M) (by positivity)))
  have b : 2 * C * K ≤ ε * y := (div_le_iff₀' he).mp big
  have second : 2 * C * (P.waste / (1 / y ^ 5) + 1 / y ^ 5 * P.waste ^ 2) ≤ ε * k := by
    apply (mul_le_mul_of_nonneg_left loss (by positivity : 0 ≤ 2 * C)).trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ y ^ 14)).trans_eq
      (by rw [mul_assoc,← pow_succ',h15])
  have mass : r * volume.real (lowLines P d) ≤ ε * k * r := by
    linarith only [first,mul_le_mul_of_nonneg_right second hr,le]
  have width := le_of_mul_le_mul_right (by rwa [mul_comm r] at mass :
    volume.real (lowLines P d) * r ≤ ε * k * r) pr
  unfold fraction
  exact sub_le_sub_left ((div_le_iff₀ hp).mpr
    (width.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) he.le))) _

end SquarePacking.WastedSpace.Transition
