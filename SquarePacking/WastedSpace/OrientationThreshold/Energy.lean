module

public import SquarePacking.WastedSpace.OrientationThreshold.Moment
public import SquarePacking.WastedSpace.OrientationThreshold.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorbing the localized energy error
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open GridTile

variable {k m n : ℕ} {a ε : ℝ}

def displaced (P : Packing (Fin n) a a) :=
  ∑ i ∈ exceptionalTiles P retentionThreshold, (P.tile i).inclination ^ 2

theorem displaced_nn (P : Packing (Fin n) a a) : 0 ≤ displaced P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem displaced_le (P : Packing (Fin n) a a) : displaced P ≤ P.angularEnergy :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem signed (P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε)) (hm : 1 ≤ m)
    (he : 0 < ε) (ht : ε ≤ retentionThreshold)
    (small : ∀ i, (P.tile i).inclination ≤ retentionThreshold) :
    1 ≤ displaced P ∧ cost P ε ≤ 3236 * displaced P ∧
      P.angularEnergy ≤ 40 * P.waste + 41 * displaced P := by
  have h := signed_energy_bounds he ht P small
  change (m:ℝ) + AboveInt.nonSlitWaste P ε / 2 + ε * offEnergy P ≤
    809 * ε * displaced P ∧ _ at h
  have nn : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
  have ml : (1:ℝ) ≤ m := by exact_mod_cast hm
  have y := mul_nonneg he.le (off_nn P)
  have le := mul_le_mul_of_nonneg_right (show 809*ε ≤ 1 by
    unfold retentionThreshold at ht; linarith) (displaced_nn P)
  have one : 1 ≤ displaced P := by linarith only [h.1,ml,nn,y,le]
  have b : offEnergy P ≤ 809 * displaced P := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h.1,nn,ml]
  refine ⟨one,?_,h.2⟩
  unfold cost
  linarith only [h.1,le,ml,y,b,one]

private theorem absorb {K E A S b : ℝ} (hK : 0 < K) (he : 0 ≤ E) (ha : 0 ≤ A)
    (small : b ≤ 1 / (164 * K)) (low : b ^ 2 * E ≤ 1 / (164 * K))
    (est : S ≤ K * budget E A b) (bound : A ≤ 40 * E + 41 * S) : A ≤ (81+82*K)*E := by
  have u := (le_div_iff₀ (by positivity : 0 < 164*K)).mp small
  have v := (le_div_iff₀ (by positivity : 0 < 164*K)).mp low
  unfold budget at est
  linarith only [est,bound,he,mul_le_mul_of_nonneg_right u ha,
    mul_le_mul_of_nonneg_right v (add_nonneg he ha)]

/-- Under a small cap with b²E small, the total energy is linear in waste. -/
theorem linear_energy :
    ∃ H > (0:ℝ), ∃ δ > (0:ℝ), ∀ {k m : ℕ} {ε b : ℝ},
      1 ≤ k → 1 ≤ m → 0 < ε → ε ≤ retentionThreshold → 0 < b → b ≤ δ →
      ∀ P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε), b^2*P.waste ≤ δ →
      (∀ i, (P.tile i).inclination ≤ b) → P.angularEnergy ≤ H * P.waste := by
  obtain ⟨K,hK,η,hη,est⟩ := exceptional_budget
  obtain ⟨C,hC,coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  have tr : 0 < retentionThreshold := by norm_num [retentionThreshold]
  let δ := min retentionThreshold (min η (1 / (164 * K)))
  refine ⟨max C (81+82*K),lt_max_of_lt_left hC,δ,
    lt_min tr (lt_min hη (by positivity)),?_⟩
  intro k m ε b hk hm he ht hb bd P low cap
  have hl : 1 ≤ (k:ℝ) + ε :=
    (show (1:ℝ) ≤ k by exact_mod_cast hk).trans (le_add_of_nonneg_right he.le)
  have h := zero_le_one.trans hl
  have e := P.waste_nonneg h h
  rcases le_total P.waste 1 with little|big
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) e)
    apply (coarse _ P h h).trans
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC.le
  have s := signed P hm he ht (fun i => (cap i).trans (bd.trans (min_le_left ..)))
  have t : δ ≤ 1 / (164 * K) := (min_le_right ..).trans (min_le_right ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) e)
  exact absorb hK e ((displaced_nn P).trans (displaced_le P)) (bd.trans t) (low.trans t)
    (est P hl big hb (bd.trans ((min_le_right ..).trans (min_le_left ..))) cap _) s.2.2

private theorem product_bound {S E D A H : ℝ} (one : 1 ≤ S) (sa : S ≤ A)
    (cap : A ≤ H * E) (he : 0 ≤ E) (hd : 0 ≤ D) (cost : D ≤ 3236 * S) :
    D*(D+E)+A ≤ (3236*(3236*H+1)+H)*(S*E) := by
  have le : D+E ≤ (3236*H+1)*E := by linarith only [cost,sa,cap]
  have nn : 0 ≤ 3236*S := hd.trans cost
  have z := mul_le_mul cost le (add_nonneg hd he) nn
  linarith only [z,cap,mul_le_mul_of_nonneg_left one (show 0 ≤ H*E by linarith)]

theorem count_bound :
    ∃ H > (0:ℝ), ∃ δ > (0:ℝ), ∀ {k m : ℕ} {ε b : ℝ},
      1 ≤ k → 1 ≤ m → 0 < ε → ε ≤ retentionThreshold → 0 < b → b ≤ δ →
      ∀ P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε), b^2*P.waste ≤ δ →
      (∀ i, (P.tile i).inclination ≤ b) → 1 ≤ H * (b^2 * P.waste) := by
  obtain ⟨H,hH,η,hη,energy⟩ := linear_energy
  obtain ⟨K,hK,cnt⟩ := simultaneous
  have tr : 0 < retentionThreshold := by norm_num [retentionThreshold]
  let C := 3236*(3236*H+1)+H
  refine ⟨K*C,by unfold C; positivity,min η retentionThreshold,lt_min hη tr,?_⟩
  intro k m ε b hk hm he ht hb bd P low cap
  have h := energy hk hm he ht hb (bd.trans (min_le_left ..)) P (low.trans (min_le_left ..)) cap
  have small (i) := (cap i).trans (bd.trans (min_le_right ..))
  have r : retentionThreshold ≤ 1 / 1000 := by norm_num [retentionThreshold]
  have e := P.waste_nonneg (by positivity) (by positivity)
  obtain ⟨one,cost',_⟩ := signed P hm he ht small
  have z := (cnt P he (ht.trans r) (fun i => (small i).trans r) retentionThreshold).trans
    (mul_le_mul_of_nonneg_left (product_bound one (displaced_le P) h e
      (cost_nn P ε) cost') hK.le)
  have le : displaced P ≤ ((exceptionalTiles P retentionThreshold).card : ℝ)*b^2 := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (P.tile i).inclination_nonneg (cap i) 2
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le one)
  rw [mul_one]
  exact (le.trans (mul_le_mul_of_nonneg_right z (sq_nonneg b))).trans_eq (by unfold C;ring)

end SquarePacking.WastedSpace.OrientationThreshold
