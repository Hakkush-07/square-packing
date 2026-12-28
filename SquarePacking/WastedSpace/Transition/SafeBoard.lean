module

public import SquarePacking.WastedSpace.Transition.AngularBoard
public import SquarePacking.WastedSpace.Transition.LineScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exceptional width and the cutoff on the critical scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter Charging Joint

private theorem root_bound {k a : ℝ} (hk : 1 ≤ k) (ha : 0 ≤ a) (hu : a ≤ 1 / 4)
    (n : ℕ) (hn : n ≤ 30) :
    rootScale (k + a) ^ n ≤ 2 * k ^ ((1 / 30 : ℝ) * n) := by
  have pk := zero_lt_one.trans_le hk
  have small : (1 / 30 : ℝ) * n ≤ 1 := by
    have : (n : ℝ) ≤ 30 := by exact_mod_cast hn
    linarith
  unfold rootScale
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ k + a)]
  apply (Real.rpow_le_rpow (by positivity) (show k + a ≤ 2 * k by linarith)
    (by positivity : 0 ≤ (1 / 30 : ℝ) * n)).trans
  rw [Real.mul_rpow (by norm_num) pk.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) small)
    (by positivity)

/-- The fixed slit reserve works for every admissible family. The
cutoff k^(-29/120) is smaller than the profile cut x^(-7). -/
theorem safe_slits {M q : ℝ} (hm : 1 ≤ M) (pq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {a : ℝ}, 0 ≤ a → a ≤ 1 / 4 →
    ∀ P : Packing (Fin n) (k + a) (k + a), P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ) →
    SafeBoard P a (rootScale (k + a)) q (slitReserve P) := by
  obtain ⟨C,D,η,hc,hd,hη,make⟩ := full_windows
  let K := C * (3 * M + (3 * M) ^ 2)
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have margin := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 120)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, margin.eventually (eventually_ge_atTop 2),
    growth.eventually (eventually_ge_atTop (1 / η)),
    growth.eventually (eventually_ge_atTop (K / q)),
    growth.eventually (eventually_ge_atTop (12 + D * (3 * M)))]
    with k hk large sd loss space
  intro n a ha hu P low
  let x := rootScale (k + a)
  let y := (k : ℝ) ^ (1 / 15 : ℝ)
  have nk : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have kp := zero_lt_one.trans_le nk
  have hy : 1 ≤ y := Real.one_le_rpow nk (by norm_num)
  have py := zero_lt_one.trans_le hy
  have size : x ^ 2 ≤ 2 * y := by
    simpa only [show (1 / 30 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 / 15 by norm_num] using
      root_bound nk ha hu 2 (by decide)
  have radius : 2 * (3 * x ^ 2) + 10 ≤ 100 * (k : ℝ) ^ (3 / 40 : ℝ) := by
    have scale : y ≤ (k : ℝ) ^ (3 / 40 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le nk (by norm_num)
    linarith
  have cutoff : x ^ 7 ≤ (k : ℝ) ^ (29 / 120 : ℝ) := by
    apply (root_bound nk ha hu 7 (by decide)).trans
    have lb : 2 ≤ (k : ℝ) ^ (1 / 120 : ℝ) := large
    apply (mul_le_mul_of_nonneg_right lb (by positivity :
      0 ≤ (k : ℝ) ^ ((1 / 30 : ℝ) * (↑(7 : ℕ) : ℝ)))).trans
    rw [← Real.rpow_add kp]
    norm_num
  have px : 0 < x := by unfold x rootScale; positivity
  refine ⟨quiet_slits ha P radius (one_div_le_one_div_of_le (by positivity) cutoff),?_⟩
  have dt : 1 / y ^ 5 ≤ η := (div_le_iff₀ (by positivity : 0 < y ^ 5)).mpr
    ((div_le_iff₀' hη).mp ((show 1 / η ≤ y from sd).trans (le_self_pow₀ hy (by decide))))
  obtain ⟨X,vol,away⟩ := make ha hu (by positivity) dt P
  have h9 : y ^ 9 = (k : ℝ) ^ (3 / 5 : ℝ) := by
    unfold y
    rw [← Real.rpow_mul_natCast kp.le]; norm_num
  rw [← h9] at low
  refine ⟨X,fun d => (vol d).trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have w := P.waste_nonneg (by positivity) (by positivity)
    have est := mul_le_mul_of_nonneg_left (mask_width_cost hm hy w low) hc.le
    have hK : K ≤ q * y := (div_le_iff₀' pq).mp loss
    have h15 : y ^ 15 = (k : ℝ) := by
      unfold y
      rw [← Real.rpow_mul_natCast kp.le]; norm_num
    have eq : rootScale (k + a) ^ 30 = (k : ℝ) + a :=
      (root_laws (nk.trans (le_add_of_nonneg_right ha))).1.symm
    rw [eq]
    apply est.trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ y ^ 14)).trans (by
      rw [mul_assoc, ← pow_succ', h15]; gcongr; exact le_add_of_nonneg_right ha)
  intro s r δ M' α N b K' J A ρ ξ H h γ Z hp hs f i hi
  have room : x ^ 2 + D * P.waste + (3 * x ^ 2 + 4) ≤ y ^ 10 := by
    have grow : 12 + D * (3 * M) ≤ y := space
    linarith only [size,le_self_pow₀ hy (show 9 ≠ 0 by decide),hy,
      mul_le_mul_of_nonneg_left low hd.le,
      mul_le_mul_of_nonneg_right grow (by positivity : 0 ≤ y ^ 9)]
  rcases i with ⟨j,i|i⟩
  · exact full_far ((f j).retained.tube i).axis
      (away hp hs (by positivity) room f j i hi)
  simp [full] at hi

end SquarePacking.WastedSpace.Transition
