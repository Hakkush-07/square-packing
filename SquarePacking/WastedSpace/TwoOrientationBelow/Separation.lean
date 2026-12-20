module

public import SquarePacking.WastedSpace.TwoOrientationBelow.WeightedMoment
public import SquarePacking.WastedSpace.Chords
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy at the smaller of two separated inclinations

The first chord estimate lets us change the frequency from sec θ to one.
The weighted estimate then removes the inverse gap from the energy bound.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TwoOrientationBelow

open Fourier

open Chords

variable {L θ b : ℝ} {n : ℕ} (P : Packing (Fin n) L L)

private theorem close {x : ℝ} (hl : 1 ≤ L) (hθ : |θ| ≤ 1 / 1024)
    (tiny : θ ^ 2 * L ≤ 1 / 1024) (hx : x ≤ L) (hn : near θ x) :
    ∃ j : ℕ, |x - 1/2 - j| ≤ 1/64 := by
  obtain ⟨j,hj⟩ := hn
  have nn : 0 ≤ (j : ℝ) + 1/2 := by positivity
  have jL : (j : ℝ) + 1/2 ≤ 4 * L := by
    linarith [(abs_le.mp hj).1, mul_le_mul_of_nonneg_left (small_cos hθ) nn]
  refine ⟨j,abs_le.mpr ?_⟩
  constructor
  · linarith only [(abs_le.mp hj).1,tiny,
      mul_le_mul_of_nonneg_right jL (sq_nonneg θ),
      mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := θ)) nn]
  · linarith only [(abs_le.mp hj).2,mul_le_mul_of_nonneg_left (Real.cos_le_one θ) nn]

private theorem unit_phase {q : UnitSquare} (hl : 1 ≤ L) (hθ : |θ| ≤ 1 / 1024)
    (tiny : θ ^ 2 * L ≤ 1 / 1024) (mem : q.center ∈ rect L L)
    (hx : near θ q.center.1) (hy : near θ q.center.2) :
    3 / 4 ≤ (centerMode q 1 1).re := by
  obtain ⟨i,hi⟩ := close hl hθ tiny mem.1.2 hx
  obtain ⟨j,hj⟩ := close hl hθ tiny mem.2.2 hy
  have ph : centerMode q 1 1 = gridPhase (q.center.1 - 1/2 + (q.center.2 - 1/2)) := by
    simp [centerMode,planeMode,mode,gridPhase_add,mul_comm]
  have small : |q.center.1 - 1/2 + (q.center.2 - 1/2) - ((i : ℤ) + j : ℤ)| ≤ 1/32 := by
    push_cast
    exact abs_le.mpr (by constructor <;>
      linarith [(abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp hj).1,(abs_le.mp hj).2])
  have z := norm_gridPhase_sub_le (q.center.1 - 1/2 + (q.center.2 - 1/2)) ((i : ℤ) + j : ℤ)
  rw [gridPhase_intCast, ← ph] at z
  have w := (abs_le.mp ((Complex.abs_re_le_norm _).trans z)).1
  rw [Complex.sub_re, Complex.one_re] at w
  linarith only [w,Real.pi_lt_four,mul_le_mul_of_nonneg_left small
    (show 0 ≤ 2*Real.pi by positivity)]

private theorem coherent (hl : 1 ≤ L) (hb : 0 < b) (hθ : |θ| ≤ 1 / 1024)
    (tiny : θ ^ 2 * L ≤ 1 / 1024) (low : |θ| ≤ b / 2)
    (least : ∀ i, |θ| ≤ (P.tile i).inclination) (sep : separated P θ b)
    (s : Finset (Fin n)) (many : 3 / 4 * L ^ 2 ≤ s.card)
    (good : ∀ i ∈ s, aligned (P.tile i) θ ∧ near θ (P.tile i).center.1 ∧
      near θ (P.tile i).center.2) :
    θ ^ 2 * L ^ 2 / 4 ≤ ‖∑ i, term (P.tile i) b‖ := by
  let f i := -term (P.tile i) b
  have lp := zero_le_one.trans hl
  have eq (i) (hi : aligned (P.tile i) θ) :
      f i = -(θ ^ 2 • centerMode (P.tile i) 1 1) := by
    have a : (P.tile i).inclination = |θ| := by
      apply le_antisymm _ (least i)
      unfold aligned at hi
      rw [UnitSquare.inclination_eq_orientationDist,orientationDist,hi]
      simpa [orientationDist] using orientationDist_le_abs_sub θ 0
    have w : saturationBump (|θ| / (b/2)) = 1 := by
      apply saturationBump.one_of_mem_closedBall
      change dist _ 0 ≤ 1
      rwa [Real.dist_0_eq_abs,abs_of_nonneg (by positivity),div_le_one (half_pos hb)]
    simp only [f,term,a,w,sq_abs,mul_one]
  have norm : ‖∑ i, f i‖ = ‖∑ i, term (P.tile i) b‖ := by simp [f]
  rw [← norm]
  apply sum_lower (sq_nonneg _) (by simpa using P.card_le_area lp lp) s many
  · intro i
    rcases sep i with hi|hi
    · rw [eq i hi]
      apply (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans _)
      simp [centerMode]
    · have w : saturationBump ((P.tile i).inclination / (b / 2)) = 0 := by
        apply saturationBump.zero_of_le_dist
        change 2 ≤ dist _ 0
        rw [Real.dist_0_eq_abs,abs_of_nonneg (div_nonneg (P.tile i).inclination_nonneg
          (half_pos hb).le),le_div_iff₀ (half_pos hb)]
        linarith
      simpa [f,term,w] using sq_nonneg θ
  · intro i hi
    obtain ⟨ha,hx,hy⟩ := good i hi
    have mem : (P.tile i).center ∈ (P.tile i).openTile := by
      norm_num [UnitSquare.openTile,UnitSquare.coord]
    have box := P.openTile_subset i mem
    have z := unit_phase hl hθ tiny (q := P.tile i)
      ⟨Ioo_subset_Icc_self box.1,Ioo_subset_Icc_self box.2⟩ hx hy
    rw [eq i ha, Complex.neg_re,Complex.real_smul,Complex.re_ofReal_mul]
    linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg θ)]


/-- If the second inclination b is large compared with E/L, the angular
energy of the least inclined family is O(E). On a board of side k-r
this also forces rL = O(E), by counting whole intervals on one chord. -/
theorem separated_bound :
    ∃ d > (0 : ℝ), ∃ B > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ}
      (P : Packing (Fin n) L L) {r θ b : ℝ},
      1 ≤ L → L = k - r → 0 < r → r ≤ 1 / 2 → 1 ≤ P.waste → 0 < b → b ≤ 1 →
      (∀ i, |θ| ≤ (P.tile i).inclination) → separated P θ b →
      (∀ i, (P.tile i).inclination ≤ b) → P.waste ≤ d * b * L →
      |θ| ≤ b / 2 ∧ θ ^ 2 * L ^ 2 ≤ B * P.waste ∧ r * L ≤ B * P.waste := by
  obtain ⟨D,hD,A,hA,base⟩ := separated_energy
  obtain ⟨F,hF,least_tilt⟩ := smallest_angle
  obtain ⟨u,hu,centres⟩ := centre_control
  obtain ⟨K,hK,upper⟩ := moment_upper
  let d := min (D/1024) (min (1/(1024*A)) (min (1/(2*F)) (min (1/2) (u/1024))))
  have hd : 0 < d := by unfold d; positivity
  let B := 2048*A + 8*K
  refine ⟨d,hd,B,by unfold B; positivity,?_⟩
  intro L k n P r θ b hl side hr half big hb h1 least sep cap small
  have lp := zero_lt_one.trans_le hl
  have he := zero_lt_one.trans_le big
  have d1 : d ≤ D/1024 := min_le_left ..
  have d2 : d ≤ min (1/(1024*A)) (min (1/(2*F)) (min (1/2) (u/1024))) := min_le_right ..
  obtain ⟨da,d2⟩ := le_min_iff.mp d2
  obtain ⟨df,d2⟩ := le_min_iff.mp d2
  obtain ⟨dh,du⟩ := le_min_iff.mp d2
  have sh : P.waste ≤ d*L := small.trans (by gcongr; exact mul_le_of_le_one_right hd.le h1)
  obtain ⟨rough,chord⟩ := base P hl hb h1 least sep (small.trans (by gcongr; linarith))
  have low : |θ| ≤ b/2 := by
    have fe := least_tilt P hl (show P.waste ≤ L/2 by
      linarith [mul_le_mul_of_nonneg_right dh lp.le]) least
    apply le_of_mul_le_mul_right _ lp
    linarith only [fe,mul_le_mul_of_nonneg_left small hF.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 2*F)).mp df)
        (mul_pos hb lp).le]
  have tiny : θ^2*L ≤ 1/1024 := by
    have s : P.waste/b ≤ d*L := (div_le_iff₀ hb).mpr (by linarith only [small])
    apply le_of_mul_le_mul_right _ lp
    linarith only [rough,mul_le_mul_of_nonneg_left s hA.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 1024*A)).mp da) lp.le]
  have sharp : θ^2 * L^2 ≤ B * P.waste := by
    rcases le_total (1/2048 : ℝ) b with large | tinyb
    · have div : P.waste/b ≤ 2048*P.waste := (div_le_iff₀ hb).mpr
        (by linarith only [mul_le_mul_of_nonneg_right large he.le])
      unfold B
      linarith only [rough,mul_le_mul_of_nonneg_left div hA.le,mul_nonneg hK.le he.le]
    have angle : |θ| ≤ 1/1024 := by linarith
    obtain ⟨s,many,good⟩ := (centres P hl hb (by norm_num : (0 : ℝ) < 1/1024)
      le_rfl angle sep (small.trans (by gcongr; linarith)) (sh.trans (by gcongr; linarith))).2
    have lo := coherent P hl hb angle tiny low least sep s many good
    have hi := upper P hl big hb (by linarith) cap (θ := θ) (fun i => by
      rcases sep i with h|h
      · left
        unfold aligned at h
        rw [UnitSquare.inclination_eq_orientationDist,orientationDist,h]
        simpa [orientationDist] using orientationDist_le_abs_sub θ 0
      · exact Or.inr h)
    unfold B
    linarith only [lo,hi,mul_le_mul_of_nonneg_right tinyb (show 0 ≤ θ^2*L^2 by positivity),
      mul_nonneg hA.le he.le,show 0 ≤ θ^2*L^2 by positivity]
  refine ⟨low,sharp,?_⟩
  obtain ⟨m,hit,fit⟩ := chord (1/1024) (by norm_num) le_rfl
    (sh.trans (by gcongr; linarith))
  have hk : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  have k1 : ((k-1:ℕ) : ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub hk,Nat.cast_one]
  have full := round_up (k := k-1) (r := 1-r) (by linarith) hl
    (by linarith) (by linarith) fit
  linarith only [full,sharp]

end SquarePacking.WastedSpace.TwoOrientationBelow
