module

public import SquarePacking.WastedSpace.Chords.Centres
public import SquarePacking.WastedSpace.Chords.Background
public import SquarePacking.Fourier.DetectorConcentration
public import SquarePacking.Fourier.TileFourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The tile response at the secant frequency

In the local coordinates of a parallel tile the frequencies are 1+t and
1-t, where t = tan θ. Their product of sinc means is negative and has
magnitude at least θ²/4. The nearly integral centre phases therefore
reinforce each other.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Chords

open Fourier

def response (t : ℝ) : ℝ :=
  -(Real.sinc (Real.pi * (1+t)) * Real.sinc (Real.pi * (1-t)))

private theorem response_eq (t : ℝ) :
    Real.pi ^ 2 * (1-t^2) * response t = Real.sin (Real.pi * t) ^ 2 := by
  have m (x : ℝ) : x * Real.sinc x = Real.sin x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Real.sinc_of_ne_zero hx]; field_simp
  calc
    _ = -(Real.pi * (1+t) * Real.sinc (Real.pi * (1+t))) *
        (Real.pi * (1-t) * Real.sinc (Real.pi * (1-t))) := by unfold response; ring
    _ = _ := by
      rw [m,m,mul_add,mul_sub,mul_one,Real.sin_add,Real.sin_sub,Real.sin_pi,Real.cos_pi]
      ring

theorem response_bound {θ : ℝ} (hθ : |θ| ≤ 1 / 1024) :
    θ ^ 2 / 4 ≤ response (Real.tan θ) := by
  let t := Real.tan θ
  have ht : |t| ≤ 1 / 100 := small_tan hθ
  have incl : |θ| ≤ |t| := by
    have eq := Real.arctan_tan (x := θ) (by linarith [(abs_le.mp hθ).1,Real.pi_gt_three])
      (by linarith [(abs_le.mp hθ).2,Real.pi_gt_three])
    simpa only [eq] using (Real.abs_arctan_le_abs (x := Real.tan θ))
  have lo : 2 * |t| ≤ |Real.sin (Real.pi*t)| := by
    have d : |Real.pi*t| ≤ Real.pi / 2 := by
      rw [abs_mul,abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le,Real.pi_pos]
    have g := Real.mul_abs_le_abs_sin d
    rw [abs_mul,abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at g
    exact g
  have h : 0 < 1 - t ^ 2 := by nlinarith [abs_nonneg t,sq_abs t]
  have pi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  change _ ≤ response t
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos Real.pi_pos) h)
  rw [response_eq]
  have fac : Real.pi ^ 2 * (1 - t ^ 2) ≤ 16 :=
    (mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg t])).trans pi
  have p := pow_le_pow_left₀ (by positivity) (show 2 * |θ| ≤ |Real.sin (Real.pi*t)|
    by linarith) 2
  rw [mul_pow,sq_abs,sq_abs] at p
  linarith [mul_le_mul_of_nonneg_right fac (sq_nonneg θ)]

theorem tile_wave {q : UnitSquare} {θ : ℝ} (h : aligned q θ) (hc : 0 < Real.cos θ) :
    (∫ p in q.openTile, wave (Real.cos θ) p) =
      -(response (Real.tan θ) : ℂ) * wave (Real.cos θ) q.center := by
  let Q : UnitSquare := ⟨q.center,θ⟩
  have eq (x y : ℝ) : wave (Real.cos θ) (Q.verticalLine x y) =
      wave (Real.cos θ) q.center * mode (1 + Real.tan θ) x * mode (1 - Real.tan θ) y := by
    simp only [wave,mode,← gridPhase_add, Q,UnitSquare.verticalLine,Real.tan_eq_sin_div_cos]
    congr 1
    field_simp
    ring
  rw [aligned_open h,integral_openTile_frame Q (continuous_wave _)]
  unfold squareAverage unitAverage
  simp_rw [eq,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_const_mul]
  change wave (Real.cos θ) q.center * modeMean (1 + Real.tan θ) * modeMean (1 - Real.tan θ) = _
  rw [modeMean_eq_sinc,modeMean_eq_sinc,response]
  push_cast
  ring


private theorem centre_re {θ : ℝ} (hθ : |θ| ≤ 1 / 1024) {p : Point}
    (hx : near θ p.1) (hy : near θ p.2) : 3 / 4 ≤ (wave (Real.cos θ) p).re := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hc := small_cos hθ
  let m := (i : ℤ) + j + 1
  have err : |(p.1 + p.2) / Real.cos θ - (m : ℝ)| ≤ 1 / 64 := by
    have hp : 0 < Real.cos θ := by linarith
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
    unfold m
    push_cast
    exact abs_le.mpr (by constructor <;>
      linarith [(abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp hj).1,(abs_le.mp hj).2])
  have h : ‖wave (Real.cos θ) p - 1‖ ≤ 1 / 4 := by
    have he := norm_gridPhase_sub_le ((p.1 + p.2) / Real.cos θ) m
    rw [gridPhase_intCast] at he
    exact he.trans (by nlinarith [Real.pi_lt_four,Real.pi_pos])
  have low := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  rw [Complex.sub_re, Complex.one_re] at low
  linarith

theorem sum_lower {n : ℕ} {L R : ℝ} (hR : 0 ≤ R) (area : (n : ℝ) ≤ L * L)
    (s : Finset (Fin n)) (many : 3 / 4 * L ^ 2 ≤ s.card) (f : Fin n → ℂ)
    (all : ∀ i, (f i).re ≤ R) (good : ∀ i ∈ s, (f i).re ≤ -(3 / 4 * R)) :
    R * L ^ 2 / 4 ≤ ‖∑ i, f i‖ := by
  classical
  have h (i) : (f i).re ≤ R - (if i ∈ s then 7 / 4 * R else 0) := by
    split
    · linarith [good i (by assumption)]
    · simpa using all i
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter] at sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at sum
  have neg := neg_le_abs ((∑ i, f i).re)
  apply le_trans _ (neg.trans (Complex.abs_re_le_norm _))
  rw [Complex.re_sum]
  linarith only [sum,mul_le_mul_of_nonneg_right many hR,
    mul_le_mul_of_nonneg_right area hR,mul_nonneg hR (sq_nonneg L)]

/-- The coherent tiles force a large negative real part of the cutoff
moment. The remaining tiles cannot cancel more than a quarter of the mass. -/
theorem moment_lower {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {θ b : ℝ}
    (hl : 0 ≤ L) (hb : 0 < b) (hθ : |θ| ≤ 1 / 1024) (low : |θ| ≤ b / 2)
    (sep : separated P θ b) (s : Finset (Fin n)) (many : 3 / 4 * L ^ 2 ≤ s.card)
    (good : ∀ i ∈ s, aligned (P.tile i) θ ∧ near θ (P.tile i).center.1 ∧
      near θ (P.tile i).center.2) :
    θ ^ 2 * L ^ 2 / 16 ≤
      ‖∑ i, (saturationBump ((P.tile i).inclination / (b / 2)) : ℝ) •
        ∫ p in (P.tile i).openTile, wave (Real.cos θ) p‖ := by
  let R := response (Real.tan θ)
  have hR : 0 ≤ R := (by positivity : 0 ≤ θ ^ 2 / 4).trans (response_bound hθ)
  have hc : 0 < Real.cos θ := by linarith [small_cos hθ]
  let f (i) := (saturationBump ((P.tile i).inclination / (b / 2)) : ℝ) •
    ∫ p in (P.tile i).openTile, wave (Real.cos θ) p
  have mul (i) (hi : aligned (P.tile i) θ) :
      (f i).re = -R * (wave (Real.cos θ) (P.tile i).center).re := by
    have hing : (P.tile i).inclination ≤ b / 2 := by
      unfold aligned at hi
      rw [UnitSquare.inclination_eq_orientationDist,orientationDist,hi]
      exact (orientationDist_le_abs_sub θ 0).trans (by simpa using low)
    have w : saturationBump ((P.tile i).inclination / (b / 2)) = 1 := by
      apply saturationBump.one_of_mem_closedBall
      change dist _ 0 ≤ 1
      rwa [Real.dist_0_eq_abs,abs_of_nonneg (div_nonneg (P.tile i).inclination_nonneg
        (half_pos hb).le),div_le_one (half_pos hb)]
    simp [f,w,tile_wave hi hc,R]
  refine le_trans ?_ (sum_lower hR (by simpa using P.card_le_area hl hl) s many f ?_ ?_)
  · unfold R; linarith [mul_le_mul_of_nonneg_right (response_bound hθ) (sq_nonneg L)]
  · intro i
    rcases sep i with hi|hi
    · rw [mul i hi]
      have h := neg_le_abs (wave (Real.cos θ) (P.tile i).center).re
      have nn := h.trans (Complex.abs_re_le_norm _)
      rw [wave,norm_gridPhase] at nn
      unfold wave
      linarith [mul_le_mul_of_nonneg_left nn hR]
    · have w : saturationBump ((P.tile i).inclination / (b / 2)) = 0 := by
        apply saturationBump.zero_of_le_dist
        change 2 ≤ dist _ 0
        rw [Real.dist_0_eq_abs,abs_of_nonneg (div_nonneg (P.tile i).inclination_nonneg
          (half_pos hb).le),le_div_iff₀ (half_pos hb)]
        linarith
      simpa [f,w] using hR
  · intro i hi
    obtain ⟨ha,hx,hy⟩ := good i hi
    rw [mul i ha]
    linarith [mul_le_mul_of_nonneg_left (centre_re hθ (p := (P.tile i).center) hx hy) hR]

end SquarePacking.WastedSpace.Chords
