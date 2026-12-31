module

public import SquarePacking.SquareCovering.Profile.Layer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Multiplying the smoothed levels without accumulating a logarithmic loss -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


variable {a s A V : ℝ} {g P F R r : Point → ℝ}

/-- The partial product has accounted for tilts up to 2s. Derivatives
of the old factors have size O(s), so the new cross terms are paid for
at the current level. -/
structure Partial (a s A : ℝ) (g P R : Point → ℝ) : Prop where
  regular : ContDiff ℝ 2 P
  range : ∀ p, P p ∈ Icc (0 : ℝ) 1
  low : ∀ p, g p ≤ a → g p ^ 2 * (1 - P p) ≤ R p
  high : ∀ p, 2 * a < g p → g p ≤ 2 * s → g p ^ 2 * P p ≤ R p
  grad : ∀ v, Axis v → ∀ p, ‖D v P p‖ ≤ A * s
  first : ∀ v, Axis v → ∀ p, a * ‖D v P p‖ ≤ R p
  square : ∀ v, Axis v → ∀ p, ‖D v P p‖ ^ 2 ≤ R p
  second : ∀ v, Axis v → ∀ w, Axis w → ∀ p, ‖D w (D v P) p‖ ≤ R p

theorem D_mul {P F : Point → ℝ} (h : ContDiff ℝ 1 P) (k : ContDiff ℝ 1 F)
    (v : Point) : D v (P * F) = F * D v P + P * D v F := by
  funext p
  rw [D, fderiv_mul (h.differentiable one_ne_zero p) (k.differentiable one_ne_zero p)]
  simp [D, add_comm]

private theorem reduce {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    ‖x * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.2

private theorem Partial.step (h : Partial a s A g P R) (k : Layer s V A g F r)
    (ha : 0 < a) (hs : a ≤ s) (hA : 1 ≤ A) (gn : ∀ p, 0 ≤ g p) :
    Partial a (2 * s) A g (P * F) (fun p => R p + 16 * A * r p) := by
  have s0 := ha.trans_le hs
  have a0 := zero_lt_one.trans_le hA
  have b := h.regular.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have d := k.regular.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have rr p := k.bill.nonneg p
  have ar p := mul_le_mul_of_nonneg_right hA (rr p)
  have bd (v) (hv : Axis v) (p) : ‖D v F p‖ ≤ A * s := by
    apply le_of_mul_le_mul_left _ s0
    linarith only [(k.grad v hv p).trans (k.bill.high p)]
  have dx (v p) : ‖D v (P*F) p‖ ≤ ‖D v P p‖ + ‖D v F p‖ := by
    rw [D_mul b d]
    exact (norm_add_le ..).trans (add_le_add (reduce (k.range p) _) (reduce (h.range p) _))
  refine ⟨h.regular.mul k.regular, fun p => ⟨mul_nonneg (h.range p).1 (k.range p).1,
    (mul_le_of_le_one_right (h.range p).1 (k.range p).2).trans (h.range p).2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have e := k.near p
    rw [ramp_low (hp.trans hs) s0, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (k.range p).2)] at e
    have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gn p) (hp.trans hs) 2)
      (sub_nonneg.mpr (k.range p).2)
    simp only [Pi.mul_apply]
    linarith only [e, l, h.low p hp, ar p, rr p, mul_nonneg (sq_nonneg (g p))
      (mul_nonneg (sub_nonneg.mpr (h.range p).2) (sub_nonneg.mpr (k.range p).2))]
  · intro p lo hi
    simp only [Pi.mul_apply]
    rcases le_total (g p) (2 * s) with small | big
    · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h.range p).1
        (k.range p).2) (sq_nonneg _)).trans ((h.high p lo small).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (rr p))))
    have e := k.near p
    rw [ramp_high big s0, sub_zero, Real.norm_of_nonneg (k.range p).1] at e
    have z := (h.square X (.inl rfl) p)
    linarith only [e, ar p, z, sq_nonneg ‖D X P p‖,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gn p) hi 2) (k.range p).1,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (k.range p).1 (h.range p).2)
        (sq_nonneg (g p))]
  · intro v hv p
    linarith only [dx v p, h.grad v hv p, bd v hv p]
  · intro v hv p
    linarith only [mul_le_mul_of_nonneg_left (dx v p) ha.le, h.first v hv p,
      mul_le_mul_of_nonneg_right hs (norm_nonneg (D v F p)), k.grad v hv p, rr p, ar p]
  · intro v hv p
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (dx v p) 2, h.square v hv p,
      mul_le_mul_of_nonneg_right (h.grad v hv p) (norm_nonneg (D v F p)),
      mul_le_mul_of_nonneg_right (bd v hv p) (norm_nonneg (D v F p)),
      mul_le_mul_of_nonneg_left (k.grad v hv p) a0.le, ar p, rr p]
  · intro v hv w hw p
    have dv := diff_D h.regular v
    have ev := diff_D k.regular v
    have e : D w (D v (P * F)) p =
        (D v P p * D w F p + F p * D w (D v P) p) +
        (D v F p * D w P p + P p * D w (D v F) p) := by
      rw [D_mul b d, show D w (F * D v P + P * D v F) p =
        D w (F * D v P) p + D w (P * D v F) p by
          have l : DifferentiableAt ℝ (F * D v P) p := (d.mul dv).differentiable one_ne_zero p
          have r : DifferentiableAt ℝ (P * D v F) p := (b.mul ev).differentiable one_ne_zero p
          rw [D, fderiv_add l r]; rfl,
        D_mul d dv, D_mul b ev]
      rfl
    rw [e]
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_add_le ..) (norm_add_le ..)).trans
    rw [norm_mul (D v P p), norm_mul (D v F p)]
    linarith only [reduce (k.range p) (D w (D v P) p), reduce (h.range p) (D w (D v F) p),
      h.second v hv w hw p, k.second v hv w hw p, ar p, rr p,
      mul_le_mul_of_nonneg_right (h.grad v hv p) (norm_nonneg (D w F p)),
      mul_le_mul_of_nonneg_left (h.grad w hw p) (norm_nonneg (D v F p)),
      mul_le_mul_of_nonneg_left (k.grad v hv p) a0.le,
      mul_le_mul_of_nonneg_left (k.grad w hw p) a0.le]

/-- The final error has bounded height and bounded integral on the full plane. -/
structure Mask (a : ℝ) (g P R : Point → ℝ) : Prop where
  regular : ContDiff ℝ 2 P
  range : ∀ p, P p ∈ Icc (0 : ℝ) 1
  low : ∀ p, g p ≤ a → g p ^ 2 * (1 - P p) ≤ R p
  high : ∀ p, 2 * a < g p → g p ^ 2 * P p ≤ R p
  first : ∀ v, Axis v → ∀ p, a * ‖D v P p‖ ≤ R p
  square : ∀ v, Axis v → ∀ p, ‖D v P p‖ ^ 2 ≤ R p
  second : ∀ v, Axis v → ∀ w, Axis w → ∀ p, ‖D w (D v P) p‖ ≤ R p

theorem Mask.nonneg (h : Mask a g P R) (p) : 0 ≤ R p :=
  (sq_nonneg _).trans (h.square X (.inl rfl) p)

theorem multilevel :
    ∃ M > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L a : ℝ} {f : Point → ℝ},
      0 ≤ L → Covers t (rect L L) → Control t L f → 0 < a → a ≤ 1 →
      ∃ P R, Mask a (meshTilt t L) P R ∧ (∀ p, R p ≤ M) ∧ Cost R (M * ∫ p, f p) := by
  obtain ⟨A, hA, layer⟩ := smooth_layer
  have a0 := zero_lt_one.trans_le hA
  let C := 16 * A ^ 2
  have cp : 0 < C := by unfold C; positivity
  refine ⟨4 * C, by positivity, fun {n t L a f} hl c h ha one => ?_⟩
  let g := meshTilt t L
  have gn p : 0 ≤ g p := (meshTilt_range ..).1
  let V s := budget g f s
  have run (m : ℕ) (s : ℝ) (hs : a ≤ s) (sm : s ≤ 2) (size : 1/s ≤ m)
      (P R : Point → ℝ) (k : Partial a s A g P R) (ht : ∀ p, R p ≤ C * s^2)
      (cost : Cost R (C * (V a - V s))) :
      ∃ P R, Mask a g P R ∧ (∀ p, R p ≤ 4 * C) ∧ Cost R (4 * C * ∫ p, f p) := by
    induction m generalizing s P R with
    | zero =>
      rw [Nat.cast_zero] at size
      exact ((one_div_pos.mpr (ha.trans_le hs)).not_ge size).elim
    | succ m ih =>
      rw [Nat.cast_succ] at size
      have s0 := ha.trans_le hs
      rcases le_or_gt 1 s with done | small
      · refine ⟨P, R, ⟨k.regular, k.range, k.low, fun p hp => k.high p hp ?_,
          k.first, k.square, k.second⟩, fun p => (ht p).trans ?_, cost.mono ?_⟩
        · linarith only [done, (meshTilt_range t L p).2]
        · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le sm 2) cp.le]
        · have u : V a - V s ≤ 4 * ∫ p, f p := by
            unfold V g
            linarith only [(level_budget h a).2, (level_budget h s).1,
              show 0 ≤ ∫ p, f p from integral_nonneg h.nonneg]
          linarith only [mul_le_mul_of_nonneg_left u cp.le]
      have ms : 1 ≤ (m : ℝ) := by
        have z : 0 < (m : ℝ) := by linarith only [size, (one_lt_div s0).mpr small]
        exact_mod_cast (show 1 ≤ m from Nat.one_le_iff_ne_zero.mpr (by simpa using z.ne'))
      obtain ⟨v, move⟩ := level_moves h hl c s0
      obtain ⟨F, r, d⟩ := layer s0 small.le v (measurable_meshTilt ..) move
      refine ih (2 * s) (by linarith) (by linarith) ?_ _ _ (k.step d ha hs hA gn) ?_ ?_
      · rw [show 1 / (2 * s) = (1/s)/2 by ring]
        linarith only [ms, size]
      · intro p
        have b := mul_le_mul_of_nonneg_left (d.bill.high p) a0.le
        have z := ht p
        unfold C at z ⊢
        linarith only [b, z, sq_nonneg (A * s)]
      · have u := cost.add (d.bill.cost.scale (16 * A))
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ 16 * A)] at u
        apply u.mono
        unfold V g C
        exact le_of_eq (by ring)
  obtain ⟨m, hm⟩ := exists_nat_gt (1/a)
  have start : Partial a a A g (fun _ => 1) (fun _ => 0) := by
    refine ⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, by simp,
      fun _ b d => (b.not_ge d).elim, ?_, ?_, ?_, ?_⟩ <;> intros <;> unfold D <;>
      simp [mul_nonneg a0.le ha.le]
  exact run m a le_rfl (by linarith) hm.le _ _ start (fun _ => by positivity)
    (by simpa using (Cost.zero (E := ℝ)))

end SquarePacking.SquareCovering.Profile
