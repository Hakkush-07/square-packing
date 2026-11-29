module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Certified bounds for boundary and middle sections

For vertical direction cosines `a ≥ b ≥ c ≥ 0`, the convolution formula for the
section area involves the distribution function of `bV + cW`. The inequalities
below use only its elementary linear and quadratic upper bounds. The kernel checks
a dyadic subdivision in the three direction cosines restricted to the unit sphere. The
extra middle-plane bound gives the side-two case of the transfer.
-/

@[expose] public section

namespace SquarePacking.CubePacking

/-- The elementary bounds on the distribution function of two weighted uniforms.
A bound requiring a positive denominator is used only when that denominator is positive. -/
structure TailBounds (F : ℝ → ℝ) (b c : ℝ) : Prop where
  mono : Monotone F
  zero (t : ℝ) (ht : t ≤ 0) : F t ≤ 0
  one (t : ℝ) : F t ≤ 1
  linear (t : ℝ) (ht : 0 ≤ t) (hb : 0 < b) : F t ≤ t / b
  quadratic (t : ℝ) (ht : 0 ≤ t) (hb : 0 < b) (hc : 0 < c) : F t ≤ t ^ 2 / (2 * b * c)

namespace SectionArea

private structure Interval where
  lo : ℚ
  hi : ℚ
deriving DecidableEq

private def Interval.contains (I : Interval) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

private def Interval.half (I : Interval) (right : Bool) : Interval :=
  let mid := (I.lo + I.hi) / 2
  if right then ⟨mid, I.hi⟩ else ⟨I.lo, mid⟩

private theorem Interval.exists_half {I : Interval} {x : ℝ} (hx : I.contains x) :
    ∃ side, (I.half side).contains x := by
  by_cases h : x ≤ (((I.lo + I.hi) / 2 : ℚ) : ℝ)
  · exact ⟨false, hx.1, h⟩
  · exact ⟨true, (le_of_not_ge h), hx.2⟩

/-- Upper bound for a tail evaluated at most at `t`, from lower bounds `b,c` on the widths. -/
private def upper (t b c : ℚ) : ℚ :=
  if t ≤ 0 then 0 else if b ≤ 0 then 1 else if c ≤ 0 then t / b
  else min (t / b) (t ^ 2 / (2 * b * c))

private theorem le_upper {F : ℝ → ℝ} {b c x : ℝ} (hF : TailBounds F b c)
    {t B C : ℚ} (ht : x ≤ t) (hb : (B : ℝ) ≤ b) (hc : (C : ℝ) ≤ c) :
    F x ≤ (upper t B C : ℝ) := by
  apply (hF.mono ht).trans
  unfold upper
  split_ifs with hz hB hC
  · exact_mod_cast hF.zero t (by exact_mod_cast hz)
  · exact_mod_cast hF.one t
  all_goals
    have ht' : 0 ≤ (t : ℝ) := by exact_mod_cast (lt_of_not_ge hz).le
    have hB' : 0 < (B : ℝ) := by exact_mod_cast lt_of_not_ge hB
    have hlin := (hF.linear t ht' (hB'.trans_le hb)).trans (div_le_div_of_nonneg_left ht' hB' hb)
  · exact_mod_cast hlin
  · have hC' : 0 < (C : ℝ) := by exact_mod_cast lt_of_not_ge hC
    have hbpos : 0 < b := hB'.trans_le hb
    have hden : 2 * (B : ℝ) * C ≤ 2 * b * c := by gcongr
    have hquad := (hF.quadratic t ht' (hB'.trans_le hb) (hC'.trans_le hc)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)
    simpa only [pow_two, Rat.cast_min, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using
      le_min hlin hquad

private def excluded (A B C : Interval) : Prop :=
  A.hi < B.lo ∨ B.hi < C.lo ∨
  (0 ≤ A.lo ∧ 0 ≤ B.lo ∧ 0 ≤ C.lo ∧ 1 < A.lo ^ 2 + B.lo ^ 2 + C.lo ^ 2) ∨
  A.hi ^ 2 + B.hi ^ 2 + C.hi ^ 2 < 1

private instance (A B C : Interval) : Decidable (excluded A B C) := by
  unfold excluded; infer_instance

private def passes (A B C : Interval) : Prop :=
  excluded A B C ∨ 9 / 10 ≤ A.lo ∨
  (let s := B.hi + C.hi
   let tail := fun t => upper t B.lo C.lo
   A.hi + tail ((s - A.lo) / 2 + 1 / 8) + tail ((s - 3 * A.lo) / 4 + 3 / 8) ≤ 1 ∧
   A.hi + tail ((3 * s - A.lo) / 4 - 3 / 8) + tail (7 / 8 - A.lo) ≤ 1 ∧
   2 / 3 * A.hi + tail (1 - A.lo) + tail ((s - A.lo) / 2) ≤ 1)

private instance (A B C : Interval) : Decidable (passes A B C) := by unfold passes; infer_instance

private def both (f : Bool → Bool) : Bool := f false && f true

private def cover (test : Interval → Interval → Interval → Bool) :
    ℕ → Interval → Interval → Interval → Bool
  | 0, A, B, C => test A B C
  | d + 1, A, B, C => test A B C ||
      both (fun i => both (fun j => both (fun l => cover test d (A.half i) (B.half j) (C.half l))))

private def unit : Interval := ⟨0, 1⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Reduce all branches of the finite subdivision in the kernel.
private theorem covered : cover (fun A B C => decide (passes A B C)) 7 unit unit unit = true := by
  decide +kernel

private def Bounds (F : ℝ → ℝ) (a b c : ℝ) : Prop :=
  (∀ x, (a + b + c) / 2 - 1 / 8 ≤ x → x ≤ 7 / 8 → a + F (b + c - x) + F (x - a) ≤ 1) ∧
  2 / 3 * a + F (1 - a) + F ((b + c - a) / 2) ≤ 1

private theorem not_excluded {a b c : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) {A B C : Interval}
    (hA : A.contains a) (hB : B.contains b) (hC : C.contains c) : ¬ excluded A B C := by
  obtain ⟨al, au⟩ := hA
  obtain ⟨bl, bu⟩ := hB
  obtain ⟨cl, cu⟩ := hC
  rintro (h | h | ⟨ha₀, hb₀, hc₀, h⟩ | h)
  · have : (A.hi : ℝ) < B.lo := by exact_mod_cast h
    linarith
  · have : (B.hi : ℝ) < C.lo := by exact_mod_cast h
    linarith
  · have hs : (1 : ℝ) < (A.lo : ℝ) ^ 2 + (B.lo : ℝ) ^ 2 + (C.lo : ℝ) ^ 2 := by
      simpa only [pow_two, Rat.cast_add, Rat.cast_mul, Rat.cast_one] using
        (Rat.cast_lt (K := ℝ)).2 h
    have hlow : (A.lo : ℝ) ^ 2 + (B.lo : ℝ) ^ 2 + (C.lo : ℝ) ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
      have ha' : (0 : ℝ) ≤ A.lo := by exact_mod_cast ha₀
      have hb' : (0 : ℝ) ≤ B.lo := by exact_mod_cast hb₀
      have hc' : (0 : ℝ) ≤ C.lo := by exact_mod_cast hc₀
      gcongr
    linarith
  · have hs : (A.hi : ℝ) ^ 2 + (B.hi : ℝ) ^ 2 + (C.hi : ℝ) ^ 2 < 1 := by
      simpa only [pow_two, Rat.cast_add, Rat.cast_mul, Rat.cast_one] using
        (Rat.cast_lt (K := ℝ)).2 h
    have hhi : a ^ 2 + b ^ 2 + c ^ 2 ≤ (A.hi : ℝ) ^ 2 + (B.hi : ℝ) ^ 2 + (C.hi : ℝ) ^ 2 := by
      have hb := hc0.trans hcb
      have ha' := hb.trans hba
      gcongr
    linarith

private theorem passes_sound {a b c : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) (ha : a < 9 / 10)
    {F : ℝ → ℝ} (hF : TailBounds F b c) {A B C : Interval}
    (hA : A.contains a) (hB : B.contains b) (hC : C.contains c)
    (h : passes A B C) : Bounds F a b c := by
  have hout := not_excluded hc0 hcb hba hunit hA hB hC
  obtain ⟨al, au⟩ := hA
  obtain ⟨bl, bu⟩ := hB
  obtain ⟨cl, cu⟩ := hC
  rcases h with h | h | ⟨h₁, h₂, h₃⟩
  · exact (hout h).elim
  · have : (9 / 10 : ℝ) ≤ A.lo := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h
    linarith
  · have bound {t : ℚ} {x : ℝ} (hx : x ≤ t) := le_upper hF hx bl cl
    constructor
    · intro x hl hu
      by_cases hmid : x ≤ (a + b + c) / 4 + 3 / 8
      · refine (add_le_add (add_le_add au (bound (t := (B.hi + C.hi - A.lo) / 2 + 1 / 8) ?_))
          (bound (t := (B.hi + C.hi - 3 * A.lo) / 4 + 3 / 8) ?_)).trans ?_
        · push_cast; linarith
        · push_cast; linarith
        · exact_mod_cast h₁
      · refine (add_le_add (add_le_add au (bound (t := (3 * (B.hi + C.hi) - A.lo) / 4 - 3 / 8) ?_))
          (bound (t := 7 / 8 - A.lo) ?_)).trans ?_
        · push_cast; linarith
        · push_cast; linarith
        · exact_mod_cast h₂
    · refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left au (by norm_num : (0 : ℝ) ≤ 2 / 3))
        (bound (t := 1 - A.lo) ?_)) (bound (t := (B.hi + C.hi - A.lo) / 2) ?_)).trans ?_
      · push_cast; linarith
      · push_cast; linarith
      · have hr := (Rat.cast_le (K := ℝ)).2 h₃
        push_cast at hr
        exact hr

private theorem both_spec {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  cases b
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

private theorem cover_sound {test : Interval → Interval → Interval → Bool} {a b c : ℝ} {P : Prop}
    (hs : ∀ {A B C : Interval}, A.contains a → B.contains b → C.contains c → test A B C = true → P)
    (d : ℕ) {A B C : Interval} (hA : A.contains a) (hB : B.contains b) (hC : C.contains c)
    (h : cover test d A B C = true) : P := by
  induction d generalizing A B C with
  | zero => exact hs hA hB hC h
  | succ d ih =>
    rcases Bool.or_eq_true_iff.mp h with hp | hsplit
    · exact hs hA hB hC hp
    · obtain ⟨i, hi⟩ := Interval.exists_half hA
      obtain ⟨j, hj⟩ := Interval.exists_half hB
      obtain ⟨l, hl⟩ := Interval.exists_half hC
      exact ih hi hj hl (both_spec (both_spec (both_spec hsplit i) j) l)

private theorem bounds {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) {F : ℝ → ℝ} (hF : TailBounds F b c) :
    Bounds F a b c := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  by_cases h : a < 9 / 10
  · apply cover_sound (test := fun A B C => decide (passes A B C))
      (fun hA hB hC hp => passes_sound hc hcb hba hu h hF hA hB hC (of_decide_eq_true hp)) 7
      (A := unit) (B := unit) (C := unit) _ _ _ covered
    · simpa [Interval.contains, unit] using And.intro ha ha₁
    · simpa [Interval.contains, unit] using And.intro hb (hba.trans ha₁)
    · simpa [Interval.contains, unit] using And.intro hc ((hcb.trans hba).trans ha₁)
  · have hbig := le_of_not_gt h
    have hs : (b + c) ^ 2 ≤ 38 / 100 := by
      have hs := mul_nonneg (sub_nonneg.mpr hbig) (show 0 ≤ a + 9 / 10 by positivity)
      nlinarith [sq_nonneg (b - c)]
    have hbc : b + c ≤ 5 / 8 := by
      by_contra! ht
      nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < b + c + 5 / 8 by positivity)]
    constructor
    · intro x hl hx
      linarith [hF.zero (b + c - x) (by linarith), hF.zero (x - a) (by linarith)]
    · have hsq : (3 * (1 - a)) ^ 2 ≤ b ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ 19 * a - 17 by linarith),
          mul_nonneg (sub_nonneg.mpr hcb) (add_nonneg hb hc)]
      have h₃ := (sq_le_sq₀ (by linarith : 0 ≤ 3 * (1 - a)) hb).mp hsq
      have htail : F (1 - a) ≤ 1 / 3 := by
        rcases eq_or_lt_of_le hb with hzero | hpos
        · linarith [hF.zero (1 - a) (by linarith)]
        · apply (hF.linear _ (by linarith) hpos).trans
          apply (div_le_iff₀ hpos).mpr
          linarith
      linarith [hF.zero ((b + c - a) / 2) (by linarith)]

/-- Bound both tails throughout the height range in equation (11). -/
theorem tails_le {a b c x : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) {F : ℝ → ℝ} (hF : TailBounds F b c)
    (hl : (a + b + c) / 2 - 1 / 8 ≤ x) (hx : x ≤ 7 / 8) :
    a + F (b + c - x) + F (x - a) ≤ 1 := (bounds hc hcb hba hu hF).1 x hl hx

/-- The weaker area threshold at the middle plane of the side-two container. -/
theorem midplane_tails_le {a b c x : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) {F : ℝ → ℝ} (hF : TailBounds F b c)
    (hl : a + b + c - 1 ≤ x) (hx : x ≤ 1) :
    2 / 3 * a + F (b + c - x) + F (x - a) ≤ 1 := by
  have h := (bounds hc hcb hba hu hF).2
  by_cases hm : x ≤ (a + b + c) / 2
  · linarith [hF.mono (show b + c - x ≤ 1 - a by linarith),
      hF.mono (show x - a ≤ (b + c - a) / 2 by linarith)]
  · linarith [hF.mono (show b + c - x ≤ (b + c - a) / 2 by linarith),
      hF.mono (show x - a ≤ 1 - a by linarith)]

/-- Lower bound on the section at a depth of at least one half, away from the
central eighth. The eight height intervals allow the two tails to be bounded together. -/
private def capSlice (A B C : Interval) (n : Fin 8) : Prop :=
  let d := (4 + (n.val : ℚ)) / 32
  let s := B.hi + C.hi
  (A.hi + s) / 2 < 1 / 2 + d ∨
    3 * A.hi ≤ (3 + 8 * d) * (1 - upper (min (s - 1 / 2) ((s - A.lo) / 2 + d + 1 / 32)) B.lo C.lo
      - upper ((s - A.lo) / 2 - d) B.lo C.lo)

private instance (A B C : Interval) (n : Fin 8) : Decidable (capSlice A B C n) := by
  unfold capSlice; infer_instance

private def capTest (A B C : Interval) : Bool :=
  decide (excluded A B C) || decide (∀ n : Fin 8, capSlice A B C n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Check all orientation boxes and height intervals for the cap estimate in the kernel.
private theorem covers_cap : cover capTest 7 unit unit unit = true := by decide +kernel

private theorem cap_bin {s : ℝ} (hl : 1 / 8 ≤ s) (hu : s ≤ 3 / 8) :
    ∃ n : Fin 8, (4 + (n.val : ℝ)) / 32 ≤ s ∧ s ≤ (4 + (n.val : ℝ)) / 32 + 1 / 32 := by
  by_cases he : s = 3 / 8
  · exact ⟨7, by norm_num [he], by norm_num [he]⟩
  let m := Nat.floor (32 * s - 4)
  have hlow : (m : ℝ) ≤ 32 * s - 4 := Nat.floor_le (by linarith)
  have hhigh : 32 * s - 4 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt := lt_of_le_of_ne hu he
  have hm : m < 8 := by exact_mod_cast (show (m : ℝ) < 8 by linarith)
  exact ⟨⟨m, hm⟩, by change (4 + (m : ℝ)) / 32 ≤ s; linarith,
    by change s ≤ (4 + (m : ℝ)) / 32 + 1 / 32; linarith⟩

theorem cap_tails_le {a b c s : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) {F : ℝ → ℝ} (hF : TailBounds F b c)
    (hs : 1 / 8 ≤ s) (hs' : s ≤ 3 / 8) (hx : 1 / 2 ≤ (a + b + c) / 2 - s) :
    3 * a ≤ (3 + 8 * s) * (1 - F ((b + c - a) / 2 + s) - F ((b + c - a) / 2 - s)) := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  obtain ⟨n, hn, hn'⟩ := cap_bin hs hs'
  apply cover_sound (test := capTest) (d := 7) (A := unit) (B := unit) (C := unit)
    (a := a) (b := b) (c := c) _
    (by simpa [unit, Interval.contains] using And.intro ha ha₁)
    (by simpa [unit, Interval.contains] using And.intro hb (hba.trans ha₁))
    (by simpa [unit, Interval.contains] using And.intro hc ((hcb.trans hba).trans ha₁)) covers_cap
  intro A B C hA hB hC hp
  have hout := not_excluded hc hcb hba hu hA hB hC
  have hall : ∀ n : Fin 8, capSlice A B C n := by
    simpa [capTest, hout] using hp
  rcases hall n with hempty | hpass
  · have h := (Rat.cast_lt (K := ℝ)).2 hempty
    push_cast at h
    linarith [hA.2, hB.2, hC.2]
  · let d := (4 + (n.val : ℚ)) / 32
    let r := B.hi + C.hi
    let U := upper (min (r - 1 / 2) ((r - A.lo) / 2 + d + 1 / 32)) B.lo C.lo
    let V := upper ((r - A.lo) / 2 - d) B.lo C.lo
    have h₁ : F ((b + c - a) / 2 + s) ≤ (U : ℝ) := by
      apply le_upper hF _ hB.1 hC.1
      dsimp only [r, d]
      push_cast
      apply le_min <;> linarith [hB.2, hC.2, hA.1]
    have h₂ : F ((b + c - a) / 2 - s) ≤ (V : ℝ) := by
      apply le_upper hF _ hB.1 hC.1
      dsimp only [r, d]
      push_cast
      linarith [hB.2, hC.2, hA.1]
    change 3 * A.hi ≤ (3 + 8 * d) * (1 - U - V) at hpass
    have hp' : 3 * (A.hi : ℝ) ≤ (3 + 8 * (d : ℝ)) * (1 - (U : ℝ) - (V : ℝ)) := by
      exact_mod_cast hpass
    have hd : 0 ≤ (d : ℝ) := by dsimp [d]; positivity
    have hds : (d : ℝ) ≤ s := by simpa [d] using hn
    have hUV : 0 ≤ 1 - (U : ℝ) - (V : ℝ) := by
      by_contra! hn
      have hneg := mul_neg_of_pos_of_neg (show 0 < 3 + 8 * (d : ℝ) by positivity) hn
      linarith [hA.2]
    calc
      _ ≤ (3 + 8 * (d : ℝ)) * (1 - (U : ℝ) - (V : ℝ)) := by linarith [hA.2]
      _ ≤ (3 + 8 * s) * (1 - F ((b + c - a) / 2 + s) - F ((b + c - a) / 2 - s)) := by
        apply mul_le_mul (by linarith) (by linarith) hUV (by linarith)

end SectionArea
end SquarePacking.CubePacking
