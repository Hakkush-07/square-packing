module

public import SquarePacking.CubePacking.DichotomyGrid
public import SquarePacking.CubePacking.DichotomyTests

/-! # Soundness and coverage of the orientation boxes -/

@[expose] public section

namespace SquarePacking.CubePacking.Dichotomy

/-- Each orientation falls in the full-parallelogram case, has enough score at
the bottom endpoint, or has a square capacity that covers the remaining heights. -/
def Outcome (a b c : ℝ) : Prop :=
  9 / 10 ≤ a ∨ ScoreTest a b c (a + b + c - 1) ∨
    ∃ k, Supports ![a, b, c] k ∧ 7 / 4 - (a + b + c) ≤ k ∧
      (1 / 4 ≤ k ∨ ScoreTest a b c ((a + b + c) / 2 - 1 / 8 + k / 2))

namespace Box

def contains (q : Box) (b c : ℝ) : Prop :=
  q.i ≤ b * q.n ∧ b * q.n ≤ (q.i : ℝ) + 1 ∧ q.j ≤ c * q.n ∧ c * q.n ≤ (q.j : ℝ) + 1

private theorem scale_pos {q : Box} (hn : 0 < q.n) : 0 < (q.scale : ℝ) := by
  simp only [scale, Nat.cast_mul, Nat.cast_ofNat]
  positivity

private theorem axis_bounds {q : Box} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hrect : q.contains b c) (hok : q.boundsOK = true) :
    ((q.aLo : ℝ) ≤ a * q.scale ∧ a * q.scale ≤ q.aHi) ∧
    ((q.bLo : ℝ) ≤ b * q.scale ∧ b * q.scale ≤ q.bHi) ∧
    ((q.cLo : ℝ) ≤ c * q.scale ∧ c * q.scale ≤ q.cHi) := by
  obtain ⟨hil, hiu, hjl, hju⟩ := hrect
  have hB : (q.bLo : ℝ) ≤ b * q.scale ∧ b * q.scale ≤ q.bHi := by
    simp only [bHi, bLo, scale, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> linarith
  have hC : (q.cLo : ℝ) ≤ c * q.scale ∧ c * q.scale ≤ q.cHi := by
    simp only [cHi, cLo, scale, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> linarith
  refine ⟨⟨?_, ?_⟩, hB, hC⟩
  all_goals
    have hs : (a * q.scale) ^ 2 + (b * q.scale) ^ 2 + (c * q.scale) ^ 2 = (q.scale : ℝ) ^ 2 := by
      linear_combination (q.scale : ℝ) ^ 2 * hu
    simp only [boundsOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  · rcases hok.1 with hzero | hlow
    · rw [hzero, Nat.cast_zero]; positivity
    · have h₁ : (q.aLo : ℝ) ^ 2 + (q.bHi : ℝ) ^ 2 + (q.cHi : ℝ) ^ 2 ≤ (q.scale : ℝ) ^ 2 := by
        exact_mod_cast hlow
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
      linarith only [h₁, hs, pow_le_pow_left₀ (by positivity) hB.2 2,
        pow_le_pow_left₀ (by positivity) hC.2 2]
  · have h₂ : (q.scale : ℝ) ^ 2 ≤ (q.aHi : ℝ) ^ 2 + (q.bLo : ℝ) ^ 2 + (q.cLo : ℝ) ^ 2 := by
      exact_mod_cast hok.2
    apply (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).mp
    linarith only [h₂, hs, pow_le_pow_left₀ (Nat.cast_nonneg _) hB.1 2,
      pow_le_pow_left₀ (Nat.cast_nonneg _) hC.1 2]

private theorem terminal_sound {q : Box} {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hn : 0 < q.n) (hrect : q.contains b c)
    (ht : q.terminal = true) : Outcome a b c := by
  have hd := scale_pos hn
  have hb := hc.le.trans hcb
  have ha := hb.trans hba
  simp only [terminal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at ht
  obtain ⟨bounds, hcase⟩ := ht
  obtain ⟨hA, hB, hC⟩ := axis_bounds ha hb hc.le hu hrect bounds
  let d : ℝ := q.scale
  have env (k r : ℤ) (i : Variable) : (q.intervals k r i).encloses
      (scaled a b c d (k / d) (r / d) i) := by
    cases i
    · change ((q.aLo : ℤ) : ℝ) ≤ a * d ∧ a * d ≤ ((q.aHi : ℤ) : ℝ)
      simpa only [Int.cast_natCast] using hA
    · change ((q.bLo : ℤ) : ℝ) ≤ b * d ∧ b * d ≤ ((q.bHi : ℤ) : ℝ)
      simpa only [Int.cast_natCast] using hB
    · change ((q.cLo : ℤ) : ℝ) ≤ c * d ∧ c * d ≤ ((q.cHi : ℤ) : ℝ)
      simpa only [Int.cast_natCast] using hC
    · change ((q.scale : ℤ) : ℝ) ≤ d ∧ d ≤ ((q.scale : ℤ) : ℝ)
      simp only [Int.cast_natCast, d, le_refl, and_self]
    · change (k : ℝ) ≤ k / d * d ∧ k / d * d ≤ k
      rw [div_mul_cancel₀ _ hd.ne']
      exact ⟨le_rfl, le_rfl⟩
    · change (r : ℝ) ≤ r / d * d ∧ r / d * d ≤ r
      rw [div_mul_cancel₀ _ hd.ne']
      exact ⟨le_rfl, le_rfl⟩
  have accepted (T : Test) (w : ℤ × ℤ) (hw : q.accepts T w = true)
      (make : ∀ {k r : ℝ}, T.holds (scaled a b c d k r) → Supports ![a, b, c] k) :
      ∃ k, Supports ![a, b, c] k ∧ 7 / 4 - (a + b + c) ≤ k ∧
        (1 / 4 ≤ k ∨ ScoreTest a b c ((a + b + c) / 2 - 1 / 8 + k / 2)) := by
    obtain ⟨hs, he⟩ := Bool.and_eq_true_iff.mp hw
    exact ⟨w.1 / d, make (Test.sound (env w.1 w.2) hs),
      enough_sound hd (Test.sound (env w.1 w.2) he)⟩
  rcases hcase with ho | ho | hflat | hbottom | halign | hdiag
  · have hl : (q.aHi : ℝ) < q.bLo := by exact_mod_cast ho
    exfalso
    linarith only [hl, hA.2, hB.1, mul_le_mul_of_nonneg_right hba hd.le]
  · have hl : (q.bHi : ℝ) < q.cLo := by exact_mod_cast ho
    exfalso
    linarith only [hl, hB.2, hC.1, mul_le_mul_of_nonneg_right hcb hd.le]
  · left
    have hh : 9 * (q.scale : ℝ) ≤ 10 * (q.aLo : ℝ) := by exact_mod_cast hflat
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith only [hh, hA.1]
  · exact Or.inr (Or.inl (bottom_sound hd (Test.sound (env 0 0) hbottom)))
  · exact Or.inr (Or.inr (accepted aligned _ halign
      (fun h => (aligned_sound hd h).supports hc hcb hba hu)))
  · exact Or.inr (Or.inr (accepted diagonal _ hdiag
      (fun h => (diagonal_sound hd h).supports hc hcb hba hu)))

private theorem bisect {x : ℝ} {i n : ℕ} (hl : i ≤ x * n) (hu : x * n ≤ (i : ℝ) + 1) :
    ∃ side : Bool, ((2 * i + side.toNat : ℕ) : ℝ) ≤ x * (2 * n : ℕ) ∧
      x * (2 * n : ℕ) ≤ ((2 * i + side.toNat : ℕ) : ℝ) + 1 := by
  by_cases h : 2 * (x * n) ≤ 2 * i + 1
  · refine ⟨false, ?_⟩
    simp only [Bool.toNat_false, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> linarith
  · refine ⟨true, ?_⟩
    simp only [Bool.toNat_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    constructor <;> linarith

theorem cover_sound {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) {q : Box} (hn : 0 < q.n) (hrect : q.contains b c)
    {depth : ℕ} (ht : cover depth q = true) : Outcome a b c := by
  induction depth generalizing q with
  | zero => exact terminal_sound hc hcb hba hu hn hrect ht
  | succ n ih =>
    obtain ht | hs := Bool.or_eq_true_iff.mp ht
    · exact terminal_sound hc hcb hba hu hn hrect ht
    · obtain ⟨hbl, hbu, hcl, hcu⟩ := hrect
      obtain ⟨i, hi, hi'⟩ := bisect hbl hbu
      obtain ⟨j, hj, hj'⟩ := bisect hcl hcu
      apply ih (q := q.child i j) (show 0 < 2 * q.n by omega) ⟨hi, hi', hj, hj'⟩
      simp only [Bool.and_eq_true] at hs
      cases i <;> cases j
      · exact hs.1.1.1
      · exact hs.1.1.2
      · exact hs.1.2
      · exact hs.2

end Box
end SquarePacking.CubePacking.Dichotomy
