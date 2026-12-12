module

public import SquarePacking.CubePacking.GridCover.Phases

/-! # Rational covers for weighted horizontal sections

The three subdivision coordinates are the two smaller vertical components and
the bottom height. Only the leaves use the order of the components to tighten
the box. Bounds for the largest component are checked by squaring.
-/

@[expose] public section
namespace SquarePacking.CubePacking.GridPlanes

structure Box where
  bLo : ℚ
  bHi : ℚ
  cLo : ℚ
  cHi : ℚ
  hLo : ℚ
  hHi : ℚ

def initialBox (k : ℕ) : Box :=
  ⟨1 / 1000, 71 / 100, 0, 58 / 100, 0, ((k : ℚ) - 1) / 2⟩

def Box.tighten (B : Box) : Box :=
  { B with bLo := max B.bLo B.cLo, cHi := min B.cHi B.bHi }

/-- The ordering or the unit norm already excludes this box. -/
def Box.excluded (B : Box) : Prop :=
  0 ≤ B.bLo ∧ 0 ≤ B.cLo ∧
    (B.bHi < B.bLo ∨ B.cHi < B.cLo ∨ 1 < 2 * B.bLo ^ 2 + B.cLo ^ 2)

/-- Rational witnesses enclose the largest component. An empty interval or a
bottom height above the reflected range closes the leaf without an area test. -/
def Box.accepts (B : Box) (k : ℕ) (aLo aHi : ℚ) : Prop :=
  0 ≤ B.bLo ∧ 0 ≤ B.cLo ∧ 0 ≤ aHi ∧
  (aLo ≤ B.bLo ∨ aLo ^ 2 + B.bHi ^ 2 + B.cHi ^ 2 ≤ 1) ∧
  1 ≤ aHi ^ 2 + B.bLo ^ 2 + B.cLo ^ 2 ∧
  (aHi < aLo ∨ (k : ℚ) < 2 * B.hLo + aLo + B.bLo + B.cLo ∨
    10000 * aHi ≤ ∑ p ∈ Finset.range (100 * k + 1), (weight k p : ℚ) *
      rationalBandLower B.bLo B.bHi B.cLo B.cHi (p / 100 - B.hHi) (p / 100 - B.hLo - aLo))

/-- A finite binary subdivision. Both children contain the cutting plane. -/
inductive Covered (k : ℕ) : Box → Prop where
  | excluded {B : Box} (test : B.tighten.excluded) : Covered k B
  | leaf {B : Box} (aLo aHi : ℚ) (test : B.tighten.accepts k aLo aHi) : Covered k B
  | splitB {B : Box} (m : ℚ) (left : Covered k { B with bHi := m })
      (right : Covered k { B with bLo := m }) : Covered k B
  | splitC {B : Box} (m : ℚ) (left : Covered k { B with cHi := m })
      (right : Covered k { B with cLo := m }) : Covered k B
  | splitH {B : Box} (m : ℚ) (left : Covered k { B with hHi := m })
      (right : Covered k { B with hLo := m }) : Covered k B

noncomputable section

def Box.contains (B : Box) (b c h : ℝ) : Prop :=
  (B.bLo : ℝ) ≤ b ∧ b ≤ B.bHi ∧ (B.cLo : ℝ) ≤ c ∧ c ≤ B.cHi ∧ (B.hLo : ℝ) ≤ h ∧ h ≤ B.hHi

private theorem Box.tighten_contains {B : Box} {b c h : ℝ} (mem : B.contains b c h)
    (hcb : c ≤ b) : B.tighten.contains b c h := by
  obtain ⟨bl, bu, cl, cu, hl, hu⟩ := mem
  simp only [contains, tighten, Rat.cast_max, Rat.cast_min]
  exact ⟨max_le bl (cl.trans hcb), bu, cl, le_min cu (hcb.trans bu), hl, hu⟩

private theorem Box.excluded_false {B : Box} {a b c h : ℝ} (test : B.excluded)
    (mem : B.contains b c h) (hba : b ≤ a) (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1) : False := by
  obtain ⟨hb, hc, bad⟩ := test
  obtain ⟨bl, bu, cl, cu, _⟩ := mem
  rcases bad with bad | bad | bad
  · exact (Rat.cast_lt.mpr bad).not_ge (bl.trans bu)
  · exact (Rat.cast_lt.mpr bad).not_ge (cl.trans cu)
  · have lt : 1 < 2 * (B.bLo : ℝ) ^ 2 + (B.cLo : ℝ) ^ 2 := by exact_mod_cast bad
    have nonneg : 0 ≤ (B.bLo : ℝ) := Rat.cast_nonneg.mpr hb
    linarith only [lt, unit, pow_le_pow_left₀ nonneg (bl.trans hba) 2,
      pow_le_pow_left₀ nonneg bl 2, pow_le_pow_left₀ (Rat.cast_nonneg.mpr hc) cl 2]

private theorem Box.accepts_sound {B : Box} {k : ℕ} {aLo aHi : ℚ} {a b c h : ℝ}
    (test : B.accepts k aLo aHi) (mem : B.contains b c h)
    (hba : b ≤ a) (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1) (top : 2 * h + a + b + c ≤ k) :
    10000 * a ≤ bandMass k a b c h := by
  obtain ⟨hb, hc, hi, lower, upper, done⟩ := test
  obtain ⟨bl, bu, cl, cu, hl, hu⟩ := mem
  have b₀ : 0 ≤ (B.bLo : ℝ) := Rat.cast_nonneg.mpr hb
  have c₀ : 0 ≤ (B.cLo : ℝ) := Rat.cast_nonneg.mpr hc
  have ha := (b₀.trans bl).trans hba
  have al : (aLo : ℝ) ≤ a := by
    rcases lower with lo | lo
    · exact (Rat.cast_le.mpr lo).trans (bl.trans hba)
    · have bound : (aLo : ℝ) ^ 2 + (B.bHi : ℝ) ^ 2 + (B.cHi : ℝ) ^ 2 ≤ 1 := by
        exact_mod_cast lo
      rcases le_total (aLo : ℝ) 0 with neg | pos
      · exact neg.trans ha
      apply (sq_le_sq₀ pos ha).mp
      linarith only [unit, bound, pow_le_pow_left₀ (b₀.trans bl) bu 2,
        pow_le_pow_left₀ (c₀.trans cl) cu 2]
  have au : a ≤ (aHi : ℝ) := by
    have bound : 1 ≤ (aHi : ℝ) ^ 2 + (B.bLo : ℝ) ^ 2 + (B.cLo : ℝ) ^ 2 := by
      exact_mod_cast upper
    apply (sq_le_sq₀ ha (Rat.cast_nonneg.mpr hi)).mp
    linarith only [unit, bound, pow_le_pow_left₀ b₀ bl 2, pow_le_pow_left₀ c₀ cl 2]
  rcases done with empty | tall | paid
  · exact ((Rat.cast_lt.mpr empty).not_ge (al.trans au)).elim
  · have lt : (k : ℝ) < 2 * B.hLo + (aLo : ℝ) + B.bLo + B.cLo := by exact_mod_cast tall
    linarith only [lt, top, hl, al, bl, cl]
  · exact band_mass_of_box hb hc al au bl bu cl cu hl hu paid

/-- Each real parameter tuple in the box is covered, including all split boundaries. -/
theorem Covered.sound {k : ℕ} {B : Box} (cover : Covered k B) {a b c h : ℝ}
    (mem : B.contains b c h) (hcb : c ≤ b) (hba : b ≤ a)
    (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1) (top : 2 * h + a + b + c ≤ k) :
    10000 * a ≤ bandMass k a b c h := by
  induction cover with
  | excluded test => exact (Box.excluded_false test (Box.tighten_contains mem hcb) hba unit).elim
  | leaf _ _ test => exact Box.accepts_sound test (Box.tighten_contains mem hcb) hba unit top
  | splitB m _ _ left right =>
    obtain ⟨bl, bu, rest⟩ := mem
    rcases le_total b (m : ℝ) with h | h
    · exact left ⟨bl, h, rest⟩
    · exact right ⟨h, bu, rest⟩
  | splitC m _ _ left right =>
    obtain ⟨bl, bu, cl, cu, rest⟩ := mem
    rcases le_total c (m : ℝ) with h | h
    · exact left ⟨bl, bu, cl, h, rest⟩
    · exact right ⟨bl, bu, h, cu, rest⟩
  | splitH m _ _ left right =>
    obtain ⟨bl, bu, cl, cu, hl, hu⟩ := mem
    rcases le_total h (m : ℝ) with h | h
    · exact left ⟨bl, bu, cl, cu, hl, h⟩
    · exact right ⟨bl, bu, cl, cu, h, hu⟩

theorem initialBox_contains {k : ℕ} {a b c h : ℝ} (hc : 0 ≤ c) (hb : 1 / 1000 ≤ b)
    (hcb : c ≤ b) (hba : b ≤ a) (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hh : 0 ≤ h) (top : 2 * h + a + b + c ≤ k) : (initialBox k).contains b c h := by
  have b₀ := hc.trans hcb
  have a₀ := b₀.trans hba
  have ab := pow_le_pow_left₀ b₀ hba 2
  have bc := pow_le_pow_left₀ hc hcb 2
  have span : 1 ≤ a + b + c := by
    by_contra! small
    have prod := mul_pos (sub_pos.mpr small) (show 0 < 1 + (a + b + c) by positivity)
    nlinarith only [prod, unit, mul_nonneg a₀ b₀, mul_nonneg a₀ hc, mul_nonneg b₀ hc]
  simp only [Box.contains, initialBox]
  push_cast
  refine ⟨hb, ?_, hc, ?_, hh, ?_⟩
  · apply (sq_le_sq₀ b₀ (by norm_num)).mp
    linarith only [unit, ab, sq_nonneg c]
  · apply (sq_le_sq₀ hc (by norm_num)).mp
    linarith only [unit, ab, bc]
  · linarith only [span, top]

/-- A finite rational cover supplies the entire interval for the selected side. -/
theorem minimumSide_eq_of_cover {k n : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8)
    (hn : firstCount k ≤ n) (hmax : n ≤ k ^ 3)
    (cover : Covered k (initialBox k)) : minimumSide n = k := by
  apply minimumSide_eq_of_large_tilt_boxes hk hk' hn hmax
  intro a b c h hc hb hcb hba unit hh top
  exact cover.sound (initialBox_contains hc hb hcb hba unit hh top) hcb hba unit top

/-- The same finite cover gives a lower bound on the number of deletions that
still force the integer side. This gives 6, 7, 7, 8 and 8 at sides 4 through 8. -/
theorem cStar_lower_of_cover {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8)
    (cover : Covered k (initialBox k)) : k ^ 3 - firstCount k ≤ cStar k := by
  have fits : firstCount k ≤ k ^ 3 := by interval_cases k <;> decide
  apply (le_cStar_iff (by omega : 0 < k) (Nat.sub_le _ _)).mpr
  rw [Nat.sub_sub_self fits]
  exact minimumSide_eq_of_cover hk hk' le_rfl fits cover

end
end SquarePacking.CubePacking.GridPlanes
