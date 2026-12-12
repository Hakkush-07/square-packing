module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Parameters

/-! # Chords with one transverse offset as large as one fifth -/

-- The external check is an explicit hypothesis with no global instance.
set_option linter.concreteInstances false

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique
noncomputable section
open TwentyTwo

private theorem choice (x : ℝ) : ∃ i : ℝ, (i = -1 ∨ i = 1) ∧ i * x = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, .inr rfl, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-1, .inl rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩

private theorem options [Certificate] {a b g i : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (hi : i = -1 ∨ i = 1) :
    ∃ j : ℝ, (j = -1 ∨ j = 1) ∧ 0 ≤ extra i j a b g := by
  have h : 0 ≤ extra i (-1) a b g ∨ 0 ≤ extra i 1 a b g := by
    rcases hi with rfl | rfl
    · exact minus a b g ha hb hg
    · exact plus a b g ha hb hg
  exact h.elim (fun t => ⟨_, .inl rfl, t⟩) (fun t => ⟨_, .inr rfl, t⟩)

private theorem wide [Certificate] {A B U V c s : ℝ} (ab : Circle A B) (uv : Circle U V)
    (cs : Circle c s) (hw : 8 / 5 ≤ s * A + |c * A * U - B * V| + |c * A * V + B * U|) :
    B/5 + A*(1 - (s*B + |B*c*U+A*V| + |B*c*V-A*U|)/2) + 83/100*s*U*V ≤ (U+V)/2 := by
  obtain ⟨a, ha, _, hA, hB⟩ := ab.parameter
  obtain ⟨b, hb, _, hU, hV⟩ := uv.parameter
  obtain ⟨g, hg, _, hc, hs⟩ := cs.parameter
  obtain ⟨i, hi, he⟩ := choice (c * A * U - B * V)
  obtain ⟨j, hj, ok⟩ := options ha hb hg hi
  have h1 : j * (B * c * V - A * U) ≤ |B * c * V - A * U| := by
    rcases hj with rfl | rfl
    · simpa using neg_le_abs (B * c * V - A * U)
    · simpa using le_abs_self (B * c * V - A * U)
  have h2 := le_abs_self (B * c * U + A * V)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 h1) ab.left
  rw [← he, abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg cs.left ab.left) uv.right)
    (mul_nonneg ab.right uv.left))] at hw
  simp only [extra, hA, hB, hU, hV, hc, hs] at ok
  have hp := mul_pos (mul_pos (sq_pos_of_pos (denom_pos a)) (sq_pos_of_pos (denom_pos b)))
    (denom_pos g)
  apply le_of_mul_le_mul_left _ hp
  linarith only [ok, mul_le_mul_of_nonneg_left hw hp.le, mul_le_mul_of_nonneg_left h3 hp.le]

private theorem signs [Certificate] {D L U V c s : ℝ} (ab : Circle |D| |L|) (uv : Circle U V)
    (cs : Circle c s) (hw : 8 / 5 ≤ s * |D| + |c * D * U - L * V| + |c * D * V + L * U|) :
    |L|/5 + |D| * (1 - (s*|L| + |L*c*U+D*V| + |L*c*V-D*U|)/2) + 83/100*s*U*V ≤
      (U + V) / 2 := by
  have vu : Circle V U := ⟨uv.right, uv.left, by linarith only [uv.unit]⟩
  rcases le_total 0 D with hd | hd <;> rcases le_total 0 L with hl | hl
  · rw [abs_of_nonneg hd, abs_of_nonneg hl] at ab
    rw [abs_of_nonneg hd] at hw
    rw [abs_of_nonneg hd, abs_of_nonneg hl]
    exact wide ab uv cs hw
  · rw [abs_of_nonneg hd, abs_of_nonpos hl] at ab
    rw [abs_of_nonneg hd] at hw
    rw [abs_of_nonneg hd, abs_of_nonpos hl]
    have t := wide ab vu cs (by
      rw [show c*D*V - -L*U = c*D*V+L*U by ring, show c*D*U + -L*V = c*D*U-L*V by ring]
      linarith only [hw])
    rw [show -L*c*V+D*U = -(L*c*V-D*U) by ring, show -L*c*U-D*V = -(L*c*U+D*V) by ring,
      abs_neg, abs_neg] at t
    linarith only [t]
  · rw [abs_of_nonpos hd, abs_of_nonneg hl] at ab
    rw [abs_of_nonpos hd] at hw
    rw [abs_of_nonpos hd, abs_of_nonneg hl]
    have t := wide ab vu cs (by
      rw [show c*(-D)*V-L*U = -(c*D*V+L*U) by ring, show c*(-D)*U+L*V = -(c*D*U-L*V) by ring,
        abs_neg, abs_neg]
      linarith only [hw])
    rw [show L*c*V+ -D*U = L*c*V-D*U by ring, show L*c*U- -D*V = L*c*U+D*V by ring] at t
    linarith only [t]
  · rw [abs_of_nonpos hd, abs_of_nonpos hl] at ab
    rw [abs_of_nonpos hd] at hw
    rw [abs_of_nonpos hd, abs_of_nonpos hl]
    have t := wide ab uv cs (by
      rw [show c*(-D)*U- -L*V = -(c*D*U-L*V) by ring, show c*(-D)*V+ -L*U = -(c*D*V+L*U)
        by ring, abs_neg, abs_neg]
      exact hw)
    rw [show -L*c*U+ -D*V = -(L*c*U+D*V) by ring, show -L*c*V- -D*U = -(L*c*V-D*U) by ring,
      abs_neg, abs_neg] at t
    exact t

theorem wide_bound [Certificate] {R : Mat} (hr : IsFrame R) (ha : 0 < R 2 0) (hb : 0 < R 2 1)
    (hc : 0 ≤ R 2 2) (hw : margin R 1 ≤ 1 / 5) :
    |R 0 2| / 5 + |R 1 2| * margin R 0 + 83 / 100 * R 2 0 * R 2 1 ≤ (R 2 0 + R 2 1) / 2 := by
  obtain ⟨p⟩ := parameters hr ha hb hc
  rw [margin, p.widthY] at hw
  have h := signs p.dl p.uv p.cs (by linarith only [hw])
  rw [p.first,p.second,p.height,p.unused,abs_neg,abs_mul,abs_of_pos p.pos,margin,p.widthZ hr]
  linarith only [mul_le_mul_of_nonneg_left h p.pos.le]

end

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
