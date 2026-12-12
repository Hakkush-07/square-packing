module

public import SquarePacking.CubePacking.Sections.IntrinsicSquare

/-! # Two choices of square directions in the section plane

The first square has a side along the projection of the third intrinsic axis.
The second has a diagonal along the projection of the sum of the second and
third axes. We also use these frames when the section is a full parallelogram.
-/

@[expose] public section
noncomputable section

open Matrix

namespace SquarePacking.CubePacking

structure SectionFrame (g : Point3) where
  u : Point3
  v : Point3
  uu : u ⬝ᵥ u = 1
  vv : v ⬝ᵥ v = 1
  uv : u ⬝ᵥ v = 0
  gu : g ⬝ᵥ u = 0
  gv : g ⬝ᵥ v = 0

def SectionFrame.width {g : Point3} (F : SectionFrame g) (i : Fin 3) : ℝ :=
  |F.u i| + |F.v i|

/-- A section frame whose square fits for every height at distance at most `K / 2`
from the cube center. -/
def Supports (g : Point3) (K : ℝ) : Prop :=
  ∃ F : SectionFrame g, (∀ i, F.width i ≤ 1) ∧ K ≤ ∑ i, g i * (1 - F.width i)

theorem Supports.inscribe {g : Point3} {K : ℝ} (h : Supports g K) (q : UnitCube)
    (hg : q.verticalRow = g) (hn : ∀ i, 0 ≤ g i) {z : ℝ} (hz : 2 * |z - q.center 2| ≤ K) :
    q.containsSquareAt z := by
  obtain ⟨F, hw, hK⟩ := h
  apply q.containsSquareAt_of_directions F.u F.v _ F.uu F.vv F.uv
  · rw [hg]; exact F.gu
  · rw [hg]; exact F.gv
  · exact hw
  · simpa only [hg, abs_of_nonneg (hn _), SectionFrame.width] using hz.trans hK

private def scaledFrame {g e f : Point3} {r : ℝ} (hr : 0 < r)
    (he : e ⬝ᵥ e = r ^ 2) (hf : f ⬝ᵥ f = r ^ 2) (hef : e ⬝ᵥ f = 0)
    (hge : g ⬝ᵥ e = 0) (hgf : g ⬝ᵥ f = 0) : SectionFrame g where
  u := r⁻¹ • e
  v := r⁻¹ • f
  uu := by rw [smul_dotProduct, dotProduct_smul, he]; simp [smul_eq_mul, pow_two, hr.ne']
  vv := by rw [smul_dotProduct, dotProduct_smul, hf]; simp [smul_eq_mul, pow_two, hr.ne']
  uv := by rw [smul_dotProduct, dotProduct_smul, hef]; simp
  gu := by rw [dotProduct_smul, hge, smul_zero]
  gv := by rw [dotProduct_smul, hgf, smul_zero]

private theorem scaled_width {g e f : Point3} {r : ℝ} (hr : 0 < r)
    (he hf hef hge hgf) (i : Fin 3) :
    (scaledFrame (g := g) (e := e) (f := f) hr he hf hef hge hgf).width i =
      (|e i| + |f i|) / r := by
  simp [SectionFrame.width, scaledFrame, abs_mul, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul,
    mul_add]

private abbrev HasWidths (g w : Point3) := ∃ F : SectionFrame g, ∀ i, F.width i = w i

/-- Coordinates of the first section frame, before any in-plane rotation. -/
theorem exists_alignedFrame {a b c r : ℝ} (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hr : 0 < r) (hr₂ : r ^ 2 = 1 - c ^ 2) :
    ∃ F : SectionFrame ![a, b, c], F.u = r⁻¹ • ![-b, a, 0] ∧
      F.v = r⁻¹ • ![-(a * c), -(b * c), 1 - c ^ 2] := by
  let e : Point3 := ![-b, a, 0]
  let f : Point3 := ![-(a * c), -(b * c), 1 - c ^ 2]
  have h₁ : e ⬝ᵥ e = r ^ 2 := by
    simp [e, dotProduct, Fin.sum_univ_three]; nlinarith
  have h₂ : f ⬝ᵥ f = r ^ 2 := by
    simp [f, dotProduct, Fin.sum_univ_three]
    linear_combination c ^ 2 * hunit - hr₂
  have h₃ : e ⬝ᵥ f = 0 := by simp [e, f, dotProduct, Fin.sum_univ_three]; ring
  have h₄ : ![a, b, c] ⬝ᵥ e = 0 := by simp [e, dotProduct, Fin.sum_univ_three]; ring
  have h₅ : ![a, b, c] ⬝ᵥ f = 0 := by
    simp [f, dotProduct, Fin.sum_univ_three]; linear_combination -c * hunit
  exact ⟨scaledFrame hr h₁ h₂ h₃ h₄ h₅, rfl, rfl⟩

private theorem aligned_widths {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hr : 0 < r) (hr₂ : r ^ 2 = 1 - c ^ 2) :
    HasWidths ![a, b, c] ![(b + a * c) / r, (a + b * c) / r, r] := by
  obtain ⟨F, hF, hG⟩ := exists_alignedFrame hunit hr hr₂
  refine ⟨F, fun i => ?_⟩
  rw [SectionFrame.width, hF, hG]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  rw [← mul_add, ← div_eq_inv_mul]
  fin_cases i
  · change (|-b| + |-(a * c)|) / r = _
    simp [abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hc)]
  · change (|a| + |-(b * c)|) / r = _
    simp [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hb hc)]
  · change (|0| + |1 - c ^ 2|) / r = r
    rw [abs_zero, zero_add, ← hr₂, abs_of_nonneg (sq_nonneg r), div_eq_iff hr.ne']
    ring

private theorem abs_diagonals (x y : ℝ) :
    |x + y| + |x - y| = 2 * max |x| |y| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private theorem diagonal_widths {a b c d : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hd : 0 < d) (hd₂ : d ^ 2 = 1 - (b + c) ^ 2 / 2) :
    HasWidths ![a, b, c] ![max (a * (b + c)) (b - c) / d, max (1 - b * (b + c)) a / d,
      max (1 - c * (b + c)) a / d] := by
  let g : Point3 := ![a, b, c]
  let e : Point3 := ![-a * (b + c), 1 - b * (b + c), 1 - c * (b + c)]
  let f : Point3 := ![b - c, -a, a]
  have he : e ⬝ᵥ e = 2 * d ^ 2 := by
    simp [e, dotProduct, Fin.sum_univ_three]
    linear_combination (b + c) ^ 2 * hunit - 2 * hd₂
  have hf : f ⬝ᵥ f = 2 * d ^ 2 := by
    simp [f, dotProduct, Fin.sum_univ_three]
    linear_combination 2 * hunit - 2 * hd₂
  have hef : e ⬝ᵥ f = 0 := by simp [e, f, dotProduct, Fin.sum_univ_three]; ring
  have hfe := (dotProduct_comm f e).trans hef
  have hge : g ⬝ᵥ e = 0 := by
    simp [g, e, dotProduct, Fin.sum_univ_three]
    linear_combination -(b + c) * hunit
  have hgf : g ⬝ᵥ f = 0 := by simp [g, f, dotProduct, Fin.sum_univ_three]; ring
  have h₁ : (e + f) ⬝ᵥ (e + f) = (2 * d) ^ 2 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, he, hf, hef, hfe]; ring
  have h₂ : (e - f) ⬝ᵥ (e - f) = (2 * d) ^ 2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, he, hf, hef, hfe]; ring
  have h₃ : (e + f) ⬝ᵥ (e - f) = 0 := by
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, he, hf, hef, hfe]; ring
  have h₄ : g ⬝ᵥ (e + f) = 0 := by rw [dotProduct_add, hge, hgf]; ring
  have h₅ : g ⬝ᵥ (e - f) = 0 := by rw [dotProduct_sub, hge, hgf]; ring
  have hpos : 0 < 2 * d := by positivity
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have hsign₁ : 0 ≤ 1 - b * (b + c) := by
    nlinarith [mul_nonneg (show 0 ≤ a - c by linarith) ha, mul_nonneg (sub_nonneg.mpr hba) hc,
      sq_nonneg c]
  have hsign₂ : 0 ≤ 1 - c * (b + c) := by
    nlinarith [mul_le_mul_of_nonneg_right hcb (add_nonneg hb hc)]
  refine ⟨scaledFrame hpos h₁ h₂ h₃ h₄ h₅, fun i => ?_⟩
  rw [scaled_width, Pi.add_apply, Pi.sub_apply, abs_diagonals, mul_div_mul_left _ _ (by norm_num)]
  fin_cases i
  · change max |-a * (b + c)| |b - c| / d = _
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg ha (add_nonneg hb hc)),
      abs_of_nonneg (sub_nonneg.mpr hcb)]
    rfl
  · change max |1 - b * (b + c)| |-a| / d = _
    rw [abs_of_nonneg hsign₁, abs_neg, abs_of_nonneg ha]; rfl
  · change max |1 - c * (b + c)| |a| / d = _
    rw [abs_of_nonneg hsign₂, abs_of_nonneg ha]; rfl

private def Admissible (g : Point3) (r N : ℝ) : Prop :=
  ∃ F : SectionFrame g, (∀ j, F.width j ≤ 1) ∧ (∑ j, g j * F.width j) * r = N

def diagonalNumerator (a b c : ℝ) : ℝ :=
  a * max (a * (b + c)) (b - c) + b * max (1 - b * (b + c)) a +
    c * max (1 - c * (b + c)) a

private theorem aligned_valid {a b c r : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hr : 0 < r) (hr₂ : r ^ 2 = 1 - c ^ 2)
    (hw : 2 * a * c ≤ b * (1 - c ^ 2)) :
    Admissible ![a, b, c] r (2 * (a * b + c * (1 - c ^ 2))) := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have hc₁ : c ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (c - 1)]
  have hr₁ : r ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg (r - 1)]
  have hB : (a + b * c) / r ≤ 1 := by
    apply (div_le_one hr).mpr
    apply (sq_le_sq₀ (by positivity) hr.le).mp
    nlinarith [mul_le_mul_of_nonneg_left hw hb]
  have hA : (b + a * c) / r ≤ 1 := by
    refine (div_le_div_of_nonneg_right ?_ hr.le).trans hB
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hc₁)]
  obtain ⟨F, hF⟩ := aligned_widths ha hb hc hu hr hr₂
  refine ⟨F, ?_, ?_⟩
  · intro i
    rw [hF]; fin_cases i
    · exact hA
    · exact hB
    · exact hr₁
  · simp only [Fin.sum_univ_three, hF]
    change (a * ((b + a * c) / r) + b * ((a + b * c) / r) + c * r) * r = _
    field_simp
    linear_combination c * hr₂ + c * hu

private theorem diagonal_valid {a b c d : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hd : 0 < d) (hd₂ : d ^ 2 = 1 - (b + c) ^ 2 / 2)
    (hw₁ : (b + c) * (1 + 2 * c ^ 2) ≤ 4 * c) (hw₂ : 2 * (a * (b + c)) ^ 2 ≤ 2 - (b + c) ^ 2) :
    Admissible ![a, b, c] d (diagonalNumerator a b c) := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have hB := add_nonneg hb hc
  have had : a ≤ d := (sq_le_sq₀ ha hd.le).mp (by nlinarith [sq_nonneg (b - c)])
  have hC : 1 - c * (b + c) ≤ d := by
    by_cases h : 0 ≤ 1 - c * (b + c)
    · apply (sq_le_sq₀ h hd.le).mp
      nlinarith [mul_le_mul_of_nonneg_left hw₁ hB]
    · linarith
  have hA : a * (b + c) ≤ d := (sq_le_sq₀ (mul_nonneg ha hB) hd.le).mp (by nlinarith)
  obtain ⟨F, hF⟩ := diagonal_widths hc hcb hba hu hd hd₂
  refine ⟨F, ?_, ?_⟩
  · intro i
    rw [hF]; fin_cases i
    · exact (div_le_one hd).mpr (max_le hA (by linarith))
    · apply (div_le_one hd).mpr (max_le _ had)
      nlinarith [mul_le_mul_of_nonneg_right hcb hB]
    · exact (div_le_one hd).mpr (max_le hC had)
  · simp only [Fin.sum_univ_three, hF]
    change (a * (max (a * (b + c)) (b - c) / d) + b * (max (1 - b * (b + c)) a / d) +
      c * (max (1 - c * (b + c)) a / d)) * d = _
    unfold diagonalNumerator
    field_simp

private theorem admissible_supports {a b c N K r R : ℝ} (h : Admissible ![a, b, c] R N)
    (hR : 0 < R) (hr : r ≤ R) (hK : 0 ≤ a + b + c - K) (hN : N ≤ (a + b + c - K) * r) :
    Supports ![a, b, c] K := by
  obtain ⟨F, hw, he⟩ := h
  have hn := hN.trans (mul_le_mul_of_nonneg_left hr hK)
  rw [← he] at hn
  have hsum := (mul_le_mul_iff_left₀ hR).mp hn
  refine ⟨F, hw, ?_⟩
  simp only [Fin.sum_univ_three] at hsum ⊢
  change a * F.width 0 + b * F.width 1 + c * F.width 2 ≤ _ at hsum
  change K ≤ a * (1 - F.width 0) + b * (1 - F.width 1) + c * (1 - F.width 2)
  linarith

/-- Tests written without division so exact integer bounds suffice on each orientation box. -/
def AlignedTest (a b c K r : ℝ) : Prop :=
  0 < r ∧ r ^ 2 ≤ 1 - c ^ 2 ∧ 2 * a * c ≤ b * (1 - c ^ 2) ∧ 0 ≤ a + b + c - K ∧
    2 * (a * b + c * (1 - c ^ 2)) ≤ (a + b + c - K) * r

def DiagonalTest (a b c K r : ℝ) : Prop :=
  0 < r ∧ 2 * r ^ 2 ≤ 2 - (b + c) ^ 2 ∧ (b + c) * (1 + 2 * c ^ 2) ≤ 4 * c ∧
    2 * (a * (b + c)) ^ 2 ≤ 2 - (b + c) ^ 2 ∧ 0 ≤ a + b + c - K ∧
    diagonalNumerator a b c ≤ (a + b + c - K) * r

theorem AlignedTest.supports_nonneg {a b c K r : ℝ} (H : AlignedTest a b c K r)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    Supports ![a, b, c] K := by
  obtain ⟨hr, hr₂, hw, hK, hN⟩ := H
  let R := √(1 - c ^ 2)
  have hp : 0 < 1 - c ^ 2 := (sq_pos_of_pos hr).trans_le hr₂
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  have hR₂ : R ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hp.le
  exact admissible_supports (aligned_valid hc hcb hba hu hR hR₂ hw) hR
    ((sq_le_sq₀ hr.le hR.le).mp (hr₂.trans_eq hR₂.symm)) hK hN

theorem DiagonalTest.supports_nonneg {a b c K r : ℝ} (H : DiagonalTest a b c K r)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    Supports ![a, b, c] K := by
  obtain ⟨hr, hr₂, hw₁, hw₂, hK, hN⟩ := H
  let D := √(1 - (b + c) ^ 2 / 2)
  have hp : 0 < 1 - (b + c) ^ 2 / 2 := by linarith [sq_pos_of_pos hr]
  have hD : 0 < D := Real.sqrt_pos.mpr hp
  have hD₂ : D ^ 2 = 1 - (b + c) ^ 2 / 2 := Real.sq_sqrt hp.le
  exact admissible_supports (diagonal_valid hc hcb hba hu hD hD₂ hw₁ hw₂) hD
    ((sq_le_sq₀ hr.le hD.le).mp (by linarith)) hK hN

private theorem flat_supports_of_frame {a b c r N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : Admissible ![a, b, c] r N) : Supports ![a, b, c] (a - b - c) := by
  obtain ⟨F, hw, _⟩ := h
  have bound (v : Point3) (hv : ![a, b, c] ⬝ᵥ v = 0) :
      a * |v 0| ≤ b * |v 1| + c * |v 2| := by
    change ∑ j, ![a, b, c] j * v j = 0 at hv
    rw [Fin.sum_univ_three] at hv
    change a * v 0 + b * v 1 + c * v 2 = 0 at hv
    have hh : a * v 0 = -(b * v 1 + c * v 2) := by linarith
    calc
      _ = |a * v 0| := by rw [abs_mul, abs_of_nonneg ha]
      _ = |b * v 1 + c * v 2| := by rw [hh, abs_neg]
      _ ≤ _ := by simpa only [abs_mul, abs_of_nonneg hb, abs_of_nonneg hc] using
                      abs_add_le (b * v 1) (c * v 2)
  have hv : a * F.width 0 ≤ b * F.width 1 + c * F.width 2 := by
    unfold SectionFrame.width
    linarith only [bound _ F.gu, bound _ F.gv]
  refine ⟨F, hw, ?_⟩
  rw [Fin.sum_univ_three]
  change a - b - c ≤ a * (1 - F.width 0) + b * (1 - F.width 1) + c * (1 - F.width 2)
  linarith [mul_le_mul_of_nonneg_left (hw 1) hb, mul_le_mul_of_nonneg_left (hw 2) hc]

/-- In the near-horizontal regime one of the same two frames fits the full
parallelogram. The two smaller coordinate widths bound the first by horizontality. -/
theorem supports_of_flat_nonneg {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (ha : 9 / 10 ≤ a) :
    Supports ![a, b, c] (a - b - c) ∧ 1 / 4 ≤ a - b - c ∧ 7 / 4 - (a + b + c) ≤ a - b - c := by
  have hb := hc.trans hcb
  have ha₀ := hb.trans hba
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  have hasq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) ha 2
  have hcsq : c ^ 2 ≤ 1 / 10 := by nlinarith [pow_le_pow_left₀ hc hcb 2]
  have hB : 0 ≤ b + c := add_nonneg hb hc
  have hBs : (b + c) ^ 2 ≤ 38 / 100 := by nlinarith [sq_nonneg (b - c)]
  have hB₁ : b + c ≤ 5 / 8 := by
    apply (sq_le_sq₀ hB (by norm_num : (0 : ℝ) ≤ 5 / 8)).mp; linarith
  refine ⟨?_, by linarith, by linarith⟩
  by_cases hw : 2 * a * c ≤ b * (1 - c ^ 2)
  · have hp : 0 < 1 - c ^ 2 := by linarith
    exact flat_supports_of_frame ha₀ hb hc (aligned_valid hc hcb hba hu (Real.sqrt_pos.mpr hp)
      (Real.sq_sqrt hp.le) hw)
  · have hbc : b ≤ 20 / 9 * c := by
      nlinarith [mul_le_mul_of_nonneg_left (show 9 / 10 ≤ 1 - c ^ 2 by linarith) hb,
        mul_le_mul_of_nonneg_right ha₁ hc]
    have hw₁ : (b + c) * (1 + 2 * c ^ 2) ≤ 4 * c := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1 + 2 * c ^ 2 ≤ 6 / 5 by linarith) hB]
    have habs : a * (b + c) ≤ b + c := by simpa using mul_le_mul_of_nonneg_right ha₁ hB
    have hw₂ : 2 * (a * (b + c)) ^ 2 ≤ 2 - (b + c) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (mul_nonneg ha₀ hB) habs 2]
    have hp : 0 < 1 - (b + c) ^ 2 / 2 := by linarith
    exact flat_supports_of_frame ha₀ hb hc (diagonal_valid hc hcb hba hu (Real.sqrt_pos.mpr hp)
      (Real.sq_sqrt hp.le) hw₁ hw₂)

theorem AlignedTest.supports {a b c K r : ℝ} (H : AlignedTest a b c K r)
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    Supports ![a, b, c] K :=
  H.supports_nonneg hc.le hcb hba hu

theorem DiagonalTest.supports {a b c K r : ℝ} (H : DiagonalTest a b c K r)
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    Supports ![a, b, c] K :=
  H.supports_nonneg hc.le hcb hba hu

theorem supports_of_flat {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (ha : 9 / 10 ≤ a) :
    Supports ![a, b, c] (a - b - c) ∧ 1 / 4 ≤ a - b - c ∧ 7 / 4 - (a + b + c) ≤ a - b - c :=
  supports_of_flat_nonneg hc.le hcb hba hu ha

end SquarePacking.CubePacking
