module

public import SquarePacking.CubePacking.SixFace.Certificate
public import SquarePacking.CubePacking.SixFace.WallTest
public import SquarePacking.CubePacking.Dichotomy.Coverage

/-! # Soundness of the square capacity bounds on an orientation box -/

@[expose] public section
noncomputable section

open Set MeasureTheory Matrix

namespace SquarePacking.CubePacking.SixFace.BoxTest

/-- Real endpoints of the enclosing box, together with their signs. -/
private structure Enclosure (B : Bounds) (a b c : ℝ) : Prop where
  aPos : 0 < (B.aLo : ℝ)
  bNonneg : 0 ≤ (B.bLo : ℝ)
  cNonneg : 0 ≤ (B.cLo : ℝ)
  aLower : (B.aLo : ℝ) ≤ a
  aUpper : a ≤ (B.aHi : ℝ)
  bLower : (B.bLo : ℝ) ≤ b
  bUpper : b ≤ (B.bHi : ℝ)
  cLower : (B.cLo : ℝ) ≤ c
  cUpper : c ≤ (B.cHi : ℝ)

private theorem aligned_supports {B : Bounds} {a b c : ℝ} (h : Enclosure B a b c)
    (hcb : c ≤ b) (hba : b ≤ a) (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1) {r : ℚ}
    (test : aligned B r = true) : Supports ![a, b, c] (alignedCapacity B r : ℝ) := by
  obtain ⟨hr, hrad, hw⟩ := of_decide_eq_true test
  obtain ⟨hA, hB, hC, al, au, bl, bu, cl, cu⟩ := h
  have hrad' : (r : ℝ) ^ 2 ≤ 1 - (B.cHi : ℝ) ^ 2 := by exact_mod_cast hrad
  have hw' : 2 * (B.aHi : ℝ) * (B.cHi : ℝ) ≤ B.bLo * (1 - (B.cHi : ℝ) ^ 2) := by
    exact_mod_cast hw
  have hR : 0 < (r : ℝ) := Rat.cast_pos.mpr hr
  have ha := hA.le.trans al
  have hb := hB.trans bl
  have hc := hC.trans cl
  have chi := hc.trans cu
  have cSq := pow_le_pow_left₀ hc cu 2
  have loSq := pow_le_pow_left₀ hC cl 2
  have nonneg : 0 ≤ 1 - (B.cHi : ℝ) ^ 2 := (sq_nonneg _).trans hrad'
  have hcSq : 0 ≤ 1 - c ^ 2 := by linarith
  have widths : 2 * a * c ≤ b * (1 - c ^ 2) := calc
    2 * a * c ≤ 2 * (B.aHi : ℝ) * B.cHi := by gcongr; linarith
    _ ≤ _ := hw'
    _ ≤ _ := by gcongr
  let N := 2 * ((B.aHi : ℝ) * B.bHi + B.cHi * (1 - (B.cLo : ℝ) ^ 2))
  have hN : 2 * (a * b + c * (1 - c ^ 2)) ≤ N := by
    dsimp [N]
    gcongr
    linarith
  have hN₀ : 0 ≤ N := le_trans (by positivity : 0 ≤ 2 * (a * b + c * (1 - c ^ 2))) hN
  have hK : (alignedCapacity B r : ℝ) =
      (B.aLo : ℝ) + B.bLo + B.cLo - N / r := by simp [alignedCapacity, N]
  refine AlignedTest.supports_nonneg (r := (r : ℝ)) ?_ hc hcb hba unit
  refine ⟨hR, by linarith, widths, ?_, ?_⟩ <;> rw [hK]
  · linarith only [al, bl, cl, div_nonneg hN₀ hR.le]
  · have he := div_mul_cancel₀ N hR.ne'
    nlinarith only [hN, he, mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add al bl) cl) hR.le]

private theorem diagonal_supports {B : Bounds} {a b c : ℝ} (h : Enclosure B a b c)
    (hcb : c ≤ b) (hba : b ≤ a) (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1) {r : ℚ}
    (test : diagonal B r = true) : Supports ![a, b, c] (diagonalCapacity B r : ℝ) := by
  obtain ⟨hr, hrad, h₁, h₂⟩ := of_decide_eq_true test
  obtain ⟨hA, hB, hC, al, au, bl, bu, cl, cu⟩ := h
  have hR : 0 < (r : ℝ) := Rat.cast_pos.mpr hr
  have r₂ : 2 * (r : ℝ) ^ 2 ≤ 2 - ((B.bHi : ℝ) + B.cHi) ^ 2 := by exact_mod_cast hrad
  have w₁ : ((B.bHi : ℝ) + B.cHi) * (1 + 2 * (B.cHi : ℝ) ^ 2) ≤ 4 * B.cLo := by exact_mod_cast h₁
  have w₂ : 2 * ((B.aHi : ℝ) * (B.bHi + B.cHi)) ^ 2 ≤ 2 - ((B.bHi : ℝ) + B.cHi) ^ 2 := by
    exact_mod_cast h₂
  have ha := hA.le.trans al
  have hb := hB.trans bl
  have hc := hC.trans cl
  have ht := add_nonneg hb hc
  have haHi := ha.trans au
  have hHi := add_le_add bu cu
  have htHi := ht.trans hHi
  have hLo := add_le_add bl cl
  have hj := pow_le_pow_left₀ ht hHi 2
  have test₁ : (b + c) * (1 + 2 * c ^ 2) ≤ 4 * c := calc
    _ ≤ ((B.bHi : ℝ) + B.cHi) * (1 + 2 * (B.cHi : ℝ) ^ 2) := by gcongr
    _ ≤ _ := w₁
    _ ≤ _ := by linarith
  have test₂ : 2 * (a * (b + c)) ^ 2 ≤ 2 - (b + c) ^ 2 := calc
    _ ≤ 2 * ((B.aHi : ℝ) * ((B.bHi : ℝ) + B.cHi)) ^ 2 := by gcongr
    _ ≤ _ := w₂
    _ ≤ _ := by linarith
  let t := (B.bHi : ℝ) + B.cHi
  let u := (B.bLo : ℝ) + B.cLo
  let N := (B.aHi : ℝ) * max ((B.aHi : ℝ) * t) ((B.bHi : ℝ) - B.cLo) +
    (B.bHi : ℝ) * max (1 - (B.bLo : ℝ) * u) (B.aHi : ℝ) +
    (B.cHi : ℝ) * max (1 - (B.cLo : ℝ) * u) (B.aHi : ℝ)
  have hN : diagonalNumerator a b c ≤ N := by
    unfold diagonalNumerator
    dsimp [N, t, u]
    gcongr <;> linarith
  have hN₀ : 0 ≤ N := le_trans (by unfold diagonalNumerator; positivity) hN
  have hK : (diagonalCapacity B r : ℝ) = (B.aLo : ℝ) + B.bLo + B.cLo - N / r := by
    simp [diagonalCapacity, N, t, u]
  refine DiagonalTest.supports_nonneg (r := (r : ℝ)) ?_ hc hcb hba unit
  refine ⟨hR, by linarith, test₁, test₂, ?_, ?_⟩ <;> rw [hK]
  · linarith only [al, bl, cl, div_nonneg hN₀ hR.le]
  · nlinarith only [hN, div_mul_cancel₀ N hR.ne', mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add al bl) cl) hR.le]

private def Interval.contains (I : Interval) (x : ℝ) := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

private theorem Interval.contains_scale {I : Interval} {x : ℝ} (h : I.contains x) (t : ℚ) :
    (I.scale t).contains ((t : ℝ) * x) := by
  simp only [Interval.contains, Interval.scale, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  rcases le_total 0 (t : ℝ) with ht | ht
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h.1 ht),
      le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 ht)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h.2 ht),
      le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 ht)⟩

private theorem Interval.contains_add {I J : Interval} {u v : ℝ}
    (h : I.contains u) (g : J.contains v) : (I.add J).contains (u + v) := by
  simpa [Interval.contains, Interval.add] using And.intro (add_le_add h.1 g.1) (add_le_add h.2 g.2)

private theorem Interval.abs_bound {I : Interval} {x : ℝ} (h : I.contains x) :
    |x| ≤ (I.absUpper : ℝ) := by
  rw [Interval.absUpper, ← abs_eq_max_neg, ← abs_eq_max_neg,
    Rat.cast_max, Rat.cast_abs, Rat.cast_abs, abs_le']
  exact ⟨h.2.trans ((le_abs_self _).trans (le_max_right _ _)),
    (neg_le_neg h.1).trans ((neg_le_abs _).trans (le_max_left _ _))⟩

private theorem rowWidth_bound {I J : Interval} {x y R : ℝ} (hI : I.contains x)
    (hJ : J.contains y) {low : ℚ} (hr : 0 < (low : ℝ)) (hR : (low : ℝ) ≤ R) (co si : ℚ) :
    (|co * x + si * y| + |(-si : ℝ) * x + co * y|) / R ≤ (rowWidth I J co si low : ℝ) := by
  have left := Interval.abs_bound (Interval.contains_add
    (Interval.contains_scale hI co) (Interval.contains_scale hJ si))
  have right := Interval.abs_bound (Interval.contains_add
    (Interval.contains_scale hI (-si)) (Interval.contains_scale hJ co))
  push_cast at right
  rw [rowWidth, Rat.cast_div, Rat.cast_add]
  exact div_le_div₀ ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (add_le_add left right))
    (add_le_add left right) hr hR

private def rotateFrame {g : Point3} (F : SectionFrame g) (c s : ℝ)
    (h : c ^ 2 + s ^ 2 = 1) : SectionFrame g where
  u := c • F.u + s • F.v
  v := (-s) • F.u + c • F.v
  uu := by
    have hdu : F.v ⬝ᵥ F.u = 0 := (dotProduct_comm ..).trans F.uv
    simp [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
      F.uu, F.vv, F.uv, hdu, smul_eq_mul]; linarith only [h]
  vv := by
    have hdu : F.v ⬝ᵥ F.u = 0 := (dotProduct_comm ..).trans F.uv
    simp [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
      F.uu, F.vv, F.uv, hdu, smul_eq_mul]; linarith only [h]
  uv := by
    have hdu : F.v ⬝ᵥ F.u = 0 := (dotProduct_comm ..).trans F.uv
    simp [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
      F.uu, F.vv, F.uv, hdu, smul_eq_mul]; ring
  gu := by simp [dotProduct_add, dotProduct_smul, F.gu, F.gv]
  gv := by simp [dotProduct_add, dotProduct_smul, F.gu, F.gv]

private theorem rotated_supports {B : Bounds} {a b c : ℝ} (h : Enclosure B a b c)
    (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1) (low high t : ℚ)
    (test : rotated B low high (rotatedWidths B low high t) = true) :
    Supports ![a, b, c] (rotatedCapacity B (rotatedWidths B low high t) : ℝ) := by
  let w := rotatedWidths B low high t
  obtain ⟨pos, lSq, hi₀, hSq, w₀, w₁, w₂⟩ := of_decide_eq_true test
  obtain ⟨hA, hB, hC, al, au, bl, bu, cl, cu⟩ := h
  have ha := hA.le.trans al
  have hb := hB.trans bl
  have hc := hC.trans cl
  have lr : 0 < (low : ℝ) := Rat.cast_pos.mpr pos
  have hlow : (low : ℝ) ^ 2 ≤ 1 - (B.cHi : ℝ) ^ 2 := by exact_mod_cast lSq
  have hhigh : 1 - (B.cLo : ℝ) ^ 2 ≤ (high : ℝ) ^ 2 := by exact_mod_cast hSq
  let R := Real.sqrt (1 - c ^ 2)
  have posR : 0 < 1 - c ^ 2 := by nlinarith only [hlow, pow_le_pow_left₀ hc cu 2, sq_pos_of_pos lr]
  have hR : 0 < R := Real.sqrt_pos.mpr posR
  have hR₂ : R ^ 2 = 1 - c ^ 2 := Real.sq_sqrt posR.le
  have loR : (low : ℝ) ≤ R := (sq_le_sq₀ lr.le hR.le).mp
    (by linarith only [hlow, hR₂, pow_le_pow_left₀ hc cu 2])
  have hiR : R ≤ (high : ℝ) := (sq_le_sq₀ hR.le (Rat.cast_nonneg.mpr hi₀)).mp
    (by linarith only [hhigh, hR₂, pow_le_pow_left₀ hC cl 2])
  let co := cosParam t
  let si := sinParam t
  have unitRat : co ^ 2 + si ^ 2 = 1 := by
    dsimp [co, si, cosParam, sinParam]
    field_simp
    ring
  have trig : (co : ℝ) ^ 2 + (si : ℝ) ^ 2 = 1 := by exact_mod_cast unitRat
  obtain ⟨F, hF, hG⟩ := exists_alignedFrame unit hR hR₂
  let G := rotateFrame F co si trig
  let e : Point3 := ![-b, a, 0]
  let f : Point3 := ![-(a * c), -(b * c), 1 - c ^ 2]
  have width (j) : G.width j =
      (|(co : ℝ) * e j + si * f j| + |(-si : ℝ) * e j + co * f j|) / R := by
    change |(co : ℝ) * F.u j + si * F.v j| + |(-si : ℝ) * F.u j + co * F.v j| = _
    rw [hF, hG]
    change |(co : ℝ) * (R⁻¹ * e j) + si * (R⁻¹ * f j)| +
      |(-si : ℝ) * (R⁻¹ * e j) + co * (R⁻¹ * f j)| = _
    rw [show (co : ℝ) * (R⁻¹ * e j) + si * (R⁻¹ * f j) = R⁻¹ * ((co : ℝ) * e j + si * f j) by ring,
      show (-si : ℝ) * (R⁻¹ * e j) + co * (R⁻¹ * f j) = R⁻¹ * ((-si : ℝ) * e j + co * f j) by ring,
      abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    ring
  have i₀ : (⟨-B.bHi, -B.bLo⟩ : Interval).contains (-b) := by
    simpa [Interval.contains] using And.intro (neg_le_neg bu) (neg_le_neg bl)
  have j₀ : (⟨-B.aHi * B.cHi, -B.aLo * B.cLo⟩ : Interval).contains (-(a * c)) := by
    simp only [Interval.contains, Rat.cast_mul, Rat.cast_neg, neg_mul, neg_le_neg_iff]
    exact ⟨mul_le_mul au cu hc (ha.trans au), mul_le_mul al cl hC ha⟩
  have i₁ : (⟨B.aLo, B.aHi⟩ : Interval).contains a := ⟨al, au⟩
  have j₁ : (⟨-B.bHi * B.cHi, -B.bLo * B.cLo⟩ : Interval).contains (-(b * c)) := by
    simp only [Interval.contains, Rat.cast_mul, Rat.cast_neg, neg_mul, neg_le_neg_iff]
    exact ⟨mul_le_mul bu cu hc (hb.trans bu), mul_le_mul bl cl hC hb⟩
  have width₀ : G.width 0 ≤ (w.1 : ℝ) := by
    rw [width]
    exact rowWidth_bound i₀ j₀ lr loR co si
  have width₁ : G.width 1 ≤ (w.2.1 : ℝ) := by
    rw [width]
    exact rowWidth_bound i₁ j₁ lr loR co si
  have width₂ : G.width 2 ≤ (w.2.2 : ℝ) := by
    rw [width]
    change (|(co : ℝ) * 0 + si * (1 - c ^ 2)| + |(-si : ℝ) * 0 + co * (1 - c ^ 2)|) / R ≤
      ((high * (max co (-co) + max si (-si)) : ℚ) : ℝ)
    rw [← abs_eq_max_neg, ← abs_eq_max_neg]
    simp only [mul_zero, zero_add, abs_mul, ← hR₂, abs_of_nonneg (sq_nonneg R), Rat.cast_mul,
      Rat.cast_add, Rat.cast_abs]
    apply (div_le_iff₀ hR).mpr
    have hsum := add_nonneg (abs_nonneg (co : ℝ)) (abs_nonneg (si : ℝ))
    have hprod := mul_le_mul_of_nonneg_right hiR hsum
    nlinarith only [mul_le_mul_of_nonneg_right hprod hR.le]
  have W₀ : (w.1 : ℝ) ≤ 1 := by exact_mod_cast (show w.1 ≤ 1 from w₀)
  have W₁ : (w.2.1 : ℝ) ≤ 1 := by exact_mod_cast (show w.2.1 ≤ 1 from w₁)
  have W₂ : (w.2.2 : ℝ) ≤ 1 := by exact_mod_cast (show w.2.2 ≤ 1 from w₂)
  refine ⟨G, ?_, ?_⟩
  · intro j; fin_cases j; exacts [width₀.trans W₀, width₁.trans W₁, width₂.trans W₂]
  · rw [Fin.sum_univ_three]
    change (rotatedCapacity B w : ℝ) ≤
      a * (1 - G.width 0) + b * (1 - G.width 1) + c * (1 - G.width 2)
    simp only [rotatedCapacity, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
    gcongr

private theorem encloses_of_box {t : Dichotomy.Box} {a b c : ℝ} (hn : 0 < t.n)
    (hrect : t.contains b c) (hok : t.boundsOK = true) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1) : Enclosure (bounds t) a b c := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have hhalf : 1 / 2 ≤ a := by
    by_contra! h
    have hsq := pow_lt_pow_left₀ h ha (by decide : 2 ≠ 0)
    linarith only [unit, hsq, pow_le_pow_left₀ hb hba 2, pow_le_pow_left₀ hc (hcb.trans hba) 2]
  obtain ⟨A, B, C⟩ := Dichotomy.Box.axis_bounds ha hb hc unit hrect hok
  have hd : 0 < (t.scale : ℝ) := by
    simp only [Dichotomy.Box.scale, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  constructor <;> simp only [bounds, Rat.cast_max, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_one, Rat.cast_ofNat]
  · exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  · positivity
  · positivity
  · exact max_le ((div_le_iff₀ hd).mpr A.1) hhalf
  · exact (le_div_iff₀ hd).mpr A.2
  · exact (div_le_iff₀ hd).mpr B.1
  · exact (le_div_iff₀ hd).mpr B.2
  · exact (div_le_iff₀ hd).mpr C.1
  · exact (le_div_iff₀ hd).mpr C.2

private theorem out_impossible {B : Bounds} {a b c : ℝ} (h : Enclosure B a b c)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (unit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (test : out B = true) : False := by
  obtain ⟨hA, hB, hC, al, au, bl, bu, cl, cu⟩ := h
  rcases of_decide_eq_true test with h | h | h | h
  · linarith only [Rat.cast_lt (K := ℝ) |>.mpr h, bu, cl, hcb]
  · linarith only [Rat.cast_lt (K := ℝ) |>.mpr h, au, bl, hba]
  · have bad : 1 < (B.bLo : ℝ) ^ 2 + (B.cLo : ℝ) ^ 2 := by exact_mod_cast h
    linarith only [bad, unit, sq_nonneg a, pow_le_pow_left₀ hB bl 2, pow_le_pow_left₀ hC cl 2]
  · have bad : (B.aHi : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr h
    have hsq := pow_lt_pow_left₀ (au.trans_lt bad) (hA.le.trans al) (by decide : 2 ≠ 0)
    linarith only [unit, hsq, pow_le_pow_left₀ (hc.trans hcb) hba 2,
      pow_le_pow_left₀ hc (hcb.trans hba) 2]

/-- Every accepted terminal proves the required single-tile alternative
throughout its closed orientation box. -/
theorem accepts_sound {mode : Cut} {box : Dichotomy.Box} {tag : Char} (hn : 0 < box.n)
    (q : UnitCube) (pos : ∀ j, 0 ≤ q.verticalRow j) (sorted : Antitone q.verticalRow)
    (wall : ∀ p ∈ q.closedTile, 0 ≤ p 2) (rect : box.contains (q.verticalRow 1) (q.verticalRow 2))
    (ok : accepts mode box tag = true) : Alternative mode q := by
  let a := q.verticalRow 0
  let b := q.verticalRow 1
  let c := q.verticalRow 2
  let B := bounds box
  have hc : 0 ≤ c := pos 2
  have hcb : c ≤ b := sorted (show (1 : Fin 3) ≤ 2 by decide)
  have hba : b ≤ a := sorted (show (0 : Fin 3) ≤ 1 by decide)
  have unit : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    simpa only [Fin.sum_univ_three] using q.sum_sq_verticalRow
  have row : q.verticalRow = ![a, b, c] := by ext j; fin_cases j <;> rfl
  unfold accepts at ok
  obtain ⟨hok, test⟩ := Bool.and_eq_true_iff.mp ok
  have h : Enclosure B a b c := encloses_of_box hn rect hok hc hcb hba unit
  have enc : B.encloses q := ⟨Rat.cast_pos.mp h.aPos, Rat.cast_nonneg.mp h.bNonneg,
    Rat.cast_nonneg.mp h.cNonneg, h.aLower, h.aUpper, h.bLower, h.bUpper, h.cLower, h.cUpper⟩
  have useCap {K : ℚ} (frame : Supports ![a, b, c] (K : ℝ)) (valid : B.withCapacity mode K = true) :
      Alternative mode q :=
    B.withCapacity_sound enc wall mode (row ▸ frame) valid
  split at test
  · exact (out_impossible h hc hcb hba unit test).elim
  split at test
  · have rat : (97 / 100 : ℚ) ≤ B.aLo := of_decide_eq_true test
    have lower : 97 / 100 ≤ (B.aLo : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr rat
    exact Alternative.nearAxis row hc hcb hba unit (lower.trans h.aLower) wall mode
  split at test
  · exact Or.inr (B.score_sound enc mode
      (by simpa using sub_nonneg.mpr (q.height_above_floor wall)) test)
  split at test
  · obtain ⟨flat, valid⟩ := Bool.and_eq_true_iff.mp test
    have rat : (9 / 10 : ℚ) ≤ B.aLo := of_decide_eq_true flat
    have lower : 9 / 10 ≤ (B.aLo : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr rat
    obtain ⟨⟨F, hw, hK⟩, _, _⟩ := supports_of_flat_nonneg hc hcb hba unit (lower.trans h.aLower)
    apply useCap _ valid
    refine ⟨F, hw, le_trans ?_ hK⟩
    push_cast
    linarith only [h.aLower, h.bUpper, h.cUpper]
  split at test
  · obtain ⟨frame, valid⟩ := Bool.and_eq_true_iff.mp test
    exact useCap (aligned_supports h hcb hba unit frame) valid
  split at test
  · obtain ⟨frame, valid⟩ := Bool.and_eq_true_iff.mp test
    exact useCap (diagonal_supports h hcb hba unit frame) valid
  · obtain ⟨frame, valid⟩ := Bool.and_eq_true_iff.mp test
    exact useCap (rotated_supports h unit _ _ _ frame) valid

end SquarePacking.CubePacking.SixFace.BoxTest
