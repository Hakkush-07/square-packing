module

public import SquarePacking.WastedSpace.GridThreshold.CoreSign
import Mathlib.MeasureTheory.Function.Floor

/-! # Sections of the slit mask through the two overlaps

The short projection of each overlap sees a section of width `(1-cos θ)/sin θ`.
Its other projection sees one full period of the slit, with section width
`(1-cos θ)/cos θ`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.GridTile

def shiftedSlit (ε z : ℝ) : Set ℝ := {t | Int.fract (z + t) < ε}

theorem measurable_shiftedSlit (ε z : ℝ) : MeasurableSet (shiftedSlit ε z) :=
  measurableSet_lt (measurable_fract.comp (measurable_const.add measurable_id)) measurable_const

private theorem shiftedSlit_period (z : ℝ) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1) :
    volume.real (Icc 0 1 ∩ shiftedSlit ε z) = ε := by
  have eqn : Icc 0 1 ∩ shiftedSlit ε z =
      (fun x : ℝ => z + x) ⁻¹' (Icc z (z + 1) ∩ {t : ℝ | Int.fract t < ε}) := by
    ext x
    change (0 ≤ x ∧ x ≤ 1) ∧ _ ↔ (z ≤ z + x ∧ z + x ≤ z + 1) ∧ _
    simp [shiftedSlit]
  rw [eqn, measureReal_def, (measurePreserving_add_left volume z).measure_preimage
    (measurableSet_Icc.inter
      (measurableSet_lt measurable_fract measurable_const)).nullMeasurableSet]
  exact slit_on_period z he he'

/-- On an interval shorter than the gap between successive slits, large removed
length forces a single slit to contain the indicated symmetric core. -/
theorem slitCoversPhase_of_length {a ε z L : ℝ} (gap : 2 * a + ε < 1)
    (pos : 0 < volume.real (Icc (-a) a ∩ shiftedSlit ε z))
    (large : a + L ≤ volume.real (Icc (-a) a ∩ shiftedSlit ε z)) : slitCoversPhase ε L z := by
  let D := Icc (-a) a ∩ shiftedSlit ε z
  have ne : D.Nonempty := by
    by_contra! h
    change 0 < volume.real D at pos
    simp [h] at pos
  obtain ⟨x, hx⟩ := ne
  let j := ⌊z + x⌋
  have same (y : ℝ) (hy : y ∈ D) : ⌊z + y⌋ = j := by
    have fx : Int.fract (z + x) < ε := hx.2
    have fy : Int.fract (z + y) < ε := hy.2
    have nx := Int.fract_nonneg (z + x)
    have ny := Int.fract_nonneg (z + y)
    simp only [Int.fract] at fx fy nx ny
    have h₁ : (⌊z + y⌋ : ℝ) < (j : ℝ) + 1 := by
      dsimp [j]; linarith only [gap, nx, ny, fx, fy, hx.1.1, hy.1.2]
    have h₂ : (j : ℝ) < (⌊z + y⌋ : ℝ) + 1 := by
      dsimp [j]; linarith only [gap, nx, ny, fx, fy, hx.1.2, hy.1.1]
    have i₁ : ⌊z + y⌋ < j + 1 := by exact_mod_cast h₁
    have i₂ : j < ⌊z + y⌋ + 1 := by exact_mod_cast h₂
    omega
  have bounds (y : ℝ) (hy : y ∈ D) : (j : ℝ) - z ≤ y ∧ y ≤ j + ε - z := by
    have fy : Int.fract (z + y) < ε := hy.2
    have ny := Int.fract_nonneg (z + y)
    simp only [Int.fract, same y hy] at fy ny
    constructor <;> linarith
  have b := bounds x hx
  have lo := measureReal_mono (μ := volume)
    (show D ⊆ Icc ((j : ℝ) - z) a from fun y hy => ⟨(bounds y hy).1, hy.1.2⟩) (by simp)
  have hi := measureReal_mono (μ := volume)
    (show D ⊆ Icc (-a) (j + ε - z) from fun y hy => ⟨hy.1.1, (bounds y hy).2⟩) (by simp)
  rw [Real.volume_real_Icc_of_le (b.1.trans hx.1.2)] at lo
  rw [Real.volume_real_Icc_of_le (hx.1.1.trans b.2)] at hi
  change a + L ≤ volume.real D at large
  exact ⟨j, by linarith, by linarith⟩

private def strip (D : Set ℝ) (d e l r : ℝ) : Set Point :=
  {p | p.1 ∈ D ∧ d * p.1 + e * p.2 ∈ Icc l r}

private theorem strip_meas {D : Set ℝ} (hD : MeasurableSet D) (d e l r : ℝ) :
    MeasurableSet (strip D d e l r) :=
  (hD.preimage measurable_fst).inter (measurableSet_Icc.preimage (by fun_prop))

private theorem strip_volume {D : Set ℝ} (hD : MeasurableSet D) (d : ℝ) {e l r : ℝ}
    (he : 0 < e) : volume (strip D d e l r) = volume D * ENNReal.ofReal ((r - l) / e) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (strip_meas hD ..)]
  have fiber (x : ℝ) : volume (Prod.mk x ⁻¹' strip D d e l r) =
      D.indicator (fun _ => ENNReal.ofReal ((r - l) / e)) x := by
    by_cases hd : x ∈ D
    · rw [indicator_of_mem hd]
      have eqn : Prod.mk x ⁻¹' strip D d e l r = Icc ((l - d * x) / e) ((r - d * x) / e) := by
        ext y
        change x ∈ D ∧ l ≤ d * x + e * y ∧ d * x + e * y ≤ r ↔ _ ∧ _
        rw [div_le_iff₀ he, le_div_iff₀ he]
        constructor
        · rintro ⟨_, h₁, h₂⟩; constructor <;> linarith
        · rintro ⟨h₁, h₂⟩; exact ⟨hd, by linarith, by linarith⟩
      rw [eqn, Real.volume_Icc]
      congr 1
      ring
    · have eqn : Prod.mk x ⁻¹' strip D d e l r = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => hd h.1
      simp [eqn, hd]
  simp_rw [fiber]
  rw [lintegral_indicator hD, setLIntegral_const, mul_comm]

private theorem strip_bound {D : Set ℝ} (hD : MeasurableSet D) (fin : volume D ≠ ⊤)
    (d : ℝ) {e l r : ℝ} (he : 0 < e) (hlr : l ≤ r) {A : Set Point}
    (sub : A ⊆ strip D d e l r) : volume.real A ≤ volume.real D * ((r - l) / e) := by
  have vol := strip_volume hD d (l := l) (r := r) he
  apply (measureReal_mono (μ := volume) sub (by rw [vol]; finiteness)).trans_eq
  rw [measureReal_def, vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

private theorem strip_bound_swap {D : Set ℝ} (hD : MeasurableSet D) (fin : volume D ≠ ⊤)
    (d : ℝ) {e l r : ℝ} (he : 0 < e) (hlr : l ≤ r) {A : Set Point}
    (sub : A ⊆ Prod.swap ⁻¹' strip D d e l r) : volume.real A ≤ volume.real D * ((r - l) / e) := by
  have eqn := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)
    ).measure_preimage (strip_meas hD d e l r).nullMeasurableSet
  have vol : volume (Prod.swap ⁻¹' strip D d e l r) = volume (strip D d e l r) := eqn
  apply (measureReal_mono (μ := volume) sub (by
    rw [vol, strip_volume hD d he]; finiteness)).trans_eq
  rw [measureReal_def, vol, strip_volume hD d he, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (div_nonneg (sub_nonneg.mpr hlr) he.le)]
  rfl

theorem intrinsicBox_subset_closed (θ l r b t : ℝ) :
    intrinsicBox θ l r b t ⊆ closedIntrinsicBox (Real.cos θ) (Real.sin θ) l r b t := by
  intro p hp
  have eqn : (UnitSquare.mk 0 θ).coord p =
      (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2) := by
    ext <;> simp [UnitSquare.coord] <;> ring
  change (UnitSquare.mk 0 θ).coord p ∈ Ioo l r ×ˢ Ioo b t at hp
  rw [eqn] at hp
  exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩

/-- Physical projections of the first overlap. The second overlap is its clockwise quarter-turn. -/
private theorem overlap_projections {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s)
    (unit : c ^ 2 + s ^ 2 = 1) (ha : 2 * a = c + s - 1) (hb : 2 * b = 1 - c + s)
    (ap : 0 ≤ a) (sp : s ≤ 1) {p : Point} (hp : p ∈ closedIntrinsicBox c s a b a (1 - b)) :
    p.1 ∈ Icc (-a) a ∧ p.2 ∈ Icc 0 1 := by
  let r := c * p.1 + s * p.2
  let t := -s * p.1 + c * p.2
  obtain ⟨⟨h₁, h₂⟩,h₃, h₄⟩ := hp
  change a ≤ r at h₁
  change r ≤ b at h₂
  change a ≤ t at h₃
  change t ≤ 1 - b at h₄
  have xp : p.1 = c * r - s * t := by dsimp [r, t]; linear_combination -p.1 * unit
  have yp : p.2 = s * r + c * t := by dsimp [r, t]; linear_combination -p.2 * unit
  have xlo : c * a - s * (1 - b) = -a := by
    linear_combination (c + 1) / 2 * ha + s / 2 * hb + unit / 2
  have xhi : c * b - s * a = a := by linear_combination c / 2 * hb - (s + 1) / 2 * ha - unit / 2
  have cc : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have bp : 0 ≤ b := by linarith
  have bp' : 0 ≤ 1 - b := by linarith
  rw [xp, yp]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [← xlo]; linarith [mul_le_mul_of_nonneg_left h₁ hc.le, mul_le_mul_of_nonneg_left h₄ hs.le]
  · rw [← xhi]; linarith [mul_le_mul_of_nonneg_left h₂ hc.le, mul_le_mul_of_nonneg_left h₃ hs.le]
  · exact add_nonneg (mul_nonneg hs.le (ap.trans h₁)) (mul_nonneg hc.le (ap.trans h₃))
  · nlinarith only [mul_le_mul_of_nonneg_left h₂ hs.le, mul_le_mul_of_nonneg_left h₄ hc.le,
      mul_le_mul_of_nonneg_right sp bp, mul_le_mul_of_nonneg_right cc bp']

/-- Separate the cuts in the short projections. The two long projections
together cost at most twice the slit width times the secant excess. -/
theorem slitOverlapLoss_cuts (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    (tilt : 0 < q.inclination) :
    let Q := positiveTile q
    let c := Real.cos Q.angle
    let s := Real.sin Q.angle
    let a := (c + s - 1) / 2
    let z := Q.center - ((1 / 2, 1 / 2) : Point)
    let U := volume.real (Icc (-a) a ∩ shiftedSlit ε z.1)
    let V := volume.real (Icc (-a) a ∩ shiftedSlit ε z.2)
    let b := (1 - c + s) / 2
    let X := intrinsicBox Q.angle a b a (1 - b)
    let Y := intrinsicBox Q.angle a (1 - b) (-b) (-a)
    let A := volume.real (X ∩ Prod.fst ⁻¹' shiftedSlit ε z.1)
    let B := volume.real (Y ∩ Prod.snd ⁻¹' shiftedSlit ε z.2)
    slitOverlapLoss ε q ≤ A + B + 2 * ((1 - c) / c) * ε ∧
      A ≤ U * ((1 - c) / s) ∧ B ≤ V * ((1 - c) / s) := by
  intro Q c s a z U V b X Y A B
  let θ := Q.angle
  let L := shiftedSlit ε z.1
  let R := shiftedSlit ε z.2
  let S := (fun u : Point => z + u) ⁻¹' AboveInt.slitSet ε
  have th : θ = q.inclination := positiveTile_angle q
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [q.inclination_le, Real.pi_pos], by linarith [q.inclination_le, Real.pi_pos]⟩
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ from th ▸ tilt)
    (by linarith [q.inclination_le, Real.pi_pos])
  have unit : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have cap : c ≤ 1 := Real.cos_le_one θ
  have sap : s ≤ 1 := Real.sin_le_one θ
  have ap : 0 ≤ a := by
    by_contra! neg
    have lt : c + s < 1 := by dsimp [a] at neg; linarith
    nlinarith only [unit, mul_nonneg (add_nonneg hc.le hs.le) (sub_nonneg.mpr lt.le),
      lt, mul_nonneg hc.le hs.le]
  have ab : a ≤ b := by dsimp [a, b]; linarith
  have width : b - a = 1 - c := by dsimp [a, b]; ring
  have Xc {p : Point} (hp : p ∈ X) := intrinsicBox_subset_closed θ a b a (1 - b) hp
  have Yc {p : Point} (hp : p ∈ Y) := intrinsicBox_subset_closed θ a (1 - b) (-b) (-a) hp
  have Xp {p : Point} (hp : p ∈ X) := overlap_projections hc hs unit
    (a := a) (b := b) (by dsimp [a]; ring) (by dsimp [b]; ring) ap sap (Xc hp)
  have Yp {p : Point} (hp : p ∈ Y) : p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc (-a) a := by
    have h := Yc hp
    have t : (-p.2, p.1) ∈ closedIntrinsicBox c s a b a (1 - b) := by
      obtain ⟨⟨h₁, h₂⟩,h₃, h₄⟩ := h
      change a ≤ c * p.1 + s * p.2 at h₁
      change c * p.1 + s * p.2 ≤ 1 - b at h₂
      change -b ≤ -s * p.1 + c * p.2 at h₃
      change -s * p.1 + c * p.2 ≤ -a at h₄
      change (_ ≤ _ ∧ _ ≤ _) ∧ _ ≤ _ ∧ _ ≤ _
      dsimp only
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := overlap_projections hc hs unit
      (by dsimp [a]; ring) (by dsimp [b]; ring) ap sap t
    dsimp only at h₁ h₂ h₃
    exact ⟨h₃, by linarith, by linarith⟩
  have splitArea (T : Set Point) : volume.real (T ∩ S) ≤
      volume.real (T ∩ Prod.fst ⁻¹' L) + volume.real (T ∩ Prod.snd ⁻¹' R) := by
    have eqn : T ∩ S = (T ∩ Prod.fst ⁻¹' L) ∪ (T ∩ Prod.snd ⁻¹' R) := by
      ext p
      change _ ∧ (_ ∨ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
      exact and_or_left
    rw [eqn]
    exact measureReal_union_le ..
  have mf (v : ℝ) (l r : ℝ) : MeasurableSet (Icc l r ∩ shiftedSlit ε v) :=
    measurableSet_Icc.inter (measurable_shiftedSlit ..)
  have fin (v : ℝ) (l r : ℝ) : volume (Icc l r ∩ shiftedSlit ε v) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left (by simp)
  have xx := strip_bound (mf z.1 (-a) a) (fin _ _ _) c hs ab
    (A := X ∩ Prod.fst ⁻¹' L) (fun p h => ⟨⟨(Xp h.1).1, h.2⟩,(Xc h.1).1⟩)
  have xy := strip_bound_swap (mf z.2 0 1) (fin _ _ _) s hc ab
    (A := X ∩ Prod.snd ⁻¹' R) (fun p h => ⟨⟨(Xp h.1).2, h.2⟩, by
      have e := (Xc h.1).1
      change c * p.1 + s * p.2 ∈ Icc a b at e
      simpa [strip, add_comm] using e⟩)
  have yx := strip_bound (mf z.1 0 1) (fin _ _ _) (-s) hc (neg_le_neg ab)
    (A := Y ∩ Prod.fst ⁻¹' L) (fun p h => ⟨⟨(Yp h.1).1, h.2⟩,(Yc h.1).2⟩)
  have yy := strip_bound_swap (mf z.2 (-a) a) (fin _ _ _) (-c) hs ab
    (A := Y ∩ Prod.snd ⁻¹' R) (fun p h => ⟨⟨(Yp h.1).2, h.2⟩, by
      have e := (Yc h.1).2
      change -b ≤ -s * p.1 + c * p.2 ∧ -s * p.1 + c * p.2 ≤ -a at e
      change a ≤ -c * p.2 + s * p.1 ∧ -c * p.2 + s * p.1 ≤ b
      constructor <;> linarith [e.1, e.2]⟩)
  rw [shiftedSlit_period _ he he'] at xy yx
  rw [show -a - -b = b - a by ring] at yx
  rw [width] at xx xy yx yy
  refine ⟨?_,xx,yy⟩
  change volume.real (X ∩ S) + volume.real (Y ∩ S) ≤
    volume.real (X ∩ Prod.fst ⁻¹' L) + volume.real (Y ∩ Prod.snd ⁻¹' R) + _
  linarith only [splitArea X,splitArea Y,xy,yx]

/-- The total area removed from the overlaps is controlled by the two removed
lengths through the short projections, plus a full-period error. -/
theorem slitOverlapLoss_le_sections (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    (tilt : 0 < q.inclination) :
    let Q := positiveTile q
    let c := Real.cos Q.angle
    let s := Real.sin Q.angle
    let a := (c + s - 1) / 2
    let z := Q.center - ((1 / 2, 1 / 2) : Point)
    let U := volume.real (Icc (-a) a ∩ shiftedSlit ε z.1)
    let V := volume.real (Icc (-a) a ∩ shiftedSlit ε z.2)
    slitOverlapLoss ε q ≤ (1 - c) / s * (U + V) + 2 * ((1 - c) / c) * ε := by
  intro Q c s a z U V
  obtain ⟨cost,x,y⟩ := slitOverlapLoss_cuts q he he' tilt
  apply cost.trans
  refine add_le_add ((add_le_add x y).trans_eq ?_) le_rfl
  change U * ((1 - c) / s) + V * ((1 - c) / s) = _
  ring

end SquarePacking.WastedSpace.GridTile
