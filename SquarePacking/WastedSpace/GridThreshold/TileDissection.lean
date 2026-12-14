module

public import SquarePacking.WastedSpace.GridThreshold.PeriodicTile
public import SquarePacking.WastedSpace.GridThreshold.TileGeometry

/-! # Exact periodic discrepancy of one rotated square

Delete from the square one copy of each overlap and insert the central hole.
The resulting region has area one and injects into the integer torus.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.GridTile

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- An open rectangle in the intrinsic coordinates at angle θ. -/
def intrinsicBox (θ l r b t : ℝ) : Set Point :=
  (UnitSquare.mk 0 θ).coord ⁻¹' (Ioo l r ×ˢ Ioo b t)

theorem measurable_intrinsicBox (θ l r b t : ℝ) : MeasurableSet (intrinsicBox θ l r b t) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).preimage (by unfold UnitSquare.coord; fun_prop)

theorem intrinsicBox_area (θ l r b t : ℝ) (hx : l ≤ r) (hy : b ≤ t) :
    volume.real (intrinsicBox θ l r b t) = (r - l) * (t - b) := by
  rw [intrinsicBox, measureReal_def, (UnitSquare.mk 0 θ).measurePreserving_coord.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hx), ENNReal.toReal_ofReal (sub_nonneg.mpr hy)]

theorem intrinsicBox_finite (θ l r b t : ℝ) : volume (intrinsicBox θ l r b t) ≠ ⊤ := by
  rw [intrinsicBox, (UnitSquare.mk 0 θ).measurePreserving_coord.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  finiteness

private theorem lattice_neighbors (q : UnitSquare) {p : Point} {i j : ℤ}
    (hp : p ∈ q.openTile) (hp' : (p.1 + i, p.2 + j) ∈ q.openTile) :
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = -1) := by
  let c := Real.cos q.angle
  let s := Real.sin q.angle
  let r := (i : ℝ) * c + (j : ℝ) * s
  let t := -(i : ℝ) * s + (j : ℝ) * c
  have hr : |r| < 1 ∧ |t| < 1 := by
    rcases hp with ⟨⟨hx, hx'⟩, hy, hy'⟩
    rcases hp' with ⟨⟨hu, hu'⟩, hv, hv'⟩
    dsimp only [UnitSquare.coord] at hx hx' hy hy' hu hu' hv hv'
    dsimp [r, t, c, s]
    rw [abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  have dist : (i : ℝ) ^ 2 + (j : ℝ) ^ 2 < 2 := calc
    _ = r ^ 2 + t ^ 2 := by
      dsimp [r, t, c, s]
      linear_combination -((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * Real.sin_sq_add_cos_sq q.angle
    _ < 1 ^ 2 + (1 : ℝ) ^ 2 := by
      simpa only [sq_abs] using add_lt_add ((sq_lt_sq₀ (abs_nonneg r) zero_le_one).mpr hr.1)
        ((sq_lt_sq₀ (abs_nonneg t) zero_le_one).mpr hr.2)
    _ = 2 := by norm_num
  have hn : i ^ 2 + j ^ 2 < 2 := by exact_mod_cast dist
  have hi : -1 ≤ i ∧ i ≤ 1 := by constructor <;> nlinarith [sq_nonneg j]
  have hj : -1 ≤ j ∧ j ≤ 1 := by constructor <;> nlinarith [sq_nonneg i]
  obtain ⟨_, _⟩ := hi
  obtain ⟨_, _⟩ := hj
  interval_cases i <;> interval_cases j <;> norm_num at *

private def base (θ : ℝ) : UnitSquare := ⟨(1 / 2, 1 / 2), θ⟩

private def overlapX (θ : ℝ) : Set Point :=
  (base θ).openTile ∩ {p | (p.1 + 1, p.2) ∈ (base θ).openTile}

private def overlapY (θ : ℝ) : Set Point :=
  (base θ).openTile ∩ {p | (p.1, p.2 + 1) ∈ (base θ).openTile}

private def hole (θ : ℝ) : Set Point :=
  let a := (Real.cos θ + Real.sin θ - 1) / 2
  intrinsicBox θ (-a) a (-a) a

private theorem overlap_boxes (θ : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) :
    let c := Real.cos θ
    let s := Real.sin θ
    let a := (c + s - 1) / 2
    let b := (1 - c + s) / 2
    overlapX θ = intrinsicBox θ a b a (1 - b) ∧
      overlapY θ = intrinsicBox θ a (1 - b) (-b) (-a) := by
  dsimp only
  constructor <;> ext p <;>
    simp only [overlapX, overlapY, base, mem_inter_iff, mem_ofPred_eq, UnitSquare.openTile,
      intrinsicBox, mem_preimage, mem_prod, mem_Ioo, UnitSquare.coord, Prod.fst_zero, Prod.snd_zero,
      sub_zero] <;>
    constructor
  all_goals
    first
    | rintro ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, h₈⟩
      exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
    | rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩,
        ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

private theorem hole_misses_base (θ : ℝ) {p : Point} (hp : p ∈ hole θ) (i j : ℤ) :
    (p.1 + i, p.2 + j) ∉ (base θ).openTile := by
  intro h
  have hc := (base θ).openTile_subset_closedTile h
  have trans : p ∈ (UnitSquare.mk ((-(i : ℝ)) + 1 / 2, (-(j : ℝ)) + 1 / 2) θ).closedTile := by
    simpa only [base, UnitSquare.closedTile, mem_preimage, UnitSquare.coord, mem_prod, mem_Icc,
      sub_add_eq_sub_sub, sub_neg_eq_add] using hc
  apply (Set.disjoint_left.mp (hole_disjoint_lattice_tile θ (-i) (-j)) hp)
  simpa only [Int.cast_neg] using trans

private theorem hole_small (θ : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) {p : Point}
    (hp : p ∈ hole θ) : |p.1| < 1 / 2 ∧ |p.2| < 1 / 2 := by
  let c := Real.cos θ
  let s := Real.sin θ
  let a := (c + s - 1) / 2
  let r := c * p.1 + s * p.2
  let t := -s * p.1 + c * p.2
  have hr : |r| < a ∧ |t| < a := by
    rcases hp with ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    dsimp only [UnitSquare.coord, Prod.fst_zero, Prod.snd_zero, sub_zero] at h₁ h₂ h₃ h₄
    dsimp [a, r, t, c, s]
    rw [abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  have unit : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have width : c + s ≤ 3 / 2 := by nlinarith [sq_nonneg (c - s), sq_nonneg (c + s - 3 / 2)]
  have ha : a ≤ 1 / 4 := by dsimp [a]; linarith
  have rc : |r| < 1 / 4 := hr.1.trans_le ha
  have tc : |t| < 1 / 4 := hr.2.trans_le ha
  have sc (z : ℝ) : |s * z| ≤ |z| := by
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_of_le_one_left (abs_nonneg z) (Real.sin_le_one _)
  have cc (z : ℝ) : |c * z| ≤ |z| := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_left (abs_nonneg z) (Real.cos_le_one _)
  have ex : p.1 = c * r - s * t := by dsimp only [r, t]; linear_combination -p.1 * unit
  have ey : p.2 = s * r + c * t := by dsimp only [r, t]; linear_combination -p.2 * unit
  constructor
  · calc |p.1| = |c * r - s * t| := congrArg _ ex
         _ ≤ |r| + |t| := (abs_sub ..).trans (add_le_add (cc r) (sc t))
         _ < 1 / 2 := by linarith
  · calc |p.2| = |s * r + c * t| := congrArg _ ey
         _ ≤ |r| + |t| := (abs_add_le ..).trans (add_le_add (sc r) (cc t))
         _ < 1 / 2 := by linarith

private theorem dissection_injective (θ : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) :
    let Q := (base θ).openTile
    let S := (Q \ (overlapX θ ∪ overlapY θ)) ∪ hole θ
    ∀ {p : Point} {i j : ℤ}, p ∈ S → (p.1 + i, p.2 + j) ∈ S → i = 0 ∧ j = 0 := by
  intro Q S p i j hp hp'
  let R := Q \ (overlapX θ ∪ overlapY θ)
  have notX (z : Point) (hz : z ∈ R) : (z.1 + 1, z.2) ∉ Q :=
    fun h => hz.2 (Or.inl ⟨hz.1, h⟩)
  have notY (z : Point) (hz : z ∈ R) : (z.1, z.2 + 1) ∉ Q :=
    fun h => hz.2 (Or.inr ⟨hz.1, h⟩)
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · rcases lattice_neighbors (base θ) hp.1 hp'.1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact False.elim (notX p hp (by simpa using hp'.1))
    · apply False.elim (notX _ hp' ?_)
      simpa using hp.1
    · exact False.elim (notY p hp (by simpa using hp'.1))
    · apply False.elim (notY _ hp' ?_)
      simpa using hp.1
  · exact False.elim (hole_misses_base θ hp' (-i) (-j) (by simpa using hp.1))
  · exact False.elim (hole_misses_base θ hp i j hp'.1)
  · obtain ⟨a, b⟩ := hole_small θ hc hs hp
    obtain ⟨c, d⟩ := hole_small θ hc hs hp'
    rw [abs_lt] at a b c d
    have hi : (-1 : ℝ) < i ∧ (i : ℝ) < 1 := ⟨by linarith [c.1, a.2], by linarith [c.2, a.1]⟩
    have hj : (-1 : ℝ) < j ∧ (j : ℝ) < 1 := ⟨by linarith [d.1, b.2], by linarith [d.2, b.1]⟩
    have hi' : -1 < i ∧ i < 1 := by exact_mod_cast hi
    have hj' : -1 < j ∧ j < 1 := by exact_mod_cast hj
    omega

/-- Integral on a rotated tile minus a full period. The three intrinsic
rectangles are respectively the horizontal overlap, the vertical overlap
and the single uncovered hole. A translate of the weight gives arbitrary
placement of the tile relative to both periodic slits. -/
theorem periodic_tile_dissection (θ : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ)
    {f : Point → ℝ} (mf : Measurable f)
    (per : ∀ (i j : ℤ) (p : Point), f (p.1 + i, p.2 + j) = f p)
    (hf : ∀ p, 0 ≤ f p) {M : ℝ} (bound : ∀ p, f p ≤ M) :
    let a := (Real.cos θ + Real.sin θ - 1) / 2
    let b := (1 - Real.cos θ + Real.sin θ) / 2
    (∫ p in (UnitSquare.mk (1 / 2, 1 / 2) θ).closedTile, f p) -
        (∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f p) =
      (∫ p in intrinsicBox θ a b a (1 - b), f p) +
        (∫ p in intrinsicBox θ a (1 - b) (-b) (-a), f p) -
        ∫ p in intrinsicBox θ (-a) a (-a) a, f p := by
  intro a b
  let Q := (base θ).openTile
  let X := overlapX θ
  let Y := overlapY θ
  let H := hole θ
  let R := Q \ (X ∪ Y)
  obtain ⟨xbox, ybox⟩ := overlap_boxes θ hc hs
  change X = intrinsicBox θ a b a (1 - b) at xbox
  change Y = intrinsicBox θ a (1 - b) (-b) (-a) at ybox
  have ha : 0 ≤ a := by
    have pos := mul_nonneg hc hs
    by_contra! h
    dsimp only [a] at h
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg (add_nonneg hc hs)
      (show 0 ≤ 1 - (Real.cos θ + Real.sin θ) by linarith)]
  have ab : a ≤ b := by dsimp [a, b]; linarith [Real.cos_le_one θ]
  have ac : a ≤ 1 - b := by dsimp [a, b]; linarith [Real.sin_le_one θ]
  have mx : MeasurableSet X := xbox ▸ measurable_intrinsicBox ..
  have my : MeasurableSet Y := ybox ▸ measurable_intrinsicBox ..
  have mh : MeasurableSet H := measurable_intrinsicBox ..
  have mr : MeasurableSet R := (base θ).isOpen_openTile.measurableSet.diff (mx.union my)
  have sub : X ∪ Y ⊆ Q := union_subset inter_subset_left inter_subset_left
  have xyd : Disjoint X Y := by
    rw [xbox, ybox, disjoint_left]
    rintro p ⟨_, t, _⟩ ⟨_, _, t'⟩
    exact (not_lt_of_ge (by linarith : -a ≤ a)) (t.trans t')
  have rh : Disjoint R H := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact hole_misses_base θ h₂ 0 0 (by simpa using h₁.1)
  have xfin : volume X ≠ ⊤ := xbox ▸ intrinsicBox_finite θ a b a (1 - b)
  have yfin : volume Y ≠ ⊤ := ybox ▸ intrinsicBox_finite θ a (1 - b) (-b) (-a)
  have hfin : volume H ≠ ⊤ := intrinsicBox_finite θ (-a) a (-a) a
  have qfin : volume Q ≠ ⊤ := by simp [Q]
  have rfin : volume R ≠ ⊤ := measure_ne_top_of_subset sdiff_subset qfin
  have sa : volume (R ∪ H) = 1 := by
    have realArea : volume.real (R ∪ H) = 1 := by
      rw [measureReal_union rh mh rfin hfin, show volume.real R = _ from
        measureReal_sdiff sub (mx.union my) qfin, measureReal_union xyd my xfin yfin, xbox, ybox,
        intrinsicBox_area _ _ _ _ _ ab ac, intrinsicBox_area _ _ _ _ _ ac (neg_le_neg ab),
        show volume.real H = _ from intrinsicBox_area θ (-a) a (-a) a (by linarith) (by linarith)]
      have qarea : volume.real Q = 1 := by simp [Q, measureReal_def]
      rw [qarea]
      dsimp only [a, b]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have fin := measure_union_ne_top rfin hfin
    exact (ENNReal.toReal_eq_toReal_iff' fin ENNReal.one_ne_top).mp
      (realArea.trans ENNReal.toReal_one.symm)
  have hi {S : Set Point} (hS : volume S ≠ ⊤) : IntegrableOn f S :=
    IntegrableOn.of_bound hS.lt_top mf.aestronglyMeasurable M
      (ae_of_all _ fun p => by simpa [Real.norm_of_nonneg (hf p)] using bound p)
  have balance := integral_lattice_injective_eq (mr.union mh) sa
    (dissection_injective θ hc hs) mf per hf bound
  rw [setIntegral_union rh mh (hi rfin) (hi hfin),
    show (∫ p in R, f p) = _ from setIntegral_sdiff (mx.union my) (hi qfin) sub,
    setIntegral_union xyd my (hi xfin) (hi yfin)] at balance
  change (∫ p in (base θ).closedTile, f p) - _ = _
  rw [setIntegral_congr_set (base θ).closedTile_ae_eq_openTile, ← xbox, ← ybox]
  change (∫ p in Q, f p) - _ = _ - ∫ p in H, f p
  linarith

/-- An arbitrary translate of the half-open unit cell has the same periodic mass. -/
theorem periodic_cell_translate (z : Point) {f : Point → ℝ} (mf : Measurable f)
    (per : ∀ (i j : ℤ) (p : Point), f (p.1 + i, p.2 + j) = f p)
    (hf : ∀ p, 0 ≤ f p) {M : ℝ} (bound : ∀ p, f p ≤ M) :
    (∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f (z + p)) =
      ∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f p := by
  let U := Ico z.1 (z.1 + 1) ×ˢ Ico z.2 (z.2 + 1)
  have pre : (fun p : Point => z + p) ⁻¹' U = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    ext p
    simp [U]
  have move := (measurePreserving_add_left volume z).setIntegral_preimage_emb
    (Homeomorph.addLeft z).measurableEmbedding f U
  rw [pre] at move
  apply move.trans
  have area : volume U = 1 := by
    dsimp only [U]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    simp
  apply integral_lattice_injective_eq (measurableSet_Ico.prod measurableSet_Ico) area _
    mf per hf bound
  intro p i j hp hp'
  rcases hp with ⟨⟨hx, hx'⟩, hy, hy'⟩
  rcases hp' with ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩
  have uniq {v t : ℝ} (k : ℤ) (hv : t ≤ v) (hv' : v < t + 1)
      (hk : t ≤ v + k) (hk' : v + k < t + 1) : k = 0 := by
    have h : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have h' : -1 < k ∧ k < 1 := by exact_mod_cast h
    omega
  exact ⟨uniq i hx hx' hx₁ hx₂, uniq j hy hy' hy₁ hy₂⟩

/-- The hole and overlap formula at the actual centre phase of a tile. -/
theorem periodic_tile_dissection_at (q : UnitSquare) (hc : 0 ≤ Real.cos q.angle)
    (hs : 0 ≤ Real.sin q.angle) {f : Point → ℝ} (mf : Measurable f)
    (per : ∀ (i j : ℤ) (p : Point), f (p.1 + i, p.2 + j) = f p)
    (hf : ∀ p, 0 ≤ f p) {M : ℝ} (bound : ∀ p, f p ≤ M) :
    let a := (Real.cos q.angle + Real.sin q.angle - 1) / 2
    let b := (1 - Real.cos q.angle + Real.sin q.angle) / 2
    let z := q.center - ((1 / 2, 1 / 2) : Point)
    let F := fun p => f (z + p)
    (∫ p in q.closedTile, f p) - (∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f p) =
      (∫ p in intrinsicBox q.angle a b a (1 - b), F p) +
        (∫ p in intrinsicBox q.angle a (1 - b) (-b) (-a), F p) -
        ∫ p in intrinsicBox q.angle (-a) a (-a) a, F p := by
  intro a b z F
  have eqn : q = (base q.angle).translate z := by
    cases q with | mk v θ =>
      congr 1
      change v = (1 / 2, 1 / 2) + (v - (1 / 2, 1 / 2))
      abel
  have pre : (fun p : Point => z + p) ⁻¹' q.closedTile = (base q.angle).closedTile := by
    ext p
    change z + p ∈ q.closedTile ↔ _
    conv_lhs => rw [eqn, UnitSquare.mem_closedTile_translate]
    simp
  have move := (measurePreserving_add_left volume z).setIntegral_preimage_emb
    (Homeomorph.addLeft z).measurableEmbedding f q.closedTile
  rw [pre] at move
  have per' (i j : ℤ) (p : Point) : F (p.1 + i, p.2 + j) = F p := by
    change f (z.1 + (p.1 + i), z.2 + (p.2 + j)) = f (z + p)
    simpa only [Prod.fst_add, Prod.snd_add, add_assoc] using per i j (z + p)
  have h := periodic_tile_dissection q.angle hc hs (f := F)
    (mf.comp (measurable_const.add measurable_id)) per' (fun p => hf _) (fun p => bound _)
  change (∫ p in (base q.angle).closedTile, f (z + p)) -
    (∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f (z + p)) = _ at h
  rwa [move, periodic_cell_translate z mf per hf bound] at h

end SquarePacking.WastedSpace.GridTile
