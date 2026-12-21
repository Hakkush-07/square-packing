module

public import SquarePacking.CubePacking.SquareSections.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local arithmetic tests for the common-plane bound

The phase test concerns only one coordinate v of the projected section.
On the other boxes, the two supports and product estimate give a single
polynomial. The checker need only establish its corner inequalities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.CubePacking.SquareSections


def Direction (a b c h z : ℝ) : Prop :=
  ∃ K, 2 * |z - (h + (a + b + c) / 2)| ≤ K ∧
    ((9 / 10 ≤ a ∧ K = a - b - c) ∨
     (∃ r, AlignedTest a b c K r) ∨ ∃ r, DiagonalTest a b c K r)

def Orientation (a b c h : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
    0 ≤ h ∧ 2 * h + a + b + c ≤ 5

theorem Direction.inscribe {a b c h z : ℝ} (t : Direction a b c h z)
    (o : Orientation a b c h) (q : UnitCube) (row : q.verticalRow = ![a, b, c])
    (center : q.center 2 = h + (a + b + c) / 2) : q.containsSquareAt z := by
  obtain ⟨hc,hcb,hba,hu,_⟩ := o
  obtain ⟨K,hK,ht⟩ := t
  have hs : Supports ![a, b, c] K := by
    rcases ht with ⟨ha,rfl⟩ | ⟨_,ht⟩ | ⟨_,ht⟩
    · exact (supports_of_flat_nonneg hc hcb hba hu ha).1
    · exact ht.supports_nonneg hc hcb hba hu
    · exact ht.supports_nonneg hc hcb hba hu
  refine hs.inscribe q row ?_ (by rw [center]; exact hK)
  intro i
  fin_cases i
  · exact (hc.trans hcb).trans hba
  · exact hc.trans hcb
  · exact hc

def atLevel (x c v : ℝ) : ℝ :=
  ∑ j, (2 * (area j : ℝ) / 100000) * ramp j (x,c) v

private theorem atLevel_integral (x c : ℝ) :
    IntegrableOn (atLevel x c) (Icc 0 1) volume ∧
    (∫ v in Icc (0 : ℝ) 1, atLevel x c v) = integratedArea (x,c) := by
  have hi (j : Plane) (_ : j ∈ Finset.univ) :
      IntegrableOn (fun v => (2 * (area j : ℝ) / 100000) * ramp j (x,c) v) (Icc 0 1) volume :=
    (show Continuous _ by unfold ramp; fun_prop).integrableOn_Icc
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold atLevel
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, integratedArea, moment]

def Phase (a b c h G : ℝ) : Prop :=
  ∀ v ∈ Icc (0 : ℝ) 1, 2 * a * b * (1 - G) ≤
    atLevel h c v + atLevel (h+a+b) c v - atLevel (h+a) c v - atLevel (h+b) c v

def Box (a b c h G : ℝ) : Prop :=
  ∃ p : SupportTerms, ∃ b₀ b₁ c₀ c₁ h₀ h₁,
    b ∈ Icc b₀ b₁ ∧ c ∈ Icc c₀ c₁ ∧ h ∈ Icc h₀ h₁ ∧
    (∀ x ∈ Icc b₀ b₁, ∀ y ∈ Icc c₀ c₁, x ^ 2 + y ^ 2 ≤ 1) ∧
    (∀ x ∈ ({b₀, b₁} : Set ℝ), ∀ y ∈ ({c₀, c₁} : Set ℝ), ∀ z ∈ ({h₀, h₁} : Set ℝ),
      0 ≤ areaTest p integratedArea x y z) ∧
    p.eval b c h ≤ integratedArea (h,c) + integratedArea (h+a+b,c) - 2*a*b*(1-G)

/-- At a horizontal face there is no division by the tilt. -/
def Axis (a b c h G : ℝ) : Prop :=
  a = 1 ∧ b = 0 ∧ c = 0 ∧ 100000 * (1 - G) ≤
    ∑ j, if height j - h ∈ Icc (0 : ℝ) 1 then (area j : ℝ) else 0

def LocalChecks : Prop :=
  ∀ a b c h, Orientation a b c h → ∃ J : Finset Plane,
    (∀ j ∈ J, Direction a b c h (height j)) ∧
    let G := (∑ j ∈ J, (bonus j : ℝ)) / 100000
    Axis a b c h G ∨ (0 < b ∧ (Phase a b c h G ∨ Box a b c h G))

private theorem phase_bound {a b c h G : ℝ} (t : Phase a b c h G) :
    2*a*b*(1-G) ≤ integratedArea (h,c) + integratedArea (h+a+b,c) -
      integratedArea (h+a,c) - integratedArea (h+b,c) := by
  have hi (x) := (atLevel_integral x c).1
  have he (x) := (atLevel_integral x c).2
  have h₁ := (hi h).add (hi (h+a+b))
  have h₂ := h₁.sub (hi (h+a))
  have le := setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ))
    (b := 1)).ne) (h₂.sub (hi (h+b))) measurableSet_Icc t
  rw [integral_sub' h₂ (hi _), integral_sub' h₁ (hi _), integral_add' (hi _) (hi _),
    he, he, he, he] at le
  simpa [setIntegral_const, Real.volume_real_Icc] using le

private theorem axis_bound {a b c h G : ℝ} (t : Axis a b c h G) (q : UnitCube)
    (row : q.verticalRow = ![a, b, c]) (center : q.center 2 = h + (a + b + c) / 2) :
    100000 * (1-G) ≤ areaMass q := by
  obtain ⟨rfl,rfl,rfl,ht⟩ := t
  refine ht.trans (Finset.sum_le_sum fun j _ => ?_)
  split
  · rename_i hx
    have hp : 0 < q.verticalRow 0 := by rw [row]; exact zero_lt_one
    rw [q.section_area_eq _ hp, row, center, Fin.sum_univ_three]
    have hs : sectionBand 1 0 0 (height j - (h+(1+0+0)/2)+(1+0+0)/2) = rect 1 1 := by
      refine inter_eq_left.mpr fun p _ => ?_
      change (0:ℝ)*p.1+0*p.2 ∈ Icc _ _
      constructor <;> linarith [hx.1,hx.2]
    change _ ≤ (area j : ℝ) * ((1:ℝ)⁻¹ * volume.real
      (sectionBand 1 0 0 (height j-(h+(1+0+0)/2)+(1+0+0)/2)))
    rw [hs,measureReal_def,SquarePacking.Packing.volume_rect zero_le_one]
    norm_num
  · exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

theorem LocalChecks.score_le (tests : LocalChecks) {a b c h : ℝ} (o : Orientation a b c h)
    (q : UnitCube) (row : q.verticalRow = ![a, b, c]) (center : q.center 2 = h + (a + b + c) / 2) :
    100000 ≤ ∑ j, score q j (height j) := by
  obtain ⟨J,hJ,ht⟩ := tests a b c h o
  let G := (∑ j ∈ J, (bonus j : ℝ)) / 100000
  have ar : 100000 * (1-G) ≤ areaMass q := by
    rcases ht with ax | ⟨hb,ht⟩
    · exact axis_bound ax q row center
    have ha := hb.trans_le o.2.2.1
    have le : 2*a*b*(1-G) ≤ integratedArea (h,c) + integratedArea (h+a+b,c) -
        integratedArea (h+a,c) - integratedArea (h+b,c) := by
      rcases ht with hp | ⟨p,_,_,_,_,_,_,h₁,h₂,h₃,hd,hv,he⟩
      · exact phase_bound hp
      have pos := integratedArea_corner_test p hd hv h₁ h₂ h₃
      unfold areaTest at pos
      rw [show 1-b^2-c^2 = a^2 by linarith [o.2.2.2.1], Real.sqrt_sq ha.le] at pos
      change _ ≤ _ - 2*a*b*(1-G) at he
      linarith
    have H := (mul_le_mul_iff_right₀ (show 0 < 2*a*b by positivity)).mp
      (le.trans (area_difference q row center ha hb))
    linarith
  have bonus_le : ∑ j ∈ J, (bonus j : ℝ) ≤ ∑ j, (bonus j : ℝ)*q.squareIndicator (height j) := by
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ J) ?_)
    · intro j hj
      simp [UnitCube.squareIndicator, (hJ j hj).inscribe o q row center]
    · intro j _ _
      unfold UnitCube.squareIndicator
      split <;> positivity
  unfold score
  rw [Finset.sum_add_distrib]
  change _ ≤ areaMass q + _
  unfold G at ar
  linarith

private def mirror : Equiv.Perm Plane where
  toFun j := (j.1,!j.2)
  invFun j := (j.1,!j.2)
  left_inv _ := by simp
  right_inv _ := by simp

private theorem mirror_height (j : Plane) : height (mirror j) = 5 - height j := by
  have small : ∀ i : Fin 74, (rows.get i).hundredths ≤ 500 := by decide +kernel
  obtain ⟨i, b⟩ := j
  cases b <;> simp [height, hundredths, mirror, Nat.cast_sub (small i)] <;> ring

private theorem reflect_le (q : UnitCube) :
    ∑ j, score (q.reflect 5) j (height j) ≤ ∑ j, score q j (height j) := by
  rw [← Equiv.sum_comp mirror (fun j => score q j (height j))]
  apply Finset.sum_le_sum
  intro j _
  rw [mirror_height, score, score, q.section_area_reflect]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  unfold UnitCube.squareIndicator
  split
  · rename_i hs
    simp [q.containsSquareAt_of_reflect hs]
  · split <;> norm_num

theorem LocalChecks.oneCube (tests : LocalChecks) : OneCubeBound := by
  intro p inside
  obtain ⟨q,_,he,hn,hs⟩ := p.exists_sorted
  have slab : ∀ x ∈ q.closedTile, x 2 ∈ Icc 0 5 := he.symm ▸ inside
  have bot := q.height_above_floor fun x hx => (slab x hx).1
  have top : q.center 2 + (∑ j, q.verticalRow j) / 2 ≤ 5 := by
    have hd : q.center + q.frame.symm (fun _ => 1/2) ∈ q.closedTile := by
      rw [UnitCube.mem_closedTile]
      simp [UnitCube.coord]
    have ht := (slab _ hd).2
    simp only [Pi.add_apply, q.height_displacement, ← Finset.sum_mul] at ht
    linarith
  have transfer (j : Plane) : score p j (height j) = score q j (height j) := by
    have areas : q.sectionAt (height j) = p.sectionAt (height j) := by
      simp only [UnitCube.sectionAt, he]
    have bonus_eq : q.containsSquareAt (height j) = p.containsSquareAt (height j) := by
      simp only [UnitCube.containsSquareAt, areas]
    simp only [score, UnitCube.squareIndicator, areas]
    split_ifs <;> first | rfl | grind
  simp_rw [transfer]
  let a := q.verticalRow 0
  let b := q.verticalRow 1
  let c := q.verticalRow 2
  have hu : a^2+b^2+c^2 = 1 := by simpa [Fin.sum_univ_three] using q.sum_sq_verticalRow
  have row : q.verticalRow = ![a,b,c] := by ext i; fin_cases i <;> rfl
  have sum : ∑ j, q.verticalRow j = a+b+c := Fin.sum_univ_three _
  rw [sum] at top bot
  have h₁ : c ≤ b := hs (by decide : (1 : Fin 3) ≤ 2)
  have h₂ : b ≤ a := hs (by decide : (0 : Fin 3) ≤ 1)
  rcases le_total (q.center 2) (5/2) with h | h
  · exact tests.score_le (h := q.center 2 - (a+b+c)/2)
      ⟨hn 2,h₁,h₂,hu,by linarith,by linarith⟩ q row (by ring)
  · refine le_trans ?_ (reflect_le q)
    apply tests.score_le (a := a) (b := b) (c := c) (h := 5 - q.center 2 - (a+b+c)/2)
    · exact ⟨hn 2,h₁,h₂,hu,by linarith,by linarith⟩
    · exact row
    · change 5 - q.center 2 = _
      ring

end SquarePacking.CubePacking.SquareSections
