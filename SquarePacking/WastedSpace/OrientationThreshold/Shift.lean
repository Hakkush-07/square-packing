module

public import SquarePacking.WastedSpace.OrientationThreshold.Probes
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The column-weighted test on a single tile

The left probe cannot be visited in an earlier column than the right
probe. If the centre is displaced horizontally by more than 1 / 10, at
least one column separates them. For centres close in both coordinates
the probes lie in the unchanged interior, so the test is exactly zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open GridTile

variable {q : UnitSquare} {k : ℕ} {z : Point}

private theorem angle (small : q.inclination ≤ 1 / 1000) :
    |Real.sin q.canonical.angle| ≤ 1 / 1000 ∧ |Real.cos q.canonical.angle| ≤ 1 := by
  refine ⟨Real.abs_sin_le_abs.trans ?_, Real.abs_cos_le_one _⟩
  rwa [show q.canonical.angle = q.signedAngle from rfl,q.abs_signedAngle]

theorem outer (small : q.inclination ≤ 1 / 1000) (hz : z ∈ q.closedTile) :
    |z.1 - q.center.1| ≤ 501 / 1000 ∧ |z.2 - q.center.2| ≤ 501 / 1000 := by
  let Q := q.canonical
  have m : z ∈ Q.closedTile := by simpa [Q]
  have hx : |(Q.coord z).1| ≤ 1 / 2 := abs_le.mpr m.1
  have hy : |(Q.coord z).2| ≤ 1 / 2 := abs_le.mpr m.2
  obtain ⟨hs,hc⟩ := angle small
  have prod {x y t : ℝ} (h : |x| ≤ 1 / 2) (h' : |y| ≤ t) :
      - (1 / 2 * t) ≤ x*y ∧ x*y ≤ 1 / 2 * t :=
    abs_le.mp (by rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (by norm_num))
  have a := prod hx hs
  have b := prod hy hs
  have c := prod hx hc
  have d := prod hy hc
  have eq := Q.verticalLine_coord z
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  change |z.1 - Q.center.1| ≤ _ ∧ |z.2 - Q.center.2| ≤ _
  simp only [UnitSquare.verticalLine] at ex ey
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

private theorem inner (small : q.inclination ≤ 1 / 1000)
    (hx : |z.1 - q.center.1| ≤ 49 / 100) (hy : |z.2 - q.center.2| ≤ 49 / 100) :
    z ∈ q.closedTile := by
  rw [← q.closedTile_canonical]
  obtain ⟨hs,hc⟩ := angle small
  have prod {x y t : ℝ} (h : |x| ≤ 49 / 100) (h' : |y| ≤ t) :
      -(49 / 100 * t) ≤ x*y ∧ x*y ≤ 49 / 100 * t :=
    abs_le.mp (by rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (by norm_num))
  have a := prod hx hs
  have b := prod hy hs
  have c := prod hx hc
  have d := prod hy hc
  simp only [UnitSquare.closedTile,mem_preimage,mem_prod]
  simp only [UnitSquare.coord,UnitSquare.canonical,mem_Icc,neg_mul] at a b c d ⊢
  constructor <;> constructor <;> linarith

theorem probe_support {a : ℝ} (h : probe a z ≠ 0) :
    Int.fract z.1 ∈ Icc a (a + 1 / 100) ∧ Int.fract z.2 ∈ Icc (7 / 100 : ℝ) (8 / 100) :=
  Classical.byContradiction fun hn => h (indicator_of_notMem hn _)

private theorem near_coord {x y : ℝ} {j : ℤ} (hx : |x - 1 / 2 - j| < 1 / 20)
    (hy : Int.fract y ∈ Icc (7 / 100 : ℝ) (93 / 100)) :
    (|y-x| ≤ 501 / 1000 → ⌊y⌋ = j) ∧ (⌊y⌋ = j → |y-x| ≤ 49 / 100) := by
  rw [abs_lt] at hx
  simp only [Int.fract,mem_Icc] at hy
  constructor
  · intro h
    rw [abs_le] at h
    rcases lt_trichotomy ⌊y⌋ j with l|e|g
    · have le : (⌊y⌋ : ℝ) + 1 ≤ j := by exact_mod_cast (show ⌊y⌋ + 1 ≤ j by omega)
      linarith
    · exact e
    · have le : (j : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast (show j + 1 ≤ ⌊y⌋ by omega)
      linarith
  · intro h
    rw [h] at hy
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sample_zero {T : Table} {B : ℝ} (bd : ∀ i j, |T i j| ≤ B) (small : q.inclination ≤ 1 / 1000)
    (near : ¬ offGridCenter q) : (∫ z in q.closedTile, sample T z) = 0 := by
  unfold offGridCenter at near
  push Not at near
  obtain ⟨⟨i,hx⟩,⟨j,hy⟩⟩ := near
  let g := gridSquare (i,j)
  have sm : g.inclination ≤ 1 / 1000 := by simp [g]
  have xg : |g.center.1 - 1 / 2 - i| < 1 / 20 := by norm_num [g,gridSquare]
  have yg : |g.center.2 - 1 / 2 - j| < 1 / 20 := by norm_num [g,gridSquare]
  have cmp {a : ℝ} (ha : 7 / 100 ≤ a) (ha' : a ≤ 92 / 100) :
      (∫ z in q.closedTile, T ⌊z.1⌋ ⌊z.2⌋ * probe a z) = T i j * (1 / 10000) := by
    have eq : q.closedTile.indicator (fun z => T ⌊z.1⌋ ⌊z.2⌋ * probe a z) =
        g.closedTile.indicator (fun z => T i j * probe a z) := by
      funext z
      by_cases p : probe a z = 0
      · simp [indicator,p]
      obtain ⟨u,v⟩ := probe_support p
      have h1 : Int.fract z.1 ∈ Icc (7 / 100 : ℝ) (93 / 100) :=
        ⟨ha.trans u.1,by linarith [u.2]⟩
      have h2 : Int.fract z.2 ∈ Icc (7 / 100 : ℝ) (93 / 100) :=
        ⟨by linarith [v.1],by linarith [v.2]⟩
      have e : ∀ (r : UnitSquare), r.inclination ≤ 1 / 1000 →
          |r.center.1 - 1 / 2 - i| < 1 / 20 → |r.center.2 - 1 / 2 - j| < 1 / 20 →
          (z ∈ r.closedTile ↔ ⌊z.1⌋ = i ∧ ⌊z.2⌋ = j) := by
        intro r hr x y
        obtain ⟨a,b⟩ := near_coord x h1
        obtain ⟨c,d⟩ := near_coord y h2
        exact ⟨fun m => ⟨a (outer hr m).1,c (outer hr m).2⟩,
          fun m => inner hr (b m.1) (d m.2)⟩
      simp only [indicator,e q small hx hy,e g sm xg yg]
      split
      · rename_i h
        simp [h.1,h.2]
      · rfl
    rw [← integral_indicator q.isClosed_closedTile.measurableSet,eq,
      integral_indicator g.isClosed_closedTile.measurableSet,integral_const_mul]
    have mass := probe_mass (by linarith : 0 ≤ a) ha' g
    rw [show g.inclination = 0 from gridSquare_inclination _,sq,zero_mul,abs_nonpos_iff,
      sub_eq_zero] at mass
    rw [mass]
  have integrable (a : ℝ) :
      IntegrableOn (fun z : Point => T ⌊z.1⌋ ⌊z.2⌋ * probe a z) q.closedTile := by
    apply IntegrableOn.of_bound (q.volume_closedTile ▸ ENNReal.one_lt_top)
      ((table_meas T).mul (measurable_probe a)).aestronglyMeasurable B
    refine ae_of_all _ fun z => ?_
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (probe_bdd a z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (probe_bdd _ _).2).trans (bd ..)
  simp only [sample,left,right,mul_sub]
  rw [integral_sub (integrable _) (integrable _),cmp (by norm_num) (by norm_num),
    cmp (by norm_num) (by norm_num),sub_self]

theorem shift_eq_zero (k : ℕ) (small : q.inclination ≤ 1 / 1000)
    (near : ¬ offGridCenter q) : (∫ z in q.closedTile, shift k z) = 0 :=
  sample_zero (columns_le k) small near

private theorem limits (small : q.inclination ≤ 1 / 1000)
    (board : q.closedTile ⊆ rect (k + 1 / 2) (k + 1 / 2)) (hk : 1 ≤ (k : ℝ)) :
    ∃ u v : ℝ, |u| ≤ 2*k ∧ |v| ≤ 2*k ∧ v ≤ u ∧
      (¬ nearGridLine q → v + 1 ≤ u) ∧
      ∀ z ∈ q.closedTile, u * left z - v * right z ≤ k * shift k z := by
  let n := ⌊q.center.1⌋
  have c : q.center ∈ q.closedTile := by norm_num [UnitSquare.closedTile, UnitSquare.coord]
  have cx := (board c).1
  have bounds {x : ℝ} (hx : x ∈ Icc 0 ((k : ℝ)+1 / 2)) : (0 : ℝ) ≤ ⌊x⌋ ∧ (⌊x⌋ : ℝ) ≤ k := by
    have lt : ⌊x⌋ < (k : ℤ)+1 := by
      rw [Int.floor_lt]
      push_cast
      linarith [hx.2]
    exact ⟨by exact_mod_cast Int.floor_nonneg.mpr hx.1,
      by exact_mod_cast (show ⌊x⌋ ≤ (k : ℤ) by omega)⟩
  obtain ⟨n0,nk⟩ := bounds cx
  let u := if (n : ℝ) + 3 / 5 < q.center.1 then (n:ℝ)+1 else (n:ℝ)
  let v := if q.center.1 < (n:ℝ)+2 / 5 then (n:ℝ)-1 else (n:ℝ)
  have nu : (n:ℝ) ≤ u := by unfold u; split <;> linarith
  have vn : v ≤ (n:ℝ) := by unfold v; split <;> linarith
  refine ⟨u,v,?_,?_,vn.trans nu,?_,?_⟩
  · unfold u n; split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  · unfold v n; split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    by_contra! bad
    apply h
    left
    refine ⟨n,abs_le.mpr ?_⟩
    dsimp [u,v] at bad
    split at bad <;> split at bad <;> constructor <;> linarith
  intro z hz
  obtain ⟨l,r⟩ := abs_le.mp (outer small hz).1
  have cn : (n:ℝ) ≤ q.center.1 := Int.floor_le _
  have nc : q.center.1 < (n:ℝ)+1 := Int.lt_floor_add_one _
  have col : (k:ℝ) * column k z.1 = (⌊z.1⌋ : ℝ) := by
    obtain ⟨lo,hi⟩ := bounds (board hz).1
    have kp : 0 < (k:ℝ) := by linarith
    rw [column,min_eq_right ((div_le_one kp).mpr hi),
      max_eq_right (div_nonneg lo kp.le),mul_div_cancel₀ _ kp.ne']
  rw [shift,← mul_assoc,col,mul_sub]
  apply sub_le_sub
  · by_cases h : left z = 0
    · simp [h]
    obtain ⟨⟨a,b⟩,_⟩ := probe_support (a := 7 / 100) h
    unfold Int.fract at a b
    apply mul_le_mul_of_nonneg_right _ (probe_bdd _ _).1
    unfold u
    split
    · rename_i big
      have gt : (n:ℝ) < ⌊z.1⌋ := by linarith only [l,b,big]
      exact_mod_cast (show n+1 ≤ ⌊z.1⌋ from Int.add_one_le_of_lt (by exact_mod_cast gt))
    · have gt : (n:ℝ) < (⌊z.1⌋ : ℝ) + 1 := by linarith only [cn,l,b]
      have : n < ⌊z.1⌋ + 1 := by exact_mod_cast gt
      exact_mod_cast (show n ≤ ⌊z.1⌋ by omega)
  · by_cases h : right z = 0
    · simp [h]
    obtain ⟨⟨a,b⟩,_⟩ := probe_support (a := 92 / 100) h
    unfold Int.fract at a b
    apply mul_le_mul_of_nonneg_right _ (probe_bdd _ _).1
    unfold v
    split
    · rename_i sm
      have lt : (⌊z.1⌋ : ℝ) < n := by linarith only [r,a,sm]
      have : ⌊z.1⌋ < n := by exact_mod_cast lt
      exact_mod_cast (show ⌊z.1⌋ ≤ n - 1 by omega)
    · have lt : (⌊z.1⌋ : ℝ) < (n:ℝ)+1 := by linarith only [r,a,nc]
      have : ⌊z.1⌋ < n+1 := by exact_mod_cast lt
      exact_mod_cast (show ⌊z.1⌋ ≤ n by omega)

/-- The first horizontal moment charges a full probe to any exceptional tile. -/
theorem shift_lower (small : q.inclination ≤ 1 / 1000)
    (board : q.closedTile ⊆ rect (k + 1 / 2) (k + 1 / 2)) (hk : 1 ≤ (k : ℝ)) :
    let cost := (k:ℝ) * (∫ z in q.closedTile, shift k z) + 4*k*q.inclination^2
    0 ≤ cost ∧ (¬ nearGridLine q → 1 / 10000 ≤ cost) := by
  obtain ⟨u,v,hu,hv,le,strict,bound⟩ := limits small board hk
  have cmp := setIntegral_mono_on (((int_probe (7 / 100) q).const_mul u).sub
    ((int_probe (92 / 100) q).const_mul v))
    ((int_shift (q.volume_closedTile ▸ ENNReal.one_lt_top) k).const_mul (k:ℝ))
    q.isClosed_closedTile.measurableSet bound
  simp only [Pi.sub_apply] at cmp
  rw [integral_sub ((int_probe _ q).const_mul u) ((int_probe _ q).const_mul v),
    integral_const_mul,integral_const_mul,integral_const_mul] at cmp
  have err {a w : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 92 / 100) (hw : |w| ≤ 2*k) :
      |w * ((∫ z in q.closedTile, probe a z) - 1 / 10000)| ≤ 2*k*q.inclination^2 := by
    rw [abs_mul]
    exact mul_le_mul hw (probe_mass ha ha' q) (abs_nonneg _) (by positivity)
  have x := (abs_le.mp (err (a := 7 / 100) (by norm_num) (by norm_num) hu)).1
  have y := (abs_le.mp (err (a := 92 / 100) (by norm_num) (by norm_num) hv)).2
  intro cost
  unfold cost
  exact ⟨by linarith only [x,y,le,cmp],fun h => by linarith only [x,y,strict h,cmp]⟩

end SquarePacking.WastedSpace.OrientationThreshold
