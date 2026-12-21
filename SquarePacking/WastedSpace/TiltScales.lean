module

public import SquarePacking.WastedSpace.TiltScales.ThreeOrientations
public import SquarePacking.WastedSpace.TiltScales.FourOrientations
public import SquarePacking.WastedSpace.TiltScales.Near
public import SquarePacking.WastedSpace.TiltScales.Matching
public import SquarePacking.WastedSpace.TiltScales.TailSharpness
public import SquarePacking.WastedSpace.TiltScales.SimultaneousTails
public import SquarePacking.WastedSpace.TwoOrientationLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inclinations in efficient packings

The imported modules count tiles in disjoint inclination intervals,
both away from integers and in packings beating an integer grid.
The constructions prescribe the populations. The simultaneous tail
results give the exact number of orientations for any finite target list.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

/-- For waste at most R, some inclination is at least c p/R² as soon as
L ≤ R² and R ≤ c p, where p = L dist(L, ℤ). -/
theorem tilt_scale_lower :
    ∃ c > (0 : ℝ), ∀ {L R : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → L ≤ R ^ 2 → 0 < R → P.waste ≤ R →
      let p := L * integerDistance L
      R ≤ c * p → ∃ i, c * p ≤ (P.tile i).inclination * R ^ 2 := by
  obtain ⟨A,hA,δ,hd,defect⟩ := BoundedTilt.exists_defect_bound
  let c := min δ (1 / (4*A))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro L R n P hl hR pos he p small
  have cp := pos.trans_le small
  have pp := pos_of_mul_pos_right cp hc.le
  have hL := zero_lt_one.trans_le hl
  have f : integerDistance L ≤ 1 := (abs_sub_round L).trans (by norm_num)
  have pr := (mul_le_of_le_one_right hL.le f).trans hR
  have hd' : c * p / R ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul (min_le_left ..) pr pp.le hd.le
  have cap := (le_div_iff₀ (by positivity : 0 < 4 * A)).mp
    (show c ≤ 1 / (4*A) from min_le_right ..)
  by_contra! all
  have q := defect P hl (div_pos cp (sq_pos_of_pos pos)) hd'
    (fun i => (le_div_iff₀ (sq_pos_of_pos pos)).mpr (all i).le)
  have hn := P.waste_nonneg hL.le hL.le
  have z : p ≤ A * (R + c * p / R ^ 2 * R ^ 2) := by
    apply q.trans
    gcongr
  rw [div_mul_cancel₀ _ (by positivity)] at z
  linarith only [pp, z, mul_le_mul_of_nonneg_right cap pp.le,
    mul_le_mul_of_nonneg_left small hA.le]

private theorem energy_consequences {n : ℕ} {L M c x : ℝ} (P : Packing (Fin n) L L)
    (hl : 1 ≤ L) (hx : 0 < x) (hL : L = x ^ 3) (hc : 0 < c) (hM : 0 < M)
    (small : P.waste ≤ L / 2) (energy : P.angularEnergy ≤ M * L) :
    P.tiltTail (c / x) ≤ M / c ^ 2 * x ^ 5 ∧
    ∃ j, (P.tile j).inclination * Real.sqrt L ≤ Real.sqrt (2*M) := by
  have lp := zero_lt_one.trans_le hl
  constructor
  · have q := (P.tiltTail_le_energy (show 0 ≤ c/x by positivity)).trans energy
    apply le_of_mul_le_mul_right _ (show 0 < (c/x)^2 by positivity)
    apply q.trans_eq
    rw [hL]
    field_simp
  · have count : L ^ 2 ≤ 2 * (Fintype.card (Fin n) : ℝ) := by
      unfold Packing.waste at small
      nlinarith
    have nn : Nonempty (Fin n) := by
      apply Fintype.card_pos_iff.mp
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at count
      nlinarith
    obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ
      (fun i => (P.tile i).inclination) (Finset.univ_nonempty_iff.mpr nn)
    have hi := (P.tile j).inclination_nonneg
    have mn : (Fintype.card (Fin n) : ℝ) * (P.tile j).inclination ^ 2 ≤ P.angularEnergy := by
      simpa [Packing.angularEnergy] using Finset.sum_le_sum (s := Finset.univ)
        (fun i h => pow_le_pow_left₀ hi (least i h) 2)
    refine ⟨j,?_⟩
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt lp.le,Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_right _ lp
    linarith only [mn,energy,mul_le_mul_of_nonneg_right count (sq_nonneg (P.tile j).inclination)]


/-- In a two-orientation packing of order-optimal waste, the greatest
inclination has order 1/x for x = L^(1/3), and at most O(x⁵) tiles can
reach that scale. The least inclination is at most O(1/√L). -/
theorem two_orientation_scales {C δ : ℝ} (hC : 1 ≤ C) (hd : 0 < δ) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∃ X > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 3 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 2 → P.UsesAtMost 2 →
      (∃ i, c ≤ (P.tile i).inclination * x) ∧ (∀ i, (P.tile i).inclination * x ≤ B) ∧
      P.angularEnergy ≤ B * L ∧ P.tiltTail (c / x) ≤ B * x ^ 5 ∧
      ∃ j, (P.tile j).inclination * Real.sqrt L ≤ B := by
  obtain ⟨u,hu,lower⟩ := tilt_scale_lower
  obtain ⟨a,ha,tilt⟩ := two_orientation_tilt
  obtain ⟨A,hA,v,hv,energy⟩ := BoundedTilt.exists_energy_bound
  have cp := zero_lt_one.trans_le hC
  let c := u * δ / C ^ 2
  let b := C / (a * δ)
  let M := A * (C + b * C ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hm : 0 < M := by dsimp [M]; positivity
  let X := max (2 * C) (max (C / (u * δ)) (b / v))
  let B := max b (max M (max (M / c ^ 2) (Real.sqrt (2*M))))
  refine ⟨c,hc,B,lt_max_of_lt_left hb,X,lt_max_of_lt_left (by positivity),?_⟩
  intro L n P x hl hX dist waste h
  obtain ⟨twice,hX⟩ := max_le_iff.mp hX
  obtain ⟨large,cap⟩ := max_le_iff.mp hX
  have hx : 1 ≤ x := by linarith
  have xp := zero_lt_one.trans_le hx
  have lp := zero_lt_one.trans_le hl
  have eq : L = x ^ 3 := by
    unfold x
    rw [← Real.rpow_mul_natCast lp.le]
    norm_num
  let R := C * x ^ 2
  have rp : 0 < R := by dsimp [R]; positivity
  have e : R ≤ L / 2 := by
    rw [eq]
    dsimp only [R]
    linarith only [mul_le_mul_of_nonneg_right twice (sq_nonneg x)]
  have rr : L ≤ R ^ 2 := by
    calc
      _ = x ^ 3 := eq
      _ ≤ x ^ 4 := pow_le_pow_right₀ hx (by decide)
      _ = (x ^ 2) ^ 2 := by ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (sq_nonneg _)
        (le_mul_of_one_le_left (sq_nonneg _) hC) 2
  have dd := mul_le_mul_of_nonneg_left dist lp.le
  have small : R ≤ u * (L * integerDistance L) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left dd hu.le)
    rw [eq]
    dsimp only [R]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hu hd)).mp large)
      (sq_nonneg x)]
  obtain ⟨i,hi⟩ := lower P hl rr rp waste small
  have lo := (mul_le_mul_of_nonneg_left dd hu.le).trans hi
  have low : c ≤ (P.tile i).inclination * x := by
    apply (div_le_iff₀ (sq_pos_of_pos cp)).mpr
    apply le_of_mul_le_mul_right _ (pow_pos xp 3)
    rw [show L * δ = x ^ 3 * δ by rw [eq]] at lo
    dsimp only [R] at lo
    linarith only [lo]
  have up (j) : (P.tile j).inclination * x ≤ b := by
    have q := (tilt P hl h j).trans waste
    have z := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dd ha.le)
      (P.tile j).inclination_nonneg).trans q
    apply (le_div_iff₀ (mul_pos ha hd)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos xp)
    rw [show L * δ = x ^ 3 * δ by rw [eq]] at z
    linarith only [z]
  have bound : P.angularEnergy ≤ M * L := by
    have t : b / x ≤ v := (div_le_iff₀ xp).mpr (by
      linarith only [(div_le_iff₀ hv).mp cap])
    have he := P.waste_nonneg lp.le lp.le
    apply (energy P hl (div_pos hb xp) t (fun j => (le_div_iff₀ xp).mpr (up j))).trans
    calc
      _ ≤ A * (C * x ^ 3 + b / x * (C * x ^ 2) ^ 2) := by
        have w := waste.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hx (by decide : 2 ≤ 3)) cp.le)
        gcongr
      _ = _ := by rw [eq]; dsimp [M]; field_simp
  obtain ⟨count,j,hj⟩ := energy_consequences P hl xp eq hc hm (waste.trans e) bound
  have bm : M ≤ B := (le_max_left ..).trans (le_max_right ..)
  have last : max (M / c ^ 2) (Real.sqrt (2*M)) ≤ B :=
    (le_max_right ..).trans (le_max_right ..)
  exact ⟨⟨i,low⟩,fun l => (up l).trans (le_max_left ..),
    bound.trans (mul_le_mul_of_nonneg_right bm lp.le),
    count.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans last) (by positivity)),
    ⟨j,hj.trans ((le_max_right ..).trans last)⟩⟩

open TiltScales in
/-- Away from integer sides, waste of order L^(2/3) with at most two
orientations forces two distinct inclinations. The larger occurs on
Θ(L^(5/3)) tiles, and the smaller on L² − Θ(L^(5/3)) tiles. -/
theorem two_orientation_population {C δ : ℝ} (hC : 1 ≤ C) (hd : 0 < δ) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∃ X > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 3 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 2 → P.UsesAtMost 2 →
      ∃ i j, (P.tile i).inclination < (P.tile j).inclination ∧
        (∀ k, orientation (P.tile k).angle = orientation (P.tile i).angle ∨
          orientation (P.tile k).angle = orientation (P.tile j).angle) ∧
        (P.tile i).inclination * Real.sqrt L ≤ B ∧
        c ≤ (P.tile j).inclination * x ∧ (P.tile j).inclination * x ≤ B ∧
        let N₁ := P.orientationCount (orientation (P.tile i).angle)
        let N₂ := P.orientationCount (orientation (P.tile j).angle)
        N₁ + N₂ = n ∧ c * x ^ 5 ≤ N₂ ∧ (N₂ : ℝ) ≤ B * x ^ 5 ∧
          (N₂ : ℝ) ≤ L ^ 2 - N₁ ∧ L ^ 2 - N₁ ≤ 2 * N₂ := by
  obtain ⟨u,hu,B,hB,X,hX,scales⟩ := two_orientation_scales hC hd
  obtain ⟨J,hJ,η,hη,defect⟩ := defect_away (sq_nonneg B)
  let d := δ / (2 * J * B ^ 2)
  have hp : 0 < d := by unfold d; positivity
  let Y := max (max X 1) (max (B / η) (max (B ^ 2 / u ^ 2 + 1)
    (max (2 * J * (1 + C) / δ) (C / d))))
  refine ⟨min u d,by positivity,B,hB,Y,lt_max_of_lt_left (lt_max_of_lt_left hX),?_⟩
  intro L n P x hl hy dist waste h
  obtain ⟨first,rest⟩ := max_le_iff.mp hy
  obtain ⟨start,hx⟩ := max_le_iff.mp first
  obtain ⟨cap,rest⟩ := max_le_iff.mp rest
  obtain ⟨sep,rest⟩ := max_le_iff.mp rest
  obtain ⟨large,last⟩ := max_le_iff.mp rest
  have xp := zero_lt_one.trans_le hx
  have lp := zero_lt_one.trans_le hl
  have eq : L = x ^ 3 := by
    unfold x
    rw [← Real.rpow_mul_natCast lp.le]
    norm_num
  obtain ⟨⟨j,high⟩,up,_,tail,i,low⟩ := scales P hl start dist waste h
  have lo := (P.tile i).inclination_nonneg
  obtain ⟨lt,am⟩ := separate_scales xp eq hu lo sep low
  have le := (div_le_iff₀ xp).mpr high
  have order := lt.trans_le le
  have cover := split_orientations P h order
  have least (k) : (P.tile i).inclination ≤ (P.tile k).inclination := by
    rcases cover k with e | e <;> rw [Chords.same_inclination e]
    exact order.le
  have small (k) : (P.tile k).inclination ≤ η := by
    apply le_of_mul_le_mul_right _ xp
    exact (up k).trans (by linarith only [(div_le_iff₀ hη).mp cap])
  obtain ⟨sum,count,energy⟩ := count_identities P lt le cover
  have bound := (mul_le_mul_of_nonneg_left dist lp.le).trans (defect P hl lo (small i)
    least small am)
  rw [energy] at bound
  rw [count] at tail
  have lower := count_lower hx eq hd hB hJ large waste (Nat.cast_nonneg _)
    (P.tile j).inclination_nonneg (up j) bound
  exact ⟨i,j,order,cover,low,(min_le_left ..).trans high,up j,sum,
    (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans lower,tail,
    count_complement P hl hx hp last waste sum lower⟩

end SquarePacking.WastedSpace
