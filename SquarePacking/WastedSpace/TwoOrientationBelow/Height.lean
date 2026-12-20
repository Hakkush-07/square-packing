module

public import SquarePacking.WastedSpace.TwoOrientationBelow.Sections
public import SquarePacking.WastedSpace.TwoOrientationBelow.Separation
public import SquarePacking.WastedSpace.BoundedTilt.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The square-root obstruction with two orientations

At cutoff proportional to 1/√E either all tiles are below the cutoff,
or only the least inclined tiles contribute. This gives a section cost
of order E√E when the second inclination is separated.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TwoOrientationBelow

open Chords

private theorem section_cost {K δ : ℝ} (hK : 0 < K) (hd : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {a b : ℝ},
      1 ≤ L → 1 ≤ P.waste → 0 ≤ a → (∀ i, (P.tile i).inclination ≤ b) →
      (∀ i, (P.tile i).inclination ≤ a ∨ b ≤ (P.tile i).inclination) →
      ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧ P.waste / t + P.smallAngleEnergy (K*t) ≤
        C * (P.waste * Real.sqrt P.waste) + a ^ 2 * L ^ 2 := by
  obtain ⟨A,hA,u,hu,energy⟩ := BoundedTilt.exists_energy_bound
  let w := min δ (min 1 u / K)
  have hw : 0 < w := by dsimp [w]; positivity
  have kw := (le_div_iff₀ hK).mp (show w ≤ min 1 u / K from min_le_right ..)
  obtain ⟨kw1,kwu⟩ := le_min_iff.mp kw
  refine ⟨1/w + 2*A,by positivity,?_⟩
  intro L n P a b hl big ha cap sep
  let E := P.waste
  let e := Real.sqrt E
  have pos : 0 < E := zero_lt_one.trans_le big
  have e1 : 1 ≤ e := Real.one_le_sqrt.mpr big
  have ep := zero_lt_one.trans_le e1
  have es : e^2 = E := Real.sq_sqrt pos.le
  let t := w / e
  have ht : 0 < t := div_pos hw ep
  have tw : t ≤ w := div_le_self hw.le e1
  refine ⟨t,ht,tw.trans (min_le_left ..),?_⟩
  have eq : E / t = 1/w * (E*e) := by dsimp [t]; field_simp
  change E / t + _ ≤ (1/w + 2*A) * (E*e) + a^2 * L^2
  rw [eq,add_mul (1/w),add_assoc]
  apply add_le_add_right
  rcases le_or_gt b (K*t) with all|gap
  · have tu : K*t ≤ u := by linarith [mul_le_mul_of_nonneg_left tw hK.le]
    have upper := energy P hl (mul_pos hK ht) tu (fun i => (cap i).trans all)
    apply (P.smallAngleEnergy_le _).trans (upper.trans _)
    apply le_add_of_le_of_nonneg _ (by positivity)
    have prod : K*t*E^2 = w*K*(E*e) := by
      unfold t
      rw [← es]
      field_simp
    change A * (E + K*t*E^2) ≤ _
    rw [prod]
    linarith only [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right pos.le e1) hA.le,
      mul_le_mul_of_nonneg_right kw1 (show 0 ≤ A * (E*e) by positivity)]
  · apply le_add_of_nonneg_of_le (by positivity)
    have q : P.smallAngleEnergy (K*t) ≤ ∑ _i : Fin n, a^2 := by
      apply Finset.sum_le_sum
      intro i _
      split
      · rename_i hit
        exact pow_le_pow_left₀ (P.tile i).inclination_nonneg
          ((sep i).resolve_right (not_le_of_gt (hit.trans_lt gap))) 2
      · exact sq_nonneg _
    have ar := P.card_le_area (zero_le_one.trans hl) (zero_le_one.trans hl)
    simpa [sq,mul_comm] using q.trans (by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ar (sq_nonneg a) :
      (∑ _i : Fin n, a^2) ≤ L*L*a^2)


/-- For a separated pair, only the first family enters the middle-height
test. Its inclination times L is O(√E), and its section cost is O(E√E). -/
theorem separated_height :
    ∃ d > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ}
      (P : Packing (Fin n) L L) {r θ b : ℝ},
      1 ≤ L → L = k - r → 0 < r → r ≤ 1 / 2 → 1 ≤ P.waste → 0 < b → b ≤ 1 →
      (∀ i, |θ| ≤ (P.tile i).inclination) → separated P θ b →
      (∀ i, (P.tile i).inclination ≤ b) → P.waste ≤ d * b * L →
      L ≤ C * P.waste ^ 2 ∧ r * L ≤ C * P.waste := by
  obtain ⟨A,K,δ,d,hA,hK,hd,hp,height⟩ := height_bound
  obtain ⟨u,hu,B,hB,control⟩ := separated_bound
  obtain ⟨J,hJ,cost⟩ := section_cost hK hd
  let C := A * (1 + Real.sqrt B * (J+B))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min d u,lt_min hp hu,max C B,lt_max_of_lt_left hC,?_⟩
  intro L k n P r θ b hl side hr half big hb h1 least sep cap small
  have lp := zero_lt_one.trans_le hl
  have he := zero_lt_one.trans_le big
  obtain ⟨_,low,short⟩ := control P hl side hr half big hb h1 least sep cap
    (small.trans (by gcongr; exact min_le_right ..))
  refine ⟨?_,short.trans (mul_le_mul_of_nonneg_right (le_max_right ..) he.le)⟩
  have pair (i) : (P.tile i).inclination ≤ |θ| ∨ b ≤ (P.tile i).inclination := by
    rcases sep i with h|h
    · unfold aligned at h
      left
      rw [UnitSquare.inclination_eq_orientationDist,orientationDist,h]
      simpa [orientationDist] using orientationDist_le_abs_sub θ 0
    · exact Or.inr h
  obtain ⟨t,ht,td,q⟩ := cost P hl big (abs_nonneg θ) cap pair
  have h := height P hl (k := k) (by linarith) (by linarith) big (abs_nonneg θ) hb
    (small.trans (by gcongr; exact min_le_left ..)) pair ht td
  have sq := Real.sq_sqrt he.le
  have x : |θ| * L ≤ Real.sqrt B * Real.sqrt P.waste := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rwa [mul_pow,sq_abs,mul_pow,sq,Real.sq_sqrt hB.le]
  have y : P.waste/t + P.smallAngleEnergy (K*t) ≤
      (J+B) * (P.waste * Real.sqrt P.waste) := by
    have h₁ := le_mul_of_one_le_right he.le (Real.one_le_sqrt.mpr big)
    rw [sq_abs] at q
    linarith only [q,low,mul_le_mul_of_nonneg_left h₁ hB.le]
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  calc
    _ ≤ A * (P.waste ^ 2 + (Real.sqrt B * Real.sqrt P.waste) *
        ((J+B) * (P.waste * Real.sqrt P.waste))) := by
      have := P.smallAngleEnergy_nonneg (K*t)
      gcongr
    _ = C * P.waste ^ 2 := by
      dsimp [C]
      linarith only [congrArg (fun z => A * Real.sqrt B * (J+B) * P.waste * z) sq]


private theorem distance_below {k : ℕ} {r L : ℝ} (hl : 1 ≤ L) (side : L = k - r)
    (hr : 0 < r) (half : r ≤ 1 / 2) : integerDistance L = r := by
  have hk : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  have e : L = ((k-1:ℕ) : ℝ) + (1-r) := by rw [Nat.cast_sub hk,Nat.cast_one]; linarith
  rw [e,integerDistance_add (by linarith) (by linarith),min_eq_right (by linarith)]
  ring

/-- For inclinations at most E/(dL), use every tile. When E² ≤ L the
energy bound is linear in E, which gives the square-root obstruction.
The boundary defect also controls the shortfall without assuming E² ≤ L. -/
theorem small_height {d : ℝ} (hd : 0 < d) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ}
      (P : Packing (Fin n) L L) {r : ℝ}, 1 ≤ L → L = k - r →
      0 < r → r ≤ 1 / 2 → 1 ≤ P.waste →
      (∀ i, (P.tile i).inclination ≤ P.waste / (d * L)) →
      L ≤ C * P.waste ^ 2 ∧ r * L ≤ C * (P.waste + P.waste ^ 3 / L) := by
  obtain ⟨A,K,t,v,hA,_,ht,hv,height⟩ := height_bound
  obtain ⟨B,hB,u,hu,energy⟩ := BoundedTilt.exists_energy_bound
  obtain ⟨F,hF,w,hw,defect⟩ := BoundedTilt.exists_defect_bound
  let z := min v (min (d*u) (d*w))
  let H := 1/t + B * (1 + 1/d)
  have hz : 0 < z := by unfold z; positivity
  have hh : 0 < H := by unfold H; positivity
  let C := max (1/z) (max (F * (1 + 1/d)) (max 1 (A * (1 + H/d))))
  have h1 : 1 ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hC := zero_lt_one.trans_le h1
  refine ⟨C,hC,?_⟩
  intro L k n P r hl side hr half big cap
  let E := P.waste
  have lp := zero_lt_one.trans_le hl
  have he : 0 < E := zero_lt_one.trans_le big
  have e2 : E ≤ E^2 := by change 1 ≤ E at big; nlinarith
  have nn : 0 ≤ E^3/L := by positivity
  by_cases small : E ≤ z*L
  swap
  · have le : L ≤ C*E := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (show 1/z ≤ C from le_max_left ..) he.le)
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hz]
      linarith
    exact ⟨le.trans (mul_le_mul_of_nonneg_left e2 hC.le),
      (mul_le_of_le_one_left lp.le (by linarith : r ≤ 1)).trans
        (le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right nn) hC.le))⟩
  let a := E/(d*L)
  have ha : 0 < a := by dsimp [a]; positivity
  have limits : z ≤ d*u ∧ z ≤ d*w := le_min_iff.mp (min_le_right ..)
  have au : a ≤ u := (div_le_iff₀ (mul_pos hd lp)).mpr
    (by linarith only [small,mul_le_mul_of_nonneg_right limits.1 lp.le])
  have aw : a ≤ w := (div_le_iff₀ (mul_pos hd lp)).mpr
    (by linarith only [small,mul_le_mul_of_nonneg_right limits.2 lp.le])
  constructor
  · rcases le_total L (E^2) with easy|few
    · exact easy.trans (le_mul_of_one_le_left (sq_nonneg _) h1)
    have cut : a * E^2 ≤ E/d := by
      apply (mul_le_mul_of_nonneg_left few ha.le).trans_eq
      dsimp [a]; field_simp
    have q := (P.smallAngleEnergy_le (K*t)).trans (energy P hl ha au cap)
    have cost : E/t + P.smallAngleEnergy (K*t) ≤ H*E := by
      calc
        _ ≤ E/t + B * (E + E/d) := add_le_add_right
          (q.trans (mul_le_mul_of_nonneg_left (add_le_add_right cut E) hB.le)) _
        _ = _ := by dsimp [H]; ring
    have ev : E ≤ v*1*L := small.trans (by rw [mul_one]; gcongr; exact min_le_left ..)
    have use := height P hl (k := k) (by linarith) (by linarith) big ha.le one_pos ev
      (fun i => Or.inl (cap i)) ht le_rfl
    apply use.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show A*(1+H/d) ≤ C from (le_max_right ..).trans
        ((le_max_right ..).trans (le_max_right ..))) (sq_nonneg _))
    calc
      _ ≤ A * (E^2 + a * L * (H*E)) := by gcongr
      _ = A * (1 + H/d) * E^2 := by dsimp [a]; field_simp
  · have q := defect P hl ha aw cap
    rw [distance_below hl side hr half,mul_comm L] at q
    apply q.trans
    have le : F * (1 + 1/d) ≤ C := (le_max_left ..).trans (le_max_right ..)
    apply le_trans _ (mul_le_mul_of_nonneg_right le (show 0 ≤ E + E^3/L by positivity))
    change F * (E + a*E^2) ≤ _
    rw [show a * E^2 = (1/d) * (E^3/L) by unfold a; field_simp]
    linarith only [mul_nonneg hF.le nn,show 0 ≤ F * (1/d) * E by positivity]


/-- Common quantitative form for both cases of the lower bound. -/
theorem joint_estimate :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L) {r : ℝ},
      1 ≤ L → L = k - r → 0 < r → r ≤ 1 / 2 → 1 ≤ P.waste → P.UsesAtMost 2 →
      L ≤ C * P.waste ^ 2 ∧ r * L ≤ C * (P.waste + P.waste ^ 3 / L) := by
  obtain ⟨d,hd,A,hA,far⟩ := separated_height
  obtain ⟨B,hB,nearby⟩ := small_height hd
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  intro L k n P r hl side hr half big h
  have lp := zero_lt_one.trans_le hl
  have he := zero_lt_one.trans_le big
  obtain ⟨θ,b,h1,least,sep,cap⟩ := two_angles P h
  have nn : 0 ≤ P.waste^3 / L := by positivity
  rcases le_total b (P.waste / (d * L)) with small|large
  · obtain ⟨x,y⟩ := nearby P hl side hr half big (fun i => (cap i).trans small)
    exact ⟨x.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)),
      y.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩
  · have hb := (div_pos he (mul_pos hd lp)).trans_le large
    have cost : P.waste ≤ d * b * L := by
      linarith only [(div_le_iff₀ (mul_pos hd lp)).mp large]
    obtain ⟨x,y⟩ := far P hl side hr half big hb h1 least sep cap cost
    exact ⟨x.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)),
      y.trans (mul_le_mul (le_max_left ..) (le_add_of_nonneg_right nn) he.le
        (hA.le.trans (le_max_left ..)))⟩

end SquarePacking.WastedSpace.TwoOrientationBelow
