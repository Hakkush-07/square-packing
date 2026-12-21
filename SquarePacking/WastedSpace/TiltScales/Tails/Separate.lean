module

public import SquarePacking.WastedSpace.TiltScales.Tails.Forced
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting distinct inclinations by separating finitely many scales -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open Real TiltScales

def Regime (δ L : ℝ) (n : ℕ) := δ ≤ integerDistance L ∨
  ∃ (k : ℕ) (r : ℝ), L = k + r ∧ 1 ≤ k ∧ k ^ 2 < n ∧ 0 < r ∧ r ≤ 1 / 2

variable {C δ c L a d : ℝ} {B : Finset ℝ} {n : ℕ}

private theorem pair (hC : 0 < C) (hd : 0 < δ) :
    ∃ u > (0 : ℝ), ∃ v > (0 : ℝ), ∀ᶠ L in atTop, ∀ {n : ℕ} (P : Packing (Fin n) L L),
      Regime δ L n → P.waste ≤ C * cost L → Band P u v (2 / 5) ∧ Band P u v (1 / 5) := by
  obtain ⟨a,b,p,q,z,X,ap,ab,pp,pq,zp,_,away⟩ := simultaneous_tilt_populations hC hd
  obtain ⟨e,f,g,h,w,Y,ep,ef,gp,gh,wp,_,grid⟩ := uniform_tilt_populations_above_grid hC
  let u := min (min a p) (min e g)
  let v := max (max b q) (max f h)
  refine ⟨u,by dsimp [u]; positivity,v,lt_max_of_lt_left (lt_max_of_lt_left (ap.trans ab)),?_⟩
  filter_upwards [eventually_ge_atTop 1, large_scale.eventually (eventually_ge_atTop X),
    large_scale.eventually (eventually_ge_atTop Y)] with L hl hx hy
  intro n P side waste
  have lp := zero_lt_one.trans_le hl
  have vp : 0 < scale L := rpow_pos_of_pos lp _
  rw [← (powers lp).2.1] at waste
  have both {A B U V Z : ℝ} (zz : 0 < Z) (ua : u ≤ A) (uu : u ≤ U) (bv : B ≤ v) (vv : V ≤ v)
      (pair : Z * scale L ^ 9 ≤ P.tiltBand (A / scale L ^ 2) (B / scale L ^ 2) ∧
        Z * scale L ^ 6 ≤ P.tiltBand (U / scale L) (V / scale L)) :
      Band P u v (2 / 5) ∧ Band P u v (1 / 5) := by
    obtain ⟨i,l,r⟩ := tile_in_band (lt_of_lt_of_le (by positivity) pair.1)
    obtain ⟨j,l',r'⟩ := tile_in_band (lt_of_lt_of_le (by positivity) pair.2)
    have m : Band P A B (2 / 5) := by
      simp only [Band,(powers lp).2.2.1, ← mul_div_assoc, mul_one]
      exact ⟨i,l.le,r⟩
    have t : Band P U V (1 / 5) := by
      simp only [Band,(powers lp).2.2.2, ← mul_div_assoc, mul_one]
      exact ⟨j,l'.le,r'⟩
    exact ⟨m.widen lp ua bv,t.widen lp uu vv⟩
  rcases side with dist | ⟨k,r,rfl,hk,hn,hr,hu⟩
  · apply both zp _ _ _ _ (away P hl hx dist waste).2
    all_goals simp [u,v]
  · apply both wp _ _ _ _ (grid hk hn hr hu P hy waste).2
    all_goals simp [u,v]

private theorem all_levels (valid : Valid B) (hC : 0 < C) (hd : 0 < δ) (hc : 0 < c) :
    ∃ l > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ L in atTop, ∀ {n : ℕ} (P : Packing (Fin n) L L),
      Regime δ L n → P.waste ≤ C * cost L → Sharp P B c →
      ∀ b ∈ levels B, Band P l r b := by
  obtain ⟨u,hu,v,hv,p⟩ := pair hC hd
  obtain ⟨a,ha,d,hq,f⟩ := forced valid hC hc
  refine ⟨min u a,by positivity,max v d,by positivity,?_⟩
  filter_upwards [p,f,eventually_gt_atTop 0] with L base other lp
  intro n P side waste sharp b hb
  have both := base P side waste
  have step := other P waste sharp
  rcases Finset.mem_union.mp hb with h | h
  · rcases Finset.mem_insert.mp h with rfl | h
    · exact both.1.widen lp (min_le_left ..) (le_max_left ..)
    exact (step _ h).1.widen lp (min_le_right ..) (le_max_right ..)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  rcases Finset.mem_insert.mp hj with rfl | hj
  · rw [show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num]
    exact both.2.widen lp (min_le_left ..) (le_max_left ..)
  exact (step _ hj).2.widen lp (min_le_right ..) (le_max_right ..)

private theorem gap {x y : ℝ} (h : x < y) (ha : 0 < a) (d : ℝ) :
    ∀ᶠ L in atTop, d * threshold L y < a * threshold L x := by
  filter_upwards [separate h (d / a)] with L u
  rw [div_mul_eq_mul_div] at u
  rwa [mul_comm a, ← div_lt_iff₀ ha]

/-- Count absolute inclinations first, so allowing either sign cannot
reduce the lower bound. -/
theorem distinct (valid : Valid B) (hC : 0 < C) (hd : 0 < δ) (hc : 0 < c) :
    ∀ᶠ L in atTop, ∀ {n : ℕ} (P : Packing (Fin n) L L),
      Regime δ L n → P.waste ≤ C * cost L → Sharp P B c →
      budget B ≤ (Finset.univ.image fun i => (P.tile i).inclination).card := by
  obtain ⟨a,ha,d,_,all⟩ := all_levels valid hC hd hc
  obtain ⟨M,_,X,_,near⟩ := nearly_upright_tile hC
  have disjoint : ∀ᶠ L in atTop, ∀ b ∈ levels B, ∀ t ∈ levels B, b < t →
      d * threshold L t < a * threshold L b := by
    refine (eventually_all_finset _).mpr fun b _ => (eventually_all_finset _).mpr fun t _ => ?_
    by_cases h : b < t
    · exact (gap h ha d).mono fun _ step _ => step
    exact Eventually.of_forall fun _ e => (h e).elim
  have below : ∀ᶠ L in atTop, ∀ b ∈ levels B, M * threshold L (1 / 2) < a * threshold L b :=
    (eventually_all_finset _).mpr fun b hb => gap (by linarith [(valid.level hb).2]) ha M
  filter_upwards [all,disjoint,below,eventually_ge_atTop 1,
    large_scale.eventually (eventually_ge_atTop X)] with L get sep low hl hx
  intro n P side waste sharp
  have lp := zero_lt_one.trans_le hl
  obtain ⟨j,hj⟩ := near P hl hx (by rw [← (powers lp).2.1] at waste; exact waste)
  have least : (P.tile j).inclination ≤ M * threshold L (1 / 2) := by
    rw [threshold,Real.rpow_neg lp.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    exact (le_div_iff₀ (sqrt_pos.mpr lp)).mpr hj
  let A := Finset.univ.image fun i => (P.tile i).inclination
  have mem : (P.tile j).inclination ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  let _ : Nonempty (Fin n) := ⟨j⟩
  have H := get P side waste sharp
  unfold Band at H
  choose! i left right using H
  let f (b : ℝ) := (P.tile (i b)).inclination
  have anti : StrictAntiOn f (levels B) := fun b hb t ht h =>
    (right t ht).trans_lt ((sep b hb t ht h).trans_le (left b hb))
  have card : (levels B).card ≤ (A.erase (P.tile j).inclination).card := by
    apply Finset.card_le_card_of_injOn f _ anti.injOn
    intro b hb
    exact Finset.mem_erase.mpr ⟨(least.trans_lt ((low b hb).trans_le (left b hb))).ne',
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [Finset.card_erase_of_mem mem] at card
  have pos := Finset.card_pos.mpr (show A.Nonempty from ⟨_,mem⟩)
  change (levels B).card + 1 ≤ A.card
  omega

theorem necessary (valid : Valid B) (hC : 0 < C) (hd : 0 < δ) (hc : 0 < c) :
    ∀ᶠ L in atTop, ∀ {n m : ℕ} (P : Packing (Fin n) L L),
      Regime δ L n → P.waste ≤ C * cost L → Sharp P B c → P.UsesAtMost m → budget B ≤ m := by
  filter_upwards [distinct valid hC hd hc] with L h
  rintro n m P side waste sharp ⟨A,card,cover⟩
  let f (θ : Real.Angle) := |θ.toReal| / 4
  refine (h P side waste sharp).trans ((Finset.card_le_card ?_).trans
    ((Finset.card_image_le (f := f)).trans card))
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image_of_mem f (cover i)

end SquarePacking.WastedSpace.Tails
