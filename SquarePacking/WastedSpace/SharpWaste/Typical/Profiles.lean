module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Lines
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.HighTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The typical profiles of a nearly sharp three-orientation packing
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter ThreeAngles FourAngles Topology Real

/-- Each actual inclination is below the smoothing cutoff. There is
a gap between the almost upright tiles and the other two classes. -/
def Separated {ι : Type} (tile : ι → UnitSquare) (δ x a u η : ℝ) :=
  ∀ i, (tile i).inclination ≤ δ ∧
    ((tile i).inclination ≤ η / x ^ 12 ∨ (a - u) / x ^ 12 ≤ (tile i).inclination)

/-- Near equality on three orientations gives one principal interval in
the long-window profile on all but a prescribed fraction of each family
of lines. The approximation tolerance can be chosen *after* the width u. -/
theorem principal_profiles_with {extra : Additional} {r u v τ q η : ℝ} (hr : 0 < r) (hu : r < 1)
    (pu : 0 < u) (pv : 0 < v) (pt : 0 < τ) (pq : 0 < q) (pη : 0 < η)
    (tiny : 9 * u < optimizer r)
    (gap : u * (2 * optimizer r / 3) * √(2 * optimizer r) < 8 * v)
    (setup : SpanFamilies r (together (coefficientAt r + 1) (√(2 * optimizer r) / 2)
      (2 * √(2 * optimizer r)) (2 * optimizer r) extra)) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ε ≤ η ∧ ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + ε) * L ^ (3 / 5 : ℝ) →
        ∃ δ, 0 < δ ∧ δ ≤ Real.pi / 8 ∧
          Separated P.pinwheelCompletion δ x (optimizer r) u η ∧
          ∃ z : Fin n, let d := (P.tile z).inclination * L ^ (1 / 5 : ℝ)
          d ∈ Icc (√(2 * optimizer r) / 2) (2 * √(2 * optimizer r)) ∧
          HighAt P (2 * optimizer r) d ∧
          ∃ ζ ∈ Ioc 0 η, Bundle extra P δ ε r ζ d (fun j _ _ _ bill =>
            Lines P.pinwheelCompletion δ j x (optimizer r) r u v τ q bill) := by
  let a := optimizer r
  let s := √(2 * a)
  let M := coefficientAt r + 1
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < s := by unfold s; positivity
  have pm : 0 < M := by change 0 < 10 / 3 * a + 1; positivity
  have ma : a + u ≤ M := by
    change a + u ≤ 10 / 3 * a + 1
    change 9 * u < a at tiny
    linarith
  have pl := half_pos ps
  obtain ⟨β,fb,get⟩ := room hu pm pu pq gap
  obtain ⟨ζ,pz,run,sz⟩ := ((show ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < ζ from self_mem_nhdsWithin).and
    (get.and ((ge_mem_nhds pη).filter_mono nhdsWithin_le_nhds))).exists
  change ζ ≤ η at sz
  have ready := sharp_surveys_with hr hu pl pz (2 * s) (2 * a) setup
  obtain ⟨ε',pe',tilts⟩ := three_orientation_sharp_tilts hr hu (lt_min (lt_min pu pη) pl)
  have limit : 0 < min (min ε' 1) (min v τ) :=
    lt_min (lt_min pe' zero_lt_one) (lt_min pv pt)
  obtain ⟨ε,pe,ok,checks,sm,sl⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    (run.and (ready.and (((ge_mem_nhds limit).filter_mono nhdsWithin_le_nhds).and
      ((ge_mem_nhds pη).filter_mono nhdsWithin_le_nhds))))).exists
  obtain ⟨left,right⟩ := le_min_iff.mp (show ε ≤ _ from sm)
  obtain ⟨ee,one⟩ := le_min_iff.mp left
  obtain ⟨ev,et⟩ := le_min_iff.mp right
  refine ⟨ε,pe,one,sl,?_⟩
  filter_upwards [checks,tilts,(root_grows hr).eventually (eventually_ge_atTop 1),
    (root_grows hr).eventually (eventually_ge_atTop (2 * s)),
    (root_grows hr).eventually (eventually_gt_atTop (a + u))] with k check sharp hx big cut
  intro L x n P three low
  have px : 0 < x := zero_lt_one.trans_le hx
  have hl : 0 < L := by unfold L; positivity
  let w := L ^ (1 / 5 : ℝ)
  have wx : w = x ^ 6 := by
    unfold w x rootScale
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have ws : w ^ 2 = x ^ 12 := by rw [wx,← pow_mul]
  obtain ⟨i,j,z,ij,jz,cover,upright,mid,top⟩ := sharp P three
    (low.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ee) (Real.rpow_nonneg hl.le _)))
  let d := (P.tile z).inclination * w
  have hd : d ∈ Icc (s / 2) (2 * s) := by
    have h := abs_lt.mp (lt_of_lt_of_le top (min_le_right ..))
    change -(s / 2) < d - s ∧ d - s < s / 2 at h
    constructor <;> linarith
  have mj := abs_lt.mp (lt_of_lt_of_le mid ((min_le_left ..).trans (min_le_left ..)))
  change -u < (P.tile j).inclination * w ^ 2 - a ∧
      (P.tile j).inclination * w ^ 2 - a < u at mj
  have high : HighAt P (2 * a) d := by
    intro t
    have jm : (P.tile j).inclination * w ^ 2 ≤ 2 * a := by
      change 9 * u < a at tiny
      linarith
    rcases cover t with eq|eq|eq
    · exact .inl ((mul_le_mul_of_nonneg_right
        ((Chords.same_inclination eq).le.trans ij.le) (sq_nonneg w)).trans jm)
    · exact .inl ((mul_le_mul_of_nonneg_right (Chords.same_inclination eq).le
        (sq_nonneg w)).trans jm)
    exact .inr (congrArg (· * w) (Chords.same_inclination eq))
  obtain ⟨δ,board⟩ := check P low
  obtain ⟨close,ι,inst,A,R,long,W,μ,ν,dis,law,sel,cost,bal,more,both⟩ := board d hd high
  obtain ⟨_,_,_,lo,_,angle,_⟩ := both .vertical
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at angle; linarith [Real.pi_pos]
  refine ⟨δ,hp,cap,?_,?_⟩
  · have last : (P.tile z).inclination ≤ δ := by
      have h : (P.tile z).inclination * x ^ 6 ≤ x ^ 4 := by
        rw [← wx]
        exact hd.2.trans (big.trans (le_self_pow₀ hx (by decide)))
      refine le_trans ?_ lo
      rw [le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_right _ (by positivity : 0 < x ^ 4)
      rwa [mul_assoc,← pow_add,one_mul]
    have first : (P.tile i).inclination ≤ η / x ^ 12 := by
      rw [le_div_iff₀ (by positivity),← ws]
      exact upright.le.trans ((min_le_left ..).trans (min_le_right ..))
    have second : (a - u) / x ^ 12 ≤ (P.tile j).inclination := by
      rw [div_le_iff₀ (by positivity),← ws]
      linarith
    rintro (t|t)
    · change (P.tile t).inclination ≤ δ ∧ _
      change _ ∧ ((P.tile t).inclination ≤ _ ∨ _ ≤ (P.tile t).inclination)
      rcases cover t with eq|eq|eq <;> rw [Chords.same_inclination eq]
      · exact ⟨ij.le.trans (jz.le.trans last),.inl first⟩
      · exact ⟨jz.le.trans last,.inr second⟩
      exact ⟨last,.inr (second.trans jz.le)⟩
    rw [show (P.pinwheelCompletion (.inr t)).inclination = 0 from
      gridSquare_inclination (t.1.gridIndex t.2)]
    exact ⟨hp.le,.inl (by positivity)⟩
  refine ⟨z,hd,high,ζ,⟨pz,sz⟩,ι,inst,A,R,long,W,μ,ν,dis,law,sel,cost,bal,more,?_⟩
  intro dir
  obtain ⟨hb,hn,nn,survey⟩ := both dir
  exact survey.lines px pm pe pu pq tiny ma (cut.trans_le (le_self_pow₀ hx (by decide)))
    ev et fb.2 ok (pl.trans_le hd.1) nn close hb hn

/-- The original profile statement drops the auxiliary data. -/
theorem principal_profiles {r u v τ q η : ℝ} (hr : 0 < r) (hu : r < 1)
    (pu : 0 < u) (pv : 0 < v) (pt : 0 < τ) (pq : 0 < q) (pη : 0 < η)
    (tiny : 9 * u < optimizer r)
    (gap : u * (2 * optimizer r / 3) * √(2 * optimizer r) < 8 * v) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + ε) * L ^ (3 / 5 : ℝ) →
        ∃ δ, 0 < δ ∧ δ ≤ Real.pi / 8 ∧
          Separated P.pinwheelCompletion δ x (optimizer r) u η ∧
          Budget P δ ε (fun j _ _ _ bill =>
            Lines P.pinwheelCompletion δ j x (optimizer r) r u v τ q bill) := by
  have pf : 0 < coefficientAt r := mul_pos (by norm_num) (optimizer_pos hu)
  have pl : 0 < √(2 * optimizer r) / 2 := by have := optimizer_pos hu; positivity
  obtain ⟨ε,pe,one,_,run⟩ := principal_profiles_with hr hu pu pv pt pq pη tiny gap
    (plain_families hr hu (le_add_of_nonneg_left pf.le) pl)
  refine ⟨ε,pe,one,?_⟩
  filter_upwards [run] with k board
  intro L x n P three low
  obtain ⟨δ,hp,hs,sep,_,_,_,_,_,data⟩ := board P three low
  exact ⟨δ,hp,hs,sep,data.budget⟩

end SquarePacking.WastedSpace.SharpWaste.Typical
