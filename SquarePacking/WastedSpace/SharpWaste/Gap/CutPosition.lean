module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafMass
public import SquarePacking.WastedSpace.SharpWaste.Gap.CutTravel
import Mathlib.Tactic.Linarith

/-! # Comparing a physical cut with the intersection of two leaves -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def cutFlux (v : Point → ℝ) (G : TransverseFlow w r) (x a b : ℝ) :=
  ∫⁻ t in uIoc (G.position x a) (G.position x b), lineFlux v t

theorem sum_cut_flux (v : Point → ℝ) (G : TransverseFlow w r) (x : ℝ)
    {a b : ℕ → ℝ} {I : Finset ℕ} (ord : SeparatedSteps I a b) :
    ∑ i ∈ I, cutFlux v G x (a i) (b i) ≤ ∫⁻ t, lineFlux v t := by
  have s : SeparatedSteps I (G.position x ∘ a) (G.position x ∘ b) := by
    intro i hi j hj ne
    have m := (G.strictMono_position x).monotone
    simpa only [Function.comp_apply,m.map_min,m.map_max] using (ord i hi j hj ne).imp
      (@m _ _) (@m _ _)
  exact s.incoming volume (lineFlux v)

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem cut_side (c y x : ℝ) :
    (leafX F G c y ≤ x ↔ F.position (G.position x c) y ≤ x) ∧
    (x ≤ leafX F G c y ↔ x ≤ F.position (G.position x c) y) := by
  have m := crossing_increasing G F h.smooth h.normal c
  have n := F.strictMono_position (G.position x c)
  have e : F.position (G.position x c) (crossingLabel G F c x) = x :=
    F.position_label (x,G.position x c)
  rw [← m.le_iff_le,← m.le_iff_le (a := x) (b := leafX F G c y),h.leaf_label,
    ← n.le_iff_le (a := y),← n.le_iff_le (b := y),e]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem cut_offset (c y x : ℝ) :
    |leafX F G c y - F.position (G.position x c) y| ≤ 1 / 4 * |leafX F G c y - x| := by
  let k : NNReal := ⟨1 / 2, by norm_num⟩
  have first := (F.lipschitz_trajectory (L := k)
    (fun z => (Real.norm_eq_abs _).trans_le (h.slow z)) y).dist_le_mul
    (leafTime F G c y) (G.position x c)
  have second := (G.lipschitz_trajectory (L := k)
    (fun z => (Real.norm_eq_abs _).trans_le (h.symm.slow z)) c).dist_le_mul (leafX F G c y) x
  simp only [Real.dist_eq,h.along,show (k : ℝ) = 1 / 2 from rfl] at first second
  unfold leafTime at first
  linarith

/-- If the two observed abscissas straddle x the entire charge comes
from the flux between the two observation times *at x*. Those times
do not depend on the trajectory. -/
theorem cut_reach (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    {a b y x : ℝ} (cross : x ∈ uIcc (leafX F G a y) (leafX F G b y)) :
    ENNReal.ofReal |leafX F G a y - x| ≤ 2 * cutFlux v G x a b := by
  let u := G.position x a
  let z := G.position x b
  have near : |F.position u y - x| ≤ |F.position z y - F.position u y| := by
    rcases mem_uIcc.mp cross with q|q
    · rw [abs_of_nonpos (sub_nonpos.mpr ((h.cut_side a y x).1.mp q.1))]
      exact le_trans (by unfold z; linarith [(h.cut_side b y x).2.mp q.2] :
        -(F.position u y - x) ≤ F.position z y - F.position u y) (le_abs_self _)
    rw [abs_of_nonneg (sub_nonneg.mpr ((h.cut_side a y x).2.mp q.2))]
    exact le_trans (by linarith [(h.cut_side b y x).1.mp q.1] :
      F.position u y - x ≤ -(F.position z y - F.position u y)) (neg_le_abs _)
  have bound : |leafX F G a y - x| ≤ 2 * |F.position z y - F.position u y| := by
    have tri := abs_sub_le (leafX F G a y) (F.position u y) x
    have off := h.cut_offset a y x
    change |leafX F G a y - F.position u y| ≤ _ at off
    linarith [abs_nonneg (leafX F G a y - x)]
  apply (ENNReal.ofReal_le_ofReal bound).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  apply mul_le_mul_right
  have cont := h.smooth.continuous.comp ((F.continuous_trajectory y).prodMk continuous_id')
  apply (Spans.displacement cont (fun t => F.velocity t y) u z).trans
  rw [cutFlux,uIoc,restrict_Ioc_eq_restrict_Icc]
  exact lintegral_mono fun t => speed _ t

end TransversePair

end SquarePacking.WastedSpace.SharpWaste.Gap
