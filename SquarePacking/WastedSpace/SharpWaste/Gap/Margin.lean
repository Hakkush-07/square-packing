module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Shared
public import SquarePacking.WastedSpace.SharpWaste.Typical.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed clear margin at the sample lines
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

def transverse (j : TransportDirection) (z : Point) :=
  match j with
  | .vertical => z.1
  | .horizontal => z.2

theorem projected (j : TransportDirection) (Q : UnitSquare) {z : ℝ}
    (h : |z - transverse j Q.center| ≤ 1 / 2) : z ∈ transverse j '' Q.closedTile := by
  have c := (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one Q.angle)
    (abs_nonneg (z - transverse j Q.center))).trans (by simpa using h)
  have s := (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one Q.angle)
    (abs_nonneg (z - transverse j Q.center))).trans (by simpa using h)
  rw [← abs_mul] at c s
  cases j
  · refine ⟨(z,Q.center.2),?_,rfl⟩
    simp only [UnitSquare.closedTile,Set.mem_preimage,UnitSquare.coord,mem_prod,mem_Icc,
      sub_self,zero_mul,add_zero,neg_mul]
    simp only [transverse] at c s
    constructor <;> constructor <;> linarith [abs_le.mp c,abs_le.mp s]
  · refine ⟨(Q.center.1,z),?_,rfl⟩
    simp only [UnitSquare.closedTile,Set.mem_preimage,UnitSquare.coord,mem_prod,mem_Icc,
      sub_self,zero_mul,zero_add,neg_zero]
    simp only [transverse] at c s
    constructor <;> constructor <;> linarith [abs_le.mp c,abs_le.mp s]

/-- A sample line stays five units away from every high center.
A unit square lies in the open disk of radius one about its center. -/
def Clear {ι : Type} (tile : ι → UnitSquare) (j : TransportDirection) (p y : ℝ) :=
  ∀ i, p ≤ (tile i).inclination → 5 < |transverse j (tile i).center - y|

theorem margin {ι : Type} (tile : ι → UnitSquare)
    (hd : Pairwise fun i k => Disjoint (tile i).openTile (tile k).openTile)
    (j : TransportDirection) {p : ℝ} (pp : 0 < p)
    (hi : Integrable (lineInclination tile (transverse j))) :
    ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (13 * (∫ t, lineInclination tile (transverse j) t) / p) ∧
      ∀ y ∉ X, Clear tile j p y := by
  let f := lineInclination tile (transverse j)
  have nn (t) : 0 ≤ f t := lineInclination_nonneg tile _ t
  have mf : Measurable f :=
    measurable_lineInclination tile hd (by
      cases j
      · exact continuous_fst
      · exact continuous_snd)
  let S := {t | p ≤ f t}
  have ms : MeasurableSet S := measurableSet_le measurable_const mf
  have b : volume S ≤ ENNReal.ofReal ((∫ t, f t) / p) := by
    have ni : 0 ≤ ∫ t, f t := integral_nonneg nn
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pp).ne'
      ENNReal.ofReal_ne_top).mp
    rw [← ENNReal.ofReal_mul pp.le,mul_div_cancel₀ _ pp.ne',
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall nn),← setLIntegral_const]
    exact (setLIntegral_mono' (g := fun t => ENNReal.ofReal (f t)) ms
      (fun t h => ENNReal.ofReal_le_ofReal h)).trans (setLIntegral_le_lintegral S _)
  let I := Finset.Icc (-6 : ℤ) 6
  let B := fun i : ℤ => (fun y : ℝ => y + i) ⁻¹' S
  refine ⟨⋃ i ∈ I, B i,I.measurableSet_biUnion (fun i _ =>
    (measurable_id.add measurable_const) ms),?_,?_⟩
  · apply (measure_biUnion_finset_le I B).trans
    simp only [B,measure_preimage_add_right,Finset.sum_const,nsmul_eq_mul]
    rw [show I.card = 13 by decide]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_left b (show 0 ≤ (13 : ℝ≥0∞) from bot_le))
    rw [show (13 : ℝ≥0∞) = ENNReal.ofReal 13 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by rw [← mul_div_assoc])
  intro y out i hit
  by_contra! small
  let m := round (transverse j (tile i).center - y)
  have close : |transverse j (tile i).center - y - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have mem : m ∈ I := by
    apply Finset.mem_Icc.mpr
    constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;>
      linarith [abs_le.mp close,abs_le.mp small]
  obtain ⟨z,hz,eq⟩ := projected j (tile i) (z := y + m) (by
    rw [abs_le]; constructor <;> linarith [abs_le.mp close])
  apply out
  apply mem_iUnion₂.mpr
  refine ⟨m,mem,?_⟩
  change p ≤ f (y + m)
  rw [← eq]
  exact hit.trans (inclination_le_lineInclination tile (transverse j) hz)

end SquarePacking.WastedSpace.SharpWaste.Gap
