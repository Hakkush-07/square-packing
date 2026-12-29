module

public import SquarePacking.Deficiency.WallReturn
public import SquarePacking.Deficiency.WallEndpoints
public import SquarePacking.WastedSpace.SharpWaste.Spans.PathIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost at the high member of a pair

Compare the other trajectory with the point obtained by a fixed
transverse flight. The excess of the potential is only needed
at this displaced point. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallJump

open WastedSpace.SharpWaste

open Spans PhysicalWindows WallReturn

variable {ι : Type} {tile : ι → UnitSquare} {δ l r : ℝ} {F : Flows tile δ l}
    {d : TransportDirection} {h y t a c H cap b rate p u : ℝ}
    {f g : Point → ℝ} {w : Point → ℝ≥0∞} {S : Set ℝ} {R : Set Point}

def bill (F : Flows tile δ l) (d : TransportDirection) (f g : Point → ℝ)
    (w : Point → ℝ≥0∞) (h y t a c D : ℝ) (z : Point) :=
  (Icc y t ×ˢ Icc a c).indicator (up (f ∘ advance F d (-h)) f) z +
    (up g f (advance F d (-h) z) + nearCost w (2 * δ) D (-h) z.2 z.1)

theorem bill_measurable
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (mf : Measurable f) (mg : Measurable g) (mw : Measurable w)
    (h y t a c D : ℝ) : Measurable (bill F d f g w h y t a c D) := by
  have m := (continuous_advance (F := F) hv (-h)).measurable
  have cup {p q : Point → ℝ} (mp : Measurable p) (mq : Measurable q) :
      Measurable (up p q) := ((mq.sub mp).max measurable_const).ennreal_ofReal
  exact ((cup (mf.comp m) mf).indicator (measurableSet_Icc.prod measurableSet_Icc)).add
    (((cup mg mf).comp m).add ((near_measurable mw _ _ _).comp measurable_swap))

theorem bill_total
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ))) (hp : 0 < δ)
    (mf : Measurable f) (mg : Measurable g) (mw : Measurable w)
    (top : ∀ z, f z ≤ cap) (ng : ∀ z, 0 ≤ g z) (nc : 0 ≤ cap)
    {D : ℝ} (nd : 0 ≤ D) (h y t a c : ℝ) :
    (∫⁻ z, bill F d f g w h y t a c D z) ≤
      (∫⁻ z in Icc y t ×ˢ Icc a c, up (f ∘ advance F d (-h)) f z) +
        (((∫⁻ z, up g f z) + ENNReal.ofReal cap * flux F d h) +
          (ENNReal.ofReal (2 * (2 * δ * |h|)) + ENNReal.ofReal (2 * D)) * ∫⁻ z, w z) := by
  have m := (continuous_advance (F := F) hv (-h)).measurable
  have mu : Measurable (up (f ∘ advance F d (-h)) f) :=
    ((mf.sub (mf.comp m)).max measurable_const).ennreal_ofReal
  have me : Measurable (up g f) := ((mf.sub mg).max measurable_const).ennreal_ofReal
  have md : Measurable (fun z => up g f (advance F d (-h) z)) := me.comp m
  have mv : Measurable (fun z : Point => nearCost w (2*δ) D (-h) z.2 z.1) :=
    (near_measurable mw _ _ _).comp measurable_swap
  unfold bill
  rw [lintegral_add_left (mu.indicator (measurableSet_Icc.prod measurableSet_Icc)),
    lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc),lintegral_add_left md]
  apply add_le_add le_rfl
  apply add_le_add
  · have k := shifted (F := F) hv me (fun z => ENNReal.ofReal_le_ofReal
      (max_le ((sub_le_self _ (ng z)).trans (top z)) nc)) (-h)
    simpa only [flux,abs_neg] using k
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ mv.aemeasurable]
  simpa only [abs_neg,Measure.volume_eq_prod] using
    (near_total mw (by positivity : 0 ≤ 2 * δ) nd (-h)).le

theorem price
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (hor : Controlled g w) (vert : Controlled (g ∘ Prod.swap) (w ∘ Prod.swap))
    {z : Point} {x D : ℝ} (mem : z ∈ Icc y t ×ˢ Icc a c)
    (close : |x - (z.2 + -h)| ≤ D) (nb : 0 ≤ b) (nr : 0 ≤ rate)
    (read : 2 * b ≤ g z → g z - rate * b ≤ f z) :
    ENNReal.ofReal (jumpPart b (g (z.1,x)) (g z)) ≤
      bill F d f g w h y t a c D z + ENNReal.ofReal rate *
        ENNReal.ofReal |g z - g (z.1,x)| := by
  by_cases hit : g (z.1,x) < b ∧ 2 * b ≤ g z
  case neg => simp [jumpPart,hit]
  have pos : 0 ≤ g z - g (z.1,x) := by linarith [hit.1,hit.2]
  let v := advance F d (-h) z
  have near : ENNReal.ofReal |g v - g (z.1,x)| ≤ nearCost w (2 * δ) D (-h) z.2 z.1 :=
    near_cost (G := F d) hor vert (by positivity) (flow_speed hd hp hs d) (-h) _ _ _ close
  have main : g z - g (z.1,x) ≤ max (f z - f v) 0 +
      (max (f v - g v) 0 + |g v - g (z.1,x)|) + rate * (g z - g (z.1,x)) := by
    have k : b ≤ g z - g (z.1,x) := by linarith [hit.1,hit.2]
    linarith only [le_max_left (f z - f v) 0,le_max_left (f v - g v) 0,
      le_abs_self (g v - g (z.1,x)),read hit.2,mul_le_mul_of_nonneg_left k nr]
  rw [jumpPart,ite_eq_left hit,abs_of_nonneg pos,bill,indicator_of_mem mem,
    ← ENNReal.ofReal_mul nr]
  exact (ENNReal.ofReal_le_ofReal main).trans ((ENNReal.ofReal_add_le ..).trans
    (add_le_add ((ENNReal.ofReal_add_le ..).trans (add_le_add le_rfl
      ((ENNReal.ofReal_add_le ..).trans (add_le_add le_rfl near)))) le_rfl))

end SquarePacking.Deficiency.WallJump
