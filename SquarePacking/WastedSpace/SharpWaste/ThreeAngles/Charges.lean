module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Boards
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The six charges of near-optimal packings
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans FourAngles Charging Filter Topology

variable {ι : Type} [Fintype ι] {α : Type} {tile : α → UnitSquare} {δ : ℝ}
    (Q : ι → Tube tile δ) (R : ι → Work) (long : ι → Bool) (W μ : ℝ) (ν : ι → Measure ℝ)

/-- T is indexed by the direction of variation, which is transverse
to the sampled direction in peakCost. -/
def balanced (r η d E : ℝ) :=
  Close r η d (normalized E (baseCost Q R long W μ .vertical))
    (normalized E (baseCost Q R long W μ .horizontal))
    (normalized E (peakCost Q R long W μ .vertical))
    (normalized E (peakCost Q R long W μ .horizontal))
    (normalized E (returnCost Q R long ν .vertical))
    (normalized E (returnCost Q R long ν .horizontal))

theorem normalized_six {E b : ℝ} (nb : 0 ≤ b)
    (cost : six Q R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal b) :
    normalized E (baseCost Q R long W μ .vertical) +
    normalized E (baseCost Q R long W μ .horizontal) +
    normalized E (peakCost Q R long W μ .vertical) +
    normalized E (peakCost Q R long W μ .horizontal) +
    normalized E (returnCost Q R long ν .vertical) +
    normalized E (returnCost Q R long ν .horizontal) ≤ b := by
  rw [six_eq] at cost
  simp only [← ENNReal.div_add_div_same] at cost
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cost
  have lim := ENNReal.toReal_mono ENNReal.ofReal_ne_top cost
  rw [ENNReal.toReal_ofReal nb] at lim
  simp only [ENNReal.add_ne_top] at fin
  obtain ⟨⟨⟨⟨⟨fv,fh⟩,tv⟩,th⟩,nv⟩,nh⟩ := fin
  have f := ENNReal.add_ne_top.mpr ⟨fv,fh⟩
  have g := ENNReal.add_ne_top.mpr ⟨f,tv⟩
  have h := ENNReal.add_ne_top.mpr ⟨g,th⟩
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h,nv⟩) nh,ENNReal.toReal_add h nv,
    ENNReal.toReal_add g th,ENNReal.toReal_add f tv,ENNReal.toReal_add fv fh] at lim
  rw [add_right_comm _ (normalized E (peakCost Q R long W μ .vertical))]
  exact lim

theorem Direction.mono {r ε d b b' T N : ℝ} (h : Direction r ε d b T N)
    (pe : 0 < ε) (pd : 0 < d) (nt : 0 ≤ T) (nn : 0 ≤ N) (hb : b ∈ Icc 0 b') :
    Direction r ε d b' T N := by
  obtain ⟨nb,le⟩ := hb
  exact ⟨h.1.trans (by gcongr),h.2.trans (by gcongr)⟩

/-- Near equality forces the six actual charges to be close to their
specified values and supplies a tile at the middle scale. Apply stability
both at the reduced caps witnessed by tiles and at the original charges. -/
theorem sharp_charges {r lo η : ℝ} (hr : 0 < r) (hu : r < 1)
    (pl : 0 < lo) (pe : 0 < η) (hi H : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let E := L ^ (3 / 5 : ℝ)
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste ≤ (coefficientAt r + ε) * E →
      ∃ (δ : ℝ) (ι : Type) (_ : Fintype ι) (Q : ι → Tube P.pinwheelCompletion δ)
        (R : ι → Work) (long : ι → Bool) (W μ : ℝ) (ν : ι → Measure ℝ),
        Parallel Q ∧ (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) ∧
        (∃ m s K e, Selection Q R long L m s W K e) ∧
        six Q R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal (2 * (P.waste / E) + ε) ∧
        ∀ d ∈ Icc lo hi, HighAt P H d →
          balanced Q R long W μ ν r η d E ∧
          ∃ i, |(P.tile i).inclination * (L ^ (1 / 5 : ℝ)) ^ 2 - optimizer r| < η := by
  let F := coefficientAt r
  have pf : 0 < F := mul_pos (by norm_num) (optimizer_pos hu)
  have hm : 1 ≤ F + 1 := le_add_of_nonneg_left pf.le
  have setup := separate_families (hi := hi) (H := H) hr hu hm pl
  have ready := stable hu pl pe hi (2 * F + 3)
  filter_upwards [self_mem_nhdsWithin, ready.filter_mono nhdsWithin_le_nhds,
    (ge_mem_nhds zero_lt_one : Iic (1 : ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds,
    (ge_mem_nhds (show 0 < η / 4 by positivity)).filter_mono nhdsWithin_le_nhds]
    with ε pos ok small fine
  change ε ≤ η / 4 at fine
  change 0 < ε at pos
  change ε ≤ 1 at small
  filter_upwards [setup ε pos] with k supply
  intro L E n P w
  have hl : 0 < L := by unfold L; positivity
  have p : 0 < E := Real.rpow_pos_of_pos hl _
  have le : P.waste / E ≤ F + ε := (div_le_iff₀ p).mpr w
  obtain ⟨δ,ι,i,Q,R,long,W,μ,ν,dis,law,sel,cost,both⟩ :=
    supply P (le.trans (add_le_add le_rfl small))
  refine ⟨δ,ι,i,Q,R,long,W,μ,ν,dis,law,sel,cost,?_⟩
  intro d hd angles
  let B := fun j => normalized E (baseCost Q R long W μ j)
  let T := fun j => normalized E (peakCost Q R long W μ j)
  let N := fun j => normalized E (returnCost Q R long ν j)
  have nb (j) : 0 ≤ B j := ENNReal.toReal_nonneg
  have nt (j) : 0 ≤ T j := ENNReal.toReal_nonneg
  have nn (j) : 0 ≤ N j := ENNReal.toReal_nonneg
  have sum : B .vertical + B .horizontal + T .vertical + T .horizontal +
      N .vertical + N .horizontal ≤ 2 * F + 3 * ε :=
    normalized_six Q R long W μ ν (by positivity)
      (cost.trans (ENNReal.ofReal_le_ofReal (by linarith only [le])))
  obtain ⟨v,hv,⟨j,tile⟩,dirV⟩ := both .vertical d hd angles
  obtain ⟨h,hh,_,dirH⟩ := both .horizontal d hd angles
  have close (v h : ℝ) (lv : v ∈ Icc 0 (B .vertical)) (lh : h ∈ Icc 0 (B .horizontal))
      (dv : Direction r ε d v (T .vertical) (N .vertical))
      (dh : Direction r ε d h (T .horizontal) (N .horizontal)) :
      Close r η d v h (T .vertical) (T .horizontal) (N .vertical) (N .horizontal) := by
    apply ok d hd v ⟨lv.1,?_⟩ h ⟨lh.1,?_⟩ (T .vertical) ⟨nt _,?_⟩
      (T .horizontal) ⟨nt _,?_⟩ (N .vertical) ⟨nn _,?_⟩ (N .horizontal) ⟨nn _,?_⟩ dv dh
    all_goals
      linarith only [sum,small,lv.2,lh.2,nb .vertical,nb .horizontal,nt .vertical,
        nt .horizontal,nn .vertical,nn .horizontal]
  have pd := pl.trans_le hd.1
  refine ⟨close _ _ ⟨nb _,le_rfl⟩ ⟨nb _,le_rfl⟩ (dirV.mono pos pd (nt _) (nn _) hv)
    (dirH.mono pos pd (nt _) (nn _) hh),j,?_⟩
  obtain ⟨u,w⟩ := abs_lt.mp (close v h hv hh dirV dirH).2.1
  obtain ⟨x,y⟩ := abs_le.mp tile
  exact abs_lt.mpr ⟨by linarith only [u,x,fine],by linarith only [w,y,fine]⟩

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
