module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LossPrice
public import SquarePacking.WastedSpace.SharpWaste.Gap.Data
import Mathlib.Tactic.Linarith

/-! # Selecting the agreement and local payment tests together

Choose the trim tolerances for both estimates before the windows are
prepared. The ordinary six-term budget then produces the original
section tests, and the reserved estimate stays available for every
measurable uncovered set on precisely those working intervals.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Filter

def Priced {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L} {α : Type}
    (Q : α → Tube P.pinwheelCompletion δ) (R : α → Work)
    (flag : α → Bool) (W μ s : ℝ) :=
  let E := L ^ (3 / 5 : ℝ)
  ∃ η > (0 : ℝ), 384 * η ≤ s ∧ δ ≤ s * η ∧
  ∀ (_ : Fintype α) (ν ω : α → Measure ℝ),
    (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) →
    (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ω i)) →
    ∀ D : ℝ, (∀ i, ∀ t ∈ Icc (R i).first (R i).last, (Q i).width t ≤ D) →
    ∀ A : Set Point, MeasurableSet A → A ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ →
    ∀ B, GapCover P.pinwheelCompletion η A B →
    six Q R flag W μ ν + volume A ≤ ENNReal.ofReal ((2 * (P.waste / E) + s) * E) +
      ENNReal.ofReal (2 + s) * ∑ i, reserve (Q i) (R i) (ω i)
        (Metric.cthickening (D + 3) (B (Q i).d))

def priced (q : ℝ) : Typical.Additional :=
  fun Q R flag W μ d ε => SameWindows Q R flag W μ d q ε ∧ Priced Q R flag W μ ε

private theorem smaller_loss {a b c A B C ρ η δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (le : a ≤ A) (ls : b ≤ B) (lt : c ≤ C)
    (pr : 0 < ρ) (pe : 0 < η) (pd : 0 < δ) :
    Charging.excess a b c ρ η δ ≤ Charging.excess A B C ρ η δ := by
  have nb := hb.le.trans ls
  have := patchCount_nn
  unfold Charging.excess localLoss holeFactor
  gcongr

set_option maxHeartbeats 800000 in
-- Both charge estimates and the section tests share the same dependent window family.
/-- The same family passes the ordinary six-term test and the one
with local payments removed. The two time measures can differ. -/
theorem priced_families {r M lo hi H q : ℝ} (hr : 0 < r) (hm : 1 ≤ M)
    (supply : WindowSupply r (paired M lo hi H q)) :
    SpanFamilies r (Typical.together M lo hi H (priced q)) := by
  intro s hs
  obtain ⟨K,J,C,A,hk,hj,hc,ha,prepare⟩ := Tube.prepare
  obtain ⟨a,b,c,pa,pb,pc,ordinary⟩ := six_terms
  obtain ⟨a',b',c',pa',pb',pc',localize⟩ := reserved_charge
  obtain ⟨u,ξ,pu,pξ,fit⟩ := supply s hs K J A hk hj ha
  obtain ⟨τ,ρ,η,κ,acc,pk,trim⟩ := choose_trims (add_pos pa pa') (add_pos pb pb')
    (add_pos pc pc') (lt_min (lt_min pu zero_lt_one) hs)
  obtain ⟨D,pD,get⟩ := fit ρ acc.split
  obtain ⟨h,ph,small⟩ := Tube.tolerance (J := J) hk hc ha acc pk pξ pD
  filter_upwards [get h (min slopeCutoffAngle (ρ * η)) ph
    (lt_min slopeCutoffAngle_pos (mul_pos acc.split acc.trim))] with k data
  intro L E n P low
  have pl : 0 < L := by unfold L; positivity
  have pe : 0 < E := Real.rpow_pos_of_pos pl _
  obtain ⟨δ,α,i,Q,x,y,hp,hd,dis,scaled,room,run⟩ := data P low
  have cutoff := hd.trans (min_le_left ..)
  have pi : δ ≤ Real.pi / 8 := cutoff.trans (by unfold slopeCutoffAngle; linarith [Real.pi_pos])
  have slow : 2 * δ ≤ 1 := by unfold slopeCutoffAngle at cutoff; linarith [Real.pi_le_four]
  have fit' (j) : ∃ R : Work, (R.first ∈ Icc (x j - 1 / 4) (x j) ∧
      R.last ∈ Icc (y j) (y j + 1 / 4)) ∧ ∃ B H, (Q j).Ready R ρ η κ B H := by
    obtain ⟨m,B,scaled'⟩ := scaled j
    obtain ⟨R,l,v,t⟩ := prepare (P.pinwheelCompletion_disjoint pl.le pl.le) hp cutoff acc
      (Q j) m (small hp scaled') _ _ (room j).1 (room j).2.1 (room j).2.2
    exact ⟨R,⟨l,v⟩,_,_,t⟩
  choose R near ready using fit'
  obtain ⟨_,_,_,_,_,_,common⟩ := common_charge
  have base := common P pl.le dis ready hp pi acc
  have fin (j) : (Q j).total (R j) ≠ ∞ := by
    have le := Finset.single_le_sum (f := fun j => (Q j).total (R j))
      (fun j _ => bot_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le.trans base)
  obtain ⟨β,j,long,m,ε,W,e,k₀,N,z,μ,Y,nk,pe',pn,nc,sel,cost,ends,err,spans⟩ :=
    run R near pi ⟨η,κ,ready⟩ fin
  obtain ⟨ν,law,bound⟩ := ordinary P pl.le dis ready hp pi acc nk pe' pn nc pe sel Y cost ends
  have tight := trim δ (hd.trans (min_le_right ..))
  have cut := tight.trans (min_le_left ..)
  have small₁ : τ + Charging.excess a b c ρ η δ ≤ u :=
    (add_le_add le_rfl (smaller_loss pa pb pc (le_add_of_nonneg_right pa'.le)
      (le_add_of_nonneg_right pb'.le) (le_add_of_nonneg_right pc'.le)
      acc.split acc.trim hp)).trans (cut.trans (min_le_left ..))
  have small₂ : τ + Charging.excess a' b' c' ρ η δ ≤ min u 1 :=
    (add_le_add le_rfl (smaller_loss pa' pb' pc' (le_add_of_nonneg_left pa.le)
      (le_add_of_nonneg_left pb.le) (le_add_of_nonneg_left pc.le)
      acc.split acc.trim hp)).trans cut
  change P.waste / E ≤ M at low
  change max (multiplier m ε u - 2) 0 * M + _ ≤ s at err
  have good : six Q R long W μ ν / ENNReal.ofReal E ≤
      ENNReal.ofReal (2 * (P.waste / E) + s) := by
    apply (bound μ).trans
    apply ENNReal.ofReal_le_ofReal
    have nw := div_nonneg (P.waste_nonneg pl.le pl.le) pe.le
    have ne := sel.error
    have pm := sel.mass
    have mul : multiplier m ε (τ + Charging.excess a b c ρ η δ) ≤ multiplier m ε u := by
      unfold multiplier
      gcongr
    have tax := mul_le_mul (le_max_left (multiplier m ε u - 2) (0 : ℝ)) low nw
      (le_max_right ..)
    linarith only [err,tax,mul_le_mul_of_nonneg_right mul nw]
  refine ⟨δ,α,i,Q,R,long,W,μ,ν,dis,law,⟨m,ε,k₀,e,sel⟩,good,fun d => ?_⟩
  obtain ⟨tests,more⟩ := spans ν law good d
  refine ⟨tests,fun t ht high => ⟨more t ht high,?_⟩⟩
  have boundτ : τ ≤ s := le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (localLoss_nn (add_pos pa pa').le
      (add_pos pb pb').le (add_pos pc pc').le acc.split acc.trim hp)) ENNReal.toReal_nonneg))
    (tight.trans (min_le_right ..))
  have rs : ρ ≤ s := by linarith only [acc.split,acc.narrow,boundτ]
  refine ⟨η,acc.trim,acc.fine.trans ((mul_le_of_le_one_left acc.split.le acc.small).trans rs),
    (hd.trans (min_le_right ..)).trans (mul_le_mul_of_nonneg_right rs acc.trim.le),?_⟩
  intro inst ω₁ ω₂ first second width fits U ma empty B cover
  obtain rfl : inst = i := Subsingleton.elim ..
  have limit := localize P pl.le dis ready hp pi slow acc fits ω₂ second U ma empty B cover
  have below := measure_mono (μ := volume) empty
  rw [P.volume_pinwheelCompletion_uncovered pl.le] at below
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top below
  have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top below
  rw [ENNReal.toReal_ofReal (P.waste_nonneg pl.le pl.le)] at le
  have nx : 0 ≤ Charging.excess a' b' c' ρ η δ :=
    mul_nonneg (mul_nonneg (by norm_num) (localLoss_nn pa'.le pb'.le pc'.le
      acc.split acc.trim hp)) ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal finite]
  exact loss_price sel.mass sel.error acc.pos nx small₂ nk pn nc pe hm ENNReal.toReal_nonneg
    le low err (sel.bound pl.le hp pi ready first μ) limit
    (end_charges pl.le hp pi ready nk pe' pn sel.short Y cost ends)

end SquarePacking.WastedSpace.SharpWaste.Gap
