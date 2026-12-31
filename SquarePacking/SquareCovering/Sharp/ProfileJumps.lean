module

public import SquarePacking.SquareCovering.Sharp.ShortSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Each endpoint jump of the interpolated comparison uses one restart -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S : Finset Life}
    {I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile}

/-- The width here is the physical width at the adjusted endpoint. -/
def endpointFee {d : TransportDirection} (F : TransverseFlow (d.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (K : ℝ)
    (j : ↥I × Bool) : ℝ≥0∞ :=
  let p := j.1.val.piece
  let u := (P j.1).work.edge j.2
  ENNReal.ofReal ((P j.1).value F p.left (σ j.1) K u *
    (F.position u p.right - F.position u p.left))

theorem axis_jump_cost {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    (mem : ∀ i : ↥I, i.val ∈ S) (duration : ∀ i : ↥I, i.val.piece.born + 5 ≤ i.val.stop)
    (schedule : CoverSchedule F r U Y S) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -4) (stop : L + 5 ≤ r) (pe : 0 < e) (pn : 0 < N) (nt : 0 ≤ T)
    (data : OnLife F P) :
    (∑ j, endpointFee F σ P (2 * T * e) j) ≤
      ENNReal.ofReal (25 * T * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) / N) := by
  classical
  let f := endpointFee F σ P (2 * T * e)
  let E := {j : ↥I × Bool // f j ≠ 0}
  have get (j : E) : ∃ i : Y.Slot, slotPiece Y i = j.val.1.val.piece ∧
      slotSide Y i = j.val.2 := by
    obtain ⟨⟨k, side⟩, nz⟩ := j
    apply source_slot
    apply ledger_source schedule.data (by rw [schedule.start]; exact start)
      (by rw [schedule.stop]; exact stop) (mem k) (data k).first.2 (data k).last.1
    by_contra h
    have far : (P k).work.edge side ≤ -2 ∨ L + 2 ≤ (P k).work.edge side := by
      simpa only [mem_Ioo, not_and_or, not_lt] using h
    apply nz
    simp only [f, endpointFee, WindowProfile.value_zero hp hs far
      (show 0 ≤ 2 * T * e by positivity), zero_mul, ENNReal.ofReal_zero]
  choose pay name side using get
  have inj : Function.Injective pay := by
    intro j k eq
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) ((side j).symm.trans (eq ▸ side k))
    exact schedule.data.piece_unique (mem _) (mem _)
      (by linarith [duration j.val.1]) (by linarith [duration k.val.1])
      ((name j).symm.trans ((congrArg (slotPiece Y) eq).trans (name k)))
  let g (i : Y.Slot) := ENNReal.ofReal (2 * T * e * Y.span i)
  have one (j : E) : f j.val ≤ g (pay j) := by
    let k := j.val.1
    let p := k.val.piece
    let u := (P k).work.edge j.val.2
    have tm : u ∈ Icc p.born k.val.stop := by
      apply (data k).sub
      unfold u Work.edge
      split
      · exact left_mem_Icc.mpr (data k).time
      · exact right_mem_Icc.mpr (data k).time
    have alive := live_between (schedule.data.active _ (mem k)) tm
    have reserve := schedule.reserve.slot (pay j)
      (tm.2.trans (schedule.data.horizon _ (mem k))) (by rw [name]; exact alive)
    rw [name, width, schedule.fit.walls] at reserve
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (comparison_cap (by positivity) ..).2
      reserve ?_ (by positivity))
    exact sub_nonneg.mpr ((F.sectionEquiv u).monotone alive.1.le)
  calc
    _ = ∑ j : E, f j.val := by
      change (∑ j, f j) = _
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => f j ≠ 0)]
      have h : (∑ j : {j // ¬ f j ≠ 0}, f j.val) = 0 :=
        Finset.sum_eq_zero (fun j _ => not_not.mp j.property)
      rw [h, add_zero]
    _ ≤ ∑ j : E, g (pay j) := Finset.sum_le_sum fun i _ => one i
    _ ≤ ∑ i, g i := by
      change (∑ j, g ((⟨pay, inj⟩ : E ↪ Y.Slot) j)) ≤ _
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := (Y.slots nt pe pn).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left schedule.cost (by positivity)) pn.le))

theorem Selected.jump_cost (sel : Selected F S I σ U α e T)
    (schedule : CoverSchedule F r U Y S) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -4) (stop : L + 5 ≤ r) (pe : 0 < e) (pn : 0 < N) (nt : 0 ≤ T)
    (data : OnLife F P) :
    (∑ j, endpointFee F σ P (2 * T * e) j) ≤
      ENNReal.ofReal (25 * T * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) / N) :=
  axis_jump_cost sel.mem sel.duration schedule hp hs start stop pe pn nt data

end SquarePacking.SquareCovering.Sharp
