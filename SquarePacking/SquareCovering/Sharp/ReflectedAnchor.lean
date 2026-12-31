module

public import SquarePacking.SquareCovering.Sharp.ReflectedTrace
public import SquarePacking.SquareCovering.Sharp.SelectedPayment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short anchors in the exchanged coordinate order -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t u : Fin n → UnitSquare} {L δ s r U e T α R N : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ}

theorem Eligible.interior {z : Point} (fit : Eligible t L δ R α e T z)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pe : 0 < e) (pa : 0 < α)
    (room : R + 1 ≤ 2 * (1 / e)) {y : ℝ} (hy : y ∈ rowSpan z.1 R) :
    y ∈ Ioo 0 L := by
  have near (x : ℝ) (h : x ∈ rowSpan z.1 (2 * (1 / e)))
      (off : ∀ p ∈ disk (x,z.2) (1 / 200), p ∉ rect L L) : False := by
    have b := fit.extended x h
    rw [(fields_zero t hp hs off).1,zero_sub,norm_neg] at b
    linarith only [fit.band.1,b,mul_pos pa pe]
  constructor
  · by_contra! h
    apply near (y - 1) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    intro p m b
    linarith [(abs_lt.mp (disk_coord m).1).2,b.1.1]
  · by_contra! h
    apply near (y + 1) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    intro p m b
    linarith [(abs_lt.mp (disk_coord m).1).1,b.1.2]

theorem reflect_schedule (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (sch : CoverSchedule F r U Y S) :
    CoverSchedule (reflectedFlow eq hp hs F) r U Y S := by
  refine ⟨⟨?_, ?_, sch.fit.size, sch.fit.threshold⟩,
    sch.start, sch.stop, sch.data, sch.reserve, sch.cost, ?_⟩
  · rw [reflected_sections]
    exact sch.fit.walls
  · have den : density u L 200 ∘ TransportDirection.horizontal.physical =
        density t L 200 ∘ TransportDirection.vertical.physical := by
      funext p
      change density u L 200 p.swap = density t L 200 p
      rw [eq,reflect_density,Prod.swap_swap]
    rw [den, sch.fit.charge]
    funext a b l r
    unfold swept
    rw [reflected_position]
  · simpa only [touches, reflected_position] using sch.cover

/-- The eligible trace is inside the board. The moving-window estimate
excludes the quarter-turn tie on every original tile meeting the trace. -/
theorem reflected_anchors :
    ∃ A > (0 : ℝ), ∀ {n : ℕ} {t u : Fin n → UnitSquare} {L δ s r U e T α N : ℝ}
      {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
      {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ},
      ∀ (eq : u = reflect t), Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      ∀ (hp : 0 < δ) (hs : δ ≤ Real.pi / 8), δ ≤ 1 / 4 →
      0 < e → 0 < α → 6 ≤ U → 3 * U + 1 ≤ 2 * (1 / e) → 0 ≤ T →
      tiltLimit A N T α U e ≤ δ / 4 →
      CoverSchedule F r U Y S → Selected F S I σ U α e T → ∀ i : ↥I,
        ShortFit (reflectedFlow (t := t) (u := u) eq hp hs F) i.val (-σ i)
          (T * e) (3 * U * ((T + α) * e)) ((2 + 12 * Real.pi) * α * e * (3 * U) ^ 2) := by
  obtain ⟨C,A,_,pa,move⟩ := moving_window
  refine ⟨A,pa,?_⟩
  intro n t u L δ s r U e T α N F Y S I σ eq c hl opt hp hs hd pe pα hu room nt cap sch sel i
  obtain ⟨z,hz,h,hit,sig⟩ := sel.anchor i
  let a := i.val.piece.left
  let b := i.val.piece.right
  let l := i.val.piece.born
  let m := i.val.stop
  let v := z.2
  let x := F.position v a
  let y := F.position v b
  have alive := sch.data.active _ (sel.mem i)
  have time : l + 2 ≤ m := by linarith [sel.duration i]
  have wide (w) (hw : w ∈ Icc l m) :
      (rebase F v).position w x + 3 ≤ (rebase F v).position w y := by
    simp only [x,y,rebase_position]
    linarith [(sch.fit.width alive hw).1]
  have len : y - x ≤ 3 * U := (sch.fit.width alive hit.1).2
  have ord : x ≤ y := hit.2.1.trans hit.2.2
  obtain ⟨bd,tilt,k,nk,err⟩ := h.anchor c hl opt hp hs hit.2 len
  have amount := tilt.trans (mul_le_mul_of_nonneg_right len (by positivity))
  have test := move c hl opt hp hd .vertical (rebase F v) ord time hit.1 wide
  simp only [x,y,rebase_position,rebase_swept] at test
  have cost := (add_le_add (mul_le_mul_of_nonneg_left amount (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (sch.fit.swept alive) pa.le)).trans cap
  have low := (test cost).1
  have trace (w : ℝ) (hw : w ∈ Icc x y) :
      tracePhase u L .horizontal v w = tracePhase t L .vertical v w := by
    have ix : w ∈ rowSpan z.1 (3 * U) :=
      ⟨by linarith [hit.2.2,hw.1],by linarith [hit.2.1,hw.2]⟩
    rw [eq]
    apply reflect_phase (p := (w,v)) (h.interior hp hs pe pα room ix)
      ⟨hz.2.1.lt_of_ne h.ordinary.1.symm,hz.2.2.lt_of_ne h.ordinary.2⟩
    intro j hj
    have sweptHit : (w,v) ∈ sweptRegion (rebase F v) x y l m :=
      ⟨hit.1,by simpa only [x,y,rebase_position] using hw⟩
    have near := (low _ sweptHit).2 (.inl j) ⟨(w,v),
      show (w,v) ∈ disk (w,v) 4 by simp [disk],hj⟩
    exact (near.trans cost).trans_lt (by linarith [Real.pi_gt_three])
  have same : sectionTilt u L δ .horizontal x y v = sectionTilt t L δ .vertical x y v := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro w _
    change ‖vector u L δ (w,v).swap‖ = ‖vector t L δ (w,v)‖
    rw [eq, reflect_norm hp, Prod.swap_swap]
  rw [sig]
  refine ⟨by rwa [abs_neg], v, hit.1, same.trans_le amount,k,nk,?_⟩
  apply le_trans (le_of_eq ?_) err
  apply setIntegral_congr_fun measurableSet_Icc
  intro w hw
  simp only [sectionError,trace w hw,TransportDirection.sign,neg_mul,one_mul,neg_neg]
  rfl

end SquarePacking.SquareCovering.Sharp
