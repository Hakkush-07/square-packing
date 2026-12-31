module

public import SquarePacking.SquareCovering.Sharp.ProfileCost
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eligible anchors, simultaneous slope control and trimmed coverage -/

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

structure Selected (F : TransverseFlow (TransportDirection.vertical.sectionVelocity
    (speed t L δ)) s) (S I : Finset Life) (σ : ↥I → ℝ) (U α e T : ℝ) : Prop where
  chosen : ∀ i, i ∈ I ↔ i ∈ S ∧ i.piece.born + 5 ≤ i.stop ∧
    ∃ z ∈ Icc 0 L ×ˢ Icc 0 L, Eligible t L δ (3 * U) α e T z ∧ touches F i z
  anchor : ∀ i : ↥I, ∃ z ∈ Icc 0 L ×ˢ Icc 0 L, Eligible t L δ (3 * U) α e T z ∧
    touches F i.val z ∧ σ i = signedTilt t L δ z

theorem Selected.mem (sel : Selected F S I σ U α e T) (i : ↥I) : i.val ∈ S :=
  ((sel.chosen _).mp i.property).1

theorem Selected.duration (sel : Selected F S I σ U α e T) (i : ↥I) :
    i.val.piece.born + 5 ≤ i.val.stop :=
  ((sel.chosen _).mp i.property).2.1

def OnLife {d : TransportDirection} (F : TransverseFlow (d.sectionVelocity
    (speed t L δ)) s) (P : ↥I → WindowProfile) :=
  ∀ i, (P i).Fits F i.val.piece.left i.val.piece.right i.val.piece.born i.val.stop

theorem select_short :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
    Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
    ∀ {s r U N T α e : ℝ}
      {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
      {Y : Batch e N} {S : Finset Life}, CoverSchedule F r U Y S →
      s ≤ -4 → L + 5 ≤ r → 6 ≤ U → 0 < e → 0 < N → 0 ≤ T → 0 < α →
      3 * U * (T * e) ≤ 1 / 2 → tiltLimit A N T α U e ≤ δ / 4 →
      3 * U * (tiltLimit A N T α U e + T * e) ≤ 1 →
    ∃ (I : Finset Life) (σ : ↥I → ℝ), Selected F S I σ U α e T ∧
      (∀ i : ↥I, ∀ z : Point, touches F i.val z → Eligible t L δ (3 * U) α e T z →
        |σ i - signedTilt t L δ z| ≤ slopeCost C N α U * e) ∧
      MeasurableSet (trims Y) ∧ volume (trims Y) ≤
        ENNReal.ofReal (75 * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) / (N * e)) ∧
      ∀ P : ↥I → WindowProfile, OnLife F P →
        ∀ z ∈ Icc 0 L ×ˢ Icc 0 L, Eligible t L δ (3 * U) α e T z → z ∉ trims Y →
          ∃ i : ↥I, touches F i.val z ∧ z.2 ∈ Ioo (P i).work.first (P i).work.last := by
  classical
  obtain ⟨C, A, pc, pa, compare⟩ := common_slope
  refine ⟨C, A, pc, pa, ?_⟩
  intro n t L δ c hl opt hp hd s r U N T α e F Y S schedule start stop big pe pn nk
    pα slow cap scale
  let H := fun i : Life => ∃ z ∈ Icc 0 L ×ˢ Icc 0 L,
    Eligible t L δ (3 * U) α e T z ∧ touches F i z
  let I := S.filter fun i => i.piece.born + 5 ≤ i.stop ∧ H i
  have choose (i : ↥I) : H i.val := (Finset.mem_filter.mp i.property).2.2
  let σ := fun i => signedTilt t L δ (choose i).choose
  have sel : Selected F S I σ U α e T := by
    refine ⟨fun i => Finset.mem_filter, ?_⟩
    intro i
    obtain ⟨board, ok, hit⟩ := (choose i).choose_spec
    exact ⟨_, board, ok, hit, rfl⟩
  obtain ⟨m, b⟩ := trim_area Y schedule.fit.continuous pn pe
  refine ⟨I, σ, sel, ?_, m, b.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left schedule.cost (by norm_num)) (by positivity))), ?_⟩
  · intro i z hz eligible
    obtain ⟨p, _, ok, hit, eq⟩ := sel.anchor i
    rw [eq]
    exact compare c hl opt hp hd schedule.fit big pe pn nk pα slow cap scale
      (schedule.data.active _ (sel.mem i)) (by linarith [sel.duration i]) hit hz ok eligible
  intro P data z board ok out
  obtain ⟨w, hw, hit, lo, hi⟩ := schedule.survive start stop board out
  let i : ↥I := ⟨w, (sel.chosen _).mpr ⟨hw, by linarith, z, board, ok, hit⟩⟩
  exact ⟨i, hit, (data i).first.2.trans_lt lo, hi.trans_le (data i).last.1⟩

theorem Selected.separate {x C a b : ℝ} {I : Finset Life} {σ : ↥I → ℝ}
    {Y : Batch (1 / x ^ 24) N} (sel : Selected F S I σ (x ^ 8) α (1 / x ^ 24) T)
    (schedule : CoverSchedule F r (x ^ 8) Y S) (start : s ≤ 0) (stop : L ≤ r)
    (hx : 110 ≤ x) (ha : 0 < α) (small : C / (α * 10 ^ 2) ≤ x)
    (keep : LongWindow t L δ x C .vertical F r a b) (i : ↥I) (u : ℝ) :
    Disjoint (Icc (F.position u i.val.piece.left) (F.position u i.val.piece.right))
      (Icc (F.position u a) (F.position u b)) := by
  obtain ⟨z, board, ok, hit, _⟩ := sel.anchor i
  exact ok.disjoint hx ha small le_rfl keep
    ⟨start.trans board.2.1, board.2.2.trans stop⟩
    ⟨by linarith [board.2.1], by linarith [board.2.2]⟩ hit.2
    (schedule.fit.width (schedule.data.active _ (sel.mem i)) hit.1).2 u

end SquarePacking.SquareCovering.Sharp
