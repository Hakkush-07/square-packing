module

public import SquarePacking.SquareCovering.Sharp.CommonSlope
public import SquarePacking.WastedSpace.SharpWaste.Spans.Survive
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A partition by covering windows and the area lost at restarts -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste Rigidity.Current

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S : Finset Life}

theorem Linked.continuous {D : System} (fit : Linked F D U N e) (x : ℝ) :
    Continuous fun u => D.wall u x := by
  rw [fit.walls]
  exact F.continuous_position.comp (continuous_id'.prodMk continuous_const)

structure CoverSchedule
    {d : TransportDirection} (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (r U : ℝ) (Y : Batch e N) (S : Finset Life) : Prop where
  fit : Linked F Y.D U N e
  start : Y.s = s
  stop : Y.D.finish = r
  data : Ledger Y S
  reserve : Reserved Y
  cost : Y.cost ≤ (diskArea 200).toReal * (n - L ^ 2 : ℝ)
  cover : ∀ z ∈ Icc (0 : ℝ) L ×ˢ Icc s r, ∃ i ∈ S, touches F i z

theorem axis_schedule :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ U e N s r : ℝ},
      Covers t (rect L L) → 0 ≤ L → 0 < δ → δ ≤ 1 / 4 →
      0 < U → 0 < e → 0 < N → C * N * e ≤ 1 / 4 → s ≤ r →
      ∀ (d : TransportDirection) (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s),
        ∃ (Y : Batch e N) (S : Finset Life), CoverSchedule F r U Y S := by
  obtain ⟨C, hc, get⟩ := covering_restart
  refine ⟨C, hc, ?_⟩
  intro n t L δ U e N s r c hl hp hd hu he hn small sr d F
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  let E := (diskArea 200).toReal * (n - L ^ 2 : ℝ)
  let a := s - r - 1
  obtain ⟨m, hm⟩ := exists_nat_gt (max (3 * U + C * E) (L - 2 * a) / U)
  have big := max_lt_iff.mp ((div_lt_iff₀ hu).mp hm)
  let b : ℝ := a + m * U
  have init : b - a = m * U := by unfold b; ring
  have wide : 3 * U + C * E ≤ b - a := by rw [init]; exact big.1.le
  have ab : a < b := by unfold a at *; linarith [big.2]
  obtain ⟨D, ps, es, wall, cost, size, threshold, finish, first, _, run, _, _⟩ :=
    get c hl hp hs hu he hn small sr m init wide d F
  have fit : Linked F D U N e := ⟨wall, cost, size, threshold⟩
  have order : s ≤ D.finish := finish.symm ▸ sr
  have trigger : D.B = N * (e * D.U) := by rw [size, threshold]
  obtain ⟨time, active, keep⟩ := reserve_widths fit.continuous first order run trigger
  let Y : Batch e N := ⟨D, s, a, b, ps, es, first, order, run, trigger, time, active⟩
  obtain ⟨S, data⟩ := enumerate_lives ab first.1 first.2.1 run
  refine ⟨Y, S, fit, rfl, finish, data, keep, ?_, ?_⟩
  · obtain ⟨iw, total⟩ := density_integral c hl 200
    change D.cost a b s D.finish ≤ _
    rw [finish, cost]
    exact (swept_total F ((continuous_density t L 200).comp d.physical.continuous)
      ((physical_preserves d).integrable_comp_of_integrable iw) (fun _ => ENNReal.toReal_nonneg)
      ab.le sr).trans_eq (((physical_preserves d).integral_comp (physical_emb d) _).trans total)
  rintro ⟨x, u⟩ ⟨hx, ht⟩
  change u ∈ Icc s r at ht
  change x ∈ Icc 0 L at hx
  have speed1 (p) : ‖d.sectionVelocity (speed t L δ) p‖ ≤ 1 :=
    (velocity_norm t L hp d p).trans (by linarith)
  have dist (y) : |F.position u y - y| ≤ u - s := by
    have h := (F.lipschitz_trajectory (L := 1) speed1 y).dist_le_mul u s
    rwa [F.initial, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1),
      NNReal.coe_one, one_mul] at h
  have hit : x ∈ Icc (F.position u a) (F.position u b) := by
    have pad : a = s - r - 1 := rfl
    exact ⟨by linarith [(abs_le.mp (dist a)).2, hx.1, ht.2],
      by linarith [(abs_le.mp (dist b)).1, hx.2, ht.2, big.2]⟩
  obtain ⟨y, hy, eq⟩ := (F.sectionEquiv u).image_Icc a b ▸
    (show x ∈ Icc (F.sectionEquiv u a) (F.sectionEquiv u b) from hit)
  obtain ⟨z, hz, labels, tm⟩ := data.cover y hy u (by rw [finish]; exact ht)
  rw [← eq]
  exact ⟨z, hz, tm, (F.sectionEquiv u).monotone labels.1, (F.sectionEquiv u).monotone labels.2⟩

theorem cover_schedule :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ U e N s r : ℝ},
      Covers t (rect L L) → 0 ≤ L → 0 < δ → δ ≤ 1 / 4 →
      0 < U → 0 < e → 0 < N → C * N * e ≤ 1 / 4 → s ≤ r →
      ∀ F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s,
        ∃ (Y : Batch e N) (S : Finset Life), CoverSchedule F r U Y S := by
  obtain ⟨C, hc, get⟩ := axis_schedule
  exact ⟨C, hc, fun c hl hp hd hu he hn small sr F =>
    get c hl hp hd hu he hn small sr .vertical F⟩

theorem CoverSchedule.survive (data : CoverSchedule F r U Y S)
    (start : s ≤ -4) (stop : L + 5 ≤ r) {x : Point} (board : x ∈ Icc 0 L ×ˢ Icc 0 L)
    (out : x ∉ trims Y) :
    ∃ z ∈ S, touches F z x ∧ x.2 ∈ Ioo (z.piece.born + 2) (z.stop - 3) := by
  obtain ⟨z, hz, tm, across⟩ := data.cover x
    ⟨board.1, by linarith [board.2.1], by linarith [board.2.2]⟩
  have active := data.data.active _ hz
  have far (ev : Event) (he : ev ∈ Y.events) (hp : z.piece ∈ ev.ends) :
      x.2 ∉ Icc (ev.time - 3) (ev.time + 2) := by
    intro near
    apply out
    refine in_trims he hp ⟨near, ?_, ?_⟩
    · linarith only [(live_width (live_between active tm)).2, Y.D.up]
    rw [data.fit.walls]
    exact across
  refine ⟨z, hz, ⟨tm, across⟩, ?_, ?_⟩
  · rcases data.data.birth _ hz with init | ⟨_, ev, he, atTime, mem⟩
    · linarith only [Y.start.2.2 _ init, data.start, start, board.2.1]
    apply lt_of_not_ge
    intro le
    apply far ev he (by simp [Event.ends, mem])
    rw [atTime]
    exact ⟨by linarith [tm.1], le⟩
  rcases data.data.death _ hz with last | ⟨ev, he, atTime, mem⟩
  · linarith only [last, data.stop, stop, board.2.2]
  apply lt_of_not_ge
  intro le
  apply far ev he (by simp only [Event.ends, List.mem_cons]; tauto)
  rw [atTime]
  exact ⟨le, by linarith [tm.2]⟩

end SquarePacking.SquareCovering.Sharp
