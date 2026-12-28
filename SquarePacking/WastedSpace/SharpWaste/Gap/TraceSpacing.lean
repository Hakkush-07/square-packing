module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceOverlap
public import SquarePacking.WastedSpace.SharpWaste.Gap.CoarseChain
public import SquarePacking.WastedSpace.SharpWaste.Gap.GridPaths
public import SquarePacking.WastedSpace.SharpWaste.Gap.GapExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trace rectangles at actual block boundaries -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

open TraceGrid

/-- Two distinct block boundaries have labels at least one full block
apart in the original grid, even with compressed gaps. -/
theorem boundary_distance {i j : ℕ} (hi : i ≤ Msh.nodes.m) (hj : j ≤ Msh.nodes.m)
    (left : g ∣ Msh.nodes.node i) (right : g ∣ Msh.nodes.node j) (ne : i ≠ j) :
    g * |stride * v| ≤ |Msh.heights i - Msh.heights j| := by
  have lower {i j : ℕ} (ai : i ≤ Msh.nodes.m) (aj : j ≤ Msh.nodes.m)
      (li : g ∣ Msh.nodes.node i) (lj : g ∣ Msh.nodes.node j) (lt : i < j) :
      (g : ℝ) ≤ |(Msh.nodes.node j : ℝ) - Msh.nodes.node i| := by
    have gap := Msh.nodes.strict ai aj lt
    have val := Nat.le_of_dvd (Nat.sub_pos_of_lt gap) (Nat.dvd_sub lj li)
    have lift : (g : ℝ) ≤ ↑(Msh.nodes.node j - Msh.nodes.node i) := by exact_mod_cast val
    rw [Nat.cast_sub gap.le] at lift
    exact lift.trans (le_abs_self _)
  unfold heights NodeChain.heights
  rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul (_ - _) (stride * v)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases lt_or_gt_of_ne ne with h|h
  · rw [abs_sub_comm]
    exact lower hi hj left right h
  exact lower hj hi right left h

variable {β radius err W pad width : ℝ} {k' : ℕ} {U : Set ℝ}

/-- The same spacing estimate works on a terminal portion of a block. -/
theorem tick_spacing (ready : Ready P δ x p a S η τ radius err W pad d k')
    (pair : TransversePair (f true).flow (f false).flow)
    (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (px : 0 < x)
    {h' : ℕ} (ph : 0 < h') (near : h' * |stride * v| ≤ radius * x ^ 12)
    {i j : ℕ} (far : h' * |stride * v| ≤ |Msh.heights i - Msh.heights j|)
    {z : ℝ} (hz : z ∈ Icc 0 L) :
    h' * |stride * v| / 4 ≤
      |(f false).flow.position z (Msh.labelsAt i) -
        (f false).flow.position z (Msh.labelsAt j)| := by
  have scale := ready.size
  rw [← step] at scale
  have pd : 0 < |stride * v| := by linarith [scale.distance]
  have one : (1 : ℝ) ≤ h' := by exact_mod_cast ph
  apply CoverGrid.spaced pair (test _ (Msh.retained j).1) (board hz)
    (by positivity) near _ far
  linarith only [mul_le_mul_of_nonneg_left scale.cost (Nat.cast_nonneg h'),
    mul_le_mul_of_nonneg_right one
      (by positivity : 0 ≤ 2 * x ^ 11 + 2 * (1 / x ^ 2) ^ 2 * (2 * x ^ 11))]

/-- Two different block boundaries are at least one block apart. -/
theorem block_spacing (ready : Ready P δ x p a S η τ radius err W pad d k')
    (pair : TransversePair (f true).flow (f false).flow)
    (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (px : 0 < x) (pg : 0 < g)
    (near : g * |stride * v| ≤ radius * x ^ 12)
    {i j : ℕ} (hi : i ∈ insert Msh.nodes.m (Msh.nodes.wholeStarts ∪ Msh.gaps))
    (hj : j ∈ insert Msh.nodes.m (Msh.nodes.wholeStarts ∪ Msh.gaps)) (ne : i ≠ j)
    {z : ℝ} (hz : z ∈ Icc 0 L) :
    g * |stride * v| / 4 ≤
      |(f false).flow.position z (Msh.labelsAt i) -
        (f false).flow.position z (Msh.labelsAt j)| := by
  obtain ⟨li,di⟩ := Msh.nodes.boundary.mp hi
  obtain ⟨lj,dj⟩ := Msh.nodes.boundary.mp hj
  exact Msh.tick_spacing ready pair board test step px pg near
    (Msh.boundary_distance li lj di dj ne) hz

def traceHeight (u : ℝ) (k : ℕ × ℕ) :=
  (f false).flow.position (center u k.2) (Msh.labelsAt k.1)

/-- The test margins put the whole column on the board horizontally.
At an interior boundary the first and last sampled heights give room
vertically, in either ordering of the leaves. -/
theorem trace_geometry {D' shift : ℝ} {I : Finset ℕ} {T : ℕ → Set ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (px : 0 < x) (pg : 0 < g)
    (near : g * |stride * v| ≤ radius * x ^ 12)
    (pos : 0 < D') (small : 196 * |β| ≤ 1) (narrow : 16 * D' < g * |stride * v| / 4)
    (dir : |shift| ≤ D')
    (rows : I ⊆ Msh.nodes.wholeStarts ∪ Msh.gaps) (initial : 0 ∉ I)
    (room : ∀ i ∈ I, ∀ z ∈ T i, Icc (z - 64 * D') (z + 128 * D') ⊆ Icc 0 L) :
    let J := selected L D' I T
    let Y := Msh.traceHeight D'
    (∀ k ∈ J, ∀ l ∈ J, k.2 = l.2 → k.1 ≠ l.1 → 14 * D' < |Y k - Y l|) ∧
    ∀ k ∈ J, tube D' shift β k.2 (Y k) ⊆ rect L L := by
  intro J Y
  have pair := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have span (k) (hk : k ∈ J) (z) (close : |z - TraceGrid.center D' k.2| ≤ 49 * D') :
      z ∈ Icc 0 L := by
    obtain ⟨x,tested,inCell⟩ := witness hk
    apply room _ (row hk) x tested
    unfold TraceGrid.center at close
    exact ⟨by linarith [(abs_le.mp close).1,inCell.2],
      by linarith [(abs_le.mp close).2,inCell.1]⟩
  have mid (k) (hk : k ∈ J) := span k hk (TraceGrid.center D' k.2)
    (by rw [sub_self,abs_zero]; positivity)
  let starts := Msh.nodes.wholeStarts ∪ Msh.gaps
  have chosen (k) (hk : k ∈ J) : k.1 ∈ starts := rows (row hk)
  have bound (k) (hk : k ∈ J) (j) (hj : j ∈ insert Msh.nodes.m starts) (ne : k.1 ≠ j) :=
    narrow.trans_le (Msh.block_spacing ready pair board test step px pg near
      (Finset.mem_insert_of_mem (chosen k hk)) hj ne (mid k hk))
  constructor
  · intro k hk j hj eq ne
    have h := bound k hk j.1 (Finset.mem_insert_of_mem (chosen j hj)) ne
    unfold Y traceHeight
    rw [← eq]
    exact lt_trans (by linarith : 14 * D' < 16 * D') h
  intro k hk z hz
  have extent := tube_extent dir small hz
  refine ⟨span k hk _ extent.1,?_⟩
  let a := TraceGrid.center D' k.2
  let f' := fun i => (f false).flow.position a (Msh.labelsAt i)
  have every (i) : f' i ∈ Icc 0 L := (Msh.retained i).2.1 a (mid k hk)
  have first : 0 ∈ insert Msh.nodes.m starts := by
    rw [← Msh.nodes.coarse_first]
    exact Msh.nodes.coarse.mem 0
  have notFirst : k.1 ≠ 0 := fun h => initial (h ▸ row hk)
  have last : k.1 < Msh.nodes.m := by
    rcases Finset.mem_union.mp (chosen k hk) with h|h
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
  have lo : 16 * D' < |f' k.1 - f' 0| := bound k hk 0 first notFirst
  have hi : 16 * D' < |f' k.1 - f' Msh.nodes.m| :=
    bound k hk _ (Finset.mem_insert_self ..) last.ne
  have close : |z.2 - f' k.1| ≤ 7 * D' := extent.2
  have mono := (f false).flow.strictMono_position a
  rcases Msh.ordered with up|down
  · have inc : Monotone f' := mono.monotone.comp up
    rw [abs_of_nonneg (sub_nonneg.mpr (inc (Nat.zero_le _)))] at lo
    rw [abs_of_nonpos (sub_nonpos.mpr (inc last.le))] at hi
    exact ⟨by linarith [(every 0).1,(abs_le.mp close).1],
      by linarith [(every Msh.nodes.m).2,(abs_le.mp close).2]⟩
  have dec : Antitone f' := mono.monotone.comp_antitone down
  rw [abs_of_nonpos (sub_nonpos.mpr (dec (Nat.zero_le _)))] at lo
  rw [abs_of_nonneg (sub_nonneg.mpr (dec last.le))] at hi
  exact ⟨by linarith [(every Msh.nodes.m).1,(abs_le.mp close).1],
    by linarith [(every 0).2,(abs_le.mp close).2]⟩

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
