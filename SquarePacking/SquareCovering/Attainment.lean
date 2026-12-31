module

public import SquarePacking.SquareCovering.Enlargement
import SquarePacking.Geometry.PackingLimits
import Mathlib.Tactic.Linarith

/-! # The supremal covered side is attained

A tile that misses the target can be moved to the origin without changing
its orientation. This bounds all centers even when overhang is allowed.
For a point on the limiting boundary we use approximating points on the
smaller boards, so the limiting family covers the entire closed square.
-/

@[expose] public section
noncomputable section

open Set Filter Function
open scoped Topology

namespace SquarePacking.SquareCovering

variable {b : ℕ∞} {n : ℕ} {L : ℝ}

private theorem bounded_centers (hL : 0 ≤ L) (h : CanCover b n L) :
    ∃ f : Fin n → UnitSquare, Covers f (rect L L) ∧ UsesAtMost f b ∧
      ∀ i, (f i).center ∈ disk 0 (2 * √(n : ℝ) + 1 + 1) := by
  classical
  have le := Real.le_sqrt_of_sq_le (h.area hL)
  obtain ⟨t, c, a⟩ := h
  let D := disk 0 (2 * √(n : ℝ) + 1 + 1)
  let f (i : Fin n) : UnitSquare :=
    ⟨if (t i).center ∈ D then (t i).center else 0, (t i).angle⟩
  refine ⟨f, ?_, a, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := c p hp
    have near : (t i).center ∈ D := by
      apply mem_disk_comm.mpr
      apply (t i).disk_subset_center_disk hi
      apply mem_disk_comm.mpr
      change dist (Complex.measurableEquivRealProd.symm p) 0 < _
      rw [dist_zero_right]
      apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
      change |p.1| + |p.2| < _
      rw [abs_of_nonneg hp.1.1, abs_of_nonneg hp.2.1]
      linarith [hp.1.2, hp.2.2]
    exact ⟨i, by simpa only [f, ite_eq_left near] using hi⟩
  · intro i
    simp only [f]
    split
    · assumption
    · exact Metric.mem_ball_self (by positivity)

/-- On a finite family, distinct limiting orientations are already distinct
at some common finite stage. Thus taking the limit cannot increase the count. -/
private theorem angles_limit {f : ℕ → Fin n → UnitSquare} {g : Fin n → UnitSquare}
    (lim : ∀ i, Tendsto (fun j => (f j i).parameters) atTop (𝓝 (g i).parameters))
    (angles : ∀ j, UsesAtMost (f j) b) : UsesAtMost g b := by
  let u (j : ℕ) (i : Fin n) := orientation (f j i).angle
  let v (i : Fin n) := orientation (g i).angle
  have conv (i) : Tendsto (fun j => u j i) atTop (𝓝 (v i)) := by
    simp only [u, v, orientation_eq_four_nsmul]
    exact (lim i).snd_nhds.nsmul 4
  have same : ∀ᶠ j in atTop, ∀ i l, u j i = u j l → v i = v l := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    by_cases h : v i = v l
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [((conv i).dist (conv l)).eventually (lt_mem_nhds (dist_pos.mpr h))]
      with j ne
    exact fun e => (dist_pos.mp ne e).elim
  obtain ⟨j, hj⟩ := same.exists
  have factor : FactorsThrough v (u j) := fun i l => hj i l
  have eq := congrArg range (factor.extend_comp id)
  rw [range_comp] at eq
  change (range v).encard ≤ b
  rw [← eq]
  exact (encard_image_le ..).trans (angles j)

/-- For every positive tile count there is a largest coverable square. -/
theorem side_attained (hb : 1 ≤ b) (hn : 0 < n) : CanCover b n (side b n) := by
  obtain ⟨x, _, lim, hx⟩ :=
    exists_seq_tendsto_sSup (insert_nonempty ..) ⟨_, sides_bound b n⟩
  have feasible (j : ℕ) : 0 ≤ x j ∧ CanCover b n (x j) := by
    rcases mem_insert_iff.mp (hx j) with zero | ⟨pos, c⟩
    · rw [zero]
      exact ⟨le_rfl, (number_le_iff hb le_rfl).mp (by rw [number_zero hb]; exact hn)⟩
    · exact ⟨pos.le, c⟩
  choose f cover angles bound using fun j => bounded_centers (feasible j).1 (feasible j).2
  obtain ⟨g, φ, inc, conv⟩ := exists_subseq_tile_parameters f _ _ bound
  refine ⟨g, ?_, angles_limit (f := f ∘ φ) conv (fun j => angles (φ j))⟩
  intro p hp
  let y (j : ℕ) := x (φ j)
  have hy : Tendsto y atTop (𝓝 (side b n)) := lim.comp inc.tendsto_atTop
  let z (j : ℕ) : Point := (min p.1 (y j), min p.2 (y j))
  have hz : Tendsto z atTop (𝓝 p) := by
    simpa only [min_eq_left hp.1.2, min_eq_left hp.2.2, Prod.mk.eta] using
      ((tendsto_const_nhds (x := p.1)).min hy).prodMk_nhds
        ((tendsto_const_nhds (x := p.2)).min hy)
  by_contra! miss
  have outside : ∀ᶠ j in atTop, ∀ i, z j ∉ (f (φ j) i).closedTile :=
    eventually_all.mpr fun i => UnitSquare.eventually_outside_closedTile (conv i) hz (miss i)
  obtain ⟨j, hj⟩ := outside.exists
  have pos : 0 ≤ y j := (feasible (φ j)).1
  obtain ⟨i, hi⟩ := cover (φ j) (z j)
    ⟨⟨le_min hp.1.1 pos, min_le_right ..⟩, le_min hp.2.1 pos, min_le_right ..⟩
  exact hj i hi

/-- Exact inversion, including the endpoint at the optimum. -/
theorem number_le_iff_le_side (hb : 1 ≤ b) (hL : 0 < L) :
    number b L ≤ n ↔ L ≤ side b n := by
  rw [number_le_iff hb hL.le]
  refine ⟨CanCover.le_side, fun le => ?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun eq => by
    rw [eq, side_zero] at le
    exact hL.not_ge le
  exact (side_attained hb hn).shrink le

end SquarePacking.SquareCovering
