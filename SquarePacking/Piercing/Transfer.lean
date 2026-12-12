module

public import SquarePacking.Piercing.Numbers
public import SquarePacking.Piercing.Product

/-! # Piercing numbers under dilation and products -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open HypercubePacking Filter Topology

variable {d e n : ℕ} {x L : ℝ}

/-- Pulling marks back from a larger box turns closed hits into interior hits. -/
theorem interiorNumber_le_closedNumber (d : ℕ) (hx : 0 ≤ x) (hlt : x < L) :
    interiorNumber d x ≤ closedNumber d L := by
  classical
  obtain ⟨S, h, hc⟩ := closedNumber_attained d L
  obtain ⟨s, hs, hy⟩ := exists_center_scale hx hlt
  have cover : IsInteriorUnavoidable x (S.image fun p => s⁻¹ • p) := by
    intro q hq
    obtain ⟨p, hp, hit⟩ := h (q.scaleCenter s)
      ((q.scaleCenter_contained hs hq).trans (Set.Icc_subset_Icc le_rfl (fun _ => hy.le)))
    exact ⟨_, Finset.mem_image_of_mem _ hp, q.pull_scaleCenter hs hit⟩
  exact cover.bound.trans (Finset.card_image_le.trans_eq hc)

/-- Both conventions have the same constant value just to the right of a side.
At the endpoint itself it is the interior number that has this value. -/
theorem right_plateau (d : ℕ) (hL : 0 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Set.Ioc L (L + ε),
      closedNumber d x = interiorNumber d L ∧ interiorNumber d x = interiorNumber d L := by
  obtain ⟨S, h, hc⟩ := interiorNumber_attained d L
  obtain ⟨ε, he, hn⟩ := interior_cover_thickens S h
  refine ⟨ε, he, ?_⟩
  intro x hx
  have hi := (interiorNumber_mono d hx.2).trans
    ((IsInteriorUnavoidable.bound hn).trans_eq hc)
  exact ⟨le_antisymm ((closedNumber_le_interiorNumber d x).trans hi)
    (interiorNumber_le_closedNumber d hL hx.1),
    le_antisymm hi (interiorNumber_mono d hx.1.le)⟩

theorem tendsto_closedNumber_right (d : ℕ) (hL : 0 ≤ L) :
    Tendsto (closedNumber d) (𝓝[>] L) (𝓝 (interiorNumber d L)) := by
  obtain ⟨ε, he, h⟩ := right_plateau d hL
  apply tendsto_const_nhds.congr'
  exact mem_nhdsGT_iff_exists_Ioc_subset.mpr
    ⟨L + ε, lt_add_of_pos_right _ he, fun x hx => (h x hx).1.symm⟩

/-- Transfer by projecting the marks in disjoint product slabs. -/
theorem mul_closedNumber_le [NeZero d] (h : minimumSide d n < L) (e : ℕ) :
    n * closedNumber e L ≤ closedNumber (d + e) L := by
  obtain ⟨_, ⟨hx, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp h
  obtain ⟨S, hit, hc⟩ := closedNumber_attained (d + e) L
  exact (product_lower_closed P hx hlt (fun _ hT => IsUnavoidable.bound hT) S hit).trans_eq hc

/-- Product slabs may touch for the interior convention. -/
theorem mul_interiorNumber_le (P : Packing d (Fin n) L) (e : ℕ) :
    n * interiorNumber e L ≤ interiorNumber (d + e) L := by
  obtain ⟨S, hit, hc⟩ := interiorNumber_attained (d + e) L
  exact (product_lower_open P (fun _ hT => IsInteriorUnavoidable.bound hT) S hit).trans_eq hc

/-- Fewer than n marks at side L rule out a packing of n cubes at any
smaller side. The infimum need not be attained for this implication. -/
theorem le_minimumSide_of_closedNumber_lt [NeZero d] (h : closedNumber d L < n) :
    L ≤ minimumSide d n := by
  by_contra! lt
  obtain ⟨_, ⟨hx, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp lt
  exact h.not_ge (by simpa using packing_le_closedNumber P hx hlt)

end SquarePacking.Piercing
