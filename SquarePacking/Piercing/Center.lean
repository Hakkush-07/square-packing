module

public import SquarePacking.Piercing.Numbers
public import SquarePacking.HypercubePacking.CommonBall
public import SquarePacking.HypercubePacking.Seven

/-! # Piercing by the container centre -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open HypercubePacking

/-- Through side 38/25 the centre hits even the interiors, in every dimension. -/
theorem common_center (d : ℕ) {L : ℝ} (hl : 1 ≤ L) (hu : L ≤ 38 / 25) :
    closedNumber d L = 1 ∧ interiorNumber d L = 1 := by
  classical
  have h : IsInteriorUnavoidable L ({fun _ => L / 2} : Finset (HypercubePacking.Point d)) :=
    fun q hq => ⟨_, Finset.mem_singleton_self _, q.container_center_mem_openTile hq hu⟩
  have hi : interiorNumber d L ≤ 1 := by simpa using h.bound
  have hc := closedNumber_le_interiorNumber d L
  have ho := one_le_closedNumber d hl
  exact ⟨le_antisymm (hc.trans hi) ho, le_antisymm hi (ho.trans hc)⟩

/-- At side two one mark still suffices for closed hits through dimension seven,
subject to the two finite covers in the two-cube result. -/
theorem closedNumber_two_of_dimension_le_seven
    (allocation : Seven.AllocationCover) (simplex : Seven.SimplexCover)
    {d : ℕ} (hd : d ≤ 7) : closedNumber d 2 = 1 := by
  classical
  have h : IsUnavoidable 2 ({fun _ => 1} : Finset (HypercubePacking.Point d)) :=
    fun q hq => ⟨_, Finset.mem_singleton_self _,
      q.center_mem_of_dimension_le_seven allocation simplex hd hq⟩
  exact le_antisymm (by simpa using h.bound) (one_le_closedNumber d (by norm_num))

end SquarePacking.Piercing
