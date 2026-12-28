module

public import SquarePacking.Covering.Sparse.Mesh
public import SquarePacking.Covering.Sparse.Crossing
public import SquarePacking.Covering.Period

/-! # Nineteen sine magnitudes at one scale

The short steps produce an interval of length u near each endpoint.
Two further lengths suffice to compare those intervals modulo one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Finset

namespace SquarePacking.Covering.Sparse

def magnitudes (u : ℝ) (D : ℕ) : Finset ℝ :=
  insert u (insert (bridge u) (insert (bridge u + u / 4)
    ((range 16).image fun i => u + u / (D : ℝ) ^ (i + 1))))

theorem magnitudes_card (u : ℝ) (D : ℕ) : (magnitudes u D).card ≤ 19 := by
  unfold magnitudes
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  exact card_image_le.trans (by simp)

theorem magnitudes_range {u s : ℝ} {D : ℕ} (hu : 0 < u) (small : u ≤ 1 / 16)
    (hd : 1 ≤ (D : ℝ)) (mem : s ∈ magnitudes u D) : 0 < s ∧ s ≤ 1 / 2 := by
  obtain ⟨pos, _, _, le⟩ := bridge_bounds hu small
  simp only [magnitudes, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at mem
  rcases mem with rfl | rfl | rfl | ⟨i, _, rfl⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · have h := div_le_self hu.le (one_le_pow₀ hd (n := i + 1))
    exact ⟨by positivity, by linarith⟩

theorem oscillation {ν : Measure ℝ} [IsFiniteMeasure ν] {u E : ℝ} {D : ℕ}
    (he : 0 ≤ E) (hu : 0 < u) (small : u ≤ 1 / 16)
    (hd : 1 ≤ (D : ℝ)) (fine : 1 / u ≤ (D : ℝ) ^ 16)
    (tests : ∀ s ∈ magnitudes u D, TiltedTest ν E s) :
    discrepancy ν ≤ 514 * ν.real univ * u ^ 2 + 64 * D * (E / u) := by
  have steps (s) (mem : s ∈ magnitudes u D) : WindowStep (primitive ν) E s := by
    obtain ⟨lo, up⟩ := magnitudes_range hu small hd mem
    exact (tests s mem).step he lo up
  have digits : ∀ i : ℕ, i < 16 → WindowStep (primitive ν) E (u + u / (D : ℝ) ^ (i+1)) := by
    intro i hi
    apply steps
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ (mem_range.mpr hi))))
  obtain ⟨T, move⟩ := mesh (primitive_phase ν) hu he hd
    (steps u (by simp [magnitudes])) 16 hu le_rfl digits
  have shift (X d : ℝ) (lo : 0 ≤ d) (hi : d ≤ u) :
      primitive ν (X + T - d) ≤ primitive ν X + 257 * ν.real univ * u ^ 2 +
        16 * D * (E / u) := by
    have err : u / (D : ℝ) ^ 16 ≤ u ^ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [div_le_iff₀ hu] at fine
      linarith only [mul_le_mul_of_nonneg_left fine hu.le]
    have a := move X d lo hi
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a, mul_le_mul_of_nonneg_left err (measureReal_nonneg (μ := ν) (s := univ))]
  refine csSup_le ⟨_, 0, 0, rfl⟩ ?_
  rintro _ ⟨X, Y, rfl⟩
  let K := 257 * ν.real univ * u ^ 2 + 16 * D * (E / u)
  have left : ∀ z ∈ Icc (X + T - u) (X + T - u + u), primitive ν z ≤ primitive ν X + K := by
    intro z hz
    have h := shift X (X + T - z) (by linarith [hz.2]) (by linarith [hz.1])
    rw [sub_sub_cancel] at h
    unfold K
    linarith only [h]
  have right : ∀ z ∈ Icc (Y - T) (Y - T + u), primitive ν Y - K ≤ primitive ν z := by
    intro z hz
    have h := shift z (z + T - Y) (by linarith [hz.1]) (by linarith [hz.2])
    rw [sub_sub_cancel] at h
    unfold K
    linarith only [h]
  have h := cross he hu small (steps _ (by simp [magnitudes]))
    (steps _ (by simp [magnitudes])) left right
  unfold K at h
  rw [mul_div_assoc] at h
  linarith only [h, mul_le_mul_of_nonneg_right hd (div_nonneg he hu.le)]

end SquarePacking.Covering.Sparse
