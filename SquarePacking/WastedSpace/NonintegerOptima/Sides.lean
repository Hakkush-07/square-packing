module

public import SquarePacking.WastedSpace.CompressionAngles.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Attainment with a fixed orientation budget -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.NonintegerOptima

open CompressionAngles
open scoped Topology

/-- Finitely many distinct limiting angles are already distinct at some
finite stage. Collisions in the limit may reduce the orientation count. -/
theorem closed_sides (b n : ℕ) : IsClosed (sides b n) := by
  classical
  apply IsSeqClosed.isClosed
  intro x L hx hs
  choose P ang using fun j => (hx j).2
  obtain ⟨Q, φ, _, lim⟩ := Packing.subseq_limit P hs
  let u (j : ℕ) (i : Fin n) := orientation ((P (φ j)).tile i).angle
  let v (i : Fin n) := orientation (Q.tile i).angle
  have conv (i) : Tendsto (fun j => u j i) atTop (𝓝 (v i)) := by
    simp only [u, v, orientation_eq_four_nsmul]
    have h : Tendsto (fun j => (((P (φ j)).tile i).angle : Real.Angle)) atTop
        (𝓝 ((Q.tile i).angle : Real.Angle)) :=
      (continuous_snd.tendsto (Q.tile i).parameters).comp (lim i)
    simpa only [show 4 = 2 + 2 from rfl, add_smul, two_smul] using (h.add h).add (h.add h)
  have same : ∀ᶠ j in atTop, ∀ i l, u j i = u j l → v i = v l := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    by_cases h : v i = v l
    · exact Eventually.of_forall fun _ _ => h
    have pos := dist_pos.mpr h
    filter_upwards [((conv i).dist (conv l)).eventually (lt_mem_nhds pos)] with j ne
    exact fun e => (dist_pos.mp ne e).elim
  obtain ⟨j, eq⟩ := same.exists
  let f (θ : Real.Angle) := if h : ∃ i, u j i = θ then v h.choose else 0
  obtain ⟨S, size, cover⟩ := ang (φ j)
  refine ⟨ge_of_tendsto' hs (fun j => (hx j).1), Q, S.image f,
    Finset.card_image_le.trans size, fun i => ?_⟩
  have hit : ∃ l, u j l = u j i := ⟨i, rfl⟩
  refine Finset.mem_image.mpr ⟨u j i, cover i, ?_⟩
  unfold f
  rw [dite_eq_left hit]
  exact eq _ i hit.choose_spec

theorem grid {b k n : ℕ} (hb : 1 ≤ b) (h : n ≤ k ^ 2) : (k : ℝ) ∈ sides b n :=
  ⟨Nat.cast_nonneg _, packing_of_le_orientationPackingNumber
    (h.trans (grid_le_orientationPackingNumber hb le_rfl))⟩

theorem side_attained {b : ℕ} (hb : 1 ≤ b) (n : ℕ) : side b n ∈ sides b n := by
  have many : n ≤ n ^ 2 := by simpa [sq] using Nat.le_mul_self n
  exact (closed_sides b n).csInf_mem ⟨_, grid hb many⟩ ⟨0, fun _ h => h.1⟩

theorem side_le {b n : ℕ} {L : ℝ} (fit : L ∈ sides b n) : side b n ≤ L :=
  csInf_le (show BddBelow (sides b n) from ⟨0, fun _ h => h.1⟩) fit

theorem minimum_le {b : ℕ} (hb : 1 ≤ b) (n : ℕ) : minimumSide n ≤ side b n := by
  obtain ⟨hl, P, _⟩ := side_attained hb n
  exact minimumSide_le_iff.mpr ⟨hl, ⟨P⟩⟩

theorem minimum_area (n : ℕ) : (n : ℝ) ≤ minimumSide n ^ 2 := by
  obtain ⟨hl, ⟨P⟩⟩ := minimumSide_attained n
  simpa only [sq, Fintype.card_fin] using P.card_le_area hl hl

theorem large_side (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ minimumSide n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (M ^ 2)] with n hn
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (minimumSide_attained n).1
    (hn.trans (minimum_area n))

end SquarePacking.WastedSpace.NonintegerOptima
