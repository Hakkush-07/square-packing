module

public import SquarePacking.Deficiency.WallSequence.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stabilizing both orders and all the strip labels -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Sampling
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

theorem Limits.subseq (f : Limits p i l b h) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Limits (p ∘ k) i l b h :=
  ⟨f.grows.comp hk, f.low.comp hk, f.mid.comp hk, fun j => (f.high j).comp hk,
    fun j => hk.eventually (f.bound j), f.finiteLow, f.finiteMid, f.finiteHigh⟩

structure Stable (p : ℕ → Board c) (i : Fin 4) (A T K : ℝ) (t : ℕ)
    (u v : Fin m → Option (Fin n)) where
  α : ℕ → ℝ
  positive : ∀ k, 0 < α k
  shrink : Tendsto α atTop (𝓝 0)
  sample : ∀ k, Sample (p k) i A T K (α k) m
  labels : ∀ k, Indexed (sample k) t u v

def Stable.subseq (s : Stable p i A T K t u v) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Stable (p ∘ k) i A T K t u v :=
  ⟨s.α ∘ k, fun j => s.positive (k j), s.shrink.comp hk, fun j => s.sample (k j),
    fun j => s.labels (k j)⟩

private theorem fixed {α : ℕ → ℝ} {N : ℕ}
    (s : ∀ k, Sample (p k) i A T K (α k) m) (bound : ∀ k, (s k).G.card ≤ N) :
    ∃ t n : ℕ, ∃ u v : Fin m → Option (Fin n), ∃ k : ℕ → ℕ,
      Tendsto k atTop atTop ∧ ∀ j, Nonempty (Indexed (s (k j)) t u v) := by
  have often : ∃ᶠ k in atTop, ∃ t ∈ Finset.range (N + 1), ∃ n ∈ Finset.range (m + m + 1),
      ∃ u v : Fin m → Option (Fin n), Nonempty (Indexed (s k) t u v) := by
    refine (Eventually.of_forall fun k => ?_).frequently
    exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (bound k)),
      _, Finset.mem_range.mpr (Nat.lt_succ_of_le (points_card m (s k).u (s k).v)),
      index (s k) rfl rfl⟩
  obtain ⟨t, _, freq⟩ := (frequently_exists_finset _).mp often
  obtain ⟨n, _, freq⟩ := (frequently_exists_finset _).mp freq
  obtain ⟨u, freq⟩ := frequently_exists.mp freq
  obtain ⟨v, freq⟩ := frequently_exists.mp freq
  exact ⟨t, n, u, v, exists_seq_forall_of_frequently freq⟩

/-- Fix the mesh, send the endpoint tolerance to zero and choose a
subsequence with one pair of lists. The labels for positions and cells
remain finite even when a side or the entire sample is empty. -/
theorem Limits.stable (f : Limits p i l b h) (pc : 0 < c)
    (tests : HasPassages p (direction i)) {ξ : ℝ} (pa : 0 < A) (px : 0 < ξ) (m : ℕ) :
    ∃ K > (0 : ℝ), ∃ t n : ℕ, ∃ u v : Fin m → Option (Fin n), ∃ k : ℕ → ℕ,
      Tendsto k atTop atTop ∧
      Nonempty (Stable (p ∘ k) i A
        ((l.toReal * b.toReal / 2 + ξ) / c ^ (-(8 / 3 : ℝ))) K t u v) := by
  obtain ⟨N, K, _, pk, built⟩ := f.samples pc tests pa px
  let α := fun j : ℕ => step (j + 1)
  let T := (l.toReal * b.toReal / 2 + ξ) / c ^ (-(8 / 3 : ℝ))
  have pos (j) : 0 < α j := step_pos _
  have small (j) : α j ≤ 1 / 4 := by
    exact (decreasing (show 1 ≤ j + 1 by omega)).trans (by norm_num [step])
  have pick (j : ℕ) : ∃ k ≥ j, ∃ s : Sample (p k) i A T K (α j) m, s.G.card ≤ ⌈N⌉₊ := by
    obtain ⟨k, ge, ok⟩ := ((eventually_ge_atTop j).and (built (pos j) (small j))).exists
    obtain ⟨s, hs⟩ := ok m
    exact ⟨k, ge, s, Nat.cast_le.mp (hs.trans (Nat.le_ceil N))⟩
  choose k ge s card using pick
  obtain ⟨t, n, u, v, j, grow, lab⟩ := fixed (p := p ∘ k) (α := α) s card
  have later := (tendsto_atTop_mono ge tendsto_id).comp grow
  have lim : Tendsto α atTop (𝓝 0) :=
    step_limit.comp (tendsto_atTop_mono (fun j : ℕ => Nat.le_succ j) tendsto_id)
  exact ⟨K, pk, t, n, u, v, k ∘ j, later, ⟨⟨α ∘ j, fun a => pos (j a), lim.comp grow,
    fun a => s (j a), fun a => (lab a).some⟩⟩⟩

end SquarePacking.Deficiency.WallSequence
