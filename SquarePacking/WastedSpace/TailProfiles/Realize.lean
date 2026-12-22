module

public import SquarePacking.WastedSpace.TailProfiles.Selection
public import SquarePacking.WastedSpace.TiltScales.Tails.Grid
import Mathlib.Tactic.Linarith

/-! # Packing families with prescribed limiting tail ratios -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.TailProfiles

open Tails Topology TiltScales

variable {K D : ℝ} {c : ℝ → ℝ} {g : ℝ → ℕ}

private theorem family {ι : Type*} [Preorder ι] {L : ι → ℝ}
    {Q : ∀ i, ∀ n : ℕ, Packing (Fin n) (L i) (L i) → Prop}
    (ok : ∀ᶠ i in atTop, ∃ n : ℕ, ∃ P, Q i n P) :
    ∃ (n : ι → ℕ) (P : ∀ i, Packing (Fin (n i)) (L i) (L i)), ∀ᶠ i in atTop, Q i (n i) (P i) := by
  classical
  have h (i) : ∃ (n : ℕ) (P : Packing (Fin n) (L i) (L i)),
      (∃ m T, Q i m T) → Q i n P := by
    by_cases e : ∃ m T, Q i m T
    · obtain ⟨n, P, a⟩ := e
      exact ⟨n, P, fun _ => a⟩
    · exact ⟨0, ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun h => (e h).elim⟩
  choose n P h using h
  exact ⟨n, P, ok.mono h⟩

private theorem tiny : ∀ᶠ L in atTop, threshold L (2 / 5) < Real.pi / 4 :=
  (small (by norm_num : (0 : ℝ) < 2 / 5)).eventually (gt_mem_nhds (by positivity))

/-- Every admissible profile occurs with actual limits along all real sides. -/
theorem realize (p : Profile c) (bd : Budget c K) (grow : Enough c g) :
    ∃ (n : ℝ → ℕ) (P : ∀ L, Packing (Fin (n L)) L L),
      (∀ᶠ L in atTop, (P L).waste ≤ wasteFactor K * cost L ∧ (P L).UsesAtMost (g L)) ∧
      ∀ b ∈ Domain, Tendsto (fun L => ratio (P L) b) atTop (𝓝 (c b)) := by
  obtain ⟨S, all, ready⟩ := select p bd grow
  have ok : ∀ᶠ L in atTop, ∃ (n : ℕ) (P : Packing (Fin n) L L),
      (P.waste ≤ wasteFactor K * cost L ∧ P.UsesAtMost (g L)) ∧
        Accurate P c (S L) K 0 := by
    filter_upwards [ready, tiny, eventually_gt_atTop 1] with L data sm hl
    obtain ⟨⟨A, β, z, card, lt, zero, stack, mem, fit⟩, few, le⟩ := data
    obtain ⟨n, P, hn, ha, hp⟩ := fit.toPacking
    refine ⟨n, P, ⟨?_, uses (card.trans few) ha⟩, fun b hb =>
      counts P hl sm bd p le_rfl ((Nat.cast_le.mpr card).trans le) zero stack lt mem ha
        (z := z) (by simpa only [zero_mul, sub_zero, copies] using hp) hb⟩
    rw [Packing.waste, Fintype.card_fin]
    linarith only [hn]
  obtain ⟨n, P, h⟩ := family (L := id) ok
  exact ⟨n, P, h.mono fun _ a => a.1, fun _ hb =>
    converge tendsto_id p bd all (h.mono fun _ a => a.2) hb⟩

theorem small_factor : wasteFactor (1 / 100) ≤ 3900 := by
  norm_num [wasteFactor, allowance]

/-- The small-budget case with exactly one more square than the grid. -/
theorem extra (p : Profile c) (bd : Budget c (1 / 100)) (hd : 2000 ≤ D)
    (grow : Enough c g) :
    ∃ (n : ℕ → ℕ) (P : ∀ k, Packing (Fin (n k)) (extraSide D k) (extraSide D k)),
      (∀ᶠ k in atTop, n k = k ^ 2 + 1 ∧ (P k).UsesAtMost (g (extraSide D k))) ∧
      ∀ b ∈ Domain, Tendsto (fun k => ratio (P k) b) atTop (𝓝 (c b)) := by
  obtain ⟨S, all, ready⟩ := select p bd grow
  have large := large_side hd
  have ok : ∀ᶠ k in atTop, ∃ (n : ℕ) (P : Packing (Fin n) (extraSide D k) (extraSide D k)),
      (n = k ^ 2 + 1 ∧ P.UsesAtMost (g (extraSide D k))) ∧
        Accurate P c (S (extraSide D k)) (1 / 100) (2 * D) := by
    filter_upwards [large.eventually ready, large.eventually tiny, large.eventually_gt_atTop 1,
      extra_area_strong hd] with k data sm hl area
    obtain ⟨⟨A, β, z, card, lt, zero, stack, mem, fit⟩, few, le⟩ := data
    have lp := zero_lt_one.trans hl
    have room : ↑(k ^ 2 + 1 : ℕ) ≤
        extraSide D k ^ 2 - wasteFactor (1 / 100) * cost (extraSide D k) := by
      linarith only [area.2.1, mul_le_mul_of_nonneg_right small_factor (cost_pos lp).le]
    obtain ⟨P, ha, hp⟩ := trim fit lp.le room
    refine ⟨_, P, ⟨rfl, uses (card.trans few) ha⟩, fun b hb =>
      counts P hl sm bd p (by linarith) ((Nat.cast_le.mpr card).trans le)
        zero stack lt mem ha (z := z) (fun θ =>
          (sub_le_sub_left area.2.2 _).trans (hp θ)) hb⟩
  obtain ⟨n, P, h⟩ := family (L := extraSide D) ok
  exact ⟨n, P, h.mono fun _ a => a.1, fun _ hb =>
    converge large p bd all (h.mono fun _ a => a.2) hb⟩

end SquarePacking.WastedSpace.TailProfiles
