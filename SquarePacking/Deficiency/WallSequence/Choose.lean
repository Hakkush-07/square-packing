module

public import SquarePacking.Deficiency.WallSequence.Board
public import SquarePacking.Deficiency.Coefficients.Limits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing all the wall data on one strict compression -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

/-- The waste on the enlarged board is the exact deficiency, even if
the amount of compression is arbitrarily small. -/
private theorem strict {k : ℕ} (hk : 0 < k) :
    ∃ P : Packing (Fin (strictPackingNumber k)) k k,
      P.waste = packingDeficiency k ∧
      ∃ a : ℝ, 0 < a ∧ a < k ∧ ∀ i, (P.tile i).closedTile ⊆ rect a a := by
  obtain ⟨a, lo, hi⟩ := exists_between (minimumSide_strictPackingNumber hk)
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_le_iff.mp lo.le
  refine ⟨P.enlarge hi.le hi.le, ?_, a, (minimumSide_attained _).1.trans_lt lo, hi, P.contained⟩
  rw [packingDeficiency_real, Packing.waste, Fintype.card_fin, sq]

/-- Set the shift and cap ranges before picking the W13 profiles. The
smallest shift is the last one and the largest cap is the last one. -/
theorem choose {c : ℝ} (pc : 0 < c) (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, Coefficients.normalized k ≤ c →
      ∃ p : Board c, p.r = r ∧ p.k = k := by
  have ps := step_pos r
  obtain ⟨w, γ, B, M₀, weight, _, _, start⟩ := at_scale ps
    (by positivity : 0 < 1 / step r ^ 2) ps (pow_pos ps 4)
  let M := max M₀ (1 / step r)
  obtain ⟨K, J, A, ρ, η, D, b, windows⟩ := start M (le_max_left ..)
  obtain ⟨α, pa, test⟩ := prices r weight K D
  have grow := growth pc
  filter_upwards [grow.eventually (WallEndpoints.label_scales zero_lt_one 1 1),
    eventually_ge_atTop r, eventually_gt_atTop 0, grow.eventually windows,
    grow.eventually test, cuts pc pa ps K D, grow.eventually
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).eventually
        (eventually_ge_atTop (1 / step r))), grow.eventually
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)).eventually
        (eventually_ge_atTop (22 / γ)))] with k sizes large pk windows ready cut slow wide
  intro low
  have pl : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  let E := c * (k : ℝ) ^ (3 / 8 : ℝ)
  let e := E ^ (-1 / 3 : ℝ)
  have pe : 0 < E := by unfold E; positivity
  obtain ⟨P, exactWaste, inside⟩ := strict pk
  have waste : P.waste ≤ E := by
    rw [exactWaste]
    exact (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ (3 / 8 : ℝ))).mp low
  have hx := WallEndpoints.horizon pl e
  obtain ⟨⟨F⟩, grids⟩ := windows P pl waste hx.1 hx.2.2.2.1
  obtain ⟨I, I', V, H, R, v, u, data, cost⟩ := grids F 10 α
  obtain ⟨x, cx⟩ := cut waste u weight.narrow (R := R ∘ Sum.inr) (fun i => data (.inr i))
  obtain ⟨y, cy⟩ := cut waste v weight.narrow (R := R ∘ Sum.inl) (fun i => data (.inl i))
  have big : 22 ≤ γ * E ^ (1 / 9 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ weight.positive).mp wide
  refine ⟨⟨r, k, _, large, P, inside, E, rfl, pe, sizes.2.2.1, slow, waste, w, γ, weight, big, M,
    le_max_right .., B, α, pa, K, J, A, ρ, η, D, b, F, I, I', V, H, R, v, u, data,
    x, y, cx, cy, ready, ?_⟩, rfl, rfl⟩
  intro j hj
  have order := decreasing hj
  exact cost (step j ^ 4) (pow_le_pow_left₀ ps.le order 4) (1 / step j ^ 2)
    ⟨by positivity, one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ps.le order 2)⟩

end SquarePacking.Deficiency.WallSequence
