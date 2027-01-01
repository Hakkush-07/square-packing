module

public import SquarePacking.Deficiency.WallSequence.Board
public import SquarePacking.Deficiency.Coefficients.Limits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing wall data while preserving the packing witness -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

/-- Set the shift and cap ranges before choosing the profiles. The board
retains both the original rectangle and its extension. Only the
original needs to witness strict compression. -/
theorem choose_with {c : ℝ} (pc : 0 < c) (r : ℕ)
    (fits : ∀ {h k m n : ℕ}, Packing (Fin m) k h → Packing (Fin n) k k → Prop) :
    ∀ᶠ h : ℕ in atTop, ∀ {k m n : ℕ} (Q : Packing (Fin m) k h) (P : Packing (Fin n) k k),
      h ≤ k → Rectangle.SquareExtension Q P → fits Q P →
      P.waste ≤ c * (h : ℝ) ^ (3 / 8 : ℝ) →
        ∃ p : Board c, p.r = r ∧ p.k = k ∧ p.height = h ∧ fits p.original p.P ∧
          p.P.waste = P.waste := by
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
        (eventually_ge_atTop (22 / γ)))] with h sizes large pk windows ready cut slow wide
  intro k m n Q P le ext inside waste
  have pl : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  let E := c * (h : ℝ) ^ (3 / 8 : ℝ)
  let e := E ^ (-1 / 3 : ℝ)
  have pe : 0 < E := by unfold E; positivity
  have hx := WallEndpoints.horizon pl e
  obtain ⟨⟨F⟩, grids⟩ := windows P pl waste hx.1 hx.2.2.2.1
  obtain ⟨I, I', V, H, R, v, u, data, cost⟩ := grids F 10 α
  obtain ⟨x, cx⟩ := cut le waste u weight.narrow (R := R ∘ Sum.inr) (fun i => data (.inr i))
  obtain ⟨y, cy⟩ := cut le waste v weight.narrow (R := R ∘ Sum.inl) (fun i => data (.inl i))
  have big : 22 ≤ γ * E ^ (1 / 9 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ weight.positive).mp wide
  refine ⟨⟨r, k, n, h, m, large, le, Q, P, ext, E, rfl, pe, sizes.2.2.1, slow, waste, w, γ,
    weight, big, M, le_max_right .., B, α, pa, K, J, A, ρ, η, D, b, F, I, I', V, H, R, v, u, data,
    x, y, cx, cy, ready, ?_⟩, rfl, rfl, rfl, inside, rfl⟩
  intro j hj
  have order := decreasing hj
  exact cost (step j ^ 4) (pow_le_pow_left₀ ps.le order 4) (1 / step j ^ 2)
    ⟨by positivity, one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ps.le order 2)⟩

/-- The additional containment used to request ordered tests on both axes. -/
def SquareCompressed {k n : ℕ} (P : Packing (Fin n) k k) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < k ∧ ∀ i, (P.tile i).closedTile ⊆ rect a a

/-- A packing attaining the strict square count gives a board for the
four-wall argument. On the enlarged board its waste is exactly D(k). -/
theorem choose {c : ℝ} (pc : 0 < c) (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, Coefficients.normalized k ≤ c →
      ∃ p : Board c, p.r = r ∧ p.k = k ∧ (p.height = p.k ∧ SquareCompressed p.P) ∧
        p.P.waste = packingDeficiency k := by
  filter_upwards [choose_with pc r (fun {_ _ _ _} _ P => SquareCompressed P),
    eventually_gt_atTop 0] with k make hk
  intro low
  obtain ⟨a, lo, hi⟩ := exists_between (minimumSide_strictPackingNumber hk)
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_le_iff.mp lo.le
  let Q := P.enlarge hi.le hi.le
  have inside : SquareCompressed Q :=
    ⟨a, (minimumSide_attained _).1.trans_lt lo, hi, P.contained⟩
  have eq : Q.waste = packingDeficiency k := by
    rw [packingDeficiency_real, Packing.waste, Fintype.card_fin, sq]
  have bound := (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ (3 / 8 : ℝ))).mp low
  obtain ⟨p, hr, hk', ht, fits, waste⟩ := make Q Q le_rfl
    ⟨rfl, fun i => ⟨i, rfl⟩, fun i => .inl ⟨i, rfl⟩⟩ inside (eq.le.trans bound)
  exact ⟨p, hr, hk', ⟨ht.trans hk'.symm, fits⟩, waste.trans eq⟩

end SquarePacking.Deficiency.WallSequence
