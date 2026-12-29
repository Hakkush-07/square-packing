module

public import SquarePacking.Deficiency.PhysicalWindows.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The simultaneous area bound for a packing

The tolerances precede the packing. The same profiles pay for every
pair of band levels and every allowed length and cap separately.
The short parameter b is the integrated scale, usually U times the
angle scale. The long selection parameters are free for use in the
subsequent coverage and sampling arguments. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

/-- W13 in uniform epsilon form. W is the full width of a long cell,
U the width of a translated test and E the given upper bound on waste.
The output includes the coverage test on both axes. -/
theorem w13 {ε k ξ : ℝ} (pe : 0 < ε) (pk : 0 < k) (px : 0 < ξ) :
    ∃ (w : ℝ → ℝ) (γ B M₀ : ℝ), Weight w γ ε ∧ 0 < B ∧ 0 < M₀ ∧
    ∀ M ≥ M₀, ∃ K J A ρ η D h a T₀ : ℝ, 0 < a ∧ 0 < T₀ ∧
    ∀ {n : ℕ} {L δ l r U W b β E : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < E → P.waste ≤ E → l ≤ -1 → l + 5 ≤ r → 0 < δ → δ ≤ a →
      T₀ ≤ W → T₀ ≤ U → 0 ≤ b → b ≤ a * δ → β ≤ a * δ →
      Nonempty (Flows P.pinwheelCompletion δ l) ∧
      ∀ (F : Flows P.pinwheelCompletion δ l) (Y e α : ℝ),
      ∃ (I J' : Finset ℤ) (V : ↥I → Tube P.pinwheelCompletion δ)
        (H : ↥J' → Tube P.pinwheelCompletion δ) (R : (↥I ⊕ ↥J') → Work),
        Grid (F .vertical) r W U Y e α β K J A ρ ξ D h γ I V ∧
        Grid (F .horizontal) r W U Y e α β K J A ρ ξ D h γ J' H ∧
        profiles (Sum.elim V H) R l r K ρ η ∧
        within (Sum.elim V H) R F w r W U B ξ b M k E T₀ ε := by
  obtain ⟨w, γ, B, M₀, weight, pb, pm, prepare⟩ := uniform pe pk px
  refine ⟨w, γ, B, M₀, weight, pb, pm, ?_⟩
  intro M large
  obtain ⟨K, J, A, ρ, η, D, h, a, T₀, pa, pt, apply⟩ := prepare M large
  refine ⟨K, J, A, ρ, η, D, h, a, T₀, pa, pt, ?_⟩
  intro n L δ l r U W b β E P hl pE waste start time hp small wide big nb short tol
  obtain ⟨launch, space, angle, use⟩ := apply P hl pE waste time hp small wide big nb short tol
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at angle; linarith [Real.pi_pos]
  obtain ⟨_, _, flow⟩ := packing_flow
  have hd := P.pinwheelCompletion_disjoint hl hl
  refine ⟨⟨fun d => Classical.choice ((flow _ hd hp hs d).2.2 l)⟩, ?_⟩
  intro F Y e α
  have duration : l + 2 ≤ r := by linarith
  obtain ⟨I, V, v⟩ := long_grid hl hp hs start duration launch
    (F .vertical) (pt.trans_le big) Y e α
  obtain ⟨J', H, u⟩ := long_grid hl hp hs start duration launch
    (F .horizontal) (pt.trans_le big) Y e α
  have rails := (v.rails space).pair (u.rails space) fun i j => by
    rw [(v.tube i).axis, (u.tube j).axis]
    simp
  have mass (i) : (1 - 5 * γ) * W ≤ (Sum.elim V H i).M := by
    cases i with
    | inl i => simpa only [Spans.cell_width, Sum.elim_inl] using (v.tube i).mass
    | inr i => simpa only [Spans.cell_width, Sum.elim_inr] using (u.tube i).mass
  obtain ⟨R, chosen, cost⟩ := use _ rails mass
  exact ⟨I, J', V, H, R, v, u, chosen, cost F⟩

open Filter

theorem large_scales {a t y₀ : ℝ} (pa : 0 < a) (pl : 0 < y₀) :
    ∀ᶠ E : ℝ in atTop,
      let δ := E ^ (-1 / 12 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      let U := E ^ (1 / 9 : ℝ)
      0 < E ∧ 0 < δ ∧ δ ≤ a ∧ t ≤ E ^ (1 / 8 : ℝ) ∧ t ≤ U ∧
      e * U ≤ a * δ ∧ E ^ (-1 / 8 : ℝ) ≤ a * δ ∧
      E ^ (-5 / 6 : ℝ) ≤ E ^ (-1 / 2 : ℝ) ∧ ∀ y ≥ y₀, t ≤ y / e ^ 2 := by
  have small (r : ℝ) (h : 0 < r) : ∀ᶠ E : ℝ in atTop, E ^ (-r) ≤ a :=
    (tendsto_rpow_neg_atTop h).eventually (ge_mem_nhds pa)
  have length := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop pl
  filter_upwards [eventually_ge_atTop (1 : ℝ), small (1 / 12) (by norm_num),
    small (5 / 36) (by norm_num), small (1 / 24) (by norm_num),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop t,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)).eventually_ge_atTop t,
    length.eventually_ge_atTop t] with E one d short long W U len
  have pE : 0 < E := by linarith
  have pd := Real.rpow_pos_of_pos pE (-1 / 12 : ℝ)
  refine ⟨pE, pd, by simpa only [neg_div] using d, W, U, ?_, ?_,
    Real.rpow_le_rpow_of_exponent_le one (by norm_num), ?_⟩
  · rw [← Real.rpow_add pE, ← div_le_iff₀ pd, ← Real.rpow_sub pE]
    norm_num at short ⊢
    exact short
  · rw [← div_le_iff₀ pd, ← Real.rpow_sub pE]
    norm_num at long ⊢
    exact long
  intro y hy
  change t ≤ y₀ * E ^ (2 / 3 : ℝ) at len
  apply len.trans
  rw [div_eq_mul_inv y, ← Real.rpow_mul_natCast pE.le, ← Real.rpow_neg pE.le]
  norm_num
  exact mul_le_mul_of_nonneg_right hy (by positivity)

/-- W13 at the powers used by the deficiency argument. The lower
bound on the shift factor and upper bound on the cap factor can
accommodate any finite group of triples at once. -/
theorem at_scale {ε k ξ y₀ : ℝ} (pe : 0 < ε) (pk : 0 < k) (px : 0 < ξ) (pl : 0 < y₀) :
    ∃ (w : ℝ → ℝ) (γ B M₀ : ℝ), Weight w γ ε ∧ 0 < B ∧ 0 < M₀ ∧
    ∀ M ≥ M₀, ∃ K J A ρ η D h : ℝ, ∀ᶠ E : ℝ in atTop,
      let δ := E ^ (-1 / 12 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      let W := E ^ (1 / 8 : ℝ)
      let U := E ^ (1 / 9 : ℝ)
      let β := E ^ (-1 / 8 : ℝ)
      ∀ {n : ℕ} {L l r : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → P.waste ≤ E → l ≤ -1 → l + 5 ≤ r →
      Nonempty (Flows P.pinwheelCompletion δ l) ∧
      ∀ (F : Flows P.pinwheelCompletion δ l) (Y α : ℝ),
      ∃ (I J' : Finset ℤ) (V : ↥I → Tube P.pinwheelCompletion δ)
        (H : ↥J' → Tube P.pinwheelCompletion δ) (R : (↥I ⊕ ↥J') → Work),
        Grid (F .vertical) r W U Y e α β K J A ρ ξ D h γ I V ∧
        Grid (F .horizontal) r W U Y e α β K J A ρ ξ D h γ J' H ∧
        profiles (Sum.elim V H) R l r K ρ η ∧
        ∀ y ≥ y₀, ∀ z ∈ Icc (0 : ℝ) k,
          budget (Sum.elim V H) R (shortFamily F w U (y / e ^ 2) B ξ (e * U)) l r
            W U (y / e ^ 2) M (2 * z * e) (E ^ (-5 / 6 : ℝ)) (E ^ (-1 / 2 : ℝ)) E ≤
              ENNReal.ofReal (4 + ε) := by
  obtain ⟨w, γ, B, M₀, weight, pb, pm, main⟩ := w13 pe (mul_pos (by norm_num : (0 : ℝ) < 2) pk) px
  refine ⟨w, γ, B, M₀, weight, pb, pm, ?_⟩
  intro M large
  obtain ⟨K, J, A, ρ, η, D, h, a, t, pa, _, apply⟩ := main M large
  refine ⟨K, J, A, ρ, η, D, h, ?_⟩
  filter_upwards [large_scales (t := t) pa pl] with E sizes
  obtain ⟨pE, pd, small, wide, big, short, tol, order, duration⟩ := sizes
  intro δ e W U β n L l r P hl waste start time
  have pe' : 0 < e := Real.rpow_pos_of_pos pE _
  have pu : 0 < U := Real.rpow_pos_of_pos pE _
  obtain ⟨flows, choose⟩ := apply P hl pE waste start time pd small wide big
    (mul_pos pe' pu).le short tol
  refine ⟨flows, ?_⟩
  intro F Y α
  obtain ⟨I, J', V, H, R, v, u, sel, bound⟩ := choose F Y e α
  refine ⟨I, J', V, H, R, v, u, sel, ?_⟩
  rintro y hy z ⟨nz, le⟩
  apply bound (duration _ hy) (by positivity) _ order
  rw [mul_assoc (2 * z)]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos pe' pu).le

end SquarePacking.Deficiency.PhysicalWindows
