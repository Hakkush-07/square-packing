module

public import SquarePacking.Deficiency.WallSequence.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A local jump criterion on the physical sequence -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

open WallPrice

namespace Stable

variable (s : Stable p i A T K t u v) (control : Control p i) (w : Fin t × ℝ → Fin n → ℝ)

/-- An exterior zero or a retained nonzero slope. -/
def node (a : Fin t) (y : ℝ) (k : ℕ) (z : Point) :=
  ((z.1 = -5 ∨ z.1 = (p k).k + 5) ∧ z.2 = 0) ∨
  ∃ x ∈ columns m (extend u) ++ columns m (extend v),
    w (a, y) x ≠ 0 ∧ z = ((s.labels k).x x, w (a, y) x)

/-- The local statement to be obtained from the physical prices.
Errors are measured in physical length, before averaging the strips.
The cutoff j is fixed while the packing and interval limits are taken. -/
def Local :=
  ∀ᵐ y : ℝ, y ∈ Ioo (0 : ℝ) 1 → ∀ j : ℕ,
    let xs := columns m (extend u) ++ columns m (extend v)
    (∀ a : Fin t, ∀ r ∈ 0 :: xs.map (w (a, y)), ∀ z ∈ 0 :: xs.map (w (a, y)), r ≠ z →
      step j ^ 2 ≤ |z - r| ∧ |z - r| * step j ^ 2 ≤ 1) →
    ∃ err : Fin t → ℕ × ℕ → ℝ≥0∞,
      (∀ a, Tendsto (fun b : ℕ × ℕ => err a b / ENNReal.ofReal ((p b.2).radius * step b.1))
        (atTop.curry atTop) (𝓝 0)) ∧
      ∀ᶠ r : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ (a : Fin t) (x z : Point), s.node w a y k x → s.node w a y k z →
          x.1 ≤ z.1 → x.2 ≠ z.2 →
          ENNReal.ofReal (4 * Real.sqrt (8 * |z.2 - x.2|)) *
            volume (interval (s.base k a) (p k).radius ((1 - step r) * step r) y) ≤
          ENNReal.ofReal (p k).radius *
            (∫⁻ h in interval (s.base k a) (p k).radius (step r) y,
              (p k).charge i j (control.w k) x.1 z.1 h) + err a (r, k)

theorem inside_region {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in atTop, ∀ k a, interval (s.base k a) (p k).radius (step r) y ⊆ s.region k a := by
  filter_upwards [step_limit.eventually (gt_mem_nhds hy.1),
    step_limit.eventually (gt_mem_nhds (sub_pos.mpr hy.2))] with r small right
  intro k a x hx
  have pr := (p k).radius_pos
  have lo := mul_pos pr (show 0 < y - step r / 2 by linarith [hy.1])
  have hi := mul_lt_mul_of_pos_left (show y + step r / 2 < 1 by linarith [hy.2]) pr
  change x ∈ Icc (s.base k a + _ * (y - step r / 2)) (s.base k a + _ * (y + step r / 2)) at hx
  unfold base at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem zero_jump (f : Fin n → ℝ) (zero : ∀ x, f x = 0) :
    jumps m (extend u) (extend v) f = 0 := by
  have nil (r : Fin m → Option (Fin n)) : spatial m (extend r) f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hit, ne⟩ := List.mem_filter.mp hx
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hit
    simp [← ha, zero] at ne
  simp [jumps, nil, OpenList.closedCost, OpenList.cost, OpenList.steps]

variable {s control w}

/-- Combining the local inequality with the already proved global charge
and paid energy estimates gives the scalar mesh bound. -/
theorem Fits.mesh {ξ : ℝ} (pc : 0 < c) (pa : 0 < A)
    (f : Limits p i l b h) (fit : s.Fits w) (localPrice : s.Local control w)
    (paid : c ^ (-(8 / 3 : ℝ)) * T ≤ l.toReal * b.toReal / 2 + ξ) :
    c ^ (-(8 / 3 : ℝ)) * A * (2 * (m / (m + 1 : ℝ)) -
      A * Real.sqrt A * OpenList.coefficient * (liminf h atTop).toReal /
        (8 * Real.sqrt 8)) ≤ l.toReal * b.toReal / 2 + ξ := by
  have py := Real.rpow_pos_of_pos pc (-(8 / 3 : ℝ))
  refine sample_mesh (l := extend u) (r := extend v) (u := w)
    (total := fun j k => (p k).highCost j i) (v := fun j a => value (s.cost j) (extend u a))
    (w := fun j a => value (s.cost j) (extend v a)) (T := fun _ => T)
    step_pos step_limit (Eventually.of_forall fun k => (p k).radius_pos) step_limit f.high
    f.finiteHigh id tendsto_id (s.projected control) control.C
    (fun j => (f.bound j).mono fun k hk => s.charge control j k hk)
    (fun x _ => fit.meas x) ?_ pa py (Eventually.of_forall s.paid)
    (fun δ hd => Eventually.of_forall fun _ => paid.trans (le_add_of_nonneg_right hd.le))
    (fun a _ => fit.value_limit _) (fun a _ => fit.value_limit _)
    (fun x _ => fit.integrable x) (fit.capped f pc pa)
  have away (a : ℝ) : ∀ᵐ y : ℝ, y ≠ a := by simp [ae_iff]
  filter_upwards [localPrice, away 0, away 1] with y price hz ho
  intro xs cost pos j _ window
  have unit : y ∈ Icc (0 : ℝ) 1 := by
    by_contra outside
    apply pos
    have zero (a : Fin t) := zero_jump (u := u) (v := v) _ (fit.outside (a, y) outside)
    simp only [cost, zero, Finset.sum_const_zero, mul_zero]
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨unit.1.lt_of_ne (Ne.symm hz), unit.2.lt_of_ne ho⟩
  obtain ⟨err, small, finite⟩ := price hy j window
  refine ⟨err, small, ?_⟩
  filter_upwards [finite, s.inside_region hy] with r ready inside
  filter_upwards [ready] with k pay
  have pk : 0 ≤ ((p k).k : ℝ) := Nat.cast_nonneg _
  have ordered := (s.labels k).order
  have order := ordered.imp (fun {a b} lt => (s.labels k).x.monotone (le_of_lt lt))
  refine sum_strips (l := extend u) (r := extend v) (I := Finset.univ)
    (Q := (p k).tubes (direction i)) (T := (p k).jobs (direction i))
    (W := (p k).E ^ (1 / 8 : ℝ)) (μ := (p k).E ^ (-1 / 2 : ℝ)) (s := step j)
    (h := (p k).shift j) (E := (p k).E) (y := -5) (t := (p k).k + 5)
    ((p k).measurable_response i j) (control.meas k) (p k).radius_pos
    (by linarith [step_small r]) (fun a _ => inside k a)
    (s.labels k).x (fun a => w (a, y)) (fun a => s.node w a y k) (fun a => err a (r, k))
    (by linarith) order (fun _ _ => .inl ⟨.inl rfl, rfl⟩)
    (fun _ _ => .inl ⟨.inr rfl, rfl⟩) ?_ (fun a _ => pay a)
  intro a _ x hx nonzero
  obtain ⟨_, _, _, col⟩ := (s.tested k x).1
  exact ⟨⟨by linarith [col.board.1], by linarith [col.board.2]⟩, .inr ⟨x, hx, nonzero, rfl⟩⟩

end Stable

end SquarePacking.Deficiency.WallSequence
