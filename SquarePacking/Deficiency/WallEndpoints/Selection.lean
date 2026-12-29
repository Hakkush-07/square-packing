module

public import SquarePacking.Deficiency.LocalEstimates.Scale
public import SquarePacking.WastedSpace.SharpWaste.Spans.PathFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One section test for flat paths and long coverage

At angle scale u² the label cost is O(E/u) plus O(T E/β) for
retention up to width T. Applying the retention statement to the
singleton recovers flatness of the actual trajectory. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

open Spans

variable {n : ℕ} {L δ l r Y e α β T y : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}

def Selected (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l)
    (r Y e α β T y z : ℝ) :=
  ∀ a b, F.label (z, y) ∈ Icc a b → b - a ≤ T →
    Retained P.pinwheelCompletion d F r Y e α β a b

theorem Selected.flat {z : ℝ} (keep : Selected F r Y e α β T y z) (hl : 0 ≤ L)
    (pt : 0 < T) (t : ℝ) (room : Icc (t - 10 * Y / e) (t + 10 * Y / e) ⊆ Icc l r) :
    transverseFlat P (across d) Y e α (t, move F y t z) := by
  let a := F.label (z, y)
  obtain ⟨b, hb, flat⟩ := (keep a a (left_mem_Icc.mpr le_rfl)
    (by rw [sub_self]; exact pt.le)).2.2.2
  have eq : b = a := le_antisymm hb.2 hb.1
  rw [eq] at flat
  exact cross_flat (z := (move F y t z, t)) hl (flat t room)

theorem selection (py : 0 < Y) (pa : 0 < α) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ l r E u T β : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → P.waste ≤ E → 0 < δ → δ ≤ slopeCutoffAngle →
      l ≤ -1 → gridPhase l = 1 → 0 ≤ r →
      0 < u → u ≤ 1 → 1 ≤ E * u → u ≤ δ / 2 →
      0 < T → T ≤ (20 * Y + 1) / u ^ 2 → 0 < β →
      ∀ {d : TransportDirection}
        (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l),
      ∀ y ∈ Icc l r, ∃ X : Set ℝ, MeasurableSet X ∧
        volume X ≤ ENNReal.ofReal (C * (E / u + T * E / β)) ∧
        ∀ z ∈ Icc 0 L, z ∉ X → Selected F r Y (u ^ 2) α β T y z := by
  obtain ⟨A, D, ha, hd, pick⟩ := long_selection
  obtain ⟨c, ⟨pc, sc⟩, scale⟩ := LocalEstimates.flat_scale py pa hd
  let B := A / c + 2 * (20 * Y + 1) * A / c ^ 2 + 2 * (20 * Y + 1 + 2 * A)
  have pb : 0 < B := by unfold B; positivity
  refine ⟨B + 2 * A, by positivity, ?_⟩
  intro n L δ l r E u T β P hl waste hp hs start entry stop pu su size small pt st pβ d F y hy
  obtain ⟨pad, err⟩ := scale pu su
  have cut := (mul_le_of_le_one_left pu.le sc).trans small
  obtain ⟨X, bound, good⟩ := pick P hl hp hs d F start entry stop py (by positivity)
    (by positivity) (by positivity) cut pt st pβ pad err y hy
  refine ⟨toMeasurable volume X, measurableSet_toMeasurable .., ?_, ?_⟩
  · rw [measure_toMeasurable]
    apply bound.trans
    apply ENNReal.ofReal_le_ofReal
    have ne := (P.waste_nonneg hl hl).trans waste
    have main := LocalEstimates.label_width ha (show 0 < 2 * A by positivity)
      py pc pu su size waste
    have extra : 2 * T * (A * P.waste) / β ≤ 2 * A * (T * E / β) := by
      rw [← mul_div_assoc, show 2 * A * (T * E) = 2 * T * (A * E) by ring]
      gcongr
    have w := mul_le_mul_of_nonneg_left waste ha.le
    have a := mul_nonneg pb.le (by positivity : 0 ≤ T * E / β)
    have b := mul_nonneg ha.le (by positivity : 0 ≤ E / u)
    dsimp only at main
    rw [mul_div_assoc _ E u] at main
    unfold B at *
    linarith only [a, b, main, extra, w, mul_nonneg ha.le ne]
  intro z hz out
  obtain ⟨x, eq, ret⟩ := good z hz (fun h => out (subset_toMeasurable volume X h))
  have hx : F.label (z, y) = x :=
    (F.bijective y).injective ((F.position_label (z, y)).trans eq.symm)
  unfold Selected
  rw [hx]
  exact ret

end SquarePacking.Deficiency.WallEndpoints
