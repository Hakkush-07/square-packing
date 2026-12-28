module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The long profile paid by a high observation
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {μ d q ε : ℝ}
variable {p b y u : ℝ}

def cellSeries (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (μ : ℝ) (i : ↥(f j).grid) (t : ℝ) :=
  cut μ (((f j).large i).clipped (R ⟨j,.inl i⟩) t)

/-- Charge the full high variation once per unit of entering label. -/
def highCharge (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (μ l : ℝ) :=
  cellValue (x ^ 2) (fun i _ => eVariationOn (cellSeries f R j μ i) univ) l

theorem charge_measurable : Measurable (highCharge f R j μ) :=
  cell_measurable fun _ => measurable_const

theorem charge_bound (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (μ : ℝ) :
    (∫⁻ z, highCharge f R j μ z) ≤
      peakCost (windows f) R (long f) (x ^ 2) μ (across (axis j)) := by
  classical
  let V := fun (i : ↥(f j).grid) (_ : ℝ) => eVariationOn (cellSeries f R j μ i) univ
  change (∫⁻ z, cellValue (x ^ 2) V z) ≤ _
  rw [cell_integral (v := V) (fun _ => measurable_const),peakCost,across_twice]
  apply grid_cost
  intro i
  unfold V
  rw [setLIntegral_const,labels,volume_Ioo,cell_width,
    mul_comm,Charging.high,ite_eq_left (show long f ⟨j,.inl i⟩ = true from rfl)]
  rfl

theorem cell_record (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (start : s ≤ -5) (stop : L + 5 ≤ r) (adj : ∀ i, Adjusted (windows f i) (R i))
    (nm : 0 ≤ μ) (nb : 0 ≤ b) (sep : 2 * b < p) {t : ℝ}
    (hit : truncate p b (longReading f R j μ (move (f j).flow y t u, t)) = 1) :
    ∃ g : ℝ → ℝ, g (-5) = 0 ∧ g (L + 5) = 0 ∧
      eVariationOn g univ ≤ highCharge f R j μ ((f j).flow.label (u,y)) ∧
      ∀ z ∈ Icc 0 L, g z = (p - 2 * b) *
        truncate p b (longReading f R j μ (move (f j).flow y z u, z)) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, live f R j (move (f j).flow y t u, t) i := by
    by_contra! miss
    have zero : longReading f R j μ (move (f j).flow y t u, t) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (miss i)
    rw [zero,truncate_low sep nb] at hit
    exact zero_ne_one hit
  have info := (f j).retained.tube i
  have old := hi.2
  let l := (f j).flow.label (u,y)
  change (f j).flow.position t l ∈ strip ((f j).large i) t at old
  rw [strip,info.left,info.right,info.pos] at old
  have lab : l ∈ labels (x ^ 2) i :=
    ⟨((f j).flow.strictMono_position t).lt_iff_lt.mp old.1,
      ((f j).flow.strictMono_position t).lt_iff_lt.mp old.2⟩
  let g := scaled p b (cellSeries f R j μ i)
  have zero (z : ℝ) (out : z ≤ -2 ∨ L + 2 ≤ z) : g z = 0 := by
    have basic := info.scaled.toBasic
    unfold g scaled cellSeries
    rw [Tube.clipped,Tube.patched_zero hl hp hs out,info.slope,sub_zero,abs_zero,cut,cut,
      max_eq_right (sub_nonpos.mpr (div_nonneg basic.floor basic.weight.pos.le)),
      max_eq_right (sub_nonpos.mpr nm),truncate_low sep nb,mul_zero]
  refine ⟨g,zero _ (.inl (by norm_num)),zero _ (.inr (by linarith)),
    (scaled_variation sep _).trans ?_,?_⟩
  · unfold highCharge cellValue
    apply le_trans _ (Finset.single_le_sum (f := fun m : ↥(f j).grid =>
      (labels (x ^ 2) m).indicator (fun _ => eVariationOn (cellSeries f R j μ m) univ) l)
      (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [indicator_of_mem lab]
  intro z hz
  have active : live f R j (move (f j).flow y z u, z) i := by
    refine ⟨grid_time (f := f j) (R := fun i => R ⟨j,.inl i⟩) start stop
      (fun i => adj ⟨j,.inl i⟩) i hz,?_⟩
    change (f j).flow.position z l ∈ strip ((f j).large i) z
    rw [strip,info.left,info.right,info.pos]
    exact ⟨(f j).flow.strictMono_position z lab.1,(f j).flow.strictMono_position z lab.2⟩
  rw [reading_eq adj active]
  rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
