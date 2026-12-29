module

public import SquarePacking.Deficiency.WallPhase.Centers
public import SquarePacking.Deficiency.WallPhase.Ends
public import SquarePacking.Deficiency.WallShift
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase cost on a sampled span

The endpoint estimates and the entry budget give a quantitative
modulo-one comparison for the real secant gains. Neither the mean
deviation nor a Jacobian bound is assumed. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPhase

open WastedSpace.SharpWaste

open Filter Spans Charging WallShift
open PhysicalWindows (Grid)
open WallEndpoints (left right horizon label_scales)

/-- The slope error, the column trace error and the travel distortion
are measured per unit length of the initial interval. -/
def error (α η u q : ℝ) :=
  (1 + 12 * Real.pi) * α + 4 * Real.pi * η + (6 + 4 * Real.pi * |q|) * u

/-- A single physical enlargement works for either choice of signs.
Only the sampled slopes and the three exceptional widths occur in
the phase cost. X is supplied by WallEndpoints.samples. -/
theorem sampled_gain (K D : ℝ) :
    ∃ C > (0 : ℝ), ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let u := E ^ (-1 / 6 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    let d := e ^ 2
    ∀ {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}, 0 ≤ L → P.waste ≤ E →
    let tile := P.pinwheelCompletion
    let l := left e
    let r := right L e
    ∀ {dir : TransportDirection} {W U Y ξ J A ρ γ b α : ℝ} {I : Finset ℤ}
      {V : ↥I → Tube tile δ}
      {F : TransverseFlow (dir.sectionVelocity (capVelocity tile δ)) l},
      Grid F r W U Y e α β K J A ρ ξ D b γ I V →
      ∀ {R T X : Set ℝ} {cost : ℝ → ℝ} {y t a c p q k σ η : ℝ} {M : Set ℝ},
      y ≤ t → 0 ≤ σ → 0 ≤ η → MeasurableSet R → MeasurableSet T → MeasurableSet X →
      Endpoint tile dir δ d L k σ η y p M R → Endpoint tile dir δ d L k σ η t q M T →
      (∀ z ∈ Icc a c, rowSpan z (C * E) ⊆ M) →
      (∀ z ∈ M, rowSpan z (1 / d) ⊆ Icc 0 L) →
      EntryBudget tile δ dir F r cost →
      (∀ z ∈ Icc 0 L \ X, Safe F cost y (1 / d) u (1 / d * u) z) →
      (∀ z ∈ Icc 0 L \ X, ∃ i : ↥I, ∀ x, move F y x z ∈ strip (V i) x) →
      ∀ {lam : ℝ}, 0 ≤ lam → lam < 2 →
      let h := shift (orient (across dir) q - orient (across dir) p) lam d
      let Q := gain F y t
      ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Icc a c →
      (∀ z ∈ S, z ∈ Icc 0 L \ X ∧ z + h ∈ Icc 0 L \ X) →
      (∫⁻ z in S, ENNReal.ofReal (4 * integerDistance (Q (z + h) - Q z - |q - p| * lam))) ≤
        ENNReal.ofReal (4 * u) * volume S +
          (ENNReal.ofReal (4 / (2 - lam)) *
            (ENNReal.ofReal (error σ η u q) * volume (Icc a c) +
              2 * (volume X + volume R + 3 * volume T)) + ENNReal.ofReal (4 / d)) := by
  obtain ⟨C, pc, travel⟩ := uniform_travel
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [gain_shift K D, label_scales zero_lt_one 1 1] with E compare scale
  intro δ u e β d n L P hl waste tile l r dir W U Y ξ J A ρ γ b α I V F grid
    R T X cost y t a c p q k σ η M order ns ne mr mt mx first last room inner budget safe follow
    lam nl sl h Q S ms sub pair
  obtain ⟨one, hp, cut, pu, su, _, _, _, pe, _⟩ := scale
  have sh : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at cut
    unfold slopeCutoffAngle at cut
    linarith [Real.pi_pos]
  have pd : 0 < d := sq_pos_of_pos pe
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hv := (flow _ hd hp sh dir).1
  have times : Icc (-5 : ℝ) (L + 5) ⊆ Icc (-10) (L + 10) :=
    Icc_subset_Icc (by norm_num) (by linarith)
  have hy := times (first.time hl)
  have ht := times (last.time hl)
  have at_start (z) (hz : z ∈ Icc a c) : z ∈ M := by
    have nn : 0 ≤ 2 * C * E := by have := zero_le_one.trans one; positivity
    exact room z hz ⟨sub_le_self _ nn, le_add_of_nonneg_right nn⟩
  have at_end (z) (hz : z ∈ Icc a c) : move F y t z ∈ M := by
    let w := F.label (z,y)
    have step (s) := (travel P hl hp sh F s w).trans (mul_le_mul_of_nonneg_left waste pc.le)
    have anchor := step y
    rw [show F.position y w = z from F.position_label (z,y)] at anchor
    change F.position t w ∈ M
    apply room z hz
    constructor <;> linarith [abs_le.mp (step t), abs_le.mp anchor]
  have inside : Icc a c ⊆ Icc 0 L := fun z hz =>
    inner z (at_start z hz) ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  have horizon' := (horizon hl e).2.2.2.2
  have estimate := centers (a := orient (across dir) p) (b := orient (across dir) q)
    (ε := (1 + 12 * Real.pi) * σ + 4 * Real.pi * η) hd budget hv (horizon' hy) (horizon' ht)
    pd pu.le su mx safe measurableSet_Icc inside mr mt (by positivity)
    (fun z hz out => first.fit hl (at_start z hz) out (inner _ (at_start z hz)))
    (fun z hz _ out => last.fit hl (at_end z hz) out (inner _ (at_end z hz)))
  rw [show |orient (across dir) q| = |q| by cases dir <;> simp [orient, across]] at estimate
  have use := compare (P := P) hl grid budget hy ht order safe follow nl sl
    (orient (across dir) q - orient (across dir) p) ms sub pair
  rw [orient_gap] at use
  exact use.trans (add_le_add le_rfl (add_le_add (mul_le_mul_right estimate _) le_rfl))

end SquarePacking.Deficiency.WallPhase
