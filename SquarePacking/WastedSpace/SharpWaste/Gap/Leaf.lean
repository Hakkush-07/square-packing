module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous agreement along good leaves of either flow
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Spans.Joint ThreeAngles

/-- The two agreeing readings are from different directions. On high
tiles both other fields vanish. On low tiles the opposite long field
need not be tested. -/
def Agreement {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p b μ : ℝ) (z : Point) (θ : ℝ) :=
  let bit := if θ = p then (1 : ℝ) else 0
  truncate p b (longReading f R j μ z) = bit ∧
  truncate p b (rowSignal f R (!j) z.1 z.2) = bit ∧
  truncate p b (rowSignal f R j z.2 z.1) = 0 ∧
  (θ = p → truncate p b (longReading f R (!j) μ z.swap) = 0)

/-- A single exceptional area and a single exceptional label set
suffice along an entire family of paths at any chosen section. The
last term in the label bound discards whole high-floor cells. -/
theorem leaf_agreement {H M α C B k ε : ℝ} (ph : 0 < H) (pm : 0 < M)
    (pa : 0 < α) (nc : 0 ≤ C) (nb : 0 ≤ B) (nk : 0 ≤ k) (pe : 0 < ε) :
    ∃ Y G : ℝ, 0 < Y ∧ 0 < G ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {n : ℕ} {s r δ N K J A ρ ξ D h γ Z F : ℝ}
      {P : Packing (Fin n) (x ^ 30) (x ^ 30)} {j : Bool}
      {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work},
    P.waste ≤ H * x ^ 18 → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
    s ≤ -4 → x ^ 30 + 5 ≤ r → 0 ≤ ξ → γ ≤ 1 / 10 → 0 < K → 0 < D → (D + Y) * (1 / x ^ 3) < δ →
    RowPieces f R (!j) → (∀ i, Adjusted (windows f i) (R i)) →
    (∃ η κ, ∀ i, ∃ v u, (windows f i).Ready (R i) ρ η κ v u) →
    Guaranteed f B → ComparisonBounds (f (!j)) (fun i => R ⟨!j,.inr i⟩) C F →
    ∀ {p t b : ℝ}, SingleHigh P.pinwheelCompletion δ t p → 1 / x ^ 7 ≤ b → 2 * b < p →
    t ≤ b / 4 → 3 * α * (1 / x ^ 6) ≤ p - b / 4 → p + b / 4 ≤ k * (1 / x ^ 6) →
    comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6) ≤ b / 4 →
    ∃ X : Set Point, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (ε * x ^ 36) ∧
    ∀ y ∈ Icc 0 (x ^ 30), ∃ U : Set ℝ, MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (G * x ^ 23) + ENNReal.ofReal (Z * x ^ 23) +
        ENNReal.ofReal (24 * ξ * ((diskArea 200).toReal * P.waste) / b) ∧
    ∀ u ∈ Icc 0 (x ^ 30), u ∉ U → ∀ z ∈ Icc 0 (x ^ 30) ×ˢ Icc 0 (x ^ 30),
      z.1 = move (f j).flow y z.2 u → z ∉ X →
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ b / 4 →
      ∀ v, (axis j).physical z ∈ (P.pinwheelCompletion v).closedTile →
        Agreement f R j p b μ z (P.pinwheelCompletion v).inclination := by
  obtain ⟨C',Y,V,pc',py,pv,large⟩ := long_agreement
  obtain ⟨V',pv',short⟩ := restarted_agreement
  obtain ⟨G,pg,paths⟩ := path_flat ph pm pa
  refine ⟨Y,G,py,pg,?_⟩
  filter_upwards [paths, eventually_ge_atTop (2 : ℝ),
    exceptional_scale pc'.le (le_refl 0) nk pv.le ph.le (half_pos pe),
    exceptional_scale nc nb nk pv'.le ph.le (half_pos pe)] with x path big lhs rhs
  intro n s r δ N K J A ρ ξ D h γ Z F P j f R waste lo cap start stop nf sg pk pd thin
    data adj ready
    cover cmp p t b types cut sep low bottom top slack
  have px : 0 < x := by linarith
  have hl : 0 ≤ x ^ 30 := by positivity
  have hd : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at cap; linarith [Real.pi_pos]
  have pb : 0 < b := lt_of_lt_of_le (by positivity) cut
  have tiny : 1 / x ^ 3 ≤ x ^ 2 / 4 := by
    field_simp
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) big 5
    linarith
  obtain ⟨η,κ,valid⟩ := ready
  obtain ⟨X,mx,sx,l⟩ := large P hl hd hs (R := fun i => R ⟨j,.inl i⟩) (η := η) (κ := κ)
    (f j).retained (by positivity) sg tiny pk pd thin (fun i => valid ⟨j,.inl i⟩) types pb sep low
  obtain ⟨Z',mz,sz,q⟩ := short data hl hd hs nc adj ⟨η,κ,valid⟩ cover cmp types pb sep low
    bottom top slack
  have nw := P.waste_nonneg hl hl
  have first := lhs (volume X) P.waste b nw waste cut (by simpa [highPrice] using sx)
  have second := rhs (volume Z') P.waste b nw waste cut sz
  have swap : MeasurePreserving Prod.swap (volume : Measure Point) volume :=
    Measure.measurePreserving_swap
  refine ⟨X ∪ Prod.swap ⁻¹' Z',mx.union (measurable_swap mz),?_,?_⟩
  · apply (measure_union_le ..).trans
    rw [swap.measure_preimage mz.nullMeasurableSet]
    apply (add_le_add first second).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  intro y hy
  obtain ⟨U,su,ok⟩ := path waste lo cap (f j).flow y hy
  obtain ⟨V₀,mv,sv,cells⟩ := good_cells hl start stop (by positivity) sg tiny nf pb adj j hy
  refine ⟨toMeasurable volume U ∪ V₀,(measurableSet_toMeasurable ..).union mv,?_,?_⟩
  · apply (measure_union_le ..).trans
    rw [measure_toMeasurable,add_assoc]
    exact add_le_add su sv
  intro u hu valid z hz pos keep μ nm sm v hit
  have out : u ∉ U := fun h => valid (.inl (subset_toMeasurable volume U h))
  obtain ⟨i,floor,cell⟩ := cells u hu fun h => valid (.inr h)
  have active : live f R j z i := by
    have a := cell z.2 hz.2
    rw [← pos] at a
    exact a
  have flat : transverseFlat P (axis (!j)) M (1 / x ^ 6) α z.swap := by
    have eq : axis (!j) = across (axis j) := by cases j <;> rfl
    rw [eq]
    have hh := ok u hu out z.2 ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
    rw [← pos] at hh
    exact hh
  have conv : (axis (!j)).physical z.swap = (axis j).physical z := by cases j <;> rfl
  have outside := not_or.mp (show ¬ (z ∈ X ∨ z.swap ∈ Z') from keep)
  have shortVal := q z.swap outside.2 v (conv.symm ▸ hit) ⟨hz.2,hz.1⟩ (fun _ => flat)
  refine ⟨?_,shortVal,?_,?_⟩
  · rw [reading_eq adj active]
    exact l z outside.1 i active.1 active.2 floor μ nm sm v hit
  · rw [restarted_zero adj active]
    exact truncate_low sep pb.le
  intro high
  have nz : rowSignal f R (!j) z.swap.2 z.swap.1 ≠ 0 := by
    intro zero
    rw [zero,truncate_low sep pb.le,ite_eq_left high] at shortVal
    exact zero_ne_one shortVal
  rw [long_zero adj nz]
  exact truncate_low sep pb.le

end SquarePacking.WastedSpace.SharpWaste.Gap
