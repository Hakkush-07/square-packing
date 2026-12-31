module

public import SquarePacking.SquareCovering.Sharp.Neighborhood
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # Uniform flatness outside sets of controlled transverse width -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

def sectionLoss (E S B H : ℝ) := windowLoss E S B H + E + 2 * (S + E)

/-- Each section has a small exceptional set. Its location can change with time. -/
theorem moving_sections (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (ph : 0 < H) (hh : H ≤ 1 / 16) (ps : 0 < S) (pr : 0 < R) (pb : 0 < B)
    (room : 2 * R + B ≤ S) (d : TransportDirection) :
    let E := transportFactor * (n - L ^ 2 : ℝ)
    ∃ U : Set Point, MeasurableSet U ∧
      (∀ u ∈ Icc 0 L, volume {a | (a, u) ∈ U} ≤ ENNReal.ofReal (sectionLoss E S B H)) ∧
      ∀ z ∈ rect L L, z ∉ U →
        FlatAt t L d (d.physical z) R (windowCost t L K R H B (d.physical z)) := by
  intro E
  have ne : 0 ≤ E := mul_nonneg transportFactor_pos.le
    (sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl))
  obtain ⟨s, hs, F, D, U, budget, cost, mu, size, good⟩ :=
    neighborhoods c hl opt hk h ph hh ps pr pb d
  have cv := flow_quarter c hl h d
  have cl : Continuous F.label := continuous_iff_continuousAt.mpr
    fun p => (F.hasFDerivAt_label cv p).continuousAt
  let V := F.label ⁻¹' U ∪ Prod.fst ⁻¹' margins L (S + E)
  have mv : MeasurableSet V := (mu.preimage cl.measurable).union
    ((measurableSet_Icc.union measurableSet_Icc).preimage measurable_fst)
  have sub : Icc 0 L ⊆ Icc s (L + R) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨V, mv, ?_, ?_⟩
  · intro u hu
    have incl : {a | (a, u) ∈ V} ⊆ F.position u '' U ∪ margins L (S + E) := by
      rintro a (bad | bad)
      · exact Or.inl ⟨_, bad, F.position_label (a, u)⟩
      exact Or.inr bad
    have nw : 0 ≤ windowLoss E S B H := by unfold windowLoss; positivity
    rw [sectionLoss, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add nw ne]
    exact (measure_mono incl).trans ((measure_union_le ..).trans
      (add_le_add ((budget.image cv mu (sub hu)).trans
        (add_le_add size (ENNReal.ofReal_le_ofReal cost))) (margins_size L (by positivity))))
  · rintro ⟨a, u⟩ ⟨ha, hu⟩ out
    let x := F.label (a, u)
    have pos : F.position u x = a := F.position_label (a, u)
    have move := (budget.shift (by norm_num) (by linarith [Real.pi_gt_three])
      cv (sub hu) x).trans cost
    rw [pos] at move
    apply (good x (fun bad => out (Or.inl bad))).2
      (inside_margins ha (fun bad => out (Or.inr bad)) move) u hu a
    intro y hy
    have sp (p) : ‖d.sectionVelocity (speed t L (1 / 4)) p‖ ≤ 1 :=
      (velocity_norm t L (by norm_num) d p).trans (by norm_num)
    have step := (F.lipschitz_trajectory (L := 1) sp x).dist_le_mul y u
    rw [pos, Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at step
    linarith [(abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩ : |y - u| ≤ R)]

/-- The straight-center version pays for travel once, for all heights. -/
theorem straight_sections (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (ph : 0 < H) (hh : H ≤ 1 / 16) (ps : 0 < S) (pr : 0 < R) (pb : 0 < B)
    (room : S / 2 + R + B ≤ S) (d : TransportDirection)
    {w : Point → ℝ} (cw : Continuous w) (iw : Integrable w)
    (vel : ∀ p, |d.sectionVelocity (speed t L (1 / 4)) p| ≤ w p) :
    let E := transportFactor * (n - L ^ 2 : ℝ)
    ∃ U : Set ℝ, MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (windowLoss E S B H + (∫ p, w p) / (S / 4) + 2 * S) ∧
      ∀ x ∈ Icc 0 L, x ∉ U → ∀ u ∈ Icc 0 L,
        FlatAt t L d (d.physical (x, u)) R (windowCost t L K R H B (d.physical (x, u))) := by
  intro E
  have ne : 0 ≤ E := mul_nonneg transportFactor_pos.le
    (sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl))
  obtain ⟨s, hs, F, D, U, budget, cost, mu, size, good⟩ :=
    neighborhoods c hl opt hk h ph hh ps pr pb d
  obtain ⟨V, mv, sz, travel⟩ := discard_travel F (flow_quarter c hl h d) cw vel iw
    (by linarith : s ≤ L + R) ps
  refine ⟨U ∪ V ∪ margins L S, (mu.union mv).union
    (measurableSet_Icc.union measurableSet_Icc), ?_, ?_⟩
  · have nw : 0 ≤ windowLoss E S B H := by unfold windowLoss; positivity
    have ni := integral_nonneg (μ := volume) fun p => (abs_nonneg _).trans (vel p)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add nw (by positivity)]
    exact (measure_union_le ..).trans (add_le_add ((measure_union_le ..).trans (add_le_add size sz))
      (margins_size L ps.le))
  intro x hx out u hu
  obtain ⟨dx, use⟩ := good x fun bad => out (Or.inl (Or.inl bad))
  have inside := inside_margins (S := S) (A := 0) (x := x) hx
    (by rw [add_zero]; exact fun bad => out (Or.inr bad)) (by simp)
  apply use inside u hu x
  intro y hy
  have jac (a) (ha : a ∈ Icc s (L + R)) : 1 / 2 ≤ F.jacobian a x := by
    linarith [(abs_le.mp (budget.jac x a ha)).1]
  have time : y ∈ Icc s (L + R) :=
    ⟨by linarith [hy.1, hu.1], by linarith [hy.2, hu.2]⟩
  linarith [travel x (fun bad => out (Or.inl (Or.inr bad))) jac y time]

end SquarePacking.SquareCovering.Sharp
