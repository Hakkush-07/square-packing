module

public import SquarePacking.Deficiency.PhysicalWindows.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two unweighted transverse jump densities -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι α : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {T : α → Tube tile δ} {S : TransportDirection → Point → Tube tile δ}
    {l r U M cap : ℝ}

/-- The absolute change of the endpoint potential with the exclusion
mask, before the factor 2 / (H E) in the transverse measure. -/
def response (T : α → Tube tile δ) (S : TransportDirection → Point → Tube tile δ)
    (l r U M cap : ℝ) (d : TransportDirection) : Point → ℝ≥0∞ :=
  {z | free T l r U d z}.indicator (fun z => changeAt (S d z) M cap)

def transverseCost (T : α → Tube tile δ) (S : TransportDirection → Point → Tube tile δ)
    (l r U H M cap : ℝ) :=
  ((∫⁻ z, response T S l r U M cap .vertical z) +
    (∫⁻ z, response T S l r U M cap .horizontal z)) / ENNReal.ofReal H

theorem observed_eq {m : ℝ} (mass : ∀ d z, (S d z).M = U * m) (d : TransportDirection)
    (z : Point) :
    observed T S l r U M cap d z = ENNReal.ofReal (U * m) * response T S l r U M cap d z := by
  unfold observed response
  by_cases h : z ∈ {z | free T l r U d z}
  · rw [indicator_of_mem h, indicator_of_mem h, charge, jump, distance, ← mass d z]
    rfl
  rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem measured_eq [Countable α] {H m : ℝ} (pu : 0 < U)
    (mass : ∀ d z, (S d z).M = U * m)
    (meas : ∀ d, Measurable (fun z => charge (S d z) M cap)) :
    (∫⁻ z, both T S l r U M cap z) / area U H =
      ENNReal.ofReal m * transverseCost T S l r U H M cap := by
  have cost (d) : (∫⁻ z, observed T S l r U M cap d z) =
      ENNReal.ofReal (U * m) * ∫⁻ z, response T S l r U M cap d z := by
    simp_rw [observed_eq mass]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have nz : ENNReal.ofReal U ≠ 0 := by positivity
  unfold both transverseCost area
  rw [lintegral_add_left (observed_measurable _ (meas _)), cost, cost, ← mul_add,
    ENNReal.ofReal_mul pu.le, mul_assoc, ENNReal.mul_div_mul_left _ _ nz ENNReal.ofReal_ne_top,
    mul_div_assoc]

variable [Fintype α] {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work} {q : ℕ}
    {H K J A ρ ξ D h x b V N C e k Z price ν μ : ℝ}
    {B : TransportDirection → Point → Tube P.pinwheelCompletion δ}

theorem joint.average (j : joint Q R U x V N C e k M Z price)
    (rails : Rails Q l r U K J A ρ ξ D h)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pz : 0 < Z)
    (pattern : Pattern B U H b x V N C e) {m : ℝ}
    (mass : ∀ d z, (B d z).M = U * m)
    (meas : ∀ d, Measurable (fun z => charge (B d z) M cap))
    (order : ν ≤ μ) (nc : 0 ≤ cap) (bound : cap * U ≤ k * b) (pq : 0 < q)
    (length : 3 * (q : ℝ) ≤ H) :
    longCost Q R ν μ + ENNReal.ofReal m * transverseCost Q B l r U H M cap ≤
      ENNReal.ofReal (price * P.waste) +
        ENNReal.ofReal (2 * Z * densityFactor * P.waste) / q := by
  have pu := (pattern.shape .vertical 0).span_pos
  have ph : 0 < H := by linarith [(pattern.shape .vertical 0).duration]
  have pn : 0 < (q : ℝ) := by positivity
  have mf : Measurable (both Q B l r U M cap) :=
    (observed_measurable _ (meas _)).add (observed_measurable _ (meas _))
  rw [← measured_eq pu mass meas]
  exact average_grid pu ph pq mf (j.lattice rails hl hp hs pz pattern order nc bound
    ((le_div_iff₀ pn).mpr length) (mul_div_cancel₀ H pn.ne'))

omit [Fintype α] in
theorem response_measurable [Countable α] (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) {s : ℝ} (F : Flows tile δ s)
    {w : ℝ → ℝ} (cw : ContDiff ℝ 1 w) (U H D m L ξ b M cap : ℝ) (d : TransportDirection) :
    Measurable (response T (family F w U H D m L ξ b) l r U M cap d) :=
  (change_measurable hd hp hs F cw U H D m L ξ b M cap d).indicator (free_measurable ..)

end SquarePacking.Deficiency.PhysicalWindows
