module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite error budget for one span

The auxiliary variables are normalized before this calculation.
It permits different discarded heights and different peak and
return errors for each span.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {r a s E e b f : ℝ} {z : ℝ≥0∞}

/-- In the absence of a large secant integral, a small phase error
modulo one already gives a real inequality. -/
theorem unwrapped {δ q y : ℝ} {n : ℤ}
    (phase : |q - y - n| ≤ δ) (small : |q| + |y| + δ < 1) : |q - y| ≤ δ := by
  have h : |(n : ℝ)| < 1 := by
    apply lt_of_le_of_lt _ small
    rw [show (n : ℝ) = (q - y) - (q - y - n) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) phase)
  have eq : n = 0 := by
    have k : |n| < 1 := by exact_mod_cast h
    rw [abs_lt] at k
    omega
  simpa [eq] using phase

/-- Unnormalized leading charges P and N are divided by E. The first
moment, the peak integral and the secant difference use the respective
mass units R, E and λR. -/
theorem span_estimate {P N : ℝ≥0∞}
    {M peak phase jump total bad loss u v w : ℝ}
    (pa : 0 < a) (nf : 0 ≤ f)
    (energy : 2 * (1 - r) ≤ a * M + loss)
    (moment : M ≤ a / distance a * peak + phase + u)
    (peaks : peak ≤ normalized E P / 2 + v)
    (angles : phase ≤ (distance a / 8 + f / 2) * jump +
      (2 * f + 2 * b ^ 3 * e ^ 2) * total + b * bad)
    (back : jump ≤ normalized E N / 2 + w)
    (account : P + N ≤ z) (fin : z / ENNReal.ofReal E ≠ ∞)
    (small : loss + a * (a / distance a * v + u +
      (distance a / 8 + f / 2) * w + f / 4 * normalized E N +
      (2 * f + 2 * b ^ 3 * e ^ 2) * total + b * bad) ≤ tolerance s / 2) :
    SpanTest r s a E z := by
  refine first_moment pa energy ?_ (normal_sum account fin) small
  have pd := distance_pos pa
  have h := mul_le_mul_of_nonneg_left peaks (div_nonneg pa.le pd.le)
  have k := mul_le_mul_of_nonneg_left back
    (show 0 ≤ distance a / 8 + f / 2 by positivity)
  rw [show a / (2 * distance a) = a / distance a / 2 by ring]
  linarith only [moment,h,angles,k]

end SquarePacking.WastedSpace.SharpWaste.Spans
