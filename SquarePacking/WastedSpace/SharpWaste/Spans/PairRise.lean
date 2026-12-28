module

public import SquarePacking.WastedSpace.SharpWaste.Spans.WrapIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The phase bound for a physical pair on either span

At each retained height we count the positive rise of the secant.
The wrap correction uses the same angle difference as the area
estimate. The outer times can be used with every adjusted profile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

def phaseFee (x H : ℝ) := 4 * H + 1 / x ^ 2

structure ComparisonLine (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (u g w cost : ℝ → ℝ) (S G : Set ℝ) (x y a b T η ε σ p H : ℝ) : Prop where
  buffer : 2 * x ^ 12 ≤ L / x ^ 9
  large : 2 ≤ x
  pos : 0 < δ
  small : δ ≤ slopeCutoffAngle
  first : s ≤ -5
  last : L + 5 ≤ r
  inner : y ∈ Icc 0 L
  step : 0 < p
  upper : p ≤ x ^ 12
  peak : 0 ≤ H
  angle : 0 < η
  line : SampleLine u g w S x a b T η ε σ L (L / x ^ 9)
  trace : u = traceLine P.pinwheelCompletion δ (across d) y
  inc : Increments P.pinwheelCompletion δ (across d) y p x S
  paths : PathData f u cost S G x y a p σ H
  source : GridSource f

theorem fixed_buffer {x : ℝ} (hx : 2 ≤ x) : 2 * x ^ 12 ≤ x ^ 30 / x ^ 9 := by
  have px : 0 < x := by linarith
  field_simp
  exact hx.trans (le_self_pow₀ (by linarith) (by decide))

def second (d : TransportDirection) (u : ℝ → ℝ) (right : Bool) (p : ℝ) :=
  signShift u (stepSize (across d) right p)

namespace ComparisonLine

variable (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)

include c

theorem sample : y ∈ Icc s r :=
  ⟨by linarith [c.inner.1,c.first],by linarith [c.inner.2,c.last]⟩

theorem outer (right : Bool) : remote L right ∈ Icc s r := by
  have hl := c.inner.1.trans c.inner.2
  cases right
  · exact ⟨c.first,by change -5 ≤ r; linarith [c.last]⟩
  exact ⟨by change s ≤ L + 5; linarith [c.first],c.last⟩

theorem room (right : Bool) : spanInterval L y right ⊆ Icc s r :=
  uIcc_subset_Icc c.sample (c.outer right)

theorem launch (right : Bool) : LaunchMap (second d u right p) G p :=
  launch_shift c.line (by linarith [c.large]) c.angle c.paths.measurable c.paths.subset
    (step_abs _ _ c.step) (by linarith [c.buffer,c.step,c.upper])

theorem phase_rise (right : Bool) {z : ℝ} (hz : z ∈ G) {C : ℝ} (cap : p * |u z| ≤ C)
    (sc : C ≤ 1 / 4) (se : phaseFee x H ≤ 1 / 2) :
    let t := second d u right p z
    let I := spanInterval L y right
    ENNReal.ofReal (p * |u z|) ≤
      (∫⁻ l in I, ENNReal.ofReal (rise (pathAngle f y z l) (pathAngle f y t l))) +
        ENNReal.ofReal (phaseFee x H / 4) + ENNReal.ofReal (4 * C * H) *
          ∫⁻ l in I, ENNReal.ofReal |pathAngle f y t l - pathAngle f y z l| := by
  intro t I
  have hl := c.inner.1.trans c.inner.2
  have start : |z-z| = p ∨ z = z := .inr rfl
  have next : |t-z| = p ∨ t = z := (c.launch right).step _ hz
  obtain ⟨iu,eq⟩ := c.source.integral hl c.pos c.small c.inner right
    (c.room right) (c.paths.members hz start).2
  obtain ⟨iv,eq'⟩ := c.source.integral hl c.pos c.small c.inner right
    (c.room right) (c.paths.members hz next).2
  have h := c.paths.jump c.line c.trace c.inc c.buffer c.step c.upper
    c.sample right (c.outer right) hz
  change 4 * integerDistance (phaseGain f.flow y (remote L right) t -
    phaseGain f.flow y (remote L right) z - directed right (p * |u z|)) ≤ phaseFee x H at h
  rw [eq',eq] at h
  have fee : 0 ≤ phaseFee x H := add_nonneg (mul_nonneg (by norm_num) c.peak) (by positivity)
  exact wrap_integral (u := pathAngle f y z) (v := pathAngle f y t) (right := right)
    measurableSet_uIcc iu iv c.peak c.paths.small
    (fun _ ht => ⟨c.paths.peak hz start (c.room _ ht),c.paths.peak hz next (c.room _ ht)⟩)
    h (mul_nonneg c.step.le (abs_nonneg _)) cap sc fee se

end ComparisonLine

end SquarePacking.WastedSpace.SharpWaste.Spans
