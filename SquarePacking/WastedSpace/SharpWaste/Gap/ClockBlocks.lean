module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockNodes
public import SquarePacking.WastedSpace.SharpWaste.Gap.ShortSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Observed width increments on blocks of a common signed mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- A good block comprises N observations of increments each made of k
clock steps. The last leaf is also observed. X marks missing blocks and
Y marks short starts, which need not be discarded as missing. -/
def BlockSample (I : Finset ℕ) (N k m : ℕ) (l u h ε t : ℝ)
    (D : ℝ → ℝ) (ok : ℝ → Prop) (z : ℝ) (X Y : Finset ℕ) :=
  let d := k * h
  let q := N * d
  ∀ i ∈ I, let x := z + i * q
    (i ∉ X →
      (∀ j : ℕ, j ≤ N → x + j * d ∈ Icc l u ∧ ok (x + j * d)) ∧
      ∀ j : ℕ, j < N → ∃ w : ℤ,
        |D (x + (j + 1 : ℝ) * d) - D (x + j * d) - (k / (m : ℝ) + w)| ≤ k * ε) ∧
      (i ∉ Y → t ≤ D x)

/-- The extra excluded heights V may also include spacing, smoothing
and local density failures. The reference line of the flow stays fixed. -/
theorem ClockSection.blocks {n N k m : ℕ} {L δ p x a r σ B h ε y l u t τ s A : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection} {positive : Bool}
    (sec : ClockSection P δ p x a r σ B h ε positive d y l u)
    (short : ShortSpans P δ p x y l u t τ d)
    (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (start : s ≤ -5) (right : Bool) (pn : 0 < N) (pk : 0 < k) (nh : h ≠ 0)
    (eq : h * (a / x ^ 12) = 1 / m) (ne : 0 ≤ ε) (pa : 0 < A)
    (pt : 0 < t * (u - l) + τ * x ^ 24)
    {V : Set ℝ} (mv : MeasurableSet V) (cv : volume V ≤ ENNReal.ofReal A)
    (I : Finset ℕ) (b : ℝ) :
    let v := clockShift d right positive h
    let q := N * (k * v)
    let D := fun z => (1 - cos p) * spanWidth P d F p y right z
    (∀ z ∈ Ioc b (b + |q|), ∀ i ∈ I, ∀ j : ℕ, j ≤ N →
      z + i * q + j * (k * v) ∈ Icc l u) →
    ∃ z ∈ Ioc b (b + |q|), ∃ X Y : Finset ℕ, X ⊆ I ∧ Y ⊆ I ∧
      |q| * X.card ≤ 2 * (N * (k : ℝ) * (ε * x ^ 24) + (N + 1 : ℝ) * A) ∧
      |q| * Y.card ≤ 2 * (t * (u - l) + τ * x ^ 24) ∧
      BlockSample I N k m l u v ε t D (fun z => z ∉ V) z X Y := by
  intro v q D inside
  obtain ⟨U,mu,cu,advance⟩ := sec.2.2.2 F start
  have step (z) (hz : z ∈ Icc l u) (out : z ∉ U) :
      ∃ w : ℤ, |D (z + v) - D z - (1 / (m : ℝ) + w)| ≤ ε := by
    obtain ⟨w,ok⟩ := advance z hz out right
    refine ⟨w,?_⟩
    unfold D
    rw [← mul_sub,← eq]
    exact ok
  have nv : v ≠ 0 := by
    unfold v
    rcases clock_sign d right positive h with e|e <;> simp [e,nh]
  let W := {z ∈ Icc l u | D z < t}
  have mw := measurableSet_toMeasurable volume W
  have cw : volume (toMeasurable volume W) ≤ ENNReal.ofReal (t * (u - l) + τ * x ^ 24) := by
    rw [measure_toMeasurable]
    exact short F start right
  obtain ⟨z,hz,X,Y,ix,iy,cx,cy,test⟩ := block_nodes I b pn pk nv mu mv mw (by positivity)
    pa pt cu cv cw
  refine ⟨z,hz,X,Y,ix,iy,cx,cy,?_⟩
  intro i hi
  have hit := inside z hz i hi
  obtain ⟨good,long⟩ := test i hi
  refine ⟨fun out => ⟨fun j hj => ⟨hit j hj,(good out).1 j hj⟩,?_⟩,?_⟩
  · intro j hj
    have endpt := hit (j + 1) hj
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at endpt
    rw [add_mul,one_mul,← add_assoc]
    exact clock_sum step k (hit j hj.le) endpt ((good out).2 j hj)
  intro out
  have begin' := hit 0 (Nat.zero_le N)
  simp only [Nat.cast_zero,zero_mul,add_zero] at begin'
  exact not_lt.mp fun hshort => long out (subset_toMeasurable volume W ⟨begin',hshort⟩)

end SquarePacking.WastedSpace.SharpWaste.Gap
