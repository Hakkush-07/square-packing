module

public import SquarePacking.SquareCovering.Sharp.PeakCharge
public import SquarePacking.SquareCovering.Sharp.FirstMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First moment on a span up to the high-to-low return cost -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable {Q : ↥I → WindowProfile} {μ : ℝ} {Y : ℝ → ℝ} {U : Set ℝ}

open WastedSpace.SharpWaste.Charging
variable {d β C M e α : ℝ} {joint lines : ℝ≥0∞} {g : Point → ℝ≥0∞}

def spanPairs (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (S : Set ℝ) (a p b : ℝ) (j : Bool) :=
  pairMass (uIcc a b) S (travel F a id) (travel F a (partner (column t L δ a) j p))

def spanCost (C d β μ H K ρ p : ℝ) (size high jump lines joint approx : ℝ≥0∞) :=
  let diff := ENNReal.ofReal (18 * p) * lines
  ENNReal.ofReal (C / d) * (ENNReal.ofReal μ * size + ENNReal.ofReal (1 + H) * high) +
    (ENNReal.ofReal (d / 8 + β / 2) * jump +
      (ENNReal.ofReal (2 * β + 2 * K ^ 3) * diff +
        ENNReal.ofReal K * (2 * ENNReal.ofReal (1 + 4 * H) * joint +
          ENNReal.ofReal (1 + H) * approx)) +
      (ENNReal.ofReal ((4 * H + ρ) / 4) * size + ENNReal.ofReal (4 * C * K) * diff))

def firstMoment (t : Fin n → UnitSquare) (L δ a : ℝ) (S : Set ℝ) :=
  ∫⁻ y in S, ENNReal.ofReal |column t L δ a y|

theorem SpanSample.moment (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
    (c : Covers t (rect L L)) (env : ∀ y, envelope t (a, y) ≤ T) (small : T ≤ δ)
    (limit : T ≤ μ) (pw : 0 < W) (fits : OnGrid F r W Q)
    (left : s ≤ -12) (right : L + 13 ≤ r)
    (cap : p * (A + ε / 2) ≤ C) (sc : C ≤ 1 / 4)
    (nr : 0 ≤ ρ) (se : 4 * H + ρ ≤ 1 / 2) (pd : 0 < d) (nb : 0 ≤ β)
    (flat : FlatOn F a p S M e α) (cut : 3 * α * e ≤ β) (step : p ≤ 1 / e ^ 2)
    (test : PairLimit (fun z => ‖vector t L δ z‖)
      (fun z => ‖vector t L δ z‖ ∈ Icc (3 * α * e) K ∧ horizontalFlat (complete t L) M e α z)
      (3 / e ^ 2) joint)
    (mg : Measurable g) (ig : (∫⁻ z, g z) ≤ lines)
    (ctrl : Controlled ((fun z => ‖vector t L δ z‖) ∘ Prod.swap) (g ∘ Prod.swap))
    (j : Bool) (fin : ∀ i, highVar F W μ Q (uIcc a (ends j)) i ≠ ⊤) :
    ENNReal.ofReal p * firstMoment t L δ a S ≤
      spanCost C d β μ H K ρ p (volume S)
        (ENNReal.ofReal (highCharge F W μ Q (uIcc a (ends j))))
        (spanPairs F S a p (ends j) j (jumpPart β)) lines joint (gridError F W Q F.position) := by
  let R := uIcc a (ends j)
  let Y := partner (column t L δ a) j p
  have sub := (data.out j).sub data.ha
  have first := launch_id data.line.measurable p
  have second := data.launch j
  have mx := data.angle first
  have my := data.angle second
  have nm := ((envelope_bounds t _).1.trans (env 0)).trans limit
  obtain ⟨mm, nn, price⟩ := data.peak_value second pw fits nm R
  have bound := data.line.retained data.ph
    (show |p| ≤ J by simpa only [abs_of_pos data.pp] using data.step)
  have h := first_total (I := R) (u := column t L δ a) (C := C)
    (A := (4 * H + ρ) / 4) (B := 4 * C * K) data.line.measurable mx my mm data.pp pd (by
      intro y hy
      have le := (mul_le_mul_of_nonneg_left (bound.2.1 y hy).2 data.pp.le).trans cap
      refine ⟨le, nn y, (data.out j).rise_bound data.ha data.reach data.hp data.hs
        (by linarith [data.sh]) data.cost data.ratio hy data.pp le sc data.sk nr se ?_⟩
      intro z hz
      obtain ⟨l, k, _, m⟩ := data.low y hy z hz
      exact ⟨l, k, m j⟩)
  have k := secant_total (M := peakValue F a W μ Y Q R) (P := observed F a W Y Q)
    (I := R) mx my pd nb data.sk (by
      intro y hy v hv
      exact ⟨nn y, data.observed_le second pw fits c env small limit j fin hy hv,
        data.peak first hy (sub hv), data.peak second hy (sub hv)⟩)
      measurableSet_uIcc data.line.measurable
  have diff := (data.difference_cost j measurableSet_uIcc sub mg ctrl).trans
    (mul_le_mul_right ig _)
  have both := data.joint j measurableSet_uIcc sub flat (@test) step cut nb
  have obs := data.observed_error second pw sub left right fits
  apply h.trans
  exact add_le_add (mul_le_mul_right price _) (add_le_add (k.trans (add_le_add le_rfl
    (add_le_add (mul_le_mul_right diff _) (mul_le_mul_right (add_le_add both obs) _))))
    (add_le_add le_rfl (mul_le_mul_right diff _)))

end SquarePacking.SquareCovering.Sharp
