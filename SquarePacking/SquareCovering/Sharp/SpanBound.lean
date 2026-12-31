module

public import SquarePacking.SquareCovering.Sharp.JumpCharge
public import SquarePacking.SquareCovering.Sharp.ShortAccount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite one-span inequality with the two directional costs separated -/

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
open WastedSpace.SharpWaste.Restart
variable {s' E α' τ θ Z : ℝ} {area flux : ℝ≥0∞} {R : Finset Life}
    {G : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s'}
    {q : ↥R → ℝ} {P : ↥R → WindowProfile} {ν : ↥R → Measure ℝ}

def comparisonCost (C d β μ H K ρ p Z δ T η σ B θ : ℝ)
    (size lines joint approx area flux high charge : ℝ≥0∞) :=
  let price := returnPrice Z (2 * K) δ T η σ B p charge area lines flux
  spanCost C d β μ H K ρ p size high (jumpPrice H K θ p price lines size / 2) lines joint approx

def sideRegion (a b : ℝ) := zone .vertical (Ioo (min a b) (max a b))

/-- Finite form of (6.1), before the scale limits. C caps the phase target,
d is the peak threshold and β the angle threshold, all in physical units. -/
theorem SpanSample.span_bound (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
    (short : ShortAccount G q P ν K α' e τ Z area)
    (c : Covers t (rect L L)) (env : ∀ y, envelope t (a, y) ≤ T) (small : T ≤ δ)
    (limit : T ≤ μ) (pw : 0 < W) (fits : OnGrid F r W Q)
    (left : s ≤ -12) (right : L + 13 ≤ r)
    (cap : p * (A + ε / 2) ≤ C) (sc : C ≤ 1 / 4)
    (nr : 0 ≤ ρ) (se : 4 * H + ρ ≤ 1 / 2) (pd : 0 < d) (nb : 0 ≤ β)
    (flat : FlatOn F a p S M e α) (cut : 3 * α * e ≤ β) (step : p ≤ 1 / e ^ 2)
    (test : PairLimit (fun z => ‖vector t L δ z‖)
      (fun z => ‖vector t L δ z‖ ∈ Icc (3 * α * e) K ∧ horizontalFlat (complete t L) M e α z)
      (3 / e ^ 2) joint)
    (cost : (∫ y, D y) ≤ E) (room : p + 2 * E < J)
    (inside : ∀ y ∈ S, ∀ z, |z - y| = p ∨ z = y → ∀ u ∈ Icc (-10) (L + 10),
      move F a u z ∈ Icc 0 L)
    (traces : FlatOn F a p S 10 e α') (band : 3 * α' * e ≤ 2 * β)
    (nk : 0 ≤ K) (space : 0 ≤ B) (nt : 0 ≤ θ) (slack : τ ≤ θ * β)
    (mg : Measurable g) (ig : (∫⁻ z, g z) ≤ lines)
    (hor : Controlled (fun z => ‖vector t L δ z‖) g)
    (vert : Controlled ((fun z => ‖vector t L δ z‖) ∘ Prod.swap) (g ∘ Prod.swap))
    (cf : (∫⁻ u, lineFlux (TransportDirection.vertical.sectionVelocity (speed t L δ)) u) ≤ flux)
    (j : Bool) (fin : ∀ i, highVar F W μ Q (uIcc a (ends j)) i ≠ ⊤) :
    ENNReal.ofReal p * firstMoment t L δ a S ≤
      comparisonCost C d β μ H K ρ p Z δ T η σ B θ (volume S) lines joint
        (gridError F W Q F.position) area flux
        (ENNReal.ofReal (highCharge F W μ Q (uIcc a (ends j))))
        (shortVariation G q P (2 * K) ν (sideRegion a (ends j))) := by
  obtain ⟨χ, gate, ext, core⟩ := (data.out j).gate data.ha
  obtain ⟨ξ, high⟩ := short.estimate
  obtain ⟨f, mf, pf, paid⟩ := return_price data.hp data.hs (by positivity) space short.cv
    short.pieces short.sectionBound short.law high data.line gate measurableSet_Ioo ext mg ig
    cf hor vert (-stepSize .vertical j p)
  rw [abs_neg, step_abs _ _ data.pp] at pf
  have jump := data.jump_total j cost room inside traces core high paid band nb nt slack
    mf pf mg ig vert
  have half := (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
    (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).mpr ((mul_comm _ 2).le.trans jump)
  apply (data.moment c env small limit pw fits left right cap sc nr se pd nb flat cut step
    (@test) mg ig vert j fin).trans
  exact add_le_add le_rfl (add_le_add (add_le_add (mul_le_mul_right half _) le_rfl) le_rfl)

end SquarePacking.SquareCovering.Sharp
