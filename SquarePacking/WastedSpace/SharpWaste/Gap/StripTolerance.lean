module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StripSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One tolerance for every thin union on the outward span -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

/-- The coordinates for a horizontal path are (height, abscissa).
The sign points from the column toward the principal row interval.
Both the transverse margin and the extension at the cut are allowed. -/
def StripControl {n : ℕ} {L δ s : ℝ} (P : Packing (Fin n) L L)
    (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) s)
    (x c sign H θ ε : ℝ) :=
  ∀ {ι : Type} (I : Finset ι) (a b : ι → ℝ), Thin I a b x H θ →
    ∀ (Y : Set Point) (bound : ℝ), MeasurableSet Y → (∀ z ∈ Y, ‖z‖ ≤ bound) →
      (∀ z ∈ Y, sign * (z.2 - c) ≤ H * x ^ 12) → Y ⊆ strips F I a b (H * x ^ 12) →
      velocityMass P.pinwheelCompletion (slopeWeight δ) .horizontal Y ≤
        ENNReal.ofReal (ε * x ^ 18)

set_option maxHeartbeats 800000 in
-- The two costs come from the same normal test and the same matched family.
/-- Choose the error before the mesh. There are no variation or derivative
hypotheses on the target strips. -/
theorem strip_tolerance {a S D M ε H : ℝ} (ps : 0 ≤ S) (pd : 0 < D)
    (pm : 0 < M) (pe : 0 < ε) (ph : 0 ≤ H) :
    ∃ θ ∈ Ioc (0 : ℝ) 1,
    ∀ {n : ℕ} {L x s r δ N α A k K J X ρ ξ F h γ Z p q σ η w ζ y l u c i j τ t V sign : ℝ}
      {P : Packing (Fin n) L L} {f : Matched P x s r δ N α A k K J X ρ ξ F h γ Z}
      {R : Index f → Work}, RunBudget f R p q S σ η →
      RunBand f R false p q c i j ((H + 14) * x ^ 12) (η * x ^ 24) (τ * x ^ 12) →
      SweptFloor f R true y l u p q w S η ζ →
      SmallBuffer P x a σ (H + 14) .vertical c →
      MeshWidths P δ p c i j w (η * x ^ 24) .horizontal →
      0 ≤ L → L ^ (3 / 5 : ℝ) = x ^ 18 → 1 ≤ x → 1 / θ ≤ x → P.waste ≤ M * x ^ 18 →
      0 < δ → δ ≤ slopeCutoffAngle → 0 ≤ q → 2 * (q * (1 / x ^ 6)) < p →
      p * x ^ 6 ≤ D → √(2 * a) / 2 / x ^ 6 ≤ p → p ≤ δ / 2 →
      SingleHigh P.pinwheelCompletion δ t p → 0 ≤ t → t ≤ q * (1 / x ^ 6) →
      σ ∈ Icc 0 θ → η ∈ Icc 0 θ → ζ ∈ Icc 0 θ → w ∈ Ioc 0 (x ^ 12) →
      0 ≤ τ → τ * x ^ 12 ≤ θ * w → σ * x ^ 12 ≤ θ * w →
      x ^ 3 ≤ θ * w → 4 ≤ θ * w → Classical.choose raw_total * M ≤ x ^ 3 →
      c ∈ Icc 0 L → (S - θ) * x ^ 24 ≤ j - i →
      |sign| = 1 → (∀ z ∈ Icc l u, (H + 14) * x ^ 12 + 2 * V ≤ sign * (z - c)) →
      (∀ t z, |(f true).flow.position t z - z| ≤ V) →
      (∫⁻ t, lineFlux ((axis false).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) ≤
        ENNReal.ofReal (θ / 6 * x ^ 24) →
      StripControl P (f false).flow x c sign H θ ε := by
  let e := ε / M
  have et : 0 < e := by unfold e; positivity
  obtain ⟨d,dd,normal⟩ := normal_tests et
  let hi := highFactor S D + 2 * (2 + D)
  let lo := labelFactor D 1 0 0
  have nhi : 0 ≤ hi := by unfold hi highFactor; positivity
  have nlo : 0 ≤ lo := by unfold lo labelFactor; positivity
  let C := 2 / d ^ 2 * (9 + 3 * (hi + lo))
  have pc : 0 < C := by unfold C; positivity
  let θ := min (1 / 64) (min d (ε / 2 / C))
  have pt : 0 < θ := by unfold θ; positivity
  have sθ : θ ≤ 1 / 64 := min_le_left ..
  have st : θ ≤ 1 := by linarith
  have td : θ ≤ d := (min_le_right ..).trans (min_le_left ..)
  have tc : C * θ ≤ ε / 2 :=
    (le_div_iff₀' pc).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨θ,⟨pt,st⟩,?_⟩
  intro n L x s r δ N α A k K J X ρ ξ F h γ Z p q σ η w ζ y l u c i j τ t V sign P f R
    budget band swept small mesh hl root hx large waste hp cap nq sep height floor tilt
    single nt tb ns nh nz step nτ time rate big wall raw center len orient apart travel flux
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have px := zero_lt_one.trans_le hx
  have pp : 0 < p := lt_of_le_of_lt (by positivity) sep
  have all (i) : (P.pinwheelCompletion i).inclination ≤ δ / 2 :=
    ((single.2.2 i).elim (fun h => h.trans single.2.1) Eq.le).trans tilt
  obtain ⟨ν,μ,pair,test⟩ := normal budget hl hp cap sep (ns.2.trans td)
    (ns.2.trans sθ) (fun i => (all i).trans (by linarith)) false
  have room := step.2.trans (le_mul_of_one_le_left (pow_nonneg px.le 12)
    (by linarith : 1 ≤ H + 14))
  have margin : H * x ^ 12 + (3 * x ^ 2 + 7) + 2 * w < (H + 14) * x ^ 12 := by
    linarith only [one_le_pow₀ (n := 12) hx,pow_le_pow_right₀ hx (by decide : 2 ≤ 12),step.2]
  have nw := P.waste_nonneg hl hl
  have buf := buffer_scaled hx step.1 nq sep height ns.1 rate big raw nw waste
  intro ι I a' b thin Y bound my bd side sub
  have paid := swept.outward pair budget small hl hp hs nt tb sep single floor step.1
    room orient travel apart margin side
  have lost := thin.projection hx pt flux
  have upper := strip_scaled hx pt st large ps nh nz step.1 nq sep height len time wall
    lost buf paid
  have low := strip_low_scaled hx pt st large ns pp.le height (le_trans le_self_add lost)
  apply (test.strip_velocity pair budget band hl hp cap all ns.1 nq sep center step.1 room
    (mul_nonneg nh.1 (by positivity)) (by positivity)
    (time.trans (mul_le_of_le_one_left step.1.le st)) mesh my bd sub).trans
  apply (derivative_scaled root ns st dd et.le nhi nlo nw waste upper low).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change C * θ + e / 2 * M ≤ ε
  linarith only [tc,show e * M = ε from div_mul_cancel₀ _ pm.ne']

end SquarePacking.WastedSpace.SharpWaste.Gap
