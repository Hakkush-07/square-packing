module

public import SquarePacking.SquareCovering.Sharp.Increment

/-! # Integrated phase residual, uniform in both observation times -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

def phaseDiameter := 2 * (1 + 2 * (localCount 1).toReal)

theorem tracked_difference (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    {v : Point → ℝ} (F : TransverseFlow v s) (d : TransportDirection) (y a b : ℝ) :
    ‖tracked F t L δ H d y b - tracked F t L δ H d y a‖ ≤ phaseDiameter := by
  apply (norm_sub_le ..).trans
  simp only [tracked, norm_mul, norm_gridPhase, mul_one, phaseDiameter]
  rw [two_mul]
  exact add_le_add (phase_bound c hl opt d _) (phase_bound c hl opt d _)

/-- The two parts of the residual use the same local portion of each remainder.
The background correction only needs the union of those portions. -/
def bufferCharge (U : Fin n → Set Point) (K : ℝ) (d : TransportDirection) (p : Point) :=
  ENNReal.ofReal (1440 * K) * (∑ i, localWaste (U i) 12 (d.physical p)) +
    (⋃ i, U i).indicator (fun _ => (2 : ℝ≥0∞)) (d.physical p)

theorem path_major {U : Fin n → Set Point} (hk : 0 ≤ K)
    (near : ContainsMass t L U (d.physical p)) :
    pathDensity t L K d p ≤ bufferCharge U K d p := by
  unfold pathDensity charge density bufferCharge
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num)
    (show 0 ≤ (exceptional t L).indicator (1 : Point → ℝ) (d.physical p) from
      indicator_nonneg (fun _ _ => zero_le_one) _)),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (localMass_ne_top _ _ _ _)]
  refine add_le_add (mul_le_mul_right near.bound _) ?_
  by_cases he : d.physical p ∈ exceptional t L
  · obtain ⟨i, hi⟩ := mem_iUnion.mp he
    have mem : d.physical p ∈ ⋃ i, U i :=
      mem_iUnion.mpr ⟨i, near i ⟨Metric.mem_ball_self (by norm_num), hi⟩⟩
    simp [he, mem]
  simp [he]

theorem buffer_cost (U : Fin n → Set Point) (mu : ∀ i, MeasurableSet (U i))
    (K : ℝ) (d : TransportDirection) :
    Measurable (bufferCharge U K d) ∧
    (∫⁻ p, bufferCharge U K d p) ≤
      (ENNReal.ofReal (1440 * K) * diskArea 12 + 2) * ∑ i, volume (U i) := by
  let R := fun z => ENNReal.ofReal (1440 * K) * ∑ i, localWaste (U i) 12 z
  let X := (⋃ i, U i).indicator (fun _ => (2 : ℝ≥0∞))
  have mr : Measurable R :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => measurable_localWaste ..)
  have mx : Measurable X := measurable_const.indicator (MeasurableSet.iUnion mu)
  change Measurable ((R + X) ∘ d.physical) ∧ (∫⁻ p, ((R + X) ∘ d.physical) p) ≤ _
  refine ⟨(mr.add mx).comp d.physical.continuous.measurable, ?_⟩
  rw [show (∫⁻ p, ((R + X) ∘ d.physical) p) = ∫⁻ p, (R + X) p from
    (physical_preserves d).lintegral_comp (mr.add mx)]
  simp only [Pi.add_apply]
  rw [lintegral_add_left mr]
  unfold R X
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _
    (fun i _ => measurable_localWaste (U i) 12), lintegral_indicator (MeasurableSet.iUnion mu),
    setLIntegral_const, add_mul, mul_assoc]
  simp_rw [lintegral_localWaste, ← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_right (by simpa using measure_iUnion_le (μ := volume) U) _)

theorem path_cost (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K) (d : TransportDirection) :
    Measurable (pathDensity t L K d) ∧
    (∫⁻ p, pathDensity t L K d p) ≤
      (ENNReal.ofReal (1440 * K) * diskArea 12 + 2) * ENNReal.ofReal (n - L ^ 2) := by
  have eq : pathDensity t L K d = bufferCharge (remainder t L) K d := by
    funext z
    unfold pathDensity charge density bufferCharge
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num)
      (show 0 ≤ (exceptional t L).indicator (1 : Point → ℝ) (d.physical z) from
        indicator_nonneg (fun _ _ => zero_le_one) _)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (localMass_ne_top _ _ _ _)]
    change _ + _ = _ + (exceptional t L).indicator (fun _ => (2 : ℝ≥0∞)) (d.physical z)
    by_cases he : d.physical z ∈ exceptional t L <;> simp [he, localMass]
  rw [eq, ← total_remainders c hl]
  exact buffer_cost _ (measurable_remainder t L) _ _

def edgeCost (K : ℝ) := 2 * (ENNReal.ofReal (2 * (864 * K)) * localCount 12)

def errorCost (K : ℝ) := ENNReal.ofReal phaseDiameter * edgeCost K +
  ENNReal.ofReal phaseFactor * (2 * (ENNReal.ofReal (1440 * K) * diskArea 12 + 2))

theorem errorCost_ne_top (K : ℝ) : errorCost K ≠ ⊤ := by
  unfold errorCost edgeCost
  have f : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top f (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (localCount_ne_top _))),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top f (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (diskArea_ne_top _), f⟩))⟩

/-- No choice of an observation height enters the exceptional-label cost. -/
theorem residual_in (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (small : δ ≤ 1 / 4)
    (hh : 0 ≤ H) (hd : H ≤ δ / 4)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) {G : Set ℝ} (mg : MeasurableSet G)
    (jac : ∀ y ∈ G, ∀ u ∈ Icc l r, 1 / 2 ≤ F.jacobian u y)
    (active : ∀ y ∈ G, ∀ u ∈ Icc l r, ‖vector t L δ (d.physical (F.sectionPath y u))‖ ≤ H)
    {U : Fin n → Set Point} (mu : ∀ i, MeasurableSet (U i)) {E : ℝ} (ne : 0 ≤ E)
    (costU : (∑ i, volume (U i)) ≤ ENNReal.ofReal E)
    (near : ∀ y ∈ G, ∀ u ∈ Icc l r, ContainsMass t L U (d.physical (F.sectionPath y u))) :
    ∃ R : ℝ → ℝ, Measurable R ∧ Integrable R ∧ (∀ y, 0 ≤ R y) ∧
      (∫ y, R y) ≤ (errorCost K).toReal * E ∧
      ∀ y ∈ G, ∀ a ∈ Icc l r, ∀ b ∈ Icc l r,
        ‖tracked F t L δ H d y b - tracked F t L δ H d y a‖ ≤ R y := by
  let B := lateralContacts F (complete t L) d G (Icc l r)
  let A := toMeasurable volume B
  have ma : MeasurableSet A := measurableSet_toMeasurable ..
  have size := contacts_in c hl opt hk h hp hs F mg measurableSet_Icc jac
    (fun y hy u hu => (active y hy u hu).trans hd) near
  have hv := (flow c hl h hp hs d).1
  obtain ⟨mw, mass⟩ := buffer_cost U mu K d
  let M := ENNReal.ofReal phaseDiameter
  let J := A.indicator (fun _ => M)
  let V := fun y => ENNReal.ofReal phaseFactor * (2 * F.weightedCost (bufferCharge U K d) y)
  have mj : Measurable J := measurable_const.indicator ma
  have mv : Measurable V := measurable_const.mul
    (measurable_const.mul (F.measurable_weightedCost hv mw))
  let D := fun y => min (J y + V y) M
  have md : Measurable D := (mj.add mv).min measurable_const
  have fd (y) : D y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right ..)
  have cost : (∫⁻ y, D y) ≤ errorCost K * ENNReal.ofReal E := by
    apply le_trans _ (mul_le_mul_right costU (errorCost K))
    apply (lintegral_mono (fun y => min_le_left (J y + V y) M)).trans
    unfold J V
    rw [lintegral_add_left mj, lintegral_indicator ma, setLIntegral_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), F.lintegral_weightedCost hv mw,
      show volume A = volume B by exact measure_toMeasurable B, errorCost, add_mul, edgeCost]
    simp only [mul_assoc]
    exact add_le_add (mul_le_mul_right size _) (mul_le_mul_right (mul_le_mul_right mass _) _)
  have cf := ENNReal.mul_ne_top (errorCost_ne_top K) (ENNReal.ofReal_ne_top
    (r := E))
  refine ⟨fun y => (D y).toReal, md.ennreal_toReal,
    integrable_toReal_of_lintegral_ne_top md.aemeasurable (ne_top_of_le_ne_top cf cost),
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [integral_toReal md.aemeasurable (ae_of_all _ fun y => (fd y).lt_top)]
    have b := ENNReal.toReal_mono cf cost
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ne] at b
  intro y hy a ha b hb
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (fd y)]
  have bound := ENNReal.ofReal_le_ofReal (tracked_difference (δ := δ) (H := H) c hl opt F d y a b)
  refine le_min ?_ bound
  by_cases bad : y ∈ A
  · apply le_trans _ le_self_add
    unfold J
    rw [indicator_of_mem bad]
    exact bound
  apply le_trans _ le_add_self
  have step (a b : ℝ) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (ab : a ≤ b) :
      ‖tracked F t L δ H d y b - tracked F t L δ H d y a‖ₑ ≤ V y := by
    have sub := Icc_subset_Icc ha.1 hb.2
    exact increment_in c hl opt hk h hp hs small hh hd F ab
      (fun u hu => jac y hy u (sub hu)) (fun u hu => active y hy u (sub hu))
      (fun u hu i hit => bad (subset_toMeasurable volume B ⟨hy, u, sub hu, i, hit⟩))
      (fun u hu => path_major hk (near y hy u (sub hu)))
  rcases le_total a b with ab | ba
  · rw [ofReal_norm]
    exact step a b ha hb ab
  rw [norm_sub_rev, ofReal_norm]
  exact step b a hb ha ba

/-- Global transport uses all discarded pieces. A single moving tube can
instead apply `residual_in` with the local part of each one. -/
theorem residual (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (small : δ ≤ 1 / 4)
    (hh : 0 ≤ H) (hd : H ≤ δ / 4)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) {G : Set ℝ} (mg : MeasurableSet G)
    (jac : ∀ y ∈ G, ∀ u ∈ Icc l r, 1 / 2 ≤ F.jacobian u y)
    (active : ∀ y ∈ G, ∀ u ∈ Icc l r, ‖vector t L δ (d.physical (F.sectionPath y u))‖ ≤ H) :
    ∃ R : ℝ → ℝ, Measurable R ∧ Integrable R ∧ (∀ y, 0 ≤ R y) ∧
      (∫ y, R y) ≤ (errorCost K).toReal * (n - L ^ 2 : ℝ) ∧
      ∀ y ∈ G, ∀ a ∈ Icc l r, ∀ b ∈ Icc l r,
        ‖tracked F t L δ H d y b - tracked F t L δ H d y a‖ ≤ R y := by
  have ne : 0 ≤ (n : ℝ) - L ^ 2 :=
    sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  exact residual_in c hl opt hk h hp hs small hh hd F mg jac active
    (measurable_remainder t L) ne (total_remainders c hl).le fun _ _ _ _ _ => inter_subset_right

end SquarePacking.SquareCovering.Sharp
