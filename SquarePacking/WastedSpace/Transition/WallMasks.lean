module

public import SquarePacking.WastedSpace.Transition.ClearScale

/-! # A common pair of slit masks independent of the transport choices -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

variable {k n : ℕ} {r t w : ℝ}

theorem mask_antitone {J K : ℝ → ℝ} (hw : 0 < w) (le : J ≤ K) :
    mask K w ≤ mask J w := by
  classical
  intro x
  by_cases h : (wrapped J).Nonempty
  · have sub : wrapped J ⊆ wrapped K := fun z hz => le_trans hz (le z)
    rw [mask, mask, ite_eq_left h, ite_eq_left (h.mono sub)]
    exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub
      (div_le_div_of_nonneg_right (Metric.infDist_le_infDist_of_subset sub h) hw.le) le_rfl))
  have eq : mask J w x = 1 := by simp [mask,h]
  rw [eq]
  exact ((mask_regular K hw).range x).2

theorem wall_mask (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection)
    (hr : 0 ≤ r) (pt : 0 < t) (pw : 0 < w) {s : ℝ} (hs : s ≤ 0) :
    mask (profile P d t s) w ≤ mask (profile P d t 0) w := by
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have dis := P.pinwheelCompletion_disjoint hl hl
  apply mask_antitone pw
  intro x
  let f (v : ℝ) := gridPhaseSpeed P.pinwheelCompletion t (d.physical (x,v))
  have cf : Continuous f :=
    ((contDiff_gridPhaseSpeed _ dis pt.le).continuous.comp d.physical.continuous).comp
      (continuous_const.prodMk continuous_id)
  have nn (v) : 0 ≤ f v := (gridPhaseSpeed_mem _ dis pt.le _).1
  dsimp only [profile, sectionLoss, gridPhaseRate]
  rw [intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_neg, neg_neg]
  exact intervalIntegral.integral_mono_interval hs hl le_rfl (ae_of_all _ nn)
    (cf.intervalIntegrable ..)

/-- The fixed reserve used in the angular comparison. The profiles
start exactly at the wall, so they need no incoming section parameter. -/
def slitReserve (P : Packing (Fin n) (k + r) (k + r)) :=
  let x := (k : ℝ) ^ (1 / 15 : ℝ)
  let t := 1 / x ^ 5
  let μ := 1 / (k : ℝ) ^ (29 / 120 : ℝ)
  let R := 100 * (k : ℝ) ^ (3 / 40 : ℝ)
  reserve P t μ R (mask (profile P .horizontal t 0) (x ^ 10))
    (mask (profile P .vertical t 0) (x ^ 10))

theorem reserve_mono (P : Packing (Fin n) (k + r) (k + r)) (t μ R : ℝ)
    {a b a' b' : ℝ → ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    reserve P t μ R a b ⊆ reserve P t μ R a' b' := by
  rintro z ⟨⟨⟨hole,act,cell⟩,clr⟩,gap⟩
  refine ⟨⟨⟨hole,?_,cell⟩,clr⟩,gap⟩
  exact act.imp (fun h => ⟨lt_of_lt_of_le h.1 (ha _),h.2⟩)
    (fun h => ⟨lt_of_lt_of_le h.1 (hb _),h.2⟩)

end SquarePacking.WastedSpace.Transition
