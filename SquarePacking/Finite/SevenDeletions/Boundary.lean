module

public import SquarePacking.Finite.SevenDeletions.Charge
public import SquarePacking.Finite.SevenDeletions.Tilt
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Closed charges at a nonintegral side

Translate an aligned tile according to the fractional parts of its lower
endpoints. Both endpoints of each interval choose the same direction.
At the two walls the translates stay inside because the side is nonintegral.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped Topology

namespace SquarePacking.Finite.SevenDeletions

private theorem step_zero (L a : ℝ) : Tendsto (step L a) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => 1 / (m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold step
  by_cases he : Int.fract a = Int.fract L
  · simpa [he] using h
  · simpa [he] using h.neg

private theorem tendsto_approach (L x : ℝ) :
    Tendsto (fun m => approach L m x) atTop (𝓝 x) := by
  simpa only [add_zero, step, approach] using (tendsto_const_nhds (x := x)).add (step_zero L x)

private theorem fits {L a : ℝ} (hL : Int.fract L ≠ 0) (ha : 0 ≤ a) (hb : a + 1 ≤ L) :
    ∀ᶠ m in atTop, step L a m ≤ a ∧ a + 1 - L ≤ step L a m := by
  apply Eventually.and
  · rcases ha.eq_or_lt with h | h
    · subst a
      exact Eventually.of_forall fun m => by
        simp only [step, Int.fract_zero, ite_eq_right (Ne.symm hL)]
        exact neg_nonpos.mpr (by positivity)
    · exact ((step_zero L a).eventually (gt_mem_nhds h)).mono fun _ hm => hm.le
  · rcases hb.eq_or_lt with h | h
    · subst L
      exact Eventually.of_forall fun m => by
        simp only [step, Int.fract_add_one, ite_true, sub_self]
        positivity
    · have hlt : a + 1 - L < 0 := by linarith
      exact ((step_zero L a).eventually (lt_mem_nhds hlt)).mono fun _ hm => hm.le

private def halfOpen (L a : ℝ) :=
  if Int.fract a = Int.fract L then Ico a (a + 1) else Ioc a (a + 1)

/-- Both the translated closed interval and the pointwise open-interval
test converge to the same choice of endpoints. -/
private theorem interval_limit (L a x : ℝ) :
    ∀ᶠ m in atTop, (x + step L a m ∈ Icc a (a + 1) ↔ x ∈ halfOpen L a) ∧
      (approach L m x ∈ Ioo a (a + 1) ↔ x ∈ halfOpen L a) := by
  have h : Tendsto (fun m => x + step L a m) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (step_zero L a)
  have h' := tendsto_approach L x
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · filter_upwards [h.eventually (gt_mem_nhds hlt), h'.eventually (gt_mem_nhds hlt)]
      with m hm hm'
    simp only [halfOpen, mem_Icc, mem_Ioo]
    split <;> simp only [mem_Ico, mem_Ioc] <;> grind
  · filter_upwards [h.eventually (gt_mem_nhds (show x < x+1 by linarith))] with m hm
    have pos : 0 < 1 / (m + 1 : ℝ) := by positivity
    simp only [approach, step, halfOpen, mem_Icc, mem_Ioo] at *
    split <;> simp only [mem_Ico, mem_Ioc] <;> grind
  rcases lt_trichotomy x (a + 1) with hlt | rfl | hhi
  · filter_upwards [h.eventually (Ioo_mem_nhds hgt hlt), h'.eventually (Ioo_mem_nhds hgt hlt)]
      with m hm hm'
    simp only [halfOpen, mem_Icc, mem_Ioo] at *
    split <;> simp only [mem_Ico, mem_Ioc] <;> grind
  · filter_upwards [h.eventually (lt_mem_nhds hgt)] with m hm
    have pos : 0 < 1 / (m + 1 : ℝ) := by positivity
    simp only [approach, step, halfOpen, mem_Icc, mem_Ioo, Int.fract_add_one] at *
    split <;> simp only [mem_Ico, mem_Ioc] <;> grind
  · filter_upwards [h.eventually (lt_mem_nhds hhi), h'.eventually (lt_mem_nhds hhi)]
      with m hm hm'
    simp only [halfOpen, mem_Icc, mem_Ioo]
    split <;> simp only [mem_Ico, mem_Ioc] <;> grind

private theorem aligned {q : UnitSquare} (h : ¬Tilted q) :
    ∃ a b : ℝ, q.closedTile = Icc a (a + 1) ×ˢ Icc b (b + 1) := by
  refine ⟨q.center.1 - 1 / 2, q.center.2 - 1 / 2, ?_⟩
  have he := sin_sq_add_cos_sq q.angle
  have pairs : (sin q.angle = 0 ∧ cos q.angle ^ 2 = 1) ∨
      (cos q.angle = 0 ∧ sin q.angle ^ 2 = 1) := by
    by_cases hs : sin q.angle = 0
    · exact Or.inl ⟨hs, by simpa [hs] using he⟩
    · have hc : cos q.angle = 0 := by_contra fun hn => h ⟨hs, hn⟩
      exact Or.inr ⟨hc, by simpa [hc] using he⟩
  simp only [sq_eq_one_iff] at pairs
  ext p
  rcases pairs with ⟨hs, hc | hc⟩ | ⟨hc, hs | hs⟩ <;>
    simp only [UnitSquare.closedTile, UnitSquare.coord, mem_preimage, mem_prod, mem_Icc,
      hs, hc, mul_zero, mul_one, mul_neg, zero_add, add_zero] <;> grind

private theorem translated_limit {L a b : ℝ} {q : UnitSquare}
    (hq : q.closedTile = Icc a (a + 1) ×ˢ Icc b (b + 1)) (p : Point) :
    ∀ᶠ m in atTop, p ∈ (q.translate (-step L a m, -step L b m)).closedTile ↔ p ∈ owned L q := by
  have ho : q.openTile = Ioo a (a + 1) ×ˢ Ioo b (b + 1) := by
    rw [← q.interior_closedTile, hq, interior_prod_eq, interior_Icc, interior_Icc]
  have h := (interval_limit L a p.1).and (interval_limit L b p.2)
  have eq : p ∈ owned L q ↔ p.1 ∈ halfOpen L a ∧ p.2 ∈ halfOpen L b := by
    simp only [owned, mem_ofPred_eq, ho, mem_prod]
    exact (eventually_congr (h.mono fun _ e => and_congr e.1.2 e.2.2)).trans eventually_const
  filter_upwards [h] with m hm
  simp only [UnitSquare.mem_closedTile_translate, hq, mem_prod, Prod.fst_sub, Prod.snd_sub,
    sub_neg_eq_add, hm.1.1, hm.2.1, eq]

/-- The field may charge aligned edges, but a tilted boundary has zero mass
for any sum of horizontal and vertical line densities and area densities. -/
theorem owned_lower {L T : ℝ} (hL : Int.fract L ≠ 0) {μ : Measure Point}
    (hf : μ univ ≠ ⊤) (hz : ∀ q : UnitSquare, Tilted q → μ (q.closedTile \ q.openTile) = 0)
    (cover : ∀ q : UnitSquare, q.closedTile ⊆ rect L L → T ≤ μ.real q.closedTile)
    (q : UnitSquare) (inside : q.closedTile ⊆ rect L L) :
    T ≤ μ.real (owned L q) := by
  have fin : μ (owned L q) ≠ ⊤ :=
    ((measure_mono (subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  by_cases ht : Tilted q
  · have sub : q.openTile ⊆ owned L q := by
      intro p hp
      exact ((tendsto_approach L p.1).prodMk_nhds (tendsto_approach L p.2)).eventually
        (q.isOpen_openTile.mem_nhds hp)
    have eq : μ.real q.closedTile = μ.real q.openTile := by
      apply measureReal_congr
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hz q ht)] with p hp
      exact ⟨fun h => by_contra fun hn => hp ⟨h, hn⟩, fun h => q.openTile_subset_closedTile h⟩
    exact (cover q inside).trans (eq.le.trans (measureReal_mono sub fin))
  obtain ⟨a, b, hq⟩ := aligned ht
  let move (m : ℕ) := q.translate (-step L a m, -step L b m)
  have lo : (a, b) ∈ rect L L := inside (by rw [hq]; simp)
  have hi : (a + 1, b + 1) ∈ rect L L := inside (by rw [hq]; simp)
  have fit : ∀ᶠ m in atTop, (move m).closedTile ⊆ rect L L := by
    filter_upwards [fits hL lo.1.1 hi.1.2, fits hL lo.2.1 hi.2.2] with m hx hy
    intro p hp
    simp only [move, UnitSquare.mem_closedTile_translate, hq, mem_prod, Prod.fst_sub,
      Prod.snd_sub, sub_neg_eq_add, mem_Icc] at hp
    simp only [rect, mem_prod, mem_Icc]
    grind
  have lim := tendsto_measure_of_tendsto_indicator (μ := μ) (A := owned L q) atTop
    (fun m => (move m).isClosed_closedTile.measurableSet) MeasurableSet.univ hf
    (Eventually.of_forall fun _ => subset_univ _) (translated_limit hq)
  apply ge_of_tendsto ((ENNReal.tendsto_toReal fin).comp lim)
  exact fit.mono fun m hm => cover (move m) hm

end SquarePacking.Finite.SevenDeletions
