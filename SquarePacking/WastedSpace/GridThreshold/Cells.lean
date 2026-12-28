module

public import SquarePacking.WastedSpace.GridThreshold.AxialPacking
public import AboveInt.SlitEnergy
import Mathlib.MeasureTheory.Function.Floor

/-! # Cell cancellation for the slit test

Complete the board by the pinwheel exterior grid. Each unit cell of the
next larger integer square has a single comparison value for all the tiles
it meets. Integrating the error uses the absolute discrepancy on one cell.
The local oscillations can use either the full uncovered area or just the
part outside the slits.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

/-- Every uncovered point of the completed plane outside the slits belongs
to the original off-slit waste. -/
theorem pinwheel_uncovered_offSlit_subset {n : ℕ} {a ε : ℝ} (P : Packing (Fin n) a a) (ha : 0 ≤ a) :
    (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ \ AboveInt.slitSet ε ⊆
      P.uncovered \ AboveInt.slitSet ε := by
  rintro p ⟨hu, hslit⟩
  refine ⟨⟨?_, ?_⟩, hslit⟩
  · by_contra outside
    obtain ⟨z, hz⟩ := ExteriorQuadrant.exists_cell_outside ha outside
    exact hu (mem_iUnion.mpr ⟨Sum.inr z, hz⟩)
  · intro covered
    obtain ⟨i, hi⟩ := mem_iUnion.mp covered
    exact hu (mem_iUnion.mpr ⟨Sum.inl i, hi⟩)

private theorem sum_local_at_grid {n k : ℕ} {a ε : ℝ} (P : Packing (Fin n) a a) (ha : 0 ≤ a) :
    let U := (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ \ AboveInt.slitSet ε
    let grid := integerGrid k k
    ∑ i, (localWaste U 10 (grid.tile i).center).toReal ≤
      (diskArea 12).toReal * AboveInt.nonSlitWaste P ε := by
  intro U grid
  have hsub := pinwheel_uncovered_offSlit_subset (ε := ε) P ha
  have hns : volume (P.uncovered \ AboveInt.slitSet ε) ≠ ⊤ :=
    ne_top_of_le_ne_top (P.volume_uncovered ha ▸ ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  have h := tsum_tile_sup_localWaste_le grid.tile grid.disjoint U 10
  norm_num only [tsum_fintype, show (10 + 1 + 1 : ℝ) = 12 by norm_num] at h
  have bound : ∑ i, localWaste U 10 (grid.tile i).center ≤
      diskArea 12 * volume (P.uncovered \ AboveInt.slitSet ε) := calc
    _ ≤ _ := Finset.sum_le_sum fun i _ => le_iSup₂_of_le _ ((grid.tile i).openTile_subset_closedTile
      (grid.tile i).center_mem_openTile) le_rfl
    _ ≤ _ := h.trans (mul_le_mul_right (measure_mono hsub) _)
  rw [AboveInt.nonSlitWaste, measureReal_def,
    ← ENNReal.toReal_sum (fun i _ => localWaste_ne_top U 10 _), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (diskArea_ne_top _) hns) bound

private theorem cell_comparison {ι : Type*} (tile : ι → UnitSquare) (g : UnitSquare)
    {v : ι → ℝ} {osc : ℝ} (hv : ∀ i, v i ∈ Icc 0 1)
    (hlocal : ∀ i j, (disk g.center 4 ∩ (tile i).closedTile).Nonempty →
      (disk g.center 4 ∩ (tile j).closedTile).Nonempty → |v i - v j| ≤ osc) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      (c < 1 → ∃ j, (g.closedTile ∩ (tile j).closedTile).Nonempty ∧ v j < 1) ∧
      ∀ i, (g.closedTile ∩ (tile i).closedTile).Nonempty → |v i - c| ≤ osc := by
  by_cases hit : ∃ j, (g.closedTile ∩ (tile j).closedTile).Nonempty
  · obtain ⟨j, hj⟩ := hit
    have sub : g.closedTile ⊆ disk g.center 4 :=
      g.closedTile_subset_disk.trans (disk_mono _ (by norm_num))
    exact ⟨v j, hv j, fun lt => ⟨j, hj, lt⟩, fun i hi =>
      hlocal i j (hi.mono (inter_subset_inter_left _ sub))
      (hj.mono (inter_subset_inter_left _ sub))⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => (lt_irrefl _ h).elim,
      fun i hi => (hit ⟨i, hi⟩).elim⟩

/-- An empty cell or one meeting only tiles with v = 1 can use c = 1.
The lower bound for the test is needed only in the other cells. -/
private theorem gap_cost {h c d : ℝ} (h₀ : 0 ≤ h) (hc : c ∈ Icc 0 1) (hd : d ≤ 1)
    (b : Prop) [Decidable b] (hb : b → c < 1 → d ≤ h) :
    (if b then d else 0) - h ≤ c * (1 - h) := by
  by_cases hhit : b
  · rw [ite_eq_left hhit]
    rcases hc.2.eq_or_lt with eq | lt
    · rw [eq, one_mul]; linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr (hb hhit lt)),
      mul_nonneg hc.1 (sub_nonneg.mpr hd)]
  · rw [ite_eq_right hhit]
    linarith [mul_nonneg (sub_nonneg.mpr hc.2) h₀, hc.1]

/-- Localized cancellation. The set A may be restricted to the cells
meeting a tile below the cutoff, including exterior tiles. The value d
is paid on the remaining uncovered area. -/
theorem localized_cell_balance {n k : ℕ} {ε σ L S : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (P : Packing (Fin n) (k + ε) (k + ε)) (H : Point → ℝ)
    (hm : Measurable H) (hB : ∃ B, ∀ p, |H p| ≤ B) (hn : ∀ p, 0 ≤ H p)
    (cell_abs : ∀ i, (∫ p in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, |1 - H p|) ≤ L)
    (hL : 0 ≤ L) (hS : 0 ≤ S) (v : UnitSquare → ℝ) (hv : ∀ q, v q ∈ Icc 0 1)
    (haxis : ∀ q : UnitSquare, q.inclination = 0 → v q = 0)
    (A : Set Point) (hA : MeasurableSet A) {d : ℝ} (hd : d ≤ 1)
    (hoff : ∀ i j, (((integerGrid (k + 1) (k + 1)).tile i).closedTile ∩
      (P.pinwheelCompletion j).closedTile).Nonempty → v (P.pinwheelCompletion j) < 1 →
      ∀ p ∈ ((integerGrid (k + 1) (k + 1)).tile i).closedTile, p ∉ A → d ≤ H p)
    (osc : ∀ z i j, (disk z 4 ∩ (P.pinwheelCompletion i).closedTile).Nonempty →
      (disk z 4 ∩ (P.pinwheelCompletion j).closedTile).Nonempty →
      |v (P.pinwheelCompletion i) - v (P.pinwheelCompletion j)| ≤ S *
        (localWaste ((⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ \ AboveInt.slitSet σ)
          10 z).toReal) :
    (n : ℝ) - (∫ p in rect (k + ε) (k + ε), H p) + volume.real (P.uncovered \ A) * d ≤
      ∑ i, (1 - v (P.tile i)) * (1 - ∫ p in (P.tile i).closedTile, H p) +
        L * S * (diskArea 12).toReal * AboveInt.nonSlitWaste P σ +
        ∑ i, |1 - ∫ p in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, H p| := by
  classical
  let a := (k : ℝ) + ε
  let b : ℝ := (k + 1 : ℕ)
  let R := rect b b
  let G := integerGrid (k + 1) (k + 1)
  let U := (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ \ AboveInt.slitSet σ
  let N := P.uncovered \ A
  let W := fun z => (localWaste U 10 z).toReal
  let T (i : Fin n) := (P.tile i).openTile
  let part (i : Fin n) := (T i).indicator (fun p => v (P.tile i) * (1 - H p))
  let F := fun p => (∑ i, part i p) - P.uncovered.indicator H p +
    N.indicator (fun _ => d) p
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have small : rect a a ⊆ R := by
    have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
    exact prod_mono (Icc_subset_Icc_right hab) (Icc_subset_Icc_right hab)
  have finR : volume R < ⊤ := by rw [Packing.volume_rect hb]; exact ENNReal.ofReal_lt_top
  have hir : IntegrableOn H R := by
    obtain ⟨B, bound⟩ := hB
    exact IntegrableOn.of_bound finR hm.aestronglyMeasurable B
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using bound p)
  have c₁ : IntegrableOn (fun _ : Point => (1 : ℝ)) R := integrableOn_const finR.ne
  have hmT (i : Fin n) : MeasurableSet (T i) := (P.tile i).isOpen_openTile.measurableSet
  have hmU : MeasurableSet P.uncovered := (measurableSet_Icc.prod measurableSet_Icc).diff
    (MeasurableSet.iUnion fun i => (P.tile i).isClosed_closedTile.measurableSet)
  have hmN : MeasurableSet N := hmU.diff hA
  have ipart (i : Fin n) : IntegrableOn (part i) R :=
    ((c₁.sub hir).const_mul _).indicator (hmT i)
  have iN : IntegrableOn (N.indicator fun _ : Point => d) R :=
    (integrableOn_const finR.ne).indicator hmN
  have iParts : IntegrableOn (fun p => ∑ i, part i p) R :=
    integrable_finsetSum _ (fun i _ => ipart i)
  have iCovered : IntegrableOn (fun p => (∑ i, part i p) - P.uncovered.indicator H p) R :=
    iParts.sub (hir.indicator hmU)
  have iF : IntegrableOn F R := iCovered.add iN
  have iU := integral_uncovered_eq_sub_tiles P (hir.mono_set small)
  have total : (∫ p in R, F p) = ∑ i, v (P.tile i) * (1 - ∫ p in (P.tile i).closedTile, H p) -
      (∫ p in P.uncovered, H p) + volume.real (P.uncovered \ A) * d := by
    dsimp only [F]
    rw [integral_add iCovered iN, integral_sub iParts (hir.indicator hmU),
      integral_finsetSum _ (fun i _ => ipart i), setIntegral_indicator hmU,
      inter_eq_right.mpr (show P.uncovered ⊆ R from sdiff_subset.trans small),
      setIntegral_indicator hmN,
      inter_eq_right.mpr (show N ⊆ R from sdiff_subset.trans (sdiff_subset.trans small)),
      setIntegral_const,
      smul_eq_mul]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    have subT := (P.tile i).openTile_subset_closedTile.trans ((P.contained i).trans small)
    dsimp only [part]
    rw [setIntegral_indicator (hmT i), inter_eq_right.mpr subT, integral_const_mul,
      integral_sub (c₁.mono_set subT) (hir.mono_set subT), setIntegral_const, measureReal_def]
    simp only [UnitSquare.volume_openTile, ENNReal.toReal_one, one_smul]
    rw [setIntegral_congr_set (P.tile i).closedTile_ae_eq_openTile]
  have empty : volume G.uncovered = 0 := by
    rw [G.volume_uncovered hb]
    simp [Packing.waste, Nat.cast_add]
  have splitGrid := integral_uncovered_eq_sub_tiles G iF
  rw [setIntegral_measure_zero _ empty] at splitGrid
  have boundCell (i) : (∫ p in (G.tile i).closedTile, F p) ≤ S * W (G.tile i).center * L +
      |1 - ∫ p in (G.tile i).closedTile, H p| := by
    let g := G.tile i
    let O := S * W g.center
    have hO : 0 ≤ O := mul_nonneg hS ENNReal.toReal_nonneg
    obtain ⟨c, hc, witness, approx⟩ := cell_comparison P.pinwheelCompletion g
      (fun i => hv (P.pinwheelCompletion i)) (osc g.center)
    have hit (j) {p : Point} (hp : p ∈ g.closedTile) (hq : p ∈ (P.pinwheelCompletion j).openTile) :
        |v (P.pinwheelCompletion j) - c| ≤ O :=
      approx j ⟨p, hp, (P.pinwheelCompletion j).openTile_subset_closedTile hq⟩
    have pointwise : ∀ᵐ p ∂volume.restrict g.closedTile,
        F p ≤ c * (1 - H p) + O * |1 - H p| := by
      filter_upwards [ae_restrict_mem g.isClosed_closedTile.measurableSet,
        ae_restrict_of_ae (μ := volume) (ae_openTile_or_uncovered P.pinwheelCompletion)] with p hg h
      have cover (j) (hp : p ∈ (P.pinwheelCompletion j).openTile) (hf : F p = v
          (P.pinwheelCompletion j) * (1 - H p)) : F p ≤ c * (1 - H p) + O * |1 - H p| := by
        have e := abs_le.mp (show |(v (P.pinwheelCompletion j) - c) * (1 - H p)| ≤
            O * |1 - H p| by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hit j hg hp) (abs_nonneg _))
        rw [hf]; linarith [e.2]
      rcases h with ⟨j | j, hj⟩ | gap
      · apply cover (Sum.inl j) hj
        have htrue : p ∉ P.uncovered := fun h => h.2 (mem_iUnion.mpr
          ⟨j, (P.tile j).openTile_subset_closedTile hj⟩)
        have hfalse : p ∉ N := fun h => htrue h.1
        rw [show F p = (∑ i, part i p) - P.uncovered.indicator H p + N.indicator
          (fun _ => d) p from rfl, indicator_of_notMem htrue, indicator_of_notMem hfalse,
          sub_zero, add_zero, Finset.sum_eq_single j]
        · exact indicator_of_mem hj _
        · intro i _ hij
          exact indicator_of_notMem (fun h => disjoint_left.mp (P.disjoint hij) h hj) _
        · simp
      · apply cover (Sum.inr j) hj
        have out : p ∉ rect a a := fun h =>
          disjoint_left.mp (j.1.openTile_disjoint_rect a a j.2) hj h
        have hgap : p ∉ P.uncovered := fun h => out h.1
        have hn' : p ∉ N := fun h => hgap h.1
        have hnone (i) : p ∉ T i := fun h =>
          out (P.contained i ((P.tile i).openTile_subset_closedTile h))
        have hzero : v (P.pinwheelCompletion (Sum.inr j)) = 0 :=
          haxis _ (gridSquare_inclination (j.1.gridIndex j.2))
        simp [F, part, hnone, hgap, hn', hzero]
      · have outside (i : Fin n) : p ∉ T i := fun h => gap (mem_iUnion.mpr
            ⟨Sum.inl i, (P.tile i).openTile_subset_closedTile h⟩)
        have HU : p ∈ P.uncovered := by
          refine ⟨?_, fun h => ?_⟩
          · by_contra out
            obtain ⟨j, hj⟩ := ExteriorQuadrant.exists_cell_outside ha out
            exact gap (mem_iUnion.mpr ⟨Sum.inr j, hj⟩)
          · obtain ⟨j, hj⟩ := mem_iUnion.mp h
            exact gap (mem_iUnion.mpr ⟨Sum.inl j, hj⟩)
        have hcost := gap_cost (hn p) hc hd (p ∉ A) (fun hp lt => by
          obtain ⟨j,meet,low⟩ := witness lt
          exact hoff i j meet low p hg hp)
        apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hO (abs_nonneg _)))
        simpa [F, part, outside, HU, N, indicator, sub_eq_add_neg, add_comm] using hcost
    have csub : g.closedTile ⊆ R := G.contained i
    have hi : IntegrableOn (fun z => 1 - H z) g.closedTile := (c₁.sub hir).mono_set csub
    have bnd := integral_mono_ae (iF.mono_set csub) ((hi.const_mul c).add
      (hi.abs.const_mul O)) pointwise
    simp only [Pi.add_apply] at bnd
    rw [integral_add (hi.const_mul c) (hi.abs.const_mul O), integral_const_mul, integral_const_mul,
      integral_sub (c₁.mono_set csub) (hir.mono_set csub), setIntegral_const,
      measureReal_def, g.volume_closedTile, ENNReal.toReal_one, one_smul] at bnd
    have offset (t : ℝ) : c * t ≤ |t| := (mul_le_mul_of_nonneg_left (le_abs_self t) hc.1).trans
      (mul_le_of_le_one_left (abs_nonneg t) hc.2)
    exact bnd.trans ((add_le_add (offset _) (mul_le_mul_of_nonneg_left (cell_abs i) hO)).trans_eq
      (add_comm ..))
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => boundCell i)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at sum
  have all := sum_local_at_grid (k := k + 1) (ε := σ) P ha
  have err := mul_le_mul_of_nonneg_left all (mul_nonneg hL hS)
  have balance : ∑ i, (1 - v (P.tile i)) * (1 - ∫ p in (P.tile i).closedTile, H p) =
      ((n : ℝ) - ∑ i, ∫ p in (P.tile i).closedTile, H p) -
      ∑ i, v (P.tile i) * (1 - ∫ p in (P.tile i).closedTile, H p) := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [balance]
  dsimp only [R, b] at total
  dsimp only [W, G, U] at sum
  dsimp only at all
  nlinarith only [splitGrid, total, iU, sum, err]

/-- Cell cancellation with a common tile cutoff and a general normalized slit
weight. The comparison is over full unit cells of the larger integer board,
so it applies also to cells meeting the thin outer border. The slit width σ
used to control oscillation can be zero independently of the board excess ε. -/
theorem grid_cell_balance {n k : ℕ} {ε σ L S : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (P : Packing (Fin n) (k + ε) (k + ε)) (H : Point → ℝ)
    (hm : Measurable H) (hB : ∃ B, ∀ p, |H p| ≤ B) (hn : ∀ p, 0 ≤ H p)
    (hoff : ∀ p ∉ AboveInt.slitSet ε, 1 / 2 ≤ H p)
    (cell_abs : ∀ i, (∫ p in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, |1 - H p|) ≤ L)
    (hL : 0 ≤ L) (hS : 0 ≤ S) (v : UnitSquare → ℝ) (hv : ∀ q, v q ∈ Icc 0 1)
    (haxis : ∀ q : UnitSquare, q.inclination = 0 → v q = 0)
    (osc : ∀ z i j, (disk z 4 ∩ (P.pinwheelCompletion i).closedTile).Nonempty →
      (disk z 4 ∩ (P.pinwheelCompletion j).closedTile).Nonempty →
      |v (P.pinwheelCompletion i) - v (P.pinwheelCompletion j)| ≤ S *
        (localWaste ((⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ \ AboveInt.slitSet σ)
          10 z).toReal) :
    (n : ℝ) - (∫ p in rect (k + ε) (k + ε), H p) + AboveInt.nonSlitWaste P ε / 2 ≤
      ∑ i, (1 - v (P.tile i)) * (1 - ∫ p in (P.tile i).closedTile, H p) +
        L * S * (diskArea 12).toReal * AboveInt.nonSlitWaste P σ +
        ∑ i, |1 - ∫ p in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, H p| := by
  have m : MeasurableSet (AboveInt.slitSet ε) :=
    (measurableSet_lt (measurable_fract.comp measurable_fst) measurable_const).union
      (measurableSet_lt (measurable_fract.comp measurable_snd) measurable_const)
  simpa only [AboveInt.nonSlitWaste, div_eq_mul_one_div (volume.real _)]
    using localized_cell_balance he he' P H hm hB hn cell_abs hL hS v hv haxis
      (AboveInt.slitSet ε) m (by norm_num : (1 : ℝ) / 2 ≤ 1) (fun _ _ _ _ p _ => hoff p) osc

/-- A Lipschitz tile cutoff. It is one below the lower threshold and tapers
linearly to zero over an interval of width `K ε` in the truncated inclination. -/
def gridCutoff (K ε : ℝ) (q : UnitSquare) : ℝ :=
  1 - min 1 (max 0 ((AboveInt.slitInclination ε q - K * ε) / (K * ε)))

theorem gridCutoff_mem (K ε : ℝ) (q : UnitSquare) : gridCutoff K ε q ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (min_le_left ..), sub_le_self _ (le_min zero_le_one (le_max_left ..))⟩

theorem gridCutoff_one {K ε : ℝ} (hK : AboveInt.slitThresholdConst ≤ K) (he : 0 < ε)
    (q : UnitSquare) (h : q.inclination < 2 * AboveInt.slitThresholdConst * ε) :
    gridCutoff K ε q = 1 := by
  have hb : 0 < AboveInt.slitThresholdConst := by norm_num [AboveInt.slitThresholdConst]
  have hscale := mul_pos (hb.trans_le hK) he
  have le : AboveInt.slitInclination ε q ≤ K * ε := by
    apply max_le hscale.le
    linarith [mul_le_mul_of_nonneg_right hK he.le]
  simp [gridCutoff, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) hscale.le)]

theorem gridCutoff_zero {K ε : ℝ} (hK : 0 < K) (he : 0 < ε)
    (q : UnitSquare) (h : (2 * K + AboveInt.slitThresholdConst) * ε < q.inclination) :
    gridCutoff K ε q = 0 := by
  have hscale := mul_pos hK he
  have ge : 1 ≤ (AboveInt.slitInclination ε q - K * ε) / (K * ε) := by
    rw [le_div_iff₀ hscale]
    linarith [show q.inclination - AboveInt.slitThresholdConst * ε ≤ AboveInt.slitInclination ε q
      from le_max_right ..]
  simp [gridCutoff, min_eq_left (ge.trans (le_max_right ..))]

theorem complementary_oscillation {K ε : ℝ} (h : 0 < K * ε) (q q' : UnitSquare) :
    |(1 - gridCutoff K ε q) - (1 - gridCutoff K ε q')| ≤
      |AboveInt.slitInclination ε q - AboveInt.slitInclination ε q'| / (K * ε) := by
  let x := (AboveInt.slitInclination ε q - K * ε) / (K * ε)
  let y := (AboveInt.slitInclination ε q' - K * ε) / (K * ε)
  simp only [gridCutoff, sub_sub_cancel]
  have a : |min 1 (max 0 x) - min 1 (max 0 y)| ≤ |max 0 x - max 0 y| := by
    simpa using abs_min_sub_min_le_max (1 : ℝ) (max 0 x) 1 (max 0 y)
  have b : |max 0 x - max 0 y| ≤ |x - y| := by
    simpa using abs_max_sub_max_le_max (0 : ℝ) x 0 y
  exact (a.trans b).trans_eq (by dsimp [x, y]; rw [← sub_div, abs_div, abs_of_pos h]; congr 2; ring)

/-- Replacing a tile cutoff by its cellwise values costs the off-slit waste
divided by the cutoff width. The per-cell means may be nonzero. -/
theorem exists_gridCutoff_test_balance :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ {K ε : ℝ}, AboveInt.slitThresholdConst ≤ K →
      0 < ε → ε ≤ η → ∀ {k n : ℕ} (P : Packing (Fin n) (k + ε) (k + ε))
      (H : Point → ℝ), Measurable H → (∃ B, ∀ p, |H p| ≤ B) → (∀ p, 0 ≤ H p) →
      (∀ p ∉ AboveInt.slitSet ε, 1 / 2 ≤ H p) → ∀ {L : ℝ}, 0 ≤ L →
      (∀ i, (∫ p in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, |1 - H p|) ≤ L) →
      (n : ℝ) - (∫ p in rect (k + ε) (k + ε), H p) + AboveInt.nonSlitWaste P ε / 2 ≤
        ∑ i, gridCutoff K ε (P.tile i) * (1 - ∫ z in (P.tile i).closedTile, H z) +
          L * (D / (K * ε)) * AboveInt.nonSlitWaste P ε +
          ∑ i, |1 - ∫ z in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, H z| := by
  obtain ⟨η, D, hη, hD, stab⟩ := AboveInt.exists_slit_orientation_stability.{0}
  refine ⟨D * (diskArea 12).toReal + 1, min η 1, by positivity, lt_min hη zero_lt_one, ?_⟩
  intro K ε hK he het k n P H hm hB hn hoff L hL cell_abs
  have hKp : 0 < K :=
    (by norm_num [AboveInt.slitThresholdConst] : 0 < AboveInt.slitThresholdConst).trans_le hK
  have hscale := mul_pos hKp he
  let v := fun q => 1 - gridCutoff K ε q
  have hv (q) : v q ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (gridCutoff_mem K ε q).2, sub_le_self _ (gridCutoff_mem K ε q).1⟩
  have axis (q : UnitSquare) (hq : q.inclination = 0) : v q = 0 := by
    have small : q.inclination < 2 * AboveInt.slitThresholdConst * ε := by
      rw [hq, AboveInt.slitThresholdConst]; positivity
    simp [v, gridCutoff_one hK he q small]
  have ha : 0 ≤ (k : ℝ) + ε := by positivity
  have cut := grid_cell_balance (σ := ε) (S := D / (K * ε)) he.le (het.trans (min_le_right ..)) P H
    hm hB hn hoff cell_abs hL (by positivity) v hv axis (fun z i j hi hj => by
      have e := stab _ P.pinwheelCompletion (P.pinwheelCompletion_disjoint ha ha) he.le
        (het.trans (min_le_left ..)) z i j hi hj
      exact (complementary_oscillation hscale _ _).trans
        ((div_le_div_of_nonneg_right e hscale.le).trans_eq (by ring)))
  simp only [v, sub_sub_cancel] at cut
  apply cut.trans
  refine add_le_add ?_ le_rfl
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  rw [mul_assoc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by linarith) hscale.le) hL

/-- For all sufficiently large cutoff constants the masked deficits of the
retained tiles pay for the extra count and one quarter of the off-slit waste.
The constants and slit-width range are uniform in the side and the packing. -/
theorem exists_gridCutoff_balance :
    ∃ K₀ η : ℝ, AboveInt.slitThresholdConst ≤ K₀ ∧ 0 < η ∧
      ∀ {K ε : ℝ}, K₀ ≤ K → 0 < ε → ε ≤ η → ∀ {k n : ℕ}
      (P : Packing (Fin n) (k + ε) (k + ε)) {p : ℝ → ℝ}, Continuous p →
      Function.Periodic p 1 → (∀ t, 0 ≤ p t) → (∀ t, p t ≤ 1) →
      (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P ε / 4 ≤
        ∑ i, gridCutoff K ε (P.tile i) * (1 - ∫ z in (P.tile i).closedTile, gridTest ε p z) := by
  obtain ⟨D, η, hD, hη, compare⟩ := exists_gridCutoff_test_balance
  let K₀ := max AboveInt.slitThresholdConst (4 * 824 * D)
  refine ⟨K₀, min η (1 / 200), le_max_left .., lt_min hη (by norm_num), ?_⟩
  intro K ε hK he het k n P p hp per hp₀ hp₁
  have hK₀ : AboveInt.slitThresholdConst ≤ K := (le_max_left ..).trans hK
  have hKp : 0 < K :=
    (by norm_num [AboveInt.slitThresholdConst] : 0 < AboveInt.slitThresholdConst).trans_le hK₀
  have hε := het.trans (min_le_right ..)
  obtain ⟨hm, hH⟩ := gridTest_pointwise he.le hε hp hp₀ hp₁
  have cut := compare hK₀ he (het.trans (min_le_left ..)) P (gridTest ε p) hm
    ⟨8, fun z => by rw [abs_of_nonneg (hH z).1]; exact (hH z).2.1⟩
    (fun z => (hH z).1) (fun z => (hH z).2.2.1) (by positivity : 0 ≤ 824 * ε)
    (fun i => integral_abs_gridTest_tile _ he.le hε hp hp₀ hp₁)
  simp only [integral_gridTest k he.le (by linarith : ε < 1) hp per hp₀,
    integral_gridTest_grid_tile _ he.le hε hp per hp₀ hp₁, sub_self, abs_zero,
    Finset.sum_const_zero, add_zero] at cut
  have coeff : 824 * ε * (D / (K * ε)) ≤ 1 / 4 := by
    have h : 4 * 824 * D ≤ K := (le_max_right ..).trans hK
    field_simp [hKp.ne', he.ne']
    linarith only [h]
  linarith only [cut, mul_le_mul_of_nonneg_right coeff
    (show 0 ≤ AboveInt.nonSlitWaste P ε from ENNReal.toReal_nonneg)]

/-- The first cell bound uses the actual cutoff energy. For the stronger
cell bound only the sign at a near-grid centre is needed; the deficit of
every remaining tile is already bounded unconditionally. -/
theorem exists_gridCutoff_estimates :
    ∃ K₀ η : ℝ, AboveInt.slitThresholdConst ≤ K₀ ∧ 0 < η ∧
      ∀ {K ε : ℝ}, K₀ ≤ K → 0 < ε → ε ≤ η → ∀ {k n : ℕ}
      (P : Packing (Fin n) (k + ε) (k + ε)),
      let t := (2 * K + AboveInt.slitThresholdConst) * ε
      let w := fun i => gridCutoff K ε (P.tile i)
      (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P ε / 4 ≤ 808 * ε * cutoffEnergy P w ∧
      ∀ {p : ℝ → ℝ}, Continuous p → Function.Periodic p 1 → (∀ u, 0 ≤ p u) → (∀ u, p u ≤ 1) →
        (∀ q : UnitSquare, q.inclination ≤ t → nearGridLine q →
          1 ≤ ∫ z in q.closedTile, gridTest ε p z) →
        (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P ε / 4 ≤
          808 * ε * t ^ 2 * (exceptionalTiles P t).card := by
  classical
  obtain ⟨K₀, η, hb, hη, bal⟩ := exists_gridCutoff_balance
  refine ⟨K₀, min η (1 / 2), hb, lt_min hη (by norm_num), ?_⟩
  intro K ε hK he hsmall k n P t w
  have hη' := hsmall.trans (min_le_left ..)
  have he' := hsmall.trans (min_le_right ..)
  have hpK : 0 < K := (by norm_num [AboveInt.slitThresholdConst] :
    0 < AboveInt.slitThresholdConst).trans_le (hb.trans hK)
  constructor
  · have bound := bal hK he hη' P continuous_const (p := fun _ => 0) (fun _ => rfl)
      (fun _ => le_rfl) (fun _ => zero_le_one)
    apply bound.trans
    rw [cutoffEnergy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have d := gridTest_deficit_le (P.tile i) he.le he' continuous_const (p := fun _ => 0)
      (fun _ => rfl) (fun _ => le_rfl) (fun _ => zero_le_one)
    exact (mul_le_mul_of_nonneg_left d (gridCutoff_mem K ε _).1).trans_eq (by dsimp [w]; ring)
  · intro p hp per hp₀ hp₁ sign
    have bound := bal hK he hη' P hp per hp₀ hp₁
    apply bound.trans
    let M := exceptionalTiles P t
    have pt (i : Fin n) : w i * (1 - ∫ z in (P.tile i).closedTile, gridTest ε p z) ≤
        (if i ∈ M then 808 * ε * t ^ 2 else 0) := by
      by_cases hi : (P.tile i).inclination ≤ t
      · by_cases near : nearGridLine (P.tile i)
        · have hout : i ∉ M := by simp [M, exceptionalTiles, near]
          rw [ite_eq_right hout]
          exact mul_nonpos_of_nonneg_of_nonpos (gridCutoff_mem K ε _).1
            (sub_nonpos.mpr (sign _ hi near))
        · have hin : i ∈ M := by simp [M, exceptionalTiles, hi, near]
          rw [ite_eq_left hin]
          have d := gridTest_deficit_le (P.tile i) he.le he' hp per hp₀ hp₁
          apply (mul_le_mul_of_nonneg_left d (gridCutoff_mem K ε _).1).trans
          calc
            _ ≤ 808 * ε * (P.tile i).inclination ^ 2 :=
              mul_le_of_le_one_left (by positivity) (gridCutoff_mem K ε _).2
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (P.tile i).inclination_nonneg hi 2) (by positivity)
      · have hout : i ∉ M := by simp [M, exceptionalTiles, hi]
        rw [ite_eq_right hout, show w i = 0 from gridCutoff_zero hpK he _ (lt_of_not_ge hi),
          zero_mul]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => pt i)).trans_eq (by
      simp [M, mul_comm])

end SquarePacking.WastedSpace
