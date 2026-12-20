module

public import SquarePacking.WastedSpace.OrientationThreshold.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Perturbing the signed grid weight

The correction vanishes on the slits and has integral zero on each
complete grid cell. Its integral on the larger board is therefore zero.
A displaced tile pays for its own deficit when k times the squared
inclination is small.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open GridTile

variable {k : ℕ} {ε : ℝ} {p : ℝ → ℝ}

theorem grid_sample {T : Table} {B : ℝ} (bd : ∀ i j, |T i j| ≤ B) (n : ℕ) (i : Fin n × Fin n) :
    (∫ z in ((integerGrid n n).tile i).closedTile, sample T z) = 0 := by
  let g := gridSquare ((i.1.val : ℤ),(i.2.val : ℤ))
  apply sample_zero (q := g) bd (by simp [g])
  rintro (h|h)
  · norm_num [g,gridSquare] at h
    specialize h i.1.val; norm_num at h
  · norm_num [g,gridSquare] at h
    specialize h i.2.val; norm_num at h

theorem sample_slit (T : Table) (he : ε ≤ 1 / 1000)
    {z : Point} (h : z ∈ AboveInt.slitSet ε) : sample T z = 0 := by
  have zero {a : ℝ} (ha : 7 / 100 ≤ a) : probe a z = 0 := by
    by_contra p
    obtain ⟨h1,h2⟩ := probe_support p
    rcases h with h|h
    · linarith [h1.1]
    · linarith [h2.1]
  rw [sample,left,right,zero (by norm_num),zero (by norm_num),sub_zero,mul_zero]

theorem board_sample {T : Table} {B : ℝ} (bd : ∀ i j, |T i j| ≤ B)
    (k : ℕ) (he : 0 < ε) (ht : ε ≤ 1 / 1000) :
    (∫ z in rect (k + ε) (k + ε), sample T z) = 0 := by
  let G := integerGrid k k
  let R := rect k k
  let B := rect (k + ε) (k + ε)
  have incl : R ⊆ B := prod_mono (Icc_subset_Icc_right (by linarith : (k : ℝ) ≤ k+ε))
    (Icc_subset_Icc_right (by linarith : (k : ℝ) ≤ k+ε))
  have fin : volume R < ⊤ := by
    rw [Packing.volume_rect (Nat.cast_nonneg _)]; exact ENNReal.ofReal_lt_top
  have eq := integral_uncovered_eq_sub_tiles G (int_sample fin bd)
  have no : volume G.uncovered = 0 := by
    rw [G.volume_uncovered (Nat.cast_nonneg _)]
    simp [Packing.waste]
  rw [setIntegral_measure_zero _ no] at eq
  simp only [G,grid_sample bd,Finset.sum_const_zero,sub_zero] at eq
  have border {t : ℝ} (h : (k : ℝ) < t) (h' : t < k+ε) : Int.fract t < ε := by
    have e : ⌊t⌋ = (k:ℤ) := Int.floor_eq_iff.mpr (by push_cast;constructor <;> linarith)
    rw [Int.fract,e,Int.cast_natCast]
    linarith
  have hz : ∀ᵐ z : Point, z ∈ B → z ∉ R → sample T z = 0 := by
    have ae : B =ᵐ[volume] (Ico 0 ((k : ℝ)+ε) ×ˢ Ico 0 ((k : ℝ)+ε)) := by
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ico_ae_eq_Icc.symm Ico_ae_eq_Icc.symm
    filter_upwards [ae] with z e m out
    have b := (show z ∈ B ↔ _ from e).mp m
    apply sample_slit T ht
    by_cases x : z.1 ≤ k
    · exact Or.inr (border (lt_of_not_ge fun y => out ⟨⟨b.1.1,x⟩,⟨b.2.1,y⟩⟩) b.2.2)
    · exact Or.inl (border (lt_of_not_ge x) b.1.2)
  apply Eq.trans _ eq.symm
  rw [← integral_indicator (show MeasurableSet B from measurableSet_Icc.prod measurableSet_Icc),
    ← integral_indicator (show MeasurableSet R from measurableSet_Icc.prod measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards [hz] with z h
  by_cases m : z ∈ R
  · rw [indicator_of_mem (incl m),indicator_of_mem m]
  rw [indicator_of_notMem m]
  by_cases b : z ∈ B
  · rw [indicator_of_mem b,h b m]
  exact indicator_of_notMem b _

theorem grid_shift (k n : ℕ) (i : Fin n × Fin n) :
    (∫ z in ((integerGrid n n).tile i).closedTile, shift k z) = 0 :=
  grid_sample (columns_le k) n i

theorem shift_slit (k : ℕ) (he : ε ≤ 1 / 1000)
    {z : Point} (h : z ∈ AboveInt.slitSet ε) : shift k z = 0 :=
  sample_slit (columns k) he h

private theorem board_shift (k : ℕ) (he : 0 < ε) (ht : ε ≤ 1 / 1000) :
    (∫ z in rect (k + ε) (k + ε), shift k z) = 0 :=
  board_sample (columns_le k) k he ht

def test (k : ℕ) (ε : ℝ) (p : ℝ → ℝ) (z : Point) : ℝ :=
  gridTest ε p z + ε / 8 * shift k z

theorem pointwise (k : ℕ) (he : 0 < ε) (ht : ε ≤ retentionThreshold)
    (hp : Continuous p) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    Measurable (test k ε p) ∧ ∀ z, 0 ≤ test k ε p z ∧ test k ε p z ≤ 9 ∧
      (z ∉ AboveInt.slitSet ε → 1 / 2 ≤ test k ε p z) := by
  have sm : ε ≤ 1 / 10000 := ht.trans (by norm_num [retentionThreshold])
  obtain ⟨m,b⟩ := gridTest_pointwise he.le (by linarith) hp h₀ h₁
  refine ⟨m.add ((measurable_shift k).const_mul _),?_⟩
  intro z
  obtain ⟨lo,hi,_,dif⟩ := b z
  have c := abs_le.mp (abs_shift k z)
  have a := mul_le_mul_of_nonneg_left c.1 he.le
  have d := mul_le_mul_of_nonneg_left c.2 he.le
  unfold test
  by_cases hz : z ∈ AboveInt.slitSet ε
  · rw [shift_slit k (by linarith) hz,mul_zero,add_zero]
    exact ⟨lo,by linarith,fun h => (h hz).elim⟩
  have h := AboveInt.one_le_extraSquareTest_of_notMem_slitSet he.le (by linarith) hz
  have dn := (abs_le.mp dif).1
  exact ⟨by linarith,by linarith,fun _ => by linarith⟩

theorem int_test {U : Set Point} (k : ℕ) (fin : volume U < ⊤)
    (he : 0 < ε) (ht : ε ≤ retentionThreshold)
    (hp : Continuous p) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    (∫ z in U, test k ε p z) =
      (∫ z in U, gridTest ε p z) + ε / 8 * (∫ z in U, shift k z) := by
  obtain ⟨m,b⟩ := gridTest_pointwise he.le (ht.trans (by norm_num [retentionThreshold])) hp h₀ h₁
  have int : IntegrableOn (gridTest ε p) U :=
    IntegrableOn.of_bound fin m.aestronglyMeasurable 8
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (b z).1]; exact (b z).2.1)
  unfold test
  rw [integral_add int ((int_shift fin k).const_mul _),integral_const_mul]

theorem test_cell_l1 (q : UnitSquare) (k : ℕ) (he : 0 < ε) (ht : ε ≤ retentionThreshold)
    (hp : Continuous p) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    (∫ z in q.closedTile, |1 - test k ε p z|) ≤ 825 * ε := by
  have sm : ε ≤ 1 / 200 := ht.trans (by norm_num [retentionThreshold])
  obtain ⟨mg,g⟩ := gridTest_pointwise he.le sm hp h₀ h₁
  have ig : IntegrableOn (gridTest ε p) q.closedTile :=
    IntegrableOn.of_bound (by simp) mg.aestronglyMeasurable 8
      (ae_of_all _ fun z => by simpa [Real.norm_of_nonneg (g z).1] using (g z).2.1)
  have one : IntegrableOn (fun _ => (1:ℝ)) q.closedTile := integrableOn_const (by simp)
  have it : IntegrableOn (test k ε p) q.closedTile :=
    ig.add ((int_shift (by simp) k).const_mul _)
  have e : IntegrableOn (fun _ => ε) q.closedTile := integrableOn_const (by simp)
  have h := integral_mono (one.sub it).abs ((one.sub ig).abs.add e) (fun z => by
    change |1 - test k ε p z| ≤ |1 - gridTest ε p z| + ε
    rw [test,← sub_sub,sub_eq_add_neg _ (ε / 8 * _)]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_neg,abs_mul,abs_of_pos (by positivity : 0 < ε / 8)]
    linarith [mul_le_mul_of_nonneg_left (abs_shift k z) he.le])
  simp only [Pi.add_apply] at h
  rw [integral_add (one.sub ig).abs e, setIntegral_const,measureReal_def,q.volume_closedTile,
    ENNReal.toReal_one,one_smul] at h
  simp only [Pi.sub_apply] at h
  linarith only [h,integral_abs_gridTest_tile q he.le sm hp h₀ h₁]

theorem full_mass (k : ℕ) (he : 0 < ε) (ht : ε ≤ retentionThreshold)
    (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    (∫ z in rect (k + ε) (k + ε), test k ε p z) = (k : ℝ)^2 ∧
    ∀ i, (∫ z in ((integerGrid (k + 1) (k + 1)).tile i).closedTile, test k ε p z) = 1 := by
  have sm : ε ≤ 1 / 1000 := ht.trans (by norm_num [retentionThreshold])
  constructor
  · rw [int_test k (by rw [Packing.volume_rect (by positivity)];exact ENNReal.ofReal_lt_top)
      he ht hp h₀ h₁, integral_gridTest _ he.le (by linarith) hp per h₀,board_shift _ he sm,
      mul_zero,add_zero]
  intro i
  rw [int_test k (by simp) he ht hp h₀ h₁,grid_shift,
    integral_gridTest_grid_tile _ he.le (by linarith) hp per h₀ h₁,mul_zero,add_zero]

theorem tile_gain (he : 0 < ε) (ht : ε ≤ retentionThreshold)
    (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (hz : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hm : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t) (hk : 1 ≤ (k : ℝ))
    (q : UnitSquare) (board : q.closedTile ⊆ rect (k + ε) (k + ε))
    (small : q.inclination ≤ retentionThreshold)
    (tiny : k * q.inclination ^ 2 ≤ 1 / 100000000) :
    1 ≤ ∫ z in q.closedTile, test k ε p z := by
  have kp := zero_lt_one.trans_le hk
  have sm : ε ≤ 1 / 2 := ht.trans (by norm_num [retentionThreshold])
  have hs : q.inclination ≤ 1 / 1000 := small.trans (by norm_num [retentionThreshold])
  obtain ⟨bound,gain⟩ := shift_lower hs (board.trans
    (prod_mono (Icc_subset_Icc_right (add_le_add_right sm (k : ℝ)))
      (Icc_subset_Icc_right (add_le_add_right sm (k : ℝ))))) hk
  rw [int_test k (by simp) he ht hp h₀ h₁]
  by_cases near : nearGridLine q
  · obtain ⟨a,b⟩ := gridTest_signed_margin he ht hp per h₀ h₁ hz hm q small near
    by_cases off : offGridCenter q
    · have s : -(4*q.inclination^2) ≤ ∫ z in q.closedTile, shift k z := by
        apply le_of_mul_le_mul_left _ kp
        linarith only [bound]
      linarith only [b off,mul_le_mul_of_nonneg_left s he.le,
        mul_nonneg he.le (sq_nonneg q.inclination)]
    rw [shift_eq_zero k hs off,mul_zero,add_zero]
    exact a
  have s : 8 * 808 * q.inclination^2 ≤ ∫ z in q.closedTile, shift k z := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [gain near,tiny]
  linarith only [gridTest_deficit_le q he.le sm hp per h₀ h₁,mul_le_mul_of_nonneg_left s he.le]

/-- Beating the grid requires a tile between two inclination thresholds.
The upper cutoff comes from slit stability. The lower one follows from
the column moment and the strict signed margin. -/
theorem intermediate_tile :
    ∃ D > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k^2 < n →
      0 < ε → ε ≤ η → ∀ P : Packing (Fin n) (k + ε) (k + ε),
      ∃ i, (P.tile i).inclination ≤ D * ε ∧
        1 / 100000000 < k * (P.tile i).inclination ^ 2 := by
  obtain ⟨C,δ,hC,hd,comp⟩ := exists_gridCutoff_test_balance
  let K := max AboveInt.slitThresholdConst (4 * 825 * C)
  have hk₀ : AboveInt.slitThresholdConst ≤ K := le_max_left ..
  have h0 : 0 < AboveInt.slitThresholdConst := by norm_num [AboveInt.slitThresholdConst]
  have hK := h0.trans_le hk₀
  let D := 2*K + AboveInt.slitThresholdConst
  have hD : 0 < D := by unfold D; positivity
  have hr : 0 < retentionThreshold := by norm_num [retentionThreshold]
  refine ⟨D,hD,min δ (min retentionThreshold (retentionThreshold/D)),
    lt_min hd (lt_min hr (by positivity)),?_⟩
  intro k n ε hk hn he small P
  obtain ⟨hd',ht⟩ := le_min_iff.mp small
  obtain ⟨hs,hdD⟩ := le_min_iff.mp ht
  obtain ⟨p,hp,per,h₀,h₁,hz,hm⟩ := exists_axial_profile
  obtain ⟨m,b⟩ := pointwise k he hs hp h₀ h₁
  obtain ⟨board,grid⟩ := full_mass k he hs hp per h₀ h₁
  have cut := comp hk₀ he hd' P _ m
    ⟨9,fun z => by rw [abs_of_nonneg (b z).1];exact (b z).2.1⟩
    (fun z => (b z).1) (fun z => (b z).2.2) (by positivity : 0 ≤ 825*ε)
    (fun i => test_cell_l1 _ k he hs hp h₀ h₁)
  simp only [board,grid,sub_self,abs_zero,Finset.sum_const_zero,add_zero] at cut
  have pay : 825 * ε * (C / (K * ε)) ≤ 1 / 4 := by
    have h : 4 * 825 * C ≤ K := le_max_right ..
    field_simp
    linarith only [h]
  by_contra! bad
  have nonpos : ∑ i, gridCutoff K ε (P.tile i) *
      (1 - ∫ z in (P.tile i).closedTile, test k ε p z) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    rcases le_or_gt (P.tile i).inclination (D*ε) with lo|hi
    · have small := lo.trans (show D*ε ≤ retentionThreshold by
        rw [mul_comm]; exact (le_div_iff₀ hD).mp hdD)
      exact mul_nonpos_of_nonneg_of_nonpos (gridCutoff_mem ..).1 (sub_nonpos.mpr
        (tile_gain he hs hp per h₀ h₁ hz hm (by exact_mod_cast hk) _
          (P.contained i) small (bad i lo)))
    rw [gridCutoff_zero hK he _ hi,zero_mul]
  have y : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
  have h : (k : ℝ)^2 < n := by exact_mod_cast hn
  linarith only [cut,h,y,nonpos,mul_le_mul_of_nonneg_right pay y]

end SquarePacking.WastedSpace.OrientationThreshold
