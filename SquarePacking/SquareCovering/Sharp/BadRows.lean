module

public import SquarePacking.SquareCovering.Sharp.RowChange
import Mathlib.Tactic.Linarith

/-! # Excluding a small set of rows with too little energy -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

open Control Rigidity

variable {n m : ℕ} {t : Fin n → UnitSquare} {L T δ q : ℝ} {f : Point → ℝ}

/-- Include the null sets for all line estimates before selecting rows. -/
theorem discard_rows (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L) (ht : 0 < T) :
    ∃ B : Set ℝ, MeasurableSet B ∧ volume B ≠ ⊤ ∧ T * volume.real B ≤ ∫ p, f p ∧
      ∀ y ∈ Icc 0 L, y ∉ B → Integrable (fun x => f (x, y)) ∧ row f y ≤ T ∧
        ∀ x, meshTilt t L (x, y) ≤ T := by
  have hi : Integrable f ((volume : Measure ℝ).prod volume) := h.integrable
  let r := h.rows.1.aestronglyMeasurable.mk (row f)
  have mr : Measurable r := h.rows.1.aestronglyMeasurable.measurable_mk
  have eq : row f =ᵐ[volume] r := h.rows.1.aestronglyMeasurable.ae_eq_mk
  have all := (hi.prod_left_ae.and (row_bound h hl c)).and eq
  obtain ⟨Z, sub, mz, z⟩ := exists_measurable_superset_of_null (ae_iff.mp all)
  let P := Icc 0 L ∩ {y | T ≤ r y}
  have mp : MeasurableSet P := measurableSet_Icc.inter (measurableSet_le measurable_const mr)
  have fin : volume P < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left) measure_Icc_lt_top
  refine ⟨P ∪ Z, mp.union mz, (measure_union_lt_top fin (by rw [z]; simp)).ne, ?_, ?_⟩
  · have bound : ∀ᵐ y ∂volume.restrict P, T ≤ row f y := by
      filter_upwards [ae_restrict_mem mp, ae_restrict_of_ae eq] with y hy e
      exact (show T ≤ r y from hy.2).trans_eq e.symm
    have a := (integral_mono_ae
      (integrableOn_const (C := T) (ne_top_of_le_ne_top measure_Icc_lt_top.ne
        (measure_mono (show P ⊆ Icc 0 L from inter_subset_left)))) h.rows.1.integrableOn
      bound).trans (setIntegral_le_integral h.rows.1 (ae_of_all _ h.row_nonneg))
    rw [setIntegral_const, smul_eq_mul, h.rows.2] at a
    have zero : volume.real Z = 0 := by simp [measureReal_def, z]
    linarith only [a, mul_le_mul_of_nonneg_left (measureReal_union_le (μ := volume) P Z) ht.le,
      congrArg (T * ·) zero]
  intro y hy keep
  have good := not_not.mp (mt (fun e => sub (a := y) e) (fun e => keep (Or.inr e)))
  have cheap : row f y ≤ T := by
    rw [show row f y = r y from good.2]
    exact le_of_not_ge (fun e => keep (Or.inl ⟨hy, e⟩))
  exact ⟨good.1.1, cheap, fun x => (good.1.2 x).trans cheap⟩

/-- Every bad row of low cost away from the end belongs to one of
two families of blocks. Test all cheap blocks containing such a row
with one Lipschitz cutoff. -/
theorem bad_blocks (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 < L)
    (de : δ = ⌈L⌉₊ - L) (ht : 0 < T) (hm : 0 < (m : ℝ))
    (drift : 4 * T ^ 2 * m ≤ q * δ) :
    ∃ B : Set ℝ, MeasurableSet B ∧ volume B ≠ ⊤ ∧
      (∃ b : ℝ, volume.real B ≤ m + (∫ p, f p) / T + 2 * b ∧
        q * δ * b ≤ 4 * T * m * (∫ p, f p) + 2 * (n - L ^ 2) + 4 * (∫ p, f p) +
          2 * δ * (4 / m) * (L * (∫ p, f p) + (n - L ^ 2))) ∧
      ∀ y ∈ Icc 0 L, y ∉ B → (∀ x, meshTilt t L (x, y) ≤ T) →
        (1 - 2 * q) * δ ≤ rowCost t L y := by
  classical
  let N := ⌊L / m⌋₊
  let J := Finset.range N
  let a (j : ℕ) := ∫ u in block m j, row f u
  let cheap := J.filter fun j => a j ≤ T * m
  let bad (j : ℕ) := ∃ z ∈ block m j, (∀ x, meshTilt t L (x, z) ≤ T) ∧
    rowCost t L z ≤ (1 - 2 * q) * δ
  let s := cheap.filter bad
  have le : (N : ℝ) * m ≤ L :=
    (le_div_iff₀ hm).mp (Nat.floor_le (by positivity))
  have rem : L < (N + 1 : ℝ) * m := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  have inside (j : ℕ) (hj : j ∈ s) : block m j ⊆ Icc 0 L := by
    have hj' : j ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have k : (j : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_range.mp hj')
    intro y hy
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) hm.le).trans hy.1.le, by
      linarith only [le, hy.2, mul_le_mul_of_nonneg_right k hm.le]⟩
  have price := selected_price h c hl de ht hm drift (s := s)
    (fun _ hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
    (fun _ hj => (Finset.mem_filter.mp hj).2)
  let U (v : Finset ℕ) := ⋃ j ∈ v, block m j
  have mu (v) : MeasurableSet (U v) :=
    v.measurableSet_biUnion fun _ _ => measurableSet_Ioc
  have mass (v) : volume.real (U v) ≤ v.card * (m : ℝ) := by
    simpa only [block_mass hm, Finset.sum_const, nsmul_eq_mul] using
      measureReal_biUnion_finset_le (μ := volume) v (block m)
  let A := J \ cheap
  have lost : volume.real (U A) ≤ (∫ p, f p) / T := by
    have high (j : ℕ) (hj : j ∈ A) : T * m ≤ a j := by
      obtain ⟨e, out⟩ := Finset.mem_sdiff.mp hj
      exact le_of_not_ge fun v => out (Finset.mem_filter.mpr ⟨e, v⟩)
    have paid := (Finset.sum_le_sum high).trans (sum_blocks_le hm h.rows.1 h.row_nonneg _)
    rw [h.rows.2, Finset.sum_const, nsmul_eq_mul] at paid
    rw [le_div_iff₀ ht]
    linarith only [paid, mul_le_mul_of_nonneg_right (mass A) ht.le]
  let R := Ioc ((N : ℝ) * m) L ∪ {0}
  have mr : MeasurableSet R := measurableSet_Ioc.union (measurableSet_singleton _)
  have tail : volume.real R ≤ m := by
    have v := measureReal_union_le (μ := volume) (Ioc ((N : ℝ) * m) L) {0}
    rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr le),
      show volume.real ({0} : Set ℝ) = 0 by simp [measureReal_def]] at v
    unfold R
    linarith only [v, rem]
  have fu (v) : volume (U v) < ⊤ :=
    measure_biUnion_lt_top v.finite_toSet (fun _ _ => measure_Ioc_lt_top)
  have fr : volume R < ⊤ := measure_union_lt_top measure_Ioc_lt_top (by simp)
  refine ⟨R ∪ U A ∪ U s, (mr.union (mu _)).union (mu _),
    (measure_union_lt_top (measure_union_lt_top fr (fu _)) (fu _)).ne, ⟨_, ?_, price⟩, ?_⟩
  · linarith only [measureReal_union_le (μ := volume) (R ∪ U A) (U s),
      measureReal_union_le (μ := volume) R (U A), tail, lost, mass s, cutoff_mass hm inside]
  intro y hy out low
  have py : 0 < y := hy.1.lt_of_ne (fun e => out (Or.inl (Or.inl (Or.inr e.symm))))
  have endy : y ≤ N * (m : ℝ) := le_of_not_gt fun e =>
    out (Or.inl (Or.inl (Or.inl ⟨e, hy.2⟩)))
  let j := ⌈y / m⌉₊ - 1
  have eq : j + 1 = ⌈y / m⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
  have mem : j ∈ J := Finset.mem_range.mpr (show j + 1 ≤ N by
    rw [eq]; exact Nat.ceil_le.mpr ((div_le_iff₀ hm).mpr endy))
  have e : y ∈ block m j := by
    have left : (j : ℝ) * m < y := (lt_div_iff₀ hm).mp (Nat.lt_ceil.mp (by omega))
    have right := (div_le_iff₀ hm).mp (Nat.le_ceil (y / m))
    rw [← eq, Nat.cast_add, Nat.cast_one] at right
    exact ⟨left, by linarith only [right]⟩
  have cj : j ∈ cheap := by
    by_contra ne
    exact out (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_sdiff.mpr ⟨mem, ne⟩, e⟩)))
  exact le_of_not_ge fun neg =>
    out (Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨cj, y, e, low, neg⟩, e⟩))

end SquarePacking.SquareCovering.Sharp
