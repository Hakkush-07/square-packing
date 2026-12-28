module

public import SquarePacking.Covering.Restricted.Bounded

/-! # A periodic cover supported on thin vertical strips

At side k-α the open board contains k-1 whole strips of width α.
In the intrinsic coordinates of a tile each horizontal fiber sees a
period minus at most 1-cos θ. This example detects the boundary term
α q² in the restricted-angle theorem, even when L is much less than q².
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering.Restricted

def strips (α : ℝ) : Set ℝ := ⋃ j : ℤ, Icc (j - α) (j : ℝ)

theorem strips_measurable (α : ℝ) : MeasurableSet (strips α) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc

variable {α c ε L q : ℝ} {k : ℕ}

/-- At most two consecutive strips are needed. The parameter x is
the left endpoint of the projected unit fiber. -/
private theorem fiber (ha : 0 < α) (small : α < 1) (hc : 0 < c) (le : c ≤ 1) (x : ℝ) :
    ENNReal.ofReal (α + c - 1) ≤
      volume {u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) | x + c * (u + 1 / 2) ∈ strips α} := by
  let j := ⌈x⌉
  let v := (j : ℝ) - x
  have vl : 0 ≤ v := sub_nonneg.mpr (Int.le_ceil x)
  have vh : v < 1 := by unfold v j; linarith [Int.ceil_lt_add_one x]
  let I (z : ℝ) := Icc (max 0 (z - α) / c - 1 / 2) (min c z / c - 1 / 2)
  have sub (n : ℤ) : I (n - x) ⊆
      {u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) | x + c * (u + 1 / 2) ∈ strips α} := by
    intro u hu
    have lo := (div_le_iff₀ hc).mp (sub_le_iff_le_add.mp hu.1)
    have hi := (le_div_iff₀ hc).mp (le_sub_iff_add_le.mp hu.2)
    have lower := max_le_iff.mp lo
    have upper := le_min_iff.mp hi
    refine ⟨⟨?_, ?_⟩, mem_iUnion.mpr ⟨n, ?_, ?_⟩⟩
    · nlinarith [lower.1]
    · nlinarith [upper.1]
    · linarith [lower.2]
    · linarith [upper.2]
  have dis : Disjoint (I v) (I (v + 1)) := by
    refine disjoint_left.mpr fun u h h' => ?_
    have lo := (div_le_iff₀ hc).mp (sub_le_iff_le_add.mp h'.1)
    have hi := (le_div_iff₀ hc).mp (le_sub_iff_add_le.mp h.2)
    linarith [(max_le_iff.mp lo).2, (le_min_iff.mp hi).2]
  have len (z : ℝ) :
      ENNReal.ofReal (max (min c z - max 0 (z - α)) 0) ≤ volume (I z) := by
    unfold I
    rw [Real.volume_Icc]
    by_cases h : min c z ≤ max 0 (z - α)
    · rw [max_eq_right (sub_nonpos.mpr h), ENNReal.ofReal_zero]
      exact bot_le
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr (le_of_not_ge h)) le]
  refine le_trans ?_ (measure_mono (union_subset (sub j) (show I (v + 1) ⊆ _ by
    rw [show v + 1 = (↑(j + 1 : ℤ) : ℝ) - x by unfold v; push_cast; ring]
    exact sub _)))
  rw [measure_union dis measurableSet_Icc]
  refine le_trans ?_ (add_le_add (len v) (len (v + 1)))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le ..)
  grind

/-- The same area estimate holds at every center, including the upright orientation. -/
theorem strip_area (ha : 0 < α) (small : α < 1) (t : UnitSquare)
    (tilt : sine (orientation t.angle) ≤ ε) :
    ENNReal.ofReal (α - ε ^ 2) ≤ volume (t.closedTile ∩ (strips α ×ˢ univ)) := by
  let θ := orientation t.angle
  let c := cosine θ
  let x (y : ℝ) := t.center.1 - y * Real.sin t.canonical.angle - c / 2
  let S := {z : Point | z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
    x z.2 + c * (z.1 + 1 / 2) ∈ strips α}
  have meas : MeasurableSet S := (measurableSet_Icc.prod measurableSet_Icc).inter
    ((strips_measurable α).preimage (f := fun z : Point => x z.2 + c * (z.1 + 1 / 2))
      (by unfold x; fun_prop))
  have eq : t.closedTile ∩ (strips α ×ˢ univ) = t.canonical.coord ⁻¹' S := by
    ext p
    have id : x (t.canonical.coord p).2 + c * ((t.canonical.coord p).1 + 1 / 2) = p.1 := by
      have e := congrArg Prod.fst (t.canonical.verticalLine_coord p)
      change t.center.1 + (t.canonical.coord p).1 * c -
        (t.canonical.coord p).2 * Real.sin t.canonical.angle = p.1 at e
      unfold x
      linarith
    rw [← t.closedTile_canonical]
    simp only [UnitSquare.closedTile, S, mem_inter_iff, mem_preimage, mem_ofPred_eq, id, mem_prod,
      mem_univ, and_true]
  have hc : 0 < c := by unfold c; linarith [(cosine_bounds θ).1]
  have le : c ≤ 1 := (cosine_bounds θ).2.1
  have bound : α - ε ^ 2 ≤ α + c - 1 := by
    have sq : sine θ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) tilt 2
    have circle : c ^ 2 + sine θ ^ 2 = 1 := unit_circle θ
    nlinarith
  rw [eq, t.canonical.measurePreserving_coord.measure_preimage meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply_symm meas]
  let J := Icc (-(1 / 2 : ℝ)) (1 / 2)
  calc
    _ = ∫⁻ y : ℝ, J.indicator (fun _ => ENNReal.ofReal (α - ε ^ 2)) y := by
      unfold J
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
      norm_num
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      by_cases h : y ∈ J
      · rw [indicator_of_mem h]
        exact (ENNReal.ofReal_le_ofReal bound).trans ((fiber ha small hc le (x y)).trans
          (measure_mono (fun _ hu => ⟨⟨hu.1, h⟩, hu.2⟩)))
      rw [indicator_of_notMem h]
      exact bot_le

private theorem width (hk : 1 ≤ k) (ha : 0 < α) :
    volume.real (Ioo 0 ((k : ℝ) - α) ∩ strips α) ≤ (k - 1 : ℝ) * α := by
  let I (i : ℕ) := Icc (i - α) (i : ℝ)
  have sub : Ioo 0 ((k : ℝ) - α) ∩ strips α ⊆ ⋃ i ∈ Finset.Ico 1 k, I i := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx.2
    have lo : (0 : ℝ) < j := hx.1.1.trans_le hj.2
    have hi : (j : ℝ) < k := by linarith [hj.1, hx.1.2]
    have jl : 0 < j := by exact_mod_cast lo
    have ju : j < k := by exact_mod_cast hi
    refine mem_iUnion₂.mpr ⟨j.toNat, Finset.mem_Ico.mpr (by omega), ?_⟩
    have eq : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg jl.le
    simpa only [I, eq] using hj
  have fin : volume (⋃ i ∈ Finset.Ico 1 k, I i) ≠ ⊤ :=
    ((Finset.Ico 1 k).isCompact_biUnion (f := I) (fun _ _ => isCompact_Icc)).measure_lt_top.ne
  refine (measureReal_mono sub fin).trans ((measureReal_biUnion_finset_le _ I).trans_eq ?_)
  simp [I, Real.volume_real_Icc, max_eq_left ha.le, Nat.cast_sub hk]

/-- Give each strip area density 1/(α-ε²). No finite list assumption is needed. -/
theorem strip_saving (hk : 1 ≤ k) (ha : ε ^ 2 < α) (small : α < 1) :
    let L := (k : ℝ) - α
    L * (α * (1 - α) - L * ε ^ 2) / (α - ε ^ 2) ≤ saving L (angles ε) := by
  intro L
  have ap : 0 < α := (sq_nonneg _).trans_lt ha
  have lp : 0 < L := sub_pos.mpr (small.trans_le (by exact_mod_cast hk))
  let S := (Ioo 0 L ∩ strips α) ×ˢ Ioo 0 L
  let μ : Measure Point := volume.restrict S
  have finite : volume S ≠ ⊤ := by
    have sub : S ⊆ Icc 0 L ×ˢ Icc 0 L := fun _ h =>
      ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.2⟩
    exact (lt_of_le_of_lt (measure_mono sub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have : IsFiniteMeasure μ := ⟨by unfold μ; rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have pos := sub_pos.mpr ha
  let w := ((α - ε ^ 2)⁻¹).toNNReal
  have hw : (w : ℝ) = (α - ε ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have cov : Covers L (angles ε) (w • μ) := by
    intro t ht
    have eq : t.closedTile ∩ S = t.closedTile ∩ (strips α ×ˢ univ) := by
      ext p
      exact ⟨fun h => ⟨h.1, h.2.1.2, trivial⟩,
        fun h => ⟨h.1, ⟨(ht.1 h.1).1, h.2.1⟩, (ht.1 h.1).2⟩⟩
    rw [measureReal_nnreal_smul_apply, hw, le_inv_mul_iff₀ pos, mul_one]
    unfold μ
    rw [measureReal_restrict_apply t.isClosed_closedTile.measurableSet, eq, measureReal_def]
    have fin := measure_ne_top (volume.restrict S) t.closedTile
    rw [Measure.restrict_apply t.isClosed_closedTile.measurableSet, eq] at fin
    exact (ENNReal.toReal_ofReal pos.le).symm.le.trans
      (ENNReal.toReal_mono fin (strip_area ap small t ht.2))
  have mass : μ.real univ ≤ (k - 1 : ℝ) * α * L := by
    unfold μ S
    rw [measureReal_restrict_apply_univ, Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_Ioo, sub_zero, max_eq_left lp.le]
    exact mul_le_mul_of_nonneg_right (width hk ap) lp.le
  unfold saving
  rw [le_sub_comm]
  refine (budget_le cov).trans ((measureReal_mono (subset_univ _)).trans ?_)
  rw [measureReal_nnreal_smul_apply, hw]
  refine (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ (α - ε ^ 2)⁻¹)).trans_eq ?_
  field_simp
  unfold L
  ring

/-- Take the board side just below the integer part of α q²/4. -/
theorem strip_example (hq : 16 ≤ q) (large : 1 ≤ α * q) (small : α ≤ 1 / 2) :
    let k := ⌊α * q ^ 2 / 4⌋₊
    let L := (k : ℝ) - α
    1 ≤ k ∧ α * q ^ 2 / 8 ≤ L ∧ L ≤ α * q ^ 2 / 4 ∧
      L / 4 ≤ saving L (angles (1 / q)) := by
  intro k L
  have qp : 0 < q := by linarith
  have ap : 0 < α := pos_of_mul_pos_left (by linarith : 0 < α * q) qp.le
  have big : 16 ≤ α * q ^ 2 := by linarith only [hq, mul_le_mul_of_nonneg_right large qp.le]
  have lo : α * q ^ 2 / 4 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : (k : ℝ) ≤ α * q ^ 2 / 4 := Nat.floor_le (by positivity)
  have hk : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have left : α * q ^ 2 / 8 ≤ L := by unfold L; linarith
  have right : L ≤ α * q ^ 2 / 4 := by unfold L; linarith
  have lp : 0 < L := lt_of_lt_of_le (by positivity) left
  have ok : (1 / q) ^ 2 < α := by field_simp; linarith
  refine ⟨hk, left, right, le_trans ?_ (strip_saving hk ok (by linarith))⟩
  change L / 4 ≤ L * (α * (1 - α) - L * (1 / q) ^ 2) / (α - (1 / q) ^ 2)
  have term : L * (1 / q) ^ 2 ≤ α / 4 := by field_simp; linarith
  rw [le_div_iff₀ (sub_pos.mpr ok), div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 / q)]) lp.le

private theorem restrict_saving {X Y : ℝ} (Θ : Set Real.Angle) (hx : 0 < X) (le : X ≤ Y) :
    saving Y Θ - (Y ^ 2 - X ^ 2) ≤ saving X Θ := by
  obtain ⟨μ, fin, cov, eq⟩ := (minimum_cover (hx.le.trans le) Θ).1
  have sub : board X ⊆ board Y := prod_mono (Ioo_subset_Ioo le_rfl le) (Ioo_subset_Ioo le_rfl le)
  have test : Covers X Θ μ := fun t ht => cov t ⟨ht.1.trans sub, ht.2⟩
  unfold saving
  linarith only [eq, (budget_le test).trans (measureReal_mono sub (μ := μ))]

/-- Matching lower bound at each offset. The integer part can depend on q and α. -/
theorem sharp_offset (hq : 16 ≤ q) (ha : 0 ≤ α) (small : α ≤ 1 / 2) :
    ∃ k : ℕ, 1 ≤ k ∧ (q + α * q ^ 2) / 64 ≤ saving (k - α : ℝ) (angles (1 / q)) := by
  rcases le_total 1 (α * q) with large | tiny
  · obtain ⟨hk, lo, _, lower⟩ := strip_example hq large small
    exact ⟨_, hk, by linarith [mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ q)]⟩
  let k := ⌊q / 2⌋₊
  have lo : q / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : (k : ℝ) ≤ q / 2 := Nat.floor_le (by positivity)
  have hk : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have le := restrict_saving (angles (1 / q)) (show 0 < (k : ℝ) - α by linarith)
    (sub_le_self _ ha)
  have bound : q / 8 ≤ saving k (angles (1 / q)) := sharp_integer (by linarith)
  exact ⟨k, hk, by linarith [mul_le_mul_of_nonneg_left hi ha, sq_nonneg α,
    mul_le_mul_of_nonneg_right tiny (by linarith : 0 ≤ q)]⟩

/-- No uniform constant can replace α q² by α L on short boards.
Take q = t² and α = 1/t, with t arbitrarily large. -/
theorem short_board (C : ℝ) (hc : 0 ≤ C) :
    ∃ (q α : ℝ) (k : ℕ), 16 ≤ q ∧ 0 < α ∧ α ≤ 1 / 2 ∧
      1 ≤ (k : ℝ) - α ∧ (k : ℝ) - α < q ^ 2 ∧
      C * (q + α * (k - α)) < saving (k - α : ℝ) (angles (1 / q)) := by
  let t := 41 * C + 4
  have ht : 4 ≤ t := by unfold t; linarith
  have tp : 0 < t := by linarith
  have hq : 16 ≤ t ^ 2 := by nlinarith
  have cap : 1 / t ≤ 1 / 2 := by gcongr; linarith
  have large : 1 ≤ 1 / t * t ^ 2 := by field_simp; linarith
  let k := ⌊1 / t * (t ^ 2) ^ 2 / 4⌋₊
  let L := (k : ℝ) - 1 / t
  obtain ⟨_, lo, hi, loss⟩ := strip_example hq large cap
  have eq : 1 / t * (t ^ 2) ^ 2 = t ^ 3 := by field_simp
  change 1 / t * (t ^ 2) ^ 2 / 8 ≤ L at lo
  change L ≤ 1 / t * (t ^ 2) ^ 2 / 4 at hi
  rw [eq] at lo hi
  have big : 64 ≤ t ^ 3 := by nlinarith [mul_le_mul hq ht (by norm_num) (by positivity)]
  have upper : 1 / t * L ≤ t ^ 2 / 4 := by field_simp; linarith
  refine ⟨t ^ 2, 1 / t, k, hq, by positivity, cap, ?_, ?_, ?_⟩
  · change 1 ≤ L
    linarith
  · change L < (t ^ 2) ^ 2
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t ^ 3 by positivity)]
  · refine lt_of_lt_of_le ?_ loss
    change C * (t ^ 2 + 1 / t * L) < L / 4
    linarith only [lo, mul_le_mul_of_nonneg_left upper hc,
      mul_lt_mul_of_pos_right (show 40 * C < t by unfold t; linarith) (sq_pos_of_pos tp)]

/-- The supremum over integer parts has order q + α q², uniformly
for 0 ≤ α ≤ 1/2. Only the upper bound uses the analytic estimates. -/
theorem offset_order {A B : ℝ} (hb : 1 ≤ B) (est : Estimates B)
    (ha : 1 ≤ A) (arcs : ArcEstimates (uniform B) A)
    (hq : 16 ≤ q) (pos : 0 ≤ α) (small : α ≤ 1 / 2) :
    (∃ k : ℕ, 1 ≤ k ∧ (q + α * q ^ 2) / 64 ≤ saving (k - α : ℝ) (angles (1 / q))) ∧
    ∀ k : ℕ, 1 ≤ k → saving (k - α : ℝ) (angles (1 / q)) ≤ near A * (q + α * q ^ 2) := by
  refine ⟨sharp_offset hq pos small, fun k hk => ?_⟩
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq' : 2 ≤ q := by linarith
  simpa only [sub_sub_cancel] using below_integer ha arcs hq' (rectangle hb est hq')
    (show 0 < (k : ℝ) - α by linarith) (sub_le_self _ pos)

end SquarePacking.Covering.Restricted
