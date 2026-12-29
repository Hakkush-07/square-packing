module

public import SquarePacking.Deficiency.LocalEstimates.Band
public import SquarePacking.Deficiency.LocalEstimates.Moments
public import SquarePacking.Deficiency.LocalEstimates.Restriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retaining the quadratic mass in finitely many strips

Discard the marked vertical strips and the columns with a large line
budget. On the remaining columns the same horizontal strips work for
both walls, even before choosing the endpoints of the primitives.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

private theorem energy_split {g : Point → ℝ} {S Z : Set Point} {u v : ℝ}
    (mg : Measurable g) (ms : MeasurableSet S) (mz : MeasurableSet Z)
    (h : ∀ p ∈ S, g p ∈ Icc 0 v ∧ (u ≤ g p → p ∈ Z)) :
    (∫⁻ p in S, ENNReal.ofReal (g p ^ 2)) ≤
      (∫⁻ p, ENNReal.ofReal (min (g p) u ^ 2)) + ENNReal.ofReal (v ^ 2) * volume Z := by
  have low : Measurable (fun p => ENNReal.ofReal (min (g p) u ^ 2)) :=
    ((mg.min measurable_const).pow_const _).ennreal_ofReal
  rw [← setLIntegral_const, ← lintegral_indicator mz, ← lintegral_add_left low]
  apply le_trans _ (setLIntegral_le_lintegral S _)
  apply setLIntegral_mono' ms
  intro p hp
  obtain ⟨size, high⟩ := h p hp
  rcases le_total (g p) u with a | b
  · rw [min_eq_left a]
    exact le_self_add
  rw [indicator_of_mem (high b)]
  exact le_add_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ size.1 size.2 2))

private theorem extend {L : ℝ} (hl : 0 ≤ L) {Z : Set Point} (mz : MeasurableSet Z) :
    ∃ W : Set Point, MeasurableSet W ∧ volume W ≤ volume Z + ENNReal.ofReal (10 * L) ∧
      ∀ p ∈ Icc 0 L ×ˢ Icc (-5) (L + 5), p ∉ W → p ∈ rect L L ∧ p ∉ Z := by
  let ends := Icc (-5 : ℝ) 0 ∪ Icc L (L + 5)
  refine ⟨Z ∪ (Icc 0 L ×ˢ ends),
    mz.union (measurableSet_Icc.prod (measurableSet_Icc.union measurableSet_Icc)), ?_, ?_⟩
  · apply (measure_union_le ..).trans
    apply add_le_add le_rfl
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    apply (mul_le_mul_right (measure_union_le ..) _).trans
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by norm_num) (by linarith),
      ← ENNReal.ofReal_mul hl]
    exact le_of_eq (congrArg _ (by ring))
  intro p hp out
  have side : p.2 ∉ ends := fun h => out (Or.inr ⟨hp.1, h⟩)
  exact ⟨⟨hp.1, le_of_not_ge fun h => side (Or.inl ⟨hp.2.1, h⟩),
    le_of_not_ge fun h => side (Or.inr ⟨h, hp.2.2⟩)⟩, fun h => out (Or.inl h)⟩

/-- A finite bound for the omitted energy on the whole padded board.
For d²R = 1 the middle-band contribution is at most C κ K² X.
The tails cost O(√α X + n/E⁴) and the two end margins cost 10 L (K d)². -/
theorem axis_energy :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∃ C > (0 : ℝ),
    ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {E e δ κ K : ℝ}, P.waste ≤ E → 1 ≤ E → 0 < e → e ≤ 1 → 1 ≤ E * (α * e) →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle → C * e ≤ κ → κ ≤ 1 → 1 ≤ κ * (E * e) →
    0 < K → (K + α) * e ^ 2 ≤ δ / 2 → (K + α) ^ 2 * e ^ 2 ≤ α →
    ∀ dir : TransportDirection,
    let d := e ^ 2
    let R := E / e
    let X := E / d
    let tile := P.pinwheelCompletion
    let g := magnitude tile δ dir
    ∃ (H : Finset ℤ) (U : Set ℝ), (H.card : ℝ) * κ ≤ C ∧ MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (B * X / K + C / κ * R) ∧
      (∀ x ∉ U, (∃ w, RegularLine (traceLine tile δ dir x) w (K * d) L) ∧
        ∀ t, g (x, t) = |traceLine tile δ dir x t| ∧ g (x, t) ≤ K * d) ∧
      (∫⁻ p in (Icc 0 L \ U) ×ˢ (Icc (-5) (L + 5) \ cells R H), ENNReal.ofReal (g p ^ 2)) ≤
        ENNReal.ofReal (16 * n / E ^ 4 + A * E ^ 2 * (Real.sqrt (3 * α) * e) +
          (K * d) ^ 2 * (C * κ * R * X + 10 * L)) := by
  obtain ⟨A, ha, moments⟩ := lower_moments
  obtain ⟨B, hb, restrict⟩ := line_restriction
  refine ⟨A, B, ha, hb, ?_⟩
  intro α pa sa
  obtain ⟨C, hc, cover⟩ := middle_band pa sa
  refine ⟨C, hc, ?_⟩
  intro n L P hl E e δ κ K he large pe se big cut hs small sk room pk cap tiny dir d R X tile g
  have positive := zero_lt_one.trans_le large
  have pd : 0 < d := sq_pos_of_pos pe
  have pr : 0 < R := div_pos positive pe
  have px : 0 < X := div_pos positive pd
  have hκ := (mul_pos hc pe).trans_le small
  have hp : 0 < δ := by linarith
  have bound : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have gap : K * d < δ := by unfold d; nlinarith [mul_pos pa (sq_pos_of_pos pe)]
  obtain ⟨V₀, H₀, Z₀, nv₀, nh₀, mz₀, cz₀, fit⟩ := cover P hl he pe se big cut hs small sk room
  let V := match dir with | .vertical => V₀ | .horizontal => H₀
  let H := match dir with | .vertical => H₀ | .horizontal => V₀
  have nv : (V.card : ℝ) * κ ≤ C := by
    cases dir
    · exact nv₀
    · exact nh₀
  have nh : (H.card : ℝ) * κ ≤ C := by
    cases dir
    · exact nh₀
    · exact nv₀
  let Z := dir.physical ⁻¹' Z₀
  have mz : MeasurableSet Z := dir.physical.continuous.measurable mz₀
  have cz : volume Z ≤ ENNReal.ofReal (C * κ * R * X) :=
    ((Charging.physical_volume dir).measure_preimage mz₀.nullMeasurableSet).le.trans cz₀
  obtain ⟨U, mu, cu, lines⟩ := restrict P hl (mul_pos pk pd) gap bound dir
  have m := mu.union (cells_measurable R V)
  refine ⟨H, U ∪ cells R V, nh, m, ?_, ?_, ?_⟩
  · apply (measure_union_le ..).trans
    rw [cells_volume pr, ENNReal.ofReal_add (by positivity) (by positivity)]
    apply add_le_add (cu.trans ?_) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_div_iff₀ hκ).mpr nv) pr.le))
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hb.le) (mul_pos pk pd).le).trans_eq (by unfold X; field_simp))
  · intro x out
    have h := lines x (fun m => out (Or.inl m))
    exact ⟨h.1, fun t => ⟨(h.2 t).1, (h.2 t).2.1⟩⟩
  obtain ⟨W, mw, cw, inside⟩ := extend hl mz
  have mg : Measurable g :=
    ((field_regular (P.pinwheelCompletion_disjoint hl hl) hp bound).1.comp
      dir.physical.continuous).norm.measurable
  have size : Real.sqrt (3 * α) * e ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) se).trans (Real.sqrt_le_one.mpr (by linarith))
  have low : (∫⁻ p, ENNReal.ofReal (min (g p) ((Real.sqrt (3 * α) * e) ^ 2) ^ 2)) ≤
      ENNReal.ofReal (16 * n / E ^ 4 + A * E ^ 2 * (Real.sqrt (3 * α) * e)) := by
    have raw := (moments P hl he large hp bound (by positivity) size).2
    cases dir
    · exact raw
    · rw [Measure.volume_eq_prod] at raw ⊢
      exact (lintegral_prod_swap (fun p : Point =>
        ENNReal.ofReal (min ‖capField tile δ p‖ ((Real.sqrt (3 * α) * e) ^ 2) ^ 2))).le.trans raw
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 * α)] at low
  apply (energy_split (u := 3 * α * d) (v := K * d) mg
    ((measurableSet_Icc.diff m).prod (measurableSet_Icc.diff (cells_measurable R H))) mw ?_).trans
  · apply (add_le_add low (mul_le_mul_right (cw.trans (add_le_add cz le_rfl)) _)).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  intro p h
  have hi : g p ≤ K * d := ((lines p.1 (fun h' => h.1.2 (Or.inl h'))).2 p.2).2.1
  refine ⟨⟨norm_nonneg _, hi⟩, ?_⟩
  intro lo
  by_contra out
  obtain ⟨board, away⟩ := inside p ⟨h.1.1, h.2.1⟩ out
  have board' : dir.physical p ∈ rect L L := by
    cases dir
    · exact board
    · exact ⟨board.2, board.1⟩
  have either := fit (dir.physical p) board' away cap tiny ⟨lo, hi⟩
  have hit : p.1 ∈ cells R V ∨ p.2 ∈ cells R H := by
    cases dir
    · exact either
    · exact either.symm
  exact hit.elim (fun a => h.1.2 (Or.inr a)) h.2.2

/-- Vertical section form of the strip estimate. -/
theorem strip_energy {α : ℝ} (pa : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
    ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {E e δ κ K : ℝ}, P.waste ≤ E → 1 ≤ E → 0 < e → e ≤ 1 → 1 ≤ E * (α * e) →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle → C * e ≤ κ → κ ≤ 1 → 1 ≤ κ * (E * e) →
    0 < K → (K + α) * e ^ 2 ≤ δ / 2 → (K + α) ^ 2 * e ^ 2 ≤ α →
    let d := e ^ 2
    let R := E / e
    let X := E / d
    let tile := P.pinwheelCompletion
    let g := fun p => ‖capField tile δ p‖
    ∃ (H : Finset ℤ) (U : Set ℝ), (H.card : ℝ) * κ ≤ C ∧ MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (B * X / K + C / κ * R) ∧
      (∀ x ∉ U, (∃ w, RegularLine (traceLine tile δ .vertical x) w (K * d) L) ∧
        ∀ t, g (x, t) = |signedField tile δ (x, t)| ∧ g (x, t) ≤ K * d) ∧
      (∫⁻ p in (Icc 0 L \ U) ×ˢ (Icc (-5) (L + 5) \ cells R H), ENNReal.ofReal (g p ^ 2)) ≤
        ENNReal.ofReal (16 * n / E ^ 4 + A * E ^ 2 * (Real.sqrt (3 * α) * e) +
          (K * d) ^ 2 * (C * κ * R * X + 10 * L)) := by
  obtain ⟨A, B, ha, hb, bands⟩ := axis_energy
  obtain ⟨C, hc, energy⟩ := bands pa sa
  refine ⟨A, B, C, ha, hb, hc, ?_⟩
  intro n L P hl E e δ κ K he large pe se big cut hs small sk room pk cap tiny
  exact energy P hl he large pe se big cut hs small sk room pk cap tiny .vertical

end SquarePacking.Deficiency.LocalEstimates
