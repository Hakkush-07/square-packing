module

public import SquarePacking.Deficiency.Rectangle.Moments
public import SquarePacking.Deficiency.LocalEstimates.Band
public import SquarePacking.Deficiency.LocalEstimates.Restriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Capturing vertical energy in finitely many horizontal strips

The number of strips and the width of the discarded columns use only
the waste scales. The energy bound includes the entire exterior of the
board on the retained columns.
-/

public section

open Set MeasureTheory
open scoped ENNReal
open SquarePacking.WastedSpace.SharpWaste SquarePacking.WastedSpace.SharpWaste.Spans

namespace SquarePacking.Deficiency.Rectangle

open LocalEstimates

private theorem split_energy {g : Point → ℝ} {S Z : Set Point} {v : ℝ}
    (ms : MeasurableSet S) (mz : MeasurableSet Z) (h : ∀ p ∈ S, g p ∈ Icc 0 v) :
    (∫⁻ p in S, ENNReal.ofReal (g p ^ 2)) ≤
      (∫⁻ p, ENNReal.ofReal ((S \ Z).indicator g p ^ 2)) + ENNReal.ofReal (v ^ 2) * volume Z := by
  rw [← setLIntegral_const, ← lintegral_indicator mz,
    ← lintegral_add_right _ (measurable_const.indicator mz)]
  apply le_trans _ (setLIntegral_le_lintegral S _)
  apply setLIntegral_mono' ms
  intro p hp
  by_cases hz : p ∈ Z
  · rw [indicator_of_mem hz]
    exact le_add_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h p hp).1 (h p hp).2 2))
  rw [indicator_of_mem (show p ∈ S \ Z from ⟨hp, hz⟩)]
  exact le_self_add

/-- The low-angle constant is chosen before α, and the strip constant
before κ and K. The height only enters the additive error. -/
theorem padded_energy :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∃ C > (0 : ℝ),
    ∀ {n k m r : ℕ} (P : Packing (Fin m) n k) (Q : Packing (Fin r) n n),
    k ≤ n → SquareExtension P Q →
    ∀ {E e δ κ K : ℝ}, Q.waste ≤ E → 0 < E → 0 < e → e ≤ 1 → 1 ≤ E * (α * e) →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle → C * e ≤ κ → κ ≤ 1 → 1 ≤ κ * (E * e) →
    0 < K → (K + α) * e ^ 2 ≤ δ / 2 → (K + α) ^ 2 * e ^ 2 ≤ α →
    ∀ dir : TransportDirection,
    let d := e ^ 2
    let R := E / e
    let X := E / d
    let tile := Q.pinwheelCompletion
    let g := magnitude tile δ dir
    ∃ (H : Finset ℤ) (U : Set ℝ), (H.card : ℝ) * κ ≤ C ∧ MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (B * X / K + C / κ * R) ∧
      (∀ x ∉ U, (∃ w, RegularLine (traceLine tile δ dir x) w (K * d) n) ∧
        ∀ t, g (x, t) = |traceLine tile δ dir x t| ∧ g (x, t) ≤ K * d) ∧
      (∫⁻ p in (Icc (0 : ℝ) n \ U) ×ˢ (cells R H)ᶜ, ENNReal.ofReal (g p ^ 2)) ≤
        ENNReal.ofReal (A * (E ^ 2 * (Real.sqrt (3 * α) * e) + E + Real.sqrt k) +
          (K * d) ^ 2 * (C * κ * R * X)) := by
  obtain ⟨A, ha, moments⟩ := Rectangle.lower_moments
  obtain ⟨B, hb, restrict⟩ := line_restriction
  refine ⟨A, B, ha, hb, ?_⟩
  intro α pa sa
  obtain ⟨C, hc, cover⟩ := middle_band pa sa
  refine ⟨C, hc, ?_⟩
  intro n k m r P Q le ext E e δ κ K he positive pe se big cut hs small sk room pk cap tiny dir
    d R X tile g
  have pd : 0 < d := sq_pos_of_pos pe
  have pr : 0 < R := div_pos positive pe
  have px : 0 < X := div_pos positive pd
  have hκ := (mul_pos hc pe).trans_le small
  have hp : 0 < δ := by linarith
  have bound : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have gap : K * d < δ := by unfold d; nlinarith [mul_pos pa (sq_pos_of_pos pe)]
  have hn := Nat.cast_nonneg (α := ℝ) n
  obtain ⟨V₀, H₀, Z₀, nv₀, nh₀, mz₀, cz₀, fit⟩ := cover Q hn he pe se big cut hs small sk room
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
  obtain ⟨U, mu, cu, lines⟩ := restrict Q hn (mul_pos pk pd) gap bound dir
  have good (x) (out : x ∉ U) :
      (∃ w, RegularLine (traceLine tile δ dir x) w (K * d) n) ∧
      ∀ t, g (x, t) = |traceLine tile δ dir x t| ∧ g (x, t) ≤ K * d := by
    have line := lines x out
    exact ⟨line.1, fun t => ⟨(line.2 t).1, (line.2 t).2.1⟩⟩
  have clean := mu.union (cells_measurable R V)
  refine ⟨H, U ∪ cells R V, nh, clean, ?_, fun x out => good x (fun h => out (Or.inl h)), ?_⟩
  · apply (measure_union_le ..).trans
    rw [cells_volume pr, ENNReal.ofReal_add (by positivity) (by positivity)]
    apply add_le_add (cu.trans ?_) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_div_iff₀ hκ).mpr nv) pr.le))
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hb.le) (mul_pos pk pd).le).trans_eq (by unfold X; field_simp))
  let S := (Icc (0 : ℝ) n \ (U ∪ cells R V)) ×ˢ (cells R H)ᶜ
  have size (p : Point) (h : p ∈ S) : g p ∈ Icc 0 (K * d) :=
    ⟨norm_nonneg _, ((good p.1 (fun a => h.1.2 (Or.inl a))).2 p.2).2⟩
  apply (split_energy ((measurableSet_Icc.diff clean).prod (cells_measurable R H).compl)
    mz size).trans
  let s := Real.sqrt (3 * α) * e
  have ps : 0 < s := by unfold s; positivity
  let u := (S \ Z).indicator g
  have inv (z : Point) : dir.physical (dir.physical z) = z := by cases dir <;> rfl
  have same := (ext.fields hp bound).1
  have low := (moments P le (ext.waste.symm.le.trans he) positive hp bound ps).2
    (u ∘ dir.physical)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
  refine add_le_add ?_ (mul_le_mul_right cz _)
  have change : (∫⁻ z, ENNReal.ofReal (u z ^ 2)) =
      ∫⁻ z, ENNReal.ofReal ((u ∘ dir.physical) z ^ 2) := by
    cases dir
    · rfl
    · rw [Measure.volume_eq_prod]
      exact (lintegral_prod_swap (fun z => ENNReal.ofReal (u z ^ 2))).symm
  apply change.le.trans
  apply low
  · intro z
    have eq : g (dir.physical z) = ‖capField P.pinwheelCompletion δ z‖ := by
      unfold g magnitude tile
      rw [inv, same]
    change u (dir.physical z) ∈ Icc 0 _
    unfold u
    by_cases h : dir.physical z ∈ S \ Z
    · rw [indicator_of_mem h, eq]
      exact ⟨norm_nonneg _, le_rfl⟩
    rw [indicator_of_notMem h]
    exact ⟨le_rfl, norm_nonneg _⟩
  intro z hz
  change u (dir.physical z) ≤ _
  unfold u
  by_cases h : dir.physical z ∈ S \ Z
  · rw [indicator_of_mem h, show s ^ 2 = 3 * α * d by
      unfold s d; rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 * α)]]
    by_contra! large
    have board : z ∈ rect n n := ⟨hz.1, hz.2.1, hz.2.2.trans (Nat.cast_le.mpr le)⟩
    have away : z ∉ Z₀ := fun a =>
      h.2 (show dir.physical (dir.physical z) ∈ Z₀ by rw [inv]; exact a)
    have hi := (size _ h.1).2
    unfold g magnitude at large hi
    rw [inv] at large hi
    have either := fit z board away cap tiny ⟨large.le, hi⟩
    have hit : (dir.physical z).1 ∈ cells R V ∨ (dir.physical z).2 ∈ cells R H := by
      cases dir
      · exact either
      · exact either.symm
    exact hit.elim (fun a => h.1.1.2 (Or.inr a)) h.1.2
  rw [indicator_of_notMem h]
  exact sq_nonneg _

/-- Return to the original height for vertical traces on an unpadded rectangle. -/
theorem vertical_energy :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∃ C > (0 : ℝ),
    ∀ {n k m : ℕ} (P : Packing (Fin m) n k), k ≤ n →
    ∀ {E e δ κ K : ℝ}, P.waste ≤ E → 0 < E → 0 < e → e ≤ 1 → 1 ≤ E * (α * e) →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle → C * e ≤ κ → κ ≤ 1 → 1 ≤ κ * (E * e) →
    0 < K → (K + α) * e ^ 2 ≤ δ / 2 → (K + α) ^ 2 * e ^ 2 ≤ α →
    let d := e ^ 2
    let R := E / e
    let X := E / d
    let tile := P.pinwheelCompletion
    let g := fun p => ‖capField tile δ p‖
    ∃ (H : Finset ℤ) (U : Set ℝ), (H.card : ℝ) * κ ≤ C ∧ MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (B * X / K + C / κ * R) ∧
      (∀ x ∉ U, (∃ w, RegularLine (traceLine tile δ .vertical x) w (K * d) k) ∧
        ∀ t, g (x, t) = |signedField tile δ (x, t)| ∧ g (x, t) ≤ K * d) ∧
      (∫⁻ p in (Icc (0 : ℝ) n \ U) ×ˢ (cells R H)ᶜ, ENNReal.ofReal (g p ^ 2)) ≤
        ENNReal.ofReal (A * (E ^ 2 * (Real.sqrt (3 * α) * e) + E + Real.sqrt k) +
          (K * d) ^ 2 * (C * κ * R * X)) := by
  obtain ⟨A, B, ha, hb, bands⟩ := padded_energy
  refine ⟨A, B, ha, hb, ?_⟩
  intro α pa sa
  obtain ⟨C, hc, cover⟩ := bands pa sa
  refine ⟨C, hc, ?_⟩
  intro n k m P le E e δ κ K he positive pe se big cut hs small sk room pk cap tiny d R X tile g
  obtain ⟨r, Q, ext⟩ := square_extension P le
  obtain ⟨H, U, count, mu, cu, lines, bound⟩ := cover P Q le ext (ext.waste.le.trans he)
    positive pe se big cut hs small sk room pk cap tiny .vertical
  have hp : 0 < δ := by linarith
  have pi : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have same := (ext.fields hp pi).1
  have signed : signedField Q.pinwheelCompletion δ = signedField tile δ :=
    funext fun z => congrArg Complex.re (congrFun same z)
  unfold magnitude at bound lines
  unfold traceLine at lines
  rw [same, signed] at lines
  rw [same] at bound
  refine ⟨H, U, count, mu, cu, ?_, bound⟩
  intro x out
  obtain ⟨⟨w, hw⟩, info⟩ := lines x out
  refine ⟨⟨w, { hw with outside := ?_ }⟩, info⟩
  exact fun t ht => congrArg Complex.re
    (outside_fields P (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp pi ht x).1

end SquarePacking.Deficiency.Rectangle
