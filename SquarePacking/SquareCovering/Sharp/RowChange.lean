module

public import SquarePacking.SquareCovering.Sharp.RowTest
import Mathlib.Tactic.Linarith

/-! # Comparing row costs inside one block -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

open Control Rigidity

variable {n m j : ℕ} {t : Fin n → UnitSquare} {L T y z : ℝ} {f : Point → ℝ}

theorem block_columns (h : Control t L f) {I : Set ℝ} (mi : MeasurableSet I) :
    Integrable (fun x => ∫ y in I, f (x, y)) ∧
      (∫ x, ∫ y in I, f (x, y)) = ∫ y in I, row f y := by
  let g := (Prod.snd ⁻¹' I).indicator f
  have hi : Integrable g ((volume : Measure ℝ).prod volume) :=
    h.integrable.indicator (mi.preimage measurable_snd)
  have e : (fun x => ∫ y in I, f (x, y)) = col g := by
    ext x
    rw [← integral_indicator mi]
    rfl
  have r : row g = I.indicator (row f) := by
    ext y
    by_cases hy : y ∈ I <;> simp [row, g, Set.indicator, hy]
  rw [e, ← integral_indicator mi, ← r]
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)⟩

theorem row_change (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (cheap : (∫ u in block m j, row f u) ≤ T * m) (ht : 0 ≤ T)
    (hy : y ∈ block m j) (hz : z ∈ block m j)
    (by' : ∀ x, meshTilt t L (x, y) ≤ row f y) (bz : ∀ x, meshTilt t L (x, z) ≤ T) :
    rowCost t L y ≤ rowCost t L z + 4 * (row f y + T) * (T * m) := by
  let I := block (m : ℝ) j
  let v (x : ℝ) := ∫ u in I, f (x, u)
  have vn (x : ℝ) : 0 ≤ v x := integral_nonneg fun _ => h.nonneg _
  obtain ⟨vi, ve⟩ := block_columns h (show MeasurableSet I from measurableSet_Ioc)
  let B := 4 * (row f y + T)
  have bn : 0 ≤ B := mul_nonneg (by norm_num) (add_nonneg (h.row_nonneg y) ht)
  have hi : Integrable f ((volume : Measure ℝ).prod volume) := h.integrable
  have each : ∀ᵐ x : ℝ, Stripe.fee (meshTilt t L (x, y)) ≤
      Stripe.fee (meshTilt t L (x, z)) + B * v x := by
    filter_upwards [hi.prod_right_ae] with x hx
    let a := meshTilt t L (x, y)
    let b := meshTilt t L (x, z)
    have ay := meshTilt_range t L (x, y)
    have az := meshTilt_range t L (x, z)
    have diff : |a - b| ≤ 2 * v x := by
      have r := on_column h hl c hx (j * (m : ℝ)) m (Ioc_subset_Icc_self hy)
      have s := on_column h hl c hx (j * (m : ℝ)) m (Ioc_subset_Icc_self hz)
      rw [abs_sub_comm] at r
      exact (abs_sub_le a (meshTilt t L (x, j * (m : ℝ))) b).trans
        ((add_le_add r s).trans_eq (two_mul _).symm)
    have u : 0 ≤ a + b := add_nonneg ay.1 az.1
    have bill := fee_change a ay b az
    rw [sq_sub_sq, abs_mul, abs_of_nonneg u] at bill
    have loss := mul_le_mul (show a + b ≤ row f y + T from add_le_add (by' x) (bz x))
      diff (abs_nonneg _) (add_nonneg (h.row_nonneg y) ht)
    change Stripe.fee a ≤ Stripe.fee b + _
    unfold B
    linarith only [bill, loss]
  have bound := integral_mono_ae (fee_line t L y)
    ((fee_line t L z).add (vi.const_mul B).integrableOn) (ae_restrict_of_ae each)
  simp only [Pi.add_apply] at bound
  rw [integral_add (fee_line t L z) (vi.const_mul B).integrableOn, integral_const_mul] at bound
  exact bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral vi (ae_of_all _ vn)).trans (ve.le.trans cheap)) bn) _)

/-- All chosen blocks contain at least one exceptional row. Test them
together so that the cost of the unowned parts is paid only once. -/
theorem selected_price (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 < L)
    {q δ : ℝ} (de : δ = ⌈L⌉₊ - L) (ht : 0 < T) (hm : 0 < (m : ℝ))
    (drift : 4 * T ^ 2 * m ≤ q * δ) {s : Finset ℕ}
    (cheap : ∀ j ∈ s, (∫ u in block m j, row f u) ≤ T * m)
    (bad : ∀ j ∈ s, ∃ z ∈ block m j, (∀ x, meshTilt t L (x, z) ≤ T) ∧
      rowCost t L z ≤ (1 - 2 * q) * δ) :
    let E := (n : ℝ) - L ^ 2
    let F := ∫ p, f p
    q * δ * (∫ y in Icc 0 L, cutoff m s y) ≤
      4 * T * m * F + 2 * E + 4 * F + 2 * δ * (4 / m) * (L * F + E) := by
  intro E F
  let ψ := cutoff (m : ℝ) s
  have hψ := cutoff_range (m : ℝ) s
  have lip := cutoff_lip hm s
  obtain ⟨int, test⟩ := row_test h c hl lip hψ
  rw [← de] at test
  let B := (1 - q) * δ
  have hi : IntegrableOn ψ (Icc 0 L) := lip.continuous.integrableOn_Icc
  have hr := h.rows.1
  have bound : ∀ᵐ y : ℝ, rowCost t L y * ψ y ≤ B * ψ y + 4 * T * m * row f y := by
    filter_upwards [row_bound h hl.le c] with y hy
    have cost := mul_nonneg (show 0 ≤ 4 * T * m by positivity) (h.row_nonneg y)
    rcases (hψ y).1.eq_or_lt with zero | pos
    · change 0 = ψ y at zero
      simpa [← zero] using cost
    obtain ⟨j, hj, e⟩ := cutoff_support hm pos
    obtain ⟨z, hz, bz, cheapRow⟩ := bad j hj
    have cmp : rowCost t L y ≤ B + 4 * T * m * row f y := by
      unfold B
      linarith only [row_change h c hl.le (cheap j hj) ht.le e hz hy bz, cheapRow, drift]
    linarith only [mul_le_mul_of_nonneg_right cmp (show 0 ≤ ψ y from (hψ y).1),
      mul_le_mul_of_nonneg_left (show ψ y ≤ 1 from (hψ y).2) cost]
  have b := integral_mono_ae int ((hi.const_mul B).add (hr.const_mul (4 * T * m)).integrableOn)
    (ae_restrict_of_ae bound)
  simp only [Pi.add_apply] at b
  rw [integral_add (hi.const_mul B) (hr.const_mul (4 * T * m)).integrableOn,
    integral_const_mul, integral_const_mul] at b
  have k := setIntegral_le_integral (s := Icc 0 L) hr (ae_of_all _ h.row_nonneg)
  rw [h.rows.2] at k
  change δ * _ ≤ _ + 2 * E + 4 * F + 2 * δ * (4 / (m : ℝ)) * (L * F + E) at test
  unfold B ψ at b
  unfold F E at *
  linarith only [b, test, mul_le_mul_of_nonneg_left k (show 0 ≤ 4 * T * m by positivity)]

end SquarePacking.SquareCovering.Sharp
