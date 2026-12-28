module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockSign
public import SquarePacking.WastedSpace.SharpWaste.Typical.Fit
public import SquarePacking.WastedSpace.SharpWaste.SignedError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The principal sign along a sampled line
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {a η q ε l u : ℝ} {positive : Bool}

theorem principal_tiles {f : ℝ → ℝ} {Q : ℝ} (mf : Measurable f)
    (pa : 0 < a) (px : 0 < x) (pq : 0 < q) (small : ε ≤ q * (a / 2) ^ 2)
    (fit : Fits f x a Q ε l u) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (q * x ^ 24) ∧
    ∀ z ∈ Icc l u, z ∉ U → |f z * x ^ 12 - a| ≤ a / 2 := by
  let g := block (Icc l u) (a / x ^ 12)
  have mg : Measurable g := measurable_const.indicator measurableSet_Icc
  have bd : (∫⁻ z, ENNReal.ofReal ((f z - g z) ^ 2)) ≤
      ENNReal.ofReal (q * x ^ 24 * (a / 2 / x ^ 12) ^ 2) := by
    refine fit.2.2.1.trans (ENNReal.ofReal_le_ofReal (small.trans_eq ?_))
    field_simp
  obtain ⟨U,mu,cu,ok⟩ := width_markov (((mf.sub mg).pow_const _).ennreal_ofReal)
    (by positivity) bd
  refine ⟨U,mu,cu,?_⟩
  intro z hz out
  have b := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (ok z out)
  change (f z - g z) ^ 2 ≤ _ at b
  rw [show g z = a / x ^ 12 from indicator_of_mem hz _] at b
  have e : |f z - a / x ^ 12| ≤ a / 2 / x ^ 12 := by
    nlinarith [sq_abs (f z - a / x ^ 12),show 0 ≤ a / 2 / x ^ 12 by positivity]
  have v := (le_div_iff₀ (by positivity)).mp e
  rw [show |f z - a / x ^ 12| * x ^ 12 = |f z - a / x ^ 12| * |x ^ 12| by
    rw [abs_of_pos (by positivity : 0 < x ^ 12)], ← abs_mul,
    sub_mul,div_mul_cancel₀ _ (by positivity)] at v
  exact v

/-- On the principal interval recover the signed trace, paying for
smoothing on the actual tile, including either choice of principal sign. -/
theorem trace_sections {M : ℝ} (pa : 0 < a) (pe : 0 < η) (pq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L},
    0 ≤ L → P.waste ≤ M * x ^ 18 → 1 / x ^ 2 ≤ δ → δ ≤ π / 8 →
    ∀ d : TransportDirection, ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (q * x ^ 30) ∧
    ∀ y ∉ Y, ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (x ^ 21) ∧
    ∀ z ∉ U, ∀ {positive : Bool}, PrincipalSign P x a η positive →
      |raw P.tile (d.physical (y,z)) * x ^ 12 - a| ≤ a / 2 →
      |traceLine P.pinwheelCompletion δ d y z - directed positive (a / x ^ 12)| ≤
        2 * η / x ^ 12 := by
  obtain ⟨C,pc,near⟩ := exists_signedField_error
  let A := (diskArea 200).toReal
  have na : 0 ≤ A := ENNReal.toReal_nonneg
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (A * M / q),
    eventually_ge_atTop (C / η),eventually_ge_atTop (3 * a)] with x hx big wide high
  intro n L δ P hl waste cut hs d
  have px := zero_lt_one.trans_le hx
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) cut
  let tile := P.pinwheelCompletion
  let g := windowDensity tile
  have cg : Continuous g := continuous_hole_charge _ _
  obtain ⟨ig,eq⟩ := window_density_mass P hl
  have cost : (∫ z, g z) ≤ q * x ^ 30 * 1 := by
    have b := (div_le_iff₀ pq).mp (big.trans (le_self_pow₀ hx (by decide : 12 ≠ 0)))
    change (∫ z, windowDensity P.pinwheelCompletion z) ≤ _
    rw [eq]
    change A * P.waste ≤ _
    linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ x ^ 18),
      mul_le_mul_of_nonneg_left waste na]
  obtain ⟨Y,_,cy,ok⟩ := line_cuts cg (fun _ => ENNReal.toReal_nonneg) ig zero_lt_one cost d
  refine ⟨Y,cy,?_⟩
  intro y out
  have m := (cg.comp (d.physical.continuous.comp
    (continuous_const (y := y) |>.prodMk continuous_id'))).measurable.ennreal_ofReal
  have bound : 1 ≤ x ^ 21 * (η / x ^ 12 / C) := by
    have b := (div_le_iff₀ pe).mp (wide.trans (le_self_pow₀ hx (by decide : 9 ≠ 0)))
    field_simp
    linarith
  obtain ⟨U,mu,cu,get⟩ := width_markov m (by positivity)
    ((ok y out).2.2.trans (ENNReal.ofReal_le_ofReal bound))
  refine ⟨U,mu,cu,?_⟩
  intro z hz pos angles fit
  let p := d.physical (y,z)
  have e : g p ≤ η / x ^ 12 / C := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (get z hz)
  have hit : ∃ i, p ∈ (P.tile i).openTile := by
    by_contra! miss
    rw [raw,tileField_of_outside _ _ miss,zero_mul,zero_sub,abs_neg,abs_of_pos pa] at fit
    linarith
  obtain ⟨i,hi⟩ := hit
  rw [raw,tileField_of_mem _ P.disjoint _ hi] at fit
  have small : (P.tile i).inclination ≤ δ / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right cut (by norm_num : (0 : ℝ) ≤ 2))
    apply le_of_mul_le_mul_right _ (show 0 < x ^ 12 by positivity)
    rw [show 1 / x ^ 2 / 2 * x ^ 12 = x ^ 10 / 2 by field_simp]
    linarith [(abs_le.mp fit).2,high.trans (le_self_pow₀ hx (by decide : 10 ≠ 0))]
  have h := near tile (P.pinwheelCompletion_disjoint hl hl) hp hs (.inl i) p
    ((P.tile i).openTile_subset_closedTile hi) small
  have l : |signedField tile δ p - (P.tile i).signedAngle| ≤ η / x ^ 12 :=
    h.trans ((mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity tile p) pc.le).trans
      ((le_div_iff₀' pc).mp e))
  exact (abs_sub_le _ (P.tile i).signedAngle _).trans
    ((add_le_add l (angles i fit)).trans_eq (by ring))

end SquarePacking.WastedSpace.SharpWaste.Gap
