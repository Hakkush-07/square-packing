module

public import SquarePacking.Deficiency.LocalEstimates.Projection
public import SquarePacking.WastedSpace.SharpWaste.SmoothedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exceptional area in one direction

With R = E/e and X = E/e², the enlarged band has area O(RX) and
the transverse variation costs O(E). The section estimate makes
both contributions O(κ RX) outside O(1/κ) marked strips.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

private theorem count {A κ R : ℝ} {F : Finset ℤ} {U : Set ℝ}
    (pa : 0 < A) (pr : 0 < R)
    (size : volume U ≤ ENNReal.ofReal (A * R))
    (charge : (F.card : ℝ≥0∞) * ENNReal.ofReal (κ * R) ≤ 3 * volume U) :
    (F.card : ℝ) * κ ≤ 3 * A := by
  have h := charge.trans (mul_le_mul_right size 3)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc, ← mul_assoc] at h
  exact (mul_le_mul_iff_left₀ pr).mp h

/-- The hypotheses allow arbitrary board sides. The bound for each axis
uses the same constants, including the cost of the two board edges. -/
theorem directional_loss {M α : ℝ} (pm : 0 < M) (pa : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {E e δ κ : ℝ}, P.waste ≤ E → 0 < e → e ≤ 1 → 1 ≤ E * (α * e) →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle → C * e ≤ κ → κ ≤ 1 → ∀ d : TransportDirection,
    let R := E / e
    let X := E / e ^ 2
    let g := magnitude P.pinwheelCompletion δ d
    ∃ (F : Finset ℤ) (Y : Set Point), (F.card : ℝ) * κ ≤ C ∧ MeasurableSet Y ∧
      volume Y ≤ ENNReal.ofReal (C * κ * R * X) ∧
      ∀ z ∈ rect L L, z.1 ∉ cells R F → z ∉ Y → 3 * α * e ^ 2 ≤ g z →
        phaseFlat P.pinwheelCompletion d M (e ^ 2) α (d.physical z) := by
  obtain ⟨A, B, pa', pb, sections⟩ := flat_sections pm pa
  obtain ⟨N, pn, lines⟩ := packing_lines
  obtain ⟨T, pt, tail⟩ := smoothed_tail_bound
  let Q := 2 * T / α ^ 3 + N / α ^ 2
  let C := 3 * A + B + Q
  have pq : 0 < Q := by unfold Q; positivity
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C, pc, ?_⟩
  intro n L P hl E e δ κ he pe se large cut hs small sk d R X g
  have pk := (mul_pos pc pe).trans_le small
  have ne := (P.waste_nonneg hl hl).trans he
  have big : 1 ≤ E * e := large.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left pe.le (by linarith)) ne)
  have positive : 0 < E := pos_of_mul_pos_left (by linarith : 0 < E * e) pe.le
  have pr : 0 < R := div_pos positive pe
  have px : 0 < X := by unfold X; positivity
  have hp : 0 < δ := by linarith
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨U, S, mu, len, loss, good⟩ := sections P hl he pe se big cut hs d
  have disp : B * E ≤ κ * R := by
    rw [show R = E / e from rfl, ← mul_div_assoc, le_div_iff₀ pe]
    have h := (mul_le_mul_of_nonneg_right (show B ≤ C by unfold C; linarith) pe.le).trans small
    exact (show B * E * e = B * e * E by ring).trans_le (mul_le_mul_of_nonneg_right h ne)
  obtain ⟨F, many, localCost⟩ := mark_strips loss mu pr
    (disp.trans (mul_le_of_le_one_left pr.le sk)) (κ * R)
  have num : (F.card : ℝ) * κ ≤ 3 * A := count pa' pr
    (len.trans_eq (by rw [mul_div_assoc])) many
  let u := 2 * (α * e) ^ 2
  have pu : 0 < u := by unfold u; positivity
  have mg : Measurable g :=
    ((field_regular (P.pinwheelCompletion_disjoint hl hl) hp cap).1.norm.comp
      d.physical.continuous).measurable
  let Y := {p ∈ S | p.1 ∉ cells R F ∧ 2 * u ≤ g p}
  refine ⟨F, Y, num.trans (by unfold C; linarith),
    loss.measurable.inter ((measurable_fst (cells_measurable R F)).compl.inter
      (measurableSet_le measurable_const mg)), ?_, ?_⟩
  · obtain ⟨w, mw, mass, ctrl, _⟩ := lines P hl hp cap d
    have band : volume {p | u ≤ g p} ≤ ENNReal.ofReal (T * E ^ 2 / (α * e) ^ 3) :=
      (d.volume_preimage_physical {z | u ≤ ‖capField P.pinwheelCompletion δ z‖}).trans_le
        (tail P hl (mul_pos pa pe) ((mul_le_of_le_one_left pe.le (by linarith)).trans se)
          he large hp cap)
    have width (i) (hi : i ∉ F) (t) :
        volume {x ∈ cell R i | (x, t) ∈ S} ≤ ENNReal.ofReal (2 * κ * R) := by
      apply (localCost i hi t).trans
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have bound := strip_projection (u := u) (b := 2 * κ) (c := 2 * κ * R / u)
      (F := F) ctrl mg mw loss.measurable loss.board pr (fun i hi t => by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          div_mul_cancel₀ _ pu.ne']
        exact ⟨width i hi t, width i hi t⟩)
    apply bound.trans
    have mass' := mass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he pn.le))
    apply (add_le_add (mul_le_mul_right band _) (mul_le_mul_right mass' _)).trans
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Q * κ * R * X := by unfold Q R X u; field_simp
      _ ≤ _ := by
        have : Q ≤ C := by unfold C; linarith
        gcongr
  intro z hz out away high
  apply good z hz
  intro h
  refine away ⟨h, out, le_trans ?_ high⟩
  unfold u
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show 4 * α ^ 2 ≤ 3 * α by nlinarith) (sq_nonneg e)]

end SquarePacking.Deficiency.LocalEstimates
