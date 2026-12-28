module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.WindowClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the physical phase source to the sampled history on an ordinary block -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Real ThreeAngles
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {N n : ℕ} {L cut τ γ σ : ℝ} {P : Packing (Fin N) L L} {side : Bool}

private theorem no_change {a b y : ℝ} (hc : cut ∈ Icc 0 L)
    (first : leafX F G a y ∈ insideSpan L cut side)
    (last : leafX F G b y ∈ insideSpan L cut side) : y ∉ changedSpan F G L cut a b := by
  have inner := (show OrdConnected (insideSpan L cut side) by
    cases side <;> simp only [insideSpan, Bool.false_eq_true, ↓reduceIte] <;>
      infer_instance).uIcc_subset first last
  rintro ((h|h)|h) <;> have hit := inner h <;> cases side <;>
    simp only [insideSpan, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hit <;>
    linarith [hit.1,hit.2,hc.1,hc.2]

private theorem sources (P : Packing (Fin N) L L) (γ : ℝ)
    (hl : 0 ≤ L) (ps : 0 < σ) (cap : σ ≤ π / 8) :
    Measurable (binarySource P γ σ) ∧ Measurable (phaseSource P γ σ) := by
  have m := (phase_source_regular (P := P) (γ := γ) hl ps cap).continuous.measurable
  exact ⟨m.add (measurable_const.mul (high_measurable P .vertical |γ|)),m⟩

private theorem sum_turns (F : TransverseFlow v s) (G : TransverseFlow w r)
    {q : Point → ℝ} (y : ℝ) (c : ℕ → ℝ) (n : ℕ)
    (ig : ∀ a b, IntervalIntegrable (fun t => q (F.sectionPath y t)) volume a b) :
    (∑ i ∈ Finset.range n, leafTurns F G q (c i) (c (i + 1)) y) =
      leafTurns F G q (c 0) (c n) y :=
  intervalIntegral.sum_integral_adjacent_intervals (a := fun i => leafTime F G (c i) y)
    (fun _ _ => ig _ _)

/-- On the physical start section the area comparison has exactly the first
Jacobian from originHistory. Summing the flights introduces no factor for the
number of fine steps. The labels may run in either direction. -/
theorem block_turn_error (h : TransversePair F G) (P : Packing (Fin N) L L) (γ : ℝ)
    (hl : 0 ≤ L) (hc : cut ∈ Icc 0 L) (ps : 0 < σ) (cap : σ ≤ π / 8)
    (c : ℕ → ℝ) (R : ℕ → Snapshot L cut τ) (side : Bool) {X : Set ℝ} (mx : MeasurableSet X)
    (path : ∀ y, leafX F G (c 0) y ∈ X → ∀ i < n,
      ∀ t ∈ uIcc (leafTime F G (c i) y) (leafTime F G (c (i + 1)) y),
        F.sectionPath y t ∈ rect L L ∧ F.position t y ∈ insideSpan L cut side) :
    let I := fun i => (R i).pull F G (c 0) (c i) side
    let T := fun x => ∑ i ∈ Finset.range n, stepTurns F G γ (c 0) (c i) (c (i + 1)) x *
      (I i).indicator (fun _ => (1 : ℝ)) x
    (∫⁻ x in X, ENNReal.ofReal |physicalTurns F G (binarySource P γ σ) (c 0) (c n) x -
      physicalTurns F G (phaseSource P γ σ) (c 0) (c n) x - T x|) ≤
      ENNReal.ofReal (1 - cos γ) * ∑ i ∈ Finset.range n, ∫⁻ y,
        originHistory P .vertical |γ| F G (R i) side (c 0) (c i) (c (i + 1)) y := by
  intro I T
  let B := binarySource P γ σ
  let q := phaseSource P γ σ
  let U (i : ℕ) := (R i).labels F G (c i) side
  let E (i : ℕ) (y : ℝ) := ENNReal.ofReal |leafTurns F G B (c i) (c (i + 1)) y -
    (leafTurns F G q (c i) (c (i + 1)) y + (1 - cos γ) *
      ((leafTime F G (c (i + 1)) y - leafTime F G (c i) y) * (U i).indicator (fun _ => (1 : ℝ)) y))|
  obtain ⟨mb,mq⟩ := sources P γ hl ps cap
  have me (i : ℕ) : Measurable (E i) :=
    ((h.leaf_turns_measurable mb _ _).sub ((h.leaf_turns_measurable mq _ _).add
      (measurable_const.mul (((h.time_measurable _).sub (h.time_measurable _)).mul
        (measurable_const.indicator ((R i).labels_measurable h _ _)))))).norm.ennreal_ofReal
  let J := crossingLabel G F (c 0)
  apply le_trans (b := ∫⁻ x in X, ∑ i ∈ Finset.range n, E i (J x))
  · apply lintegral_mono
    intro x
    have iq (a b : ℝ) : IntervalIntegrable (fun t => q (F.sectionPath (J x) t)) volume a b :=
      ((phase_source_regular hl ps cap).continuous.comp
        (F.continuous_sectionPath (J x))).intervalIntegrable a b
    have ib (a b : ℝ) : IntervalIntegrable (fun t => B (F.sectionPath (J x) t)) volume a b := by
      have ih : IntervalIntegrable
          (fun t => high P .vertical |γ| (F.sectionPath (J x) t)) volume a b := by
        apply bounded_interval ((high_measurable ..).comp (F.continuous_sectionPath _).measurable)
        intro t
        rw [Function.comp_apply,high,highBit]
        split <;> norm_num
      exact (iq _ _).add (ih.const_mul (1 - cos γ))
    change ENNReal.ofReal |leafTurns F G B (c 0) (c n) (J x) -
      leafTurns F G q (c 0) (c n) (J x) - T x| ≤ _
    dsimp only [T]
    rw [← sum_turns F G (J x) c n ib,← sum_turns F G (J x) c n iq,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    apply Finset.sum_le_sum
    intro i _
    have eq : (I i).indicator (fun _ => (1 : ℝ)) x =
        (U i).indicator (fun _ => (1 : ℝ)) (J x) := by
      by_cases hx : x ∈ I i
      · rw [indicator_of_mem hx,indicator_of_mem (show J x ∈ U i from hx)]
      rw [indicator_of_notMem hx,indicator_of_notMem (show J x ∉ U i from hx)]
    dsimp only [E,stepTurns]
    rw [eq,sub_sub,mul_assoc]
  rw [lintegral_finsetSum _ (f := fun i x => E i (J x))
    (fun i _ => (me i).comp (h.crossing_continuous _).measurable),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply (h.turn_error_integral _ mx (E i)).trans
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (setLIntegral_le_lintegral (leafX F G (c 0) ⁻¹' X) _)
  apply setLIntegral_mono' ((h.x_continuous _).measurable mx)
  intro y hy
  have sideAt (j : ℕ) (hj : j < n) : leafX F G (c j) y ∈ insideSpan L cut side := by
    simpa only [h.along] using (path y hy j hj _ left_mem_uIcc).2
  have first := sideAt 0 (Nat.zero_le i |>.trans_lt (Finset.mem_range.mp hi))
  exact union_turns (U := U i) hl ps cap first (no_change hc first (sideAt i
    (Finset.mem_range.mp hi))) (fun t ht => (path y hy i (Finset.mem_range.mp hi) t
      (uIoc_subset_uIcc ht)).1)

/-- The mean variation for the binary source on windows ending off. The last
term is the smooth low-source variation, to which the band estimate applies. -/
theorem block_window (h : TransversePair F G) (P : Packing (Fin N) L L) (γ : ℝ)
    (hl : 0 ≤ L) (hc : cut ∈ Icc 0 L) (ps : 0 < σ) (cap : σ ≤ π / 8)
    (c : ℕ → ℝ) (R : ℕ → Snapshot L cut τ) (side : Bool)
    {l e : ℝ} (pl : 0 < l) {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X)
    (off : Disjoint X ((R n).pull F G (c 0) (c n) side))
    (path : ∀ y, leafX F G (c 0) y ∈ X → ∀ i < n,
      ∀ t ∈ uIcc (leafTime F G (c i) y) (leafTime F G (c (i + 1)) y),
        F.sectionPath y t ∈ rect L L ∧ F.position t y ∈ insideSpan L cut side)
    (d : ℕ → ℝ) (close : ∀ z ∈ X, (∑ i ∈ Finset.range n,
      |stepTurns F G γ (c 0) (c i) (c (i + 1)) z - d i|) ≤ e) :
    let I := fun i => (R i).pull F G (c 0) (c i) side
    let V := fun q => ∫⁻ z in A, meanTurn (physicalTurns F G q (c 0) (c n)) (offsetPairs l) z
    V (binarySource P γ σ) ≤
      2 * (ENNReal.ofReal (1 - cos γ) * (∑ i ∈ Finset.range n, ∫⁻ y,
        originHistory P .vertical |γ| F G (R i) side (c 0) (c i) (c (i + 1)) y) +
        ENNReal.ofReal e * ∑ i ∈ Finset.range n, volume (deletions I i)) +
      ENNReal.ofReal ((∑ i ∈ Finset.range n, |d i|) * (2 * l)) + V (phaseSource P γ σ) := by
  intro I V
  obtain ⟨mb,mq⟩ := sources P γ hl ps cap
  have bounded (i : ℕ) := (R i).pull_bounds h hc (c 0) (c i) side
  have compare := history_window I (fun i _ => (R i).pull_interval h _ _ _)
    (fun i _ => (bounded i).1) (fun i _ => (bounded i).2) d
    (fun i => stepTurns F G γ (c 0) (c i) (c (i + 1)))
    (fun _ _ => h.step_turns_measurable ..) pl ma mx padded off close
    ((h.leaf_turns_measurable mb (c 0) (c n)).comp (h.crossing_continuous (c 0)).measurable)
    ((h.leaf_turns_measurable mq (c 0) (c n)).comp (h.crossing_continuous (c 0)).measurable)
  exact compare.trans (add_le_add_left (add_le_add_left (mul_le_mul_right
    (add_le_add_left (block_turn_error h P γ hl hc ps cap c R side mx path) _) _) _) _)

end SquarePacking.WastedSpace.SharpWaste.Gap
