module

public import SquarePacking.WastedSpace.Slicing.Variation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Local charges and disjoint intervals on a line -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.Slicing

open MeasureTheory Set Real
open scoped ENNReal

/-- For a pair of labels with difference d, a linear bound on the transverse
distance from a supporting vertex gives a triangular correction of mass d*r. -/
def peak (d z r y : ℝ) := d * max 0 (1 - |y - z| / r)

theorem peak_nonneg {d : ℝ} (h : 0 ≤ d) (z r y : ℝ) : 0 ≤ peak d z r y :=
  mul_nonneg h (le_max_left _ _)

theorem peak_area (d z : ℝ) {r : ℝ} (h : 0 < r) :
    Integrable (peak d z r) ∧ (∫ y, peak d z r y) = d * r := by
  have cont : Continuous (peak d z r) := by unfold peak; fun_prop
  have hs : Function.support (peak d z r) ⊆ Icc (z - r) (z + r) := by
    intro x hx
    by_contra a
    have ne : r ≤ |x - z| := by
      by_contra! b
      exact a ⟨by linarith [(abs_lt.mp b).1],by linarith [(abs_lt.mp b).2]⟩
    exact hx (by simp [peak,max_eq_left (sub_nonpos.mpr ((one_le_div h).mpr ne))])
  have c := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  refine ⟨cont.integrable_of_hasCompactSupport c,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (z - r) (z + r))
    (fun x hx => not_not.mp (fun e => hx (hs e))),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := z)
      (cont.intervalIntegrable _ _ ) (cont.intervalIntegrable _ _)]
  have left : (∫ y in z - r..z, peak d z r y) = ∫ y in z - r..z, d * (1 - (z - y) / r) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro y hy
    rw [peak,abs_of_nonpos (by linarith [hy.2]),neg_sub,
      max_eq_right (sub_nonneg.mpr ((div_le_one h).mpr (by linarith [hy.1])))]
  have right : (∫ y in z..z + r, peak d z r y) = ∫ y in z..z + r, d * (1 - (y - z) / r) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro y hy
    rw [peak,abs_of_nonneg (by linarith [hy.1]),
      max_eq_right (sub_nonneg.mpr ((div_le_one h).mpr (by linarith [hy.2])))]
  have hi : IntervalIntegrable (fun y => (z - y)/r) volume (z - r) z :=
    (by fun_prop : Continuous (fun y => (z - y)/r)).intervalIntegrable ..
  have hj : IntervalIntegrable (fun y => (y - z)/r) volume z (z + r) :=
    (by fun_prop : Continuous (fun y => (y - z)/r)).intervalIntegrable ..
  rw [left,right,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_sub intervalIntegrable_const hj,
    intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (g := fun x => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_sub (f := fun x => x) (continuous_id.intervalIntegrable ..)
      intervalIntegrable_const]
  simp only [intervalIntegral.integral_const,smul_eq_mul,integral_id]
  field_simp
  ring

/-- A pair can require a correction only on crossing its separator. For a
line parallel to it no pair can occur and any cut coordinate suffices. -/
structure Trace where
  z : ℝ
  r : ℝ
  pos : 0 < r
  cut : ℝ → ℝ
  band : Set ℝ
  low : ℝ
  high : ℝ
  measurable : MeasurableSet band
  finite : volume band ≠ ⊤

variable {ι κ : Type*} [Fintype κ] {S : ι → Set ℝ} {v : ι → ℝ}
    {T : κ → Trace} {d : κ → ℝ} {y : ℝ}

def fee (T : κ → Trace) (d : κ → ℝ) (y : ℝ) :=
  ∑ e, peak (d e) (T e).z (T e).r y

def tests (T : κ → Trace) (d : κ → ℝ) (y : ℝ) :=
  ∑ e, (T e).band.indicator (fun _ => d e) y

/-- The two uses of the same close pairs. Any direct step can cross a
separator. To count hidden pairs, charge disjoint subintervals with labels
actually present at their ends. -/
structure LineChecks (S : ι → Set ℝ) (v : ι → ℝ) (T : κ → Trace) (d : κ → ℝ) (y : ℝ) : Prop where
  jump : ∀ ⦃i j x w⦄, x ∈ S i → w ∈ S j → x ≤ w →
    |v i - v j| ≤ 16 * (w - x) ∨ ∃ e, x < (T e).cut y ∧ (T e).cut y ≤ w ∧
      |v i - v j| ≤ peak (d e) (T e).z (T e).r y + 16 * (w - x)
  read : ∀ e, y ∈ (T e).band → (T e).low ≤ (T e).high ∧
    ∃ i j, (T e).low ∈ S i ∧ (T e).high ∈ S j ∧ d e = |v i - v j|
  apart : ∀ e f, e ≠ f → y ∈ (T e).band → y ∈ (T f).band →
    (T e).high ≤ (T f).low ∨ (T f).high ≤ (T e).low
  outside : ∀ x : ℝ, ∃ i j a b, a ∈ S i ∧ b ∈ S j ∧ a ≤ x ∧ x ≤ b ∧ v i = 0 ∧ v j = 0

private theorem read_bound (line : LineChecks S v T d y) {B : ℝ} {H : ℝ → ℝ}
    (mono : Monotone H) (range : ∀ x, 0 ≤ H x ∧ H x ≤ B)
    (bound : ∀ ⦃i j x w⦄, x ∈ S i → w ∈ S j → x ≤ w → |v i - v j| ≤ H w - H x) :
    tests T d y ≤ B ∧ ∀ i, ∀ x ∈ S i, 2 * v i ≤ B := by
  classical
  constructor
  · let F := Finset.univ.filter (fun e => y ∈ (T e).band)
    let J := fun e => Ioo (H (T e).low) (H (T e).high)
    have dis : (F : Set κ).PairwiseDisjoint J := by
      intro e he f hf ne
      rcases line.apart e f ne (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 with a|a
      · exact disjoint_left.mpr fun _ h k => h.2.not_ge ((mono a).trans k.1.le)
      · exact disjoint_left.mpr fun _ h k => k.2.not_ge ((mono a).trans h.1.le)
    have sub : (⋃ e ∈ F, J e) ⊆ Icc 0 B :=
      iUnion₂_subset fun e _ => Ioo_subset_Icc_self.trans
        (Icc_subset_Icc (range _).1 (range _).2)
    calc
      tests T d y = ∑ e ∈ F, d e := by
        simp only [tests,F,Finset.sum_filter,indicator]
      _ ≤ ∑ e ∈ F, volume.real (J e) := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨le,i,j,a,b,eq⟩ := line.read e (Finset.mem_filter.mp he).2
        unfold J
        rw [eq, volume_real_Ioo_of_le (mono le)]
        exact bound a b le
      _ = volume.real (⋃ e ∈ F, J e) :=
        (measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioo)
          (fun _ _ => measure_Ioo_lt_top.ne)).symm
      _ ≤ volume.real (Icc 0 B) := measureReal_mono sub measure_Icc_lt_top.ne
      _ = B := by rw [volume_real_Icc_of_le ((range 0).1.trans (range 0).2),sub_zero]
  intro i x hx
  obtain ⟨j,k,a,b,hj,hk,l,r,u,w⟩ := line.outside x
  have p := bound hj hx l
  have q := bound hx hk r
  rw [u,zero_sub,abs_neg] at p
  rw [w,sub_zero] at q
  linarith only [p,q,le_abs_self (v i),(range a).1,(range b).2]

theorem line_bound [Finite ι] (line : LineChecks S v T d y) (ms : ∀ i, MeasurableSet (S i))
    (hd : ∀ e, 0 ≤ d e) (fin : volume (⋃ i, S i)ᶜ ≠ ⊤) :
    let B := fee T d y + 16 * volume.real (⋃ i, S i)ᶜ
    tests T d y ≤ B ∧ ∀ i, ∀ x ∈ S i, 2 * v i ≤ B := by
  let g (e) (x : ℝ) := if (T e).cut y ≤ x then peak (d e) (T e).z (T e).r y else 0
  have non (e) := peak_nonneg (hd e) (T e).z (T e).r y
  have inc (e) : Monotone (g e) := by
    intro a b h
    unfold g
    split_ifs <;> first | exact le_rfl | exact non e | grind
  let P (x : ℝ) := ∑ e, g e x
  have mono : Monotone P := fun _ _ h => Finset.sum_le_sum fun e _ => inc e h
  have lo (x) : 0 ≤ P x := Finset.sum_nonneg fun e _ => by
    unfold g; split <;> first | exact non e | exact le_rfl
  have hi (x) : P x ≤ fee T d y := Finset.sum_le_sum fun e _ => by
    unfold g; split <;> first | exact non e | exact le_rfl
  have direct : Controls S v P (⋃ i, S i)ᶜ := by
    refine remove_all ms mono ?_
    intro i j x w hx hw le
    rcases line.jump hx hw le with a|⟨e,a,b,c⟩
    · linarith [mono le]
    have h : g e w - g e x ≤ P w - P x := by
      unfold P
      rw [← Finset.sum_sub_distrib]
      exact Finset.single_le_sum (f := fun i => g i w - g i x)
        (fun k _ => sub_nonneg.mpr (inc k le)) (Finset.mem_univ e)
    simpa [g,b,a.not_ge] using c.trans
      (show peak (d e) (T e).z (T e).r y + 16 * (w - x) ≤ _ from
        add_le_add (by simpa [g,b,a.not_ge] using h) le_rfl)
  obtain ⟨H,m,b,h⟩ := cumulative (MeasurableSet.iUnion ms).compl fin mono direct lo hi
  exact read_bound line m b h

end SquarePacking.WastedSpace.Slicing
