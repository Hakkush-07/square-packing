module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AngleFee
public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed transverse drops paid on a longitudinal path
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Spans.Joint
open scoped Interval

variable {n : ℕ} {L s r δ y z p k h b B τ D u : ℝ} {P : Packing (Fin n) L L}
    {v q : Point → ℝ} {F : TransverseFlow v s} {G : TransverseFlow q s}
    {w : Point → ℝ≥0∞} {j right : Bool} {V : ℝ → ℝ → ℝ}

/-- The test uses the whole half-plane. The common cut belongs to
the left side and can be discarded on either path for free. -/
def half (y : ℝ) (right : Bool) : Set Point :=
  if right then {z | y < z.1} else {z | z.1 ≤ y}

theorem half_measurable (y : ℝ) (right : Bool) : MeasurableSet (half y right) := by
  cases right
  · exact measurableSet_le measurable_fst measurable_const
  · exact measurableSet_lt measurable_const measurable_fst

def price (G : TransverseFlow q s) (g : Point → ℝ) (y : ℝ) (right : Bool) (k : ℝ) :=
  (half y right).indicator (fun z => ENNReal.ofReal (g z - g (land G k z)))

theorem price_measurable (hv : ContDiff ℝ 1 q) {g : Point → ℝ} (mg : Measurable g)
    (G : TransverseFlow q s) (y : ℝ) (right : Bool) (k : ℝ) :
    Measurable (price G g y right k) :=
  (mg.sub (mg.comp (land_measurable G hv k))).ennreal_ofReal.indicator (half_measurable ..)

private theorem side_mem (hy : y ∈ Icc 0 L) {t a : ℝ} (ht : t ∈ spanInterval L y right)
    (ne : t ≠ y) : (t,a) ∈ half y right := by
  cases right
  · rw [spanInterval,uIcc_of_ge (remote_order hy).1] at ht
    exact ht.2
  rw [spanInterval,uIcc_of_le (remote_order hy).2] at ht
  exact lt_of_le_of_ne ht.1 (Ne.symm ne)

private theorem span_room (hy : y ∈ Icc 0 L) (start : s ≤ -5) (stop : L + 5 ≤ r) :
    spanInterval L y right ⊆ Icc s r := by
  have bounds : y ∈ Icc s r := ⟨start.trans (by linarith [hy.1]),hy.2.trans (by linarith)⟩
  cases right
  · rw [spanInterval,uIcc_of_ge (remote_order hy).1]
    exact Icc_subset_Icc start bounds.2
  rw [spanInterval,uIcc_of_le (remote_order hy).2]
  exact Icc_subset_Icc bounds.1 stop

theorem priced_width (P : Packing (Fin n) L L) (d : TransportDirection) (F : TransverseFlow v s)
    (p y : ℝ) (right : Bool) (z : ℝ) {C : ℝ} (nc : 0 ≤ C) :
    (∫⁻ t in spanInterval L y right, ENNReal.ofReal C *
      ENNReal.ofReal (high P d p (move F y t z,t))) =
    ENNReal.ofReal (C * spanWidth P d F p y right z) := by
  let g := fun t => high P d p (move F y t z,t)
  have pos (t) : 0 ≤ g t := by unfold g high highBit; split <;> simp
  have m : Measurable g := (high_measurable P d p).comp
    (((F.continuous_trajectory (F.label (z,y))).prodMk continuous_id').measurable)
  have i : IntegrableOn g (spanInterval L y right) := by
    apply (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono' m.aestronglyMeasurable
    apply ae_of_all
    intro t
    unfold g high highBit
    split <;> simp
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul nc,
    spanWidth,ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ pos)]

/-- A high tile on the new path has three ways of being paid for.
The old path is high, the time was discarded, or the fixed-step flight
suffers a drop up to the two path errors. -/
private theorem path_charge (hy : y ∈ Icc 0 L)
    (fee : NeighborCost G (reading V p b) P j p D h w) (hk : |k| = h)
    {W : Set ℝ} {t : ℝ} (ht : t ∈ spanInterval L y right)
    (close : |move F y t u - (move F y t z + k)| ≤ D)
    (ok : t ∉ W → high P (axis j) p (move F y t z, t) = 1 →
      truncate p b (V (move F y t z) t) = 1) :
    let C := ENNReal.ofReal (p - 2*b)
    C * ENNReal.ofReal (high P (axis j) p (move F y t z,t)) ≤
      price G (reading V p b) y right k (t,move F y t z) +
      (w (move F y t z,t) + w (move F y t u,t)) +
      (W ∪ {y}).indicator (fun _ => C) t +
      C * ENNReal.ofReal (high P (axis j) p (move F y t u,t)) := by
  intro C
  by_cases hi : high P (axis j) p (move F y t z, t) = 1
  · rw [hi,ENNReal.ofReal_one,mul_one]
    by_cases old : high P (axis j) p (move F y t u,t) = 1
    · rw [old,ENNReal.ofReal_one,mul_one]
      exact le_add_left le_rfl
    by_cases bad : t ∈ W ∪ {y}
    · rw [indicator_of_mem bad]
      exact le_add_right (le_add_left le_rfl)
    have read := ok (fun e => bad (.inl e)) hi
    have test : reading V p b (t,move F y t z) = p - 2*b := by simp [reading,read]
    have near := fee _ _ _ _ hk close old
    refine le_add_right (le_add_right ?_)
    rw [price,indicator_of_mem (side_mem hy ht (fun e => bad (.inr e))),test]
    let a := reading V p b (land G k (t,move F y t z))
    exact (ENNReal.ofReal_le_ofReal (by linarith : p-2*b ≤ (p-2*b - a) + a)).trans
      ((ENNReal.ofReal_add_le ..).trans (add_le_add le_rfl near))
  have off : high P (axis j) p (move F y t z,t) = 0 := by
    unfold high highBit at hi ⊢
    split at hi
    · contradiction
    rename_i hne
    exact ite_eq_right hne
  simp [off]

theorem toll_measurable (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    (mw : Measurable w) (y r : ℝ) : Measurable (toll F w y r) := by
  have meas : Measurable (Function.uncurry fun z u => w (move F y u z,u)) :=
    mw.comp (measurable_swap.comp ((flight_measurable (F := F) (y := y) hv measurable_id).comp
      measurable_swap))
  exact meas.lintegral_prod_right' (ν := volume.restrict (Icc s r))

/-- Pay for a width increment with one signed drop, irrespective of
which end of the pair is the larger. The sign k points from z to u. -/
theorem path_price (sep : 2 * b < p) (hy : y ∈ Icc 0 L)
    (start : s ≤ -5) (stop : L + 5 ≤ r)
    (fee : NeighborCost G (reading V p b) P j p D h w) (hk : |k| = h)
    (mw : Measurable w) (mg : Measurable (reading V p b)) (hv : ContDiff ℝ 1 q)
    (nz : 0 ≤ B) (nt : 0 ≤ τ)
    (cz : toll F w y r z ≤ ENNReal.ofReal B) (cu : toll F w y r u ≤ ENNReal.ofReal B)
    {W : Set ℝ} (mW : MeasurableSet W) (cW : volume W ≤ ENNReal.ofReal τ)
    (close : ∀ t ∈ Icc s r, |move F y t u - (move F y t z + k)| ≤ D)
    (ok : ∀ t, t ∉ W → high P (axis j) p (move F y t z, t) = 1 →
      truncate p b (V (move F y t z) t) = 1) (right : Bool) :
    ENNReal.ofReal ((p - 2*b) * (spanWidth P (axis j) F p y right z -
        spanWidth P (axis j) F p y right u - τ) - 2*B) ≤
      toll F (price G (reading V p b) y right k ∘ Prod.swap) y r z := by
  let g := price G (reading V p b) y right k
  let C := p - 2*b
  let I := spanInterval L y right
  let T := W ∪ {y}
  have mt : MeasurableSet T := mW.union (measurableSet_singleton _)
  have nc : 0 ≤ C := (sub_pos.mpr sep).le
  have room : I ⊆ Icc s r := span_room hy start stop
  have m (a : ℝ) : Measurable (fun t => (move F y t a,t)) :=
    ((F.continuous_trajectory (F.label (a,y))).prodMk continuous_id').measurable
  have md : Measurable (fun t => g (t,move F y t z)) :=
    (price_measurable hv mg G y right k).comp (measurable_swap.comp (m z))
  have mt' : Measurable (T.indicator (fun _ => ENNReal.ofReal C)) :=
    measurable_const.indicator mt
  have ca : (∫⁻ t in I, T.indicator (fun _ => ENNReal.ofReal C) t) ≤
      ENNReal.ofReal C * ENNReal.ofReal τ := by
    apply (setLIntegral_le_lintegral I _).trans
    rw [lintegral_indicator mt,setLIntegral_const]
    exact mul_le_mul_right ((measure_union_le ..).trans (by simpa using cW)) _
  have hi := setLIntegral_mono' (μ := volume) (show MeasurableSet I from measurableSet_uIcc)
    (fun t ht => path_charge hy fee hk ht (close t (room ht)) (ok t))
  have wz : Measurable (fun t => w (move F y t z,t)) := mw.comp (m z)
  have bit : Measurable (fun t => ENNReal.ofReal (p - 2*b) *
      ENNReal.ofReal (high P (axis j) p (move F y t u,t))) :=
    measurable_const.mul (((high_measurable P (axis j) p).comp (m u)).ennreal_ofReal)
  rw [lintegral_add_right _ bit,lintegral_add_right _ mt',
    lintegral_add_left md,lintegral_add_left wz,priced_width _ _ _ _ _ _ _ nc,
    priced_width _ _ _ _ _ _ _ nc] at hi
  have mz := (lintegral_mono_set (f := fun t => w (move F y t z,t)) room).trans cz
  have mu := (lintegral_mono_set (f := fun t => w (move F y t u,t)) room).trans cu
  have n := spanWidth_nonneg P (axis j) F p y right u
  rw [mul_sub,mul_sub,ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_sub _ (by positivity),ENNReal.ofReal_sub _ (by positivity),
    tsub_le_iff_right,tsub_le_iff_right,tsub_le_iff_right,two_mul B,ENNReal.ofReal_add nz nz,
    ENNReal.ofReal_mul nc (q := τ)]
  exact hi.trans (add_le_add (add_le_add (add_le_add (lintegral_mono_set room)
    (add_le_add mz mu)) ca) le_rfl)

end SquarePacking.WastedSpace.SharpWaste.Gap
