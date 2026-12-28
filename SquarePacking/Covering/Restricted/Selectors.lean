module

public import SquarePacking.Covering.Restricted.Geometry
public import SquarePacking.Covering.Restricted.Bounded

/-! # Reducing directional selectors to ordinary covering

Test a finite fractional packing against a finite measure on selectors.
One compatible selector costs at most one, and any other selector
costs at most the area of its patch. Only the claims and the exceptional
set need to be measurable. The witnessing points can be chosen separately.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open SquarePacking.Finite.Selector

namespace SquarePacking.Covering.Directional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Point → ℝ} {Z : Set Ω} {ε δ L : ℝ}

def claims (f : Ω → Point → ℝ) (t : UnitSquare) : Set Ω :=
  {ω | matchesProjections (f ω) t}

/-- The claim predicates need only be measurable for legal tests. -/
def System (μ : Measure Ω) (f : Ω → Point → ℝ) (L : ℝ) : Prop :=
  ∀ t : UnitSquare, t.closedTile ⊆ board L →
    MeasurableSet (claims f t) ∧ 1 ≤ μ.real (claims f t)

def penalty (ε : ℝ) := 4 * (1 + ε) ^ 2 - 1

private theorem area (g : Point → ℝ) (a : ℝ) (he : 0 ≤ ε) :
    volume.real (patch g a ε) = 1 + penalty ε := by
  unfold patch penalty
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

variable {ι : Type} [Fintype ι] {tile : ι → UnitSquare} {w : ι → ℝ}

/-- Integrating point capacity on an arbitrary finite patch includes
the entire weight of each selected tile contained in that patch. -/
private theorem on_patch (pack : Fractional tile w) {S : Set Point} (finite : volume S ≠ ⊤)
    (I : Set ι) (inside : ∀ i ∈ I, (tile i).closedTile ⊆ S) :
    ∑ i, I.indicator w i ≤ volume.real S := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  let g (i : ι) := (tile i).closedTile.indicator (fun _ => w i)
  have hi (i : ι) : Integrable (g i) (volume.restrict S) :=
    (integrable_const _).indicator (tile i).isClosed_closedTile.measurableSet
  calc
    _ ≤ ∑ i, ∫ p in S, g i p := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : i ∈ I
      · rw [indicator_of_mem h]
        unfold g
        rw [integral_indicator_const _ (tile i).isClosed_closedTile.measurableSet,
          measureReal_restrict_apply (tile i).isClosed_closedTile.measurableSet,
          inter_eq_self_of_subset_left (inside i h), measureReal_def, (tile i).volume_closedTile,
          ENNReal.toReal_one, one_smul]
      rw [indicator_of_notMem h]
      exact integral_nonneg (fun _ => indicator_nonneg (fun _ _ => pack.1 i) _)
    _ = ∫ p in S, ∑ i, g i p := (integral_finsetSum _ fun i _ => hi i).symm
    _ ≤ ∫ _ in S, (1 : ℝ) :=
      integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_const _) pack.2
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]

omit [MeasurableSpace Ω] in
private theorem charge (pack : Fractional tile w)
    (angles : ∀ i, sine (orientation (tile i).angle) ≤ ε) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (good : ∀ ω ∉ Z, ∃ p, Agrees (f ω) p ε δ) (ω : Ω) :
    (∑ i, (claims f (shift (1 + 2 * δ) (tile i))).indicator (fun _ => w i) ω) ≤
      1 + Z.indicator (fun _ => penalty ε) ω := by
  let a := 1 + 2 * δ
  have ha : 1 ≤ a := by unfold a; linarith
  by_cases bad : ω ∈ Z
  · let I := {i | ω ∈ claims f (shift a (tile i))}
    have finite : volume (patch (f ω) a ε) ≠ ⊤ :=
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    have bound := on_patch pack finite I (fun i h => exceptional ha (angles i) h)
    rw [indicator_of_mem bad, ← area _ a he]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) bound
    by_cases h : i ∈ I
    · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ claims f (shift a (tile i)) from h)]
    rw [indicator_of_notMem h, indicator_of_notMem (show ω ∉ claims f (shift a (tile i)) from h)]
  rw [indicator_of_notMem bad, add_zero]
  obtain ⟨p, hp⟩ := good ω bad
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (pack.2 (pull a p))
  by_cases h : ω ∈ claims f (shift a (tile i))
  · rw [indicator_of_mem h, indicator_of_mem (compatible hd (angles i) hp h)]
  rw [indicator_of_notMem h]
  exact indicator_nonneg (fun _ _ => pack.1 i) _

/-- The geometric reduction uses no hypotheses on the analytic estimates. -/
theorem reduction (sys : System μ f L) (hl : 0 ≤ L) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (mz : MeasurableSet Z) (good : ∀ ω ∉ Z, ∃ p, Agrees (f ω) p ε δ) :
    budget (L / (1 + 2 * δ)) (Restricted.angles ε) ≤
      μ.real univ + penalty ε * μ.real Z := by
  let a := 1 + 2 * δ
  have ha : 1 ≤ a := by unfold a; linarith
  rw [← duality (by positivity)]
  apply csSup_le ⟨0, zero_mem_weights _ _⟩
  rintro _ ⟨ι, inst, t, w, fit, pack, rfl⟩
  let C i := claims f (shift a (t i))
  have mc (i) : MeasurableSet (C i) ∧ 1 ≤ μ.real (C i) := sys _ (legal ha (fit i).1)
  let g (i) := (C i).indicator (fun _ => w i)
  have int (i) : Integrable (g i) μ := (integrable_const _).indicator (mc i).1
  calc
    _ ≤ ∑ i, ∫ ω, g i ω ∂μ := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold g
      rw [integral_indicator_const _ (mc i).1, smul_eq_mul]
      exact le_mul_of_one_le_left (pack.1 i) (mc i).2
    _ = ∫ ω, ∑ i, g i ω ∂μ := (integral_finsetSum _ fun i _ => int i).symm
    _ ≤ ∫ ω, 1 + Z.indicator (fun _ => penalty ε) ω ∂μ :=
      integral_mono (integrable_finsetSum _ fun i _ => int i)
        ((integrable_const _).add ((integrable_const _).indicator mz))
        (charge pack (fun i => (fit i).2) he hd good)
    _ = _ := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator mz),
        integral_const, integral_indicator_const _ mz, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- The integer comparison uses the original side k even if k/(1+2δ) is below one. -/
theorem saving_le {k : ℕ} (hk : 0 < k) (sys : System μ f k) (hd : 0 ≤ δ)
    {q C : ℝ} (hq : 2 ≤ q) (hc : 0 ≤ C)
    (upper : ∀ x : ℝ, 0 < x → x ≤ k →
      saving x (Restricted.angles (1 / q)) ≤ C * (q + (k - x) * q ^ 2))
    (mz : MeasurableSet Z) (good : ∀ ω ∉ Z, ∃ p, Agrees (f ω) p (1 / q) δ) :
    (k : ℝ) ^ 2 - μ.real univ ≤ penalty (1 / q) * μ.real Z +
      C * q + 4 * δ * (k : ℝ) ^ 2 + 2 * C * δ * k * q ^ 2 := by
  let x := (k : ℝ) / (1 + 2 * δ)
  have pos : 0 < x := by unfold x; positivity
  have eq : x * (1 + 2 * δ) = k := div_mul_cancel₀ _ (by positivity)
  have le : x ≤ k := by nlinarith
  have gap : (k : ℝ) - x ≤ 2 * δ * k := by nlinarith
  have sq : (k : ℝ) ^ 2 - x ^ 2 ≤ 4 * δ * (k : ℝ) ^ 2 := by
    linarith only [mul_le_mul gap (show (k : ℝ) + x ≤ 2 * k by linarith)
      (by positivity) (by positivity)]
  have h := upper x pos le
  unfold saving at h
  have cost := reduction sys (by positivity) (by positivity) hd mz good
  have err := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right gap (sq_nonneg q)) hc
  change budget x _ ≤ _ at cost
  linarith only [cost, sq, h, err]

/-- If the reciprocal cutoff squared is at most the board side, the
extra error from the left-hand estimate is absorbed by the area loss. -/
theorem power_bound {k : ℕ} (hk : 0 < k) (sys : System μ f k) (hd : 0 ≤ δ)
    {q A B M : ℝ} (hq : 2 ≤ q) (long : q ^ 2 ≤ k)
    (hb : 1 ≤ B) (est : Restricted.Estimates B)
    (ha : 1 ≤ A) (arcs : Restricted.ArcEstimates (Restricted.uniform B) A)
    (mz : MeasurableSet Z) (good : ∀ ω ∉ Z, ∃ p, Agrees (f ω) p (1 / q) δ)
    (rate : δ * (k : ℝ) ^ 2 ≤ M * q) :
    (k : ℝ) ^ 2 - μ.real univ ≤ 8 * μ.real Z +
      (Restricted.near A + (4 + 2 * Restricted.near A) * M) * q := by
  have nn : 0 ≤ Restricted.near A := by unfold Restricted.near; positivity
  have upper := saving_le hk sys hd hq nn
    (fun _ pos le => Restricted.below_integer ha arcs hq (Restricted.rectangle hb est hq) pos le)
    mz good
  have cost : penalty (1 / q) ≤ 8 := by
    have cap : 1 / q ≤ 1 / 2 := by gcongr
    unfold penalty
    nlinarith [show 0 ≤ 1 / q by positivity]
  have err := mul_le_mul_of_nonneg_left long (by positivity : 0 ≤ Restricted.near A * δ * k)
  linarith only [upper, mul_le_mul_of_nonneg_right cost (measureReal_nonneg (μ := μ) (s := Z)),
    err, mul_le_mul_of_nonneg_left rate (by positivity : 0 ≤ 4 + 2 * Restricted.near A)]

end SquarePacking.Covering.Directional
