module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunCharge
public import SquarePacking.WastedSpace.SharpWaste.Gap.WasteBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common budget on the two selected cuts
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}

/-- Variation measures for the actual restarted pieces, before
summing any jumps that might cancel. -/
def ReturnBudget (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (p q S η : ℝ) :=
  ∃ ν : Index f → Measure ℝ,
    (∀ i, TimeMeasure ((windows f i).value (R i)) (R i).first (R i).last (ν i)) ∧
    ∀ d, movingMeasure (windows f) R (long f) ν d univ ≤
      ENNReal.ofReal ((4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * (q * (1 / x ^ 6))))

/-- The density is on entering labels, including rejected ones. Keep
its excess estimate attached to the very same working intervals. -/
def LowDensity (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (p σ : ℝ) :=
  ∃ a ∈ Icc 0 (2 * (p * x ^ 6) ^ 2), ∀ j, ∃ c : ℝ → ℝ,
    Pays (windows f) R (long f) (1 / x ^ 7) (axis j) x c ∧
    Measurable c ∧ (∀ z, 0 ≤ c z) ∧ Excess c a (x ^ 30) (σ / 5 * a)

def RunBudget (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (p q S σ η : ℝ) :=
  s ≤ -5 ∧ L + 5 ≤ r ∧ (∀ i, Adjusted (windows f i) (R i)) ∧
    Prepared f R ∧ ReturnBudget f R p q S η ∧
    Leaves f R (1 / x ^ 7) (p * x ^ 6) q σ ∧
    (∀ j, (∫⁻ z, highCharge f R j (1 / x ^ 7) z) ≤
      ENNReal.ofReal ((4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * (q * (1 / x ^ 6))))) ∧
    LowDensity f R p σ ∧ 1 ≤ x ∧ γ ≤ 1 / 10 ∧ WasteBound (windows f) R σ

/-- Take both peak budgets and the physical comparison from one witness.
In particular, no selection is repeated after seeing a leaf. -/
theorem ClockBoard.budget {p q σ η B ε : ℝ} {positive : Bool}
    (board : ClockBoard P δ p x (optimizer r) r q B σ ε positive)
    (hu : r < 1) (hl : 1 ≤ L) (root : x = rootScale L) (pη : 0 < η) (sq : σ ≤ q)
    (small : ((4 * (2 * (1 - r) / optimizer r ^ 2) + η) * 3 + 1) * q ≤
      η * √(2 * optimizer r)) :
    ∃ s v M α N k K J A ρ ξ D h γ Z : ℝ,
      ∃ (f : Matched P x s v δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work),
        RunBudget f R p q (2 * (1 - r) / optimizer r ^ 2) σ η := by
  obtain ⟨height,_,⟨ζ,hζ,e,he,u,v,τ,su,cheap,bundle⟩,_⟩ := board
  obtain ⟨ι,inst,Q,V,flag,W,μ,ν,_,law,_,cost,bal,⟨more,paid⟩,lines⟩ := bundle
  obtain ⟨z,s,t,M,α,N,k,K,J,A,ρ,ξ,D,h,γ,Z,hz,side,w,m,f,R,e',match',_,_,start,stop,
    sg,adj,prep,leaves⟩ := more
  have eq : x = z := by
    rw [root,side,rootScale,← Real.rpow_natCast_mul (zero_le_one.trans hz)]
    norm_num
  subst z W μ
  rw [← side] at stop
  have px := zero_lt_one.trans_le hz
  have ps : 0 < 2 * (1 - r) / optimizer r ^ 2 := by
    have := optimizer_pos hu
    have := sub_pos.mpr hu
    positivity
  have energy : L ^ (3 / 5 : ℝ) = x ^ 18 := by rw [root]; exact (root_laws hl).2.1
  have pe : 0 < L ^ (3 / 5 : ℝ) := by rw [energy]; positivity
  have localCost := (paid.waste_bound law pe he hζ.2 cheap cost bal).reindex
    (T := windows f) (V := R) e' (fun i => ⟨(match' i).1,(match' i).2.1⟩)
  have lim := high_limits hu pe hζ.1 cost bal
  rw [energy] at lim
  have raw := ENNReal.ofReal_le_ofReal
    (charge_scale px ps pη (four_trips hu) small (hζ.2.trans sq) bal.1.le)
  refine ⟨s,t,M,α,N,k,K,J,A,ρ,ξ,D,h,γ,Z,f,R,start,stop,adj,prep,
    ⟨ν ∘ e',?_,?_⟩,leaves.mono he.2,?_,?_,hz,sg,localCost⟩
  · intro i
    simpa only [(match' i).1,(match' i).2.1,Function.comp_apply] using law (e' i)
  · intro d
    rw [reindex_moving match']
    exact (lim d).2.trans raw
  · intro j
    exact (reindex_peak match' j).trans ((lim _).1.trans raw)
  have pa := optimizer_pos hu
  have upper : optimizer r ≤ 2 * (p * x ^ 6) ^ 2 := by
    have lo := pow_le_pow_left₀ (by positivity) height.1 2
    rw [div_pow,sq_sqrt (by positivity)] at lo
    linarith only [lo]
  refine ⟨optimizer r,⟨pa.le,upper⟩,?_⟩
  intro j
  obtain ⟨c,pay,mc,nc,ex,_⟩ := lines (axis j)
  refine ⟨c,?_,mc,nc,?_⟩
  · intro i keep dir y hy
    have bill := pay (e' i) ((match' i).2.2.trans keep)
      (by rw [(match' i).1]; exact dir) y (by rw [(match' i).1]; exact hy)
    simpa only [(match' i).1,(match' i).2.1,← root] using bill
  unfold Excess at ex ⊢
  exact ex.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left su (div_nonneg (he.1.le.trans he.2) (by norm_num)))
    (by positivity)))

end SquarePacking.WastedSpace.SharpWaste.Gap
