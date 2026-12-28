module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PrincipalInterval
public import SquarePacking.WastedSpace.SharpWaste.Typical.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # What a single retained label supplies
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

def zone (x : ℝ) := Icc (-2 : ℝ) (x ^ 30 + 2)

/-- The scaled cost c includes the floor twice. This retains separate
control of the floor after proving a lower bound for the cap. -/
structure WindowAt (g p : ℝ → ℝ) (x c b h κ : ℝ) : Prop where
  floor : 0 ≤ h
  price : c = b + h
  error : (∫⁻ t in zone x, ENNReal.ofReal |g t - p t|) ≤ ENNReal.ofReal (κ * x ^ 12)
  cap : b < x ^ 5 → ∀ t, p t ≤ b / x ^ 12
  variation : b < x ^ 5 →
    eVariationOn (fun t => max (p t - h / x ^ 12) 0) univ = ENNReal.ofReal (2 * ((b - h) / x ^ 12))
  interval : ∀ A H, b ≤ A → A < x ^ 5 → 0 < H → H ≤ A → A < 2 * H →
    (∃ t, (H + h) / x ^ 12 ≤ p t) →
    ∃ l r, l ≤ r ∧ (∀ t ∈ Icc l r, (2 * H - A) / x ^ 12 ≤ p t) ∧
      ∀ t ∉ Icc l r, p t ≤ (H + h) / x ^ 12

variable {n : ℕ} {x δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)}
    {Q : Tube P.pinwheelCompletion δ} {R : Work}

theorem window_at {ρ η κ B H τ : ℝ} {g : ℝ → ℝ} (px : 0 < x)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (ready : Q.Ready R ρ η κ B H) (flat : Q.slope = 0) (id' : Q.transform = id)
    (fin : lowVariation Q R (1 / x ^ 7) ≠ ∞)
    (err : (∫⁻ t in zone x, ENNReal.ofReal |g t - uncut Q R t|) ≤ ENNReal.ofReal (τ * x ^ 12)) :
    let b := cellCap Q R (1 / x ^ 7) * x ^ 12
    let h := Q.floor / Q.M * x ^ 12
    WindowAt g (uncut Q R) x (b + h) b h τ := by
  intro b h
  have hl : 0 ≤ x ^ 30 := by positivity
  have floor := div_nonneg ready.floor ready.weight.pos.le
  have cost : b / x ^ 12 = cellCap Q R (1 / x ^ 7) := mul_div_cancel_right₀ _ (by positivity)
  have fee : h / x ^ 12 = Q.floor / Q.M := mul_div_cancel_right₀ _ (by positivity)
  have eq : x ^ 5 / x ^ 12 = 1 / x ^ 7 := by field_simp
  have cap (small : b < x ^ 5) : ∀ t, uncut Q R t ≤ b / x ^ 12 := by
    rw [cost]
    exact cap_profile hl hp hs ready.toBasic flat fin (by
      rw [← cost,← eq]; gcongr)
  refine ⟨mul_nonneg floor (by positivity),rfl,err,cap,?_,?_⟩
  · intro small
    have id : (fun t => max (uncut Q R t - h / x ^ 12) 0) =
        (fun t => min (Q.clipped R t) (1 / x ^ 7)) := by
      funext t
      rw [fee,min_eq_left]
      · rfl
      have le : uncut Q R t ≤ 1 / x ^ 7 := (cap small t).trans (by rw [← eq]; gcongr)
      exact max_le (by change uncut Q R t - _ ≤ _; linarith) (by positivity)
    rw [id,sub_div,cost,fee,cellCap,add_sub_cancel_right,mul_div_cancel₀ _ (by norm_num)]
    exact (ENNReal.ofReal_toReal fin).symm
  intro A H le cut ph ha deep hit
  let f := fun t => min (Q.clipped R t) (1 / x ^ 7)
  have small : A / x ^ 12 < 1 / x ^ 7 := by rw [← eq]; gcongr
  have bound : eVariationOn f univ ≤ ENNReal.ofReal (2 * (A / x ^ 12)) := by
    have price := div_le_div_of_nonneg_right le (by positivity : 0 ≤ x ^ 12)
    rw [cost,cellCap] at price
    change lowVariation Q R (1 / x ^ 7) ≤ _
    exact (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal
      (by linarith only [price,floor]))
  have reach : ∃ t, H / x ^ 12 ≤ Q.clipped R t := by
    obtain ⟨t,high⟩ := hit
    rw [add_div,fee] at high
    exact ⟨t,(le_sub_iff_add_le.mpr high).trans (le_max_left ..)⟩
  have pay : eVariationOn f univ ≤ ENNReal.ofReal (2 * ((A + 0) * (1 / x ^ 12))) := by
    rwa [add_zero,← div_eq_mul_one_div]
  obtain ⟨l,r,lr,_,_,inner,outer⟩ := long_interval hl hp hs ready flat id'
    (by positivity : 0 < 1 / x ^ 12) (sub_nonneg.mpr ha) (by linarith : A - H < A)
    (le_refl 0) (by rwa [add_zero,← div_eq_mul_one_div]) pay
    (by rwa [sub_sub_cancel,← div_eq_mul_one_div])
  rw [sub_sub_cancel,← div_eq_mul_one_div] at outer
  refine ⟨l,r,lr,?_,?_⟩
  · intro t ht
    have low := (inner t ht).1
    rw [show A - 2 * (A - H) - 0 = 2 * H - A by ring,← div_eq_mul_one_div] at low
    have pos : 0 < (2 * H - A) / x ^ 12 := div_pos (sub_pos.mpr deep) (by positivity)
    have le : (2 * H - A) / x ^ 12 ≤ uncut Q R t - Q.floor / Q.M :=
      (le_max_iff.mp low).resolve_right pos.not_ge
    linarith only [le,floor]
  intro t ht
  rw [add_div,fee]
  exact sub_le_iff_le_add.mp ((le_max_left ..).trans (outer t ht).le)

end SquarePacking.WastedSpace.SharpWaste.Typical
