module

public import SquarePacking.WastedSpace.BelowInteger.Cuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Accounting for the bends of a moving cut

An ordinary block adds one positive change in slope. The last block
cancels that change at its clipping height. Keep both the area correction
and the total absolute variation for the final wall packing.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

/-- A cut ending in the line s + g y, with bends no higher than H.
Each bend of size b at t contributes b t²/2 to the area to the left. -/
def Profile (X : ℝ → ℝ) (s g H C V : ℝ) : Prop :=
  ∃ (n : ℕ) (b t : Fin n → ℝ), (∀ i, t i ∈ Icc 0 H) ∧
    (∑ i, b i * (t i) ^ 2 / 2) = C ∧ (∑ i, |b i|) = V ∧
    ∀ y, X y = s + g * y + ∑ i, b i * max (t i - y) 0

variable {s g H C V z : ℝ} {X : ℝ → ℝ} {B P : ℕ}

theorem Profile.first (s g H : ℝ) : Profile (fun y => s + g * y) s g H 0 0 := by
  exact ⟨0,0,0,by simp,by simp,by simp,by simp⟩

theorem Profile.line (h : Profile X s g H C V) {y : ℝ} (hy : H ≤ y) :
    X y = s + g * y := by
  obtain ⟨_,b,t,ht,_,_,eq⟩ := h
  rw [eq,Finset.sum_eq_zero (fun i _ => by
    rw [max_eq_right (sub_nonpos.mpr ((ht i).2.trans hy)),mul_zero]),add_zero]

theorem Profile.raise (h : Profile X s g H C V) {H' : ℝ} (le : H ≤ H') :
    Profile X s g H' C V := by
  obtain ⟨n,b,t,ht,c,v,eq⟩ := h
  exact ⟨n,b,t,fun i => ⟨(ht i).1,(ht i).2.trans le⟩,c,v,eq⟩

private theorem insert (h : Profile X s g H C V) {Y : ℝ → ℝ} {s' g' u r : ℝ}
    (hu : 0 ≤ u) (le : H ≤ u)
    (step : ∀ y, Y y = X y + (s' - s) + (g' - g) * y + r * max (u - y) 0) :
    Profile Y s' g' u (C + r * u ^ 2 / 2) (V + |r|) := by
  obtain ⟨n,b,t,ht,c,v,eq⟩ := h.raise le
  refine ⟨n+1,Fin.cons r b,Fin.cons u t,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · exact ⟨hu,le_rfl⟩
    · exact ht _
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,c,add_comm]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,v,add_comm]
  intro y
  rw [step,eq,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

theorem Profile.next (h : Profile X s g B C V) (hk : 0 < κ z g) (P : ℕ) :
    Profile (ordinary X z g B P) (advance s z g B P) (g + κ z g) B
      (C + κ z g * (B : ℝ) ^ 2 / 2) (V + κ z g) := by
  have adj := insert (Y := ordinary X z g B P) (s' := advance s z g B P) (g' := g + κ z g)
    (r := κ z g) h (Nat.cast_nonneg B) le_rfl
  rw [abs_of_pos hk] at adj
  apply adj
  intro y
  unfold ordinary advance
  rcases le_total y (B : ℝ) with le | le
  · rw [max_eq_right (sub_nonpos.mpr le),max_eq_left (sub_nonneg.mpr le)]
    ring
  rw [max_eq_left (sub_nonneg.mpr le),max_eq_right (sub_nonpos.mpr le)]
  ring

def stop (s z g : ℝ) (P : ℕ) := s + P * pitch g + pad z g
def duration (z g : ℝ) (P : ℕ) := (P : ℝ) / Z z g

theorem duration_mul (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) (P : ℕ) :
    κ z g * duration z g P = (pitch g - 1) * P := by
  unfold duration κ
  rw [mul_assoc,mul_div_cancel₀ _ (Z_pos hz hg hd).ne']

theorem Profile.last (h : Profile X s g B C V)
    (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) (P : ℕ) :
    let J := duration z g P
    Profile (clipped X z g B P) (stop s z g P) g (B + J)
      (C - κ z g * (B * J + J ^ 2 / 2)) (V + 2 * κ z g) := by
  intro J
  have pos : 0 ≤ J := div_nonneg (Nat.cast_nonneg _) (Z_pos hz hg hd).le
  have hk := bend_pos hz hg hd
  have eq : κ z g * J = (pitch g - 1) * P := duration_mul hz hg hd _
  have bound : (B : ℝ) ≤ B + J := le_add_of_nonneg_right pos
  have step := insert (Y := clipped X z g B P) (s' := stop s z g P) (g' := g)
    (r := -κ z g) (h.next hk P) ((Nat.cast_nonneg B).trans bound) bound
  rw [abs_neg,abs_of_pos hk,show V + κ z g + κ z g = V + 2 * κ z g by ring,
    show C + κ z g * (B : ℝ) ^ 2 / 2 + -κ z g * (B + J) ^ 2 / 2 =
      C - κ z g * (B * J + J ^ 2 / 2) by ring] at step
  apply step
  intro y
  rw [clipped_eq X B P hz hg hd]
  change X y + P + pad z g + κ z g * min (max (y - B) 0) J = _
  unfold stop advance ordinary
  rcases le_total y ((B : ℝ) + J) with le | le
  · rw [min_eq_left (max_le (by linarith) pos),max_eq_left (sub_nonneg.mpr le)]
    linarith only [eq]
  rw [max_eq_left (by linarith : 0 ≤ y - B),min_eq_right (by linarith),
    max_eq_right (sub_nonpos.mpr le)]
  linarith only [eq]

end SquarePacking.WastedSpace.BelowInteger.Block
