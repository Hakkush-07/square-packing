module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The six terms of the common estimate

Keep the contributions of the windows separate for later section
tests. The moving term is the interior variation with physical
width, plus both jumps to zero. Totals are in area units here.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    {L δ ρ η κ τ m ε T e K N C E : ℝ} {P : Packing (Fin n) L L}
    {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work} {long : α → Bool}

open Classical in
def along {ι : Type*} {tile : ι → UnitSquare} (Q : α → Tube tile δ)
    (d : TransportDirection) (v : α → ℝ≥0∞) :=
  ∑ i, if (Q i).d = d then v i else 0

theorem both (v : α → ℝ≥0∞) :
    along Q .vertical v + along Q .horizontal v = ∑ i, v i := by
  classical
  rw [along,along,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases (Q i).d <;> simp

section

variable {ι : Type} {tile : ι → UnitSquare}
    (Q : α → Tube tile δ) (R : α → Work) (long : α → Bool) (T μ : ℝ) (ν : α → Measure ℝ)

def low (i : α) :=
  if long i then ENNReal.ofReal T *
    eVariationOn (fun t => min ((Q i).clipped (R i) t) μ) univ else 0

def high (i : α) :=
  if long i then ENNReal.ofReal T *
    eVariationOn (fun t => cut μ ((Q i).clipped (R i) t)) univ else 0

def moving (i : α) :=
  if long i then 0 else (Q i).interiorMass (R i) (ν i) + ∑ b, (Q i).jump (R i) b

def six :=
  (along Q .vertical (low Q R long T μ) + along Q .horizontal (low Q R long T μ)) +
  (along Q .vertical (high Q R long T μ) + along Q .horizontal (high Q R long T μ)) +
  (along Q .vertical (moving Q R long ν) + along Q .horizontal (moving Q R long ν))

end

structure Selection {ι : Type*} {tile : ι → UnitSquare} (Q : α → Tube tile δ)
    (R : α → Work) (long : α → Bool) (L m ε T K e : ℝ) : Prop where
  mass : 0 < m
  error : 0 ≤ ε
  scale : 0 ≤ T
  retained : ∀ i, long i = true → (Q i).slope = 0 ∧ (Q i).transform = id ∧
    (R i).first ≤ -2 ∧ L + 2 ≤ (R i).last ∧ m * T ≤ (Q i).M
  short : ∀ i, long i = false →
    (Q i).transform = compareAt (2 * K * e) (Q i).slope ((Q i).floor / (Q i).M)
  widths : ∀ i, long i = false → ∃ l : ℝ, m * l ≤ (Q i).M ∧
    ∀ t ∈ Icc (R i).first (R i).last, (Q i).width t ≤ (1 + ε) * l

theorem width_ratio {l M w : ℝ} (hm : 0 < m) (hε : 0 ≤ ε)
    (mass : m * l ≤ M) (width : w ≤ (1 + ε) * l) :
    w ≤ (1 + ε) / m * M := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right width hm.le,
    mul_le_mul_of_nonneg_left mass (show 0 ≤ 1 + ε by linarith)]

theorem Selection.bound (S : Selection Q R long L m ε T K e)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)
    {ν : α → Measure ℝ} (law : ∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i))
    (μ : ℝ) :
    six Q R long T μ ν ≤
      ENNReal.ofReal ((1 + ε) / m) * (∑ i, (Q i).total (R i)) +
      ∑ i, if long i then 0 else ∑ b, (Q i).jump (R i) b := by
  have hm := S.mass
  have hε := S.error
  rw [six,both,both,both,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨_,_,r⟩ := ready i
  have eq : ENNReal.ofReal ((1 + ε) / m) * (Q i).total (R i) =
      variation ((1 + ε) / m * (Q i).M) ((Q i).value (R i)) (R i).first (R i).last := by
    rw [Tube.total,variation,variation,ENNReal.ofReal_mul (by positivity),mul_assoc]
  rw [eq]
  cases g : long i with
  | true =>
    obtain ⟨s,id',l,u,wt⟩ := S.retained i g
    have w := width_ratio (w := T) hm hε wt (by nlinarith [S.scale])
    simp only [low,high,moving,g,↓reduceIte,add_zero,← mul_add,
      Tube.long_split hl hp hs r.toBasic s id' l u μ,variation]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal w) bot_le
  | false =>
    obtain ⟨l,wt,bd⟩ := S.widths i g
    simp only [low,high,moving,g,Bool.false_eq_true,↓reduceIte,zero_add]
    exact add_le_add (Tube.interior_bound r.timeOrder (law i) fun t ht =>
      width_ratio hm hε wt (bd t ht)) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Charging
