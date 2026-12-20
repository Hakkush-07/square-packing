module

public import SquarePacking.WastedSpace.OrientationThreshold.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Horizontal flux across the grid lines
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

variable {q : UnitSquare} {T R : Table} {B C : ℝ}

def edge (x : ℝ) : ℤ := if (⌊x⌋:ℝ) + 3 / 5 < x then ⌊x⌋ + 1 else ⌊x⌋

def far (x : ℝ) := ¬ ∃ j : ℤ, |x - 1 / 2 - j| ≤ 1 / 10

private theorem low {x t : ℝ} (h : |t - x| ≤ 501 / 1000)
    (m : Int.fract t ∈ Icc (7 / 100 : ℝ) (8 / 100)) :
    (⌊t⌋ = ⌊x⌋ ∨ ⌊t⌋ = ⌊x⌋ + 1) ∧ (far x → ⌊t⌋ = edge x) := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨a,b⟩ := m
  rw [Int.fract] at a b
  have u := Int.floor_le x
  have v := Int.lt_floor_add_one x
  have r : ⌊x⌋ - 1 < ⌊t⌋ := by
    exact_mod_cast (show (⌊x⌋:ℝ)-1 < ⌊t⌋ by linarith)
  have s : ⌊t⌋ < ⌊x⌋ + 2 := by
    exact_mod_cast (show (⌊t⌋:ℝ) < (⌊x⌋:ℝ)+2 by linarith)
  have c : ⌊t⌋ = ⌊x⌋ ∨ ⌊t⌋ = ⌊x⌋+1 := by omega
  refine ⟨c,fun f => ?_⟩
  unfold edge
  split
  · rcases c with e | e
    · rw [e] at b
      linarith
    exact e
  · rcases c with e | e
    · exact e
    rw [e,Int.cast_add,Int.cast_one] at a
    exact (f ⟨⌊x⌋,abs_le.mpr ⟨by linarith,by linarith⟩⟩).elim

private theorem high {x t : ℝ} (h : |t - x| ≤ 501 / 1000)
    (m : Int.fract t ∈ Icc (92 / 100 : ℝ) (92 / 100 + 1 / 100)) :
    (⌊t⌋ = ⌊x⌋ - 1 ∨ ⌊t⌋ = ⌊x⌋) ∧ (far x → ⌊t⌋ = edge x - 1) := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨a,b⟩ := m
  rw [Int.fract] at a b
  have u := Int.floor_le x
  have v := Int.lt_floor_add_one x
  have r : ⌊x⌋ - 2 < ⌊t⌋ := by
    exact_mod_cast (show (⌊x⌋:ℝ)-2 < ⌊t⌋ by linarith)
  have s : ⌊t⌋ < ⌊x⌋ + 1 := by
    exact_mod_cast (show (⌊t⌋:ℝ) < (⌊x⌋:ℝ)+1 by linarith)
  have c : ⌊t⌋ = ⌊x⌋ - 1 ∨ ⌊t⌋ = ⌊x⌋ := by omega
  refine ⟨c,fun f => ?_⟩
  unfold edge
  split
  · rcases c with e | e
    · rw [e,Int.cast_sub,Int.cast_one] at b
      linarith
    omega
  · rcases c with e | e
    · exact e
    rw [e] at a
    exact (f ⟨⌊x⌋,abs_le.mpr ⟨by linarith,by linarith⟩⟩).elim

theorem supportL {z : Point} (small : q.inclination ≤ 1 / 1000) (m : z ∈ q.closedTile)
    (l : left z ≠ 0) :
    (⌊z.1⌋ = col q ∨ ⌊z.1⌋ = col q + 1) ∧ (⌊z.2⌋ = row q ∨ ⌊z.2⌋ = row q + 1) ∧
    (¬ nearGridLine q → ⌊z.1⌋ = edge q.center.1 ∧ ⌊z.2⌋ = edge q.center.2) := by
  obtain ⟨x,y⟩ := probe_support (a := 7 / 100) l
  have a := low (outer small m).1 ⟨x.1,by linarith [x.2]⟩
  have b := low (outer small m).2 y
  exact ⟨a.1,b.1,fun f => ⟨a.2 (fun h => f (.inl h)),b.2 (fun h => f (.inr h))⟩⟩

theorem supportR {z : Point} (small : q.inclination ≤ 1 / 1000) (m : z ∈ q.closedTile)
    (r : right z ≠ 0) :
    (⌊z.1⌋ = col q - 1 ∨ ⌊z.1⌋ = col q) ∧ (⌊z.2⌋ = row q ∨ ⌊z.2⌋ = row q + 1) ∧
    (¬ nearGridLine q → ⌊z.1⌋ = edge q.center.1 - 1 ∧ ⌊z.2⌋ = edge q.center.2) := by
  obtain ⟨x,y⟩ := probe_support (a := 92 / 100) r
  have a := high (outer small m).1 x
  have b := low (outer small m).2 y
  exact ⟨a.1,b.1,fun f => ⟨a.2 (fun h => f (.inl h)),b.2 (fun h => f (.inr h))⟩⟩

def move (q : UnitSquare) (T : Table) : Table := fun i j => T i j - T (col q) j

def flux (q : UnitSquare) (T : Table) := ∫ z in q.closedTile, sample (move q T) z

theorem int_move (q : UnitSquare) (bd : ∀ i j, |T i j| ≤ B) :
    IntegrableOn (sample (move q T)) q.closedTile :=
  int_sample (by simp) (B := B+B) fun _ _ => (abs_sub ..).trans (add_le_add (bd ..) (bd ..))

def rises (T : Table) := ∀ i j, T (i-1) j ≤ T i j

theorem flux_pos (small : q.inclination ≤ 1 / 1000) (inc : rises T) : 0 ≤ flux q T := by
  apply setIntegral_nonneg q.isClosed_closedTile.measurableSet
  intro z hz
  rw [sample,mul_sub,sub_nonneg]
  apply le_trans (b := 0)
  · by_cases r : right z = 0
    · simp [r]
    apply mul_nonpos_of_nonpos_of_nonneg _ (probe_bdd _ _).1
    rw [move,sub_nonpos]
    rcases (supportR small hz r).1 with e | e
    · rw [e]; exact inc ..
    rw [e]
  · by_cases l : left z = 0
    · simp [l]
    apply mul_nonneg _ (probe_bdd _ _).1
    rw [move,sub_nonneg]
    rcases (supportL small hz l).1 with e | e
    · rw [e]
    rw [e]
    simpa only [add_sub_cancel_right] using inc (col q + 1) ⌊z.2⌋

/-- When both phases are far, every sample contributing to the flux
crosses the same edge. Its weight is at least half the probe area. -/
theorem flux_gain (small : q.inclination ≤ 1 / 1000) (inc : rises T) (f : ¬ nearGridLine q) :
    (T (edge q.center.1) (edge q.center.2) - T (edge q.center.1 - 1) (edge q.center.2)) /
      20000 ≤ flux q T := by
  let i := edge q.center.1
  let j := edge q.center.2
  have eq : flux q T =
      (T i j - T (col q) j) * (∫ z in q.closedTile, left z) -
      (T (i-1) j - T (col q) j) * (∫ z in q.closedTile, right z) := by
    have il : IntegrableOn left q.closedTile := int_probe _ _
    have ir : IntegrableOn right q.closedTile := int_probe _ _
    rw [← integral_const_mul,← integral_const_mul,← integral_sub
      (il.const_mul _) (ir.const_mul _)]
    apply setIntegral_congr_fun q.isClosed_closedTile.measurableSet
    intro z hz
    rw [sample,mul_sub,move]
    congr 1
    · by_cases l : left z = 0
      · simp [l]
      obtain ⟨x,y⟩ := (supportL small hz l).2.2 f
      rw [x,y]
    · by_cases r : right z = 0
      · simp [r]
      obtain ⟨x,y⟩ := (supportR small hz r).2.2 f
      rw [x,y]
  have pos : 0 ≤ T i j - T (i-1) j := sub_nonneg.mpr (inc ..)
  have side : i = col q ∨ i = col q + 1 := by unfold i edge col;split <;> simp
  have area {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 92 / 100) :
      1 / 20000 ≤ ∫ z in q.closedTile, probe a z := by
    linarith only [(abs_le.mp (probe_mass ha ha' q)).1,
      pow_le_pow_left₀ q.inclination_nonneg small 2]
  rw [eq]
  change (T i j - T (i-1) j)/20000 ≤ _
  rcases side with e|e
  · rw [← e]
    unfold right
    linarith only [mul_le_mul_of_nonneg_left
      (area (by norm_num : (0:ℝ) ≤ 92 / 100) le_rfl) pos]
  · rw [show col q = i - 1 by omega]
    unfold left
    linarith only [mul_le_mul_of_nonneg_left (area (by norm_num : (0:ℝ) ≤ 7 / 100)
      (by norm_num)) pos]

def changeRow (q : UnitSquare) (T : Table) := T (col q) (row q + 1) - T (col q) (row q)

theorem split_sample (small : q.inclination ≤ 1 / 1000) (bd : ∀ i j, |T i j| ≤ B) :
    (∫ z in q.closedTile, sample T z) = flux q T + cross q * changeRow q T +
      charge q * T (col q) (row q) := by
  have u := (int_sample (U := q.closedTile) (by simp) (upperRow_le q)).mul_const
    (changeRow q T)
  have v : IntegrableOn (fun z => (left z - right z) * T (col q) (row q)) q.closedTile :=
    ((int_probe (7 / 100) q).sub (int_probe (92 / 100) q)).mul_const (T (col q) (row q))
  erw [flux,cross,charge,← integral_mul_const,← integral_mul_const,
    ← integral_add (int_move q bd) u,← integral_add ((int_move q bd).add u) v]
  apply setIntegral_congr_fun q.isClosed_closedTile.measurableSet
  intro z m
  by_cases h : left z = 0 ∧ right z = 0
  · simp [sample,h.1,h.2]
  have r : ⌊z.2⌋ = row q ∨ ⌊z.2⌋ = row q+1 := by
    by_cases l : left z = 0
    · exact (supportR small m fun u => h ⟨l,u⟩).2.1
    exact (supportL small m l).2.1
  rcases r with e | e <;> simp [sample,upperRow,move,changeRow,e] <;> ring

variable {n k : ℕ} {a ε : ℝ}

def total (P : Packing (Fin n) a a) (T : Table) := ∑ i, flux (P.tile i) T

def across (P : Packing (Fin n) a a) (T : Table) := ∑ i, cross (P.tile i) * changeRow (P.tile i) T

def cost (P : Packing (Fin n) a a) (ε : ℝ) := AboveInt.nonSlitWaste P ε + 2 * offEnergy P

theorem cost_nn (P : Packing (Fin n) a a) (ε : ℝ) : 0 ≤ cost P ε :=
  add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) (off_nn P))

theorem mirror_cost (P : Packing (Fin n) a a) (ε : ℝ) : cost (mirror P) ε = cost P ε := by
  rw [cost,cost,mirror_off,mirror_waste]

theorem balance (P : Packing (Fin n) (k + ε) (k + ε)) (he : 0 < ε) (ht : ε ≤ 1 / 1000)
    (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) (bd : ∀ i j, |T i j| ≤ B) :
    |total P T + across P T| ≤ B * cost P ε := by
  have h := board_bound P he ht bd
  simp_rw [fun i => split_sample (small i) bd] at h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  unfold total across cost
  rw [mul_add]
  have t := (abs_sub ..).trans (add_le_add h (charge_bound P small bd))
  rwa [add_sub_cancel_right] at t

end SquarePacking.WastedSpace.OrientationThreshold
