module

public import SquarePacking.Deficiency.OpenList.Envelope
public import SquarePacking.Deficiency.OpenList.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp open-list inequality

For a signed list starting at an implicit zero, the integral of the
squared envelope is at most a sharp constant times the square-root
jump cost. Sorting by magnitude can only decrease the cost. On the
sorted list the potential below telescopes, with zero boundary terms.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.OpenList

private def potential (U x : ℝ) := x ^ 2 * (1 - x) - U * x + weight U * mass x

private theorem diagonal {U : ℝ} (hu : 0 ≤ U) : potential U U = 0 := by
  rw [potential, weight_mass hu]
  ring

private theorem step {x y U : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hu : y ≤ U) :
    (y ^ 2 - x ^ 2) * (1 - y) ≤
      coefficient * Real.sqrt (y - x) + potential U y - potential U x := by
  have h := increment hx (sub_nonneg.mpr hxy) (by rwa [add_sub_cancel] : x + (y - x) ≤ U)
  rw [add_sub_cancel] at h
  unfold potential
  linarith only [h]

/-- Stop the potential at one. All later samples add zero area but may
still increase the cost. -/
private theorem capped_step {x y U : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hu : min y 1 ≤ U) :
    (y ^ 2 - x ^ 2) * max (1 - y) 0 ≤
      coefficient * Real.sqrt |y - x| + potential U (min y 1) - potential U (min x 1) := by
  have h := step (le_min hx zero_le_one) (min_le_min_right (1 : ℝ) hxy) hu
  have len : min y 1 - min x 1 ≤ |y - x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    rcases le_total x 1 with hx' | hx'
    · rw [min_eq_left hx']
      exact sub_le_sub (min_le_left y 1) le_rfl
    · rw [min_eq_right hx', min_eq_right (hx'.trans hxy)]
      linarith
  have e : (y ^ 2 - x ^ 2) * max (1 - y) 0 =
      ((min y 1) ^ 2 - (min x 1) ^ 2) * (1 - min y 1) := by
    rcases le_total y 1 with hy | hy
    · rw [min_eq_left hy, min_eq_left (hxy.trans hy), max_eq_left (sub_nonneg.mpr hy)]
    · rw [min_eq_right hy, max_eq_right (sub_nonpos.mpr hy), sub_self, mul_zero, mul_zero]
  rw [e]
  linarith only [h, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt len) coefficient_pos.le]

private theorem last_top {p : List ℝ} (hs : (0 :: p).Pairwise (· ≤ ·)) :
    0 ≤ p.getLastD 0 ∧ ∀ v ∈ p, |v| ≤ p.getLastD 0 := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p y _ =>
    rw [last_snoc]
    have nonneg := (List.pairwise_cons.mp hs).1
    rw [← List.cons_append] at hs
    have last := (List.pairwise_append.mp hs).2.2
    refine ⟨last 0 List.mem_cons_self y List.mem_cons_self, ?_⟩
    intro v hv
    rw [abs_of_nonneg (nonneg _ hv)]
    rcases List.mem_append.mp hv with hv | hv
    · exact last v (List.mem_cons_of_mem _ hv) y List.mem_cons_self
    · exact (List.mem_singleton.mp hv).le

private theorem telescope {p : List ℝ} (hs : (0 :: p).Pairwise (· ≤ ·))
    (U : ℝ) (hu : min (p.getLastD 0) 1 ≤ U) :
    area p ≤ coefficient * cost p + potential U (min (p.getLastD 0) 1) := by
  induction p using List.reverseRecOn with
  | nil => simp [cost, steps, potential]
  | append_singleton p y ih =>
    rw [last_snoc] at hu ⊢
    rw [← List.cons_append] at hs
    obtain ⟨pref, _, last⟩ := List.pairwise_append.mp hs
    obtain ⟨hx, top⟩ := last_top pref
    have hit := last_mem p 0
    have hxy := last (p.getLastD 0) (List.mem_cons.mpr hit) y List.mem_cons_self
    have prev := ih pref ((min_le_min_right 1 hxy).trans hu)
    rw [area_snoc hx hxy top hit, cost, steps_snoc]
    rw [cost] at prev
    linarith only [prev, capped_step hx hxy hu]

/-- (O16) for every finite signed list, including repetitions and
magnitudes above one. The initial zero is implicit in both definitions. -/
theorem open_bound (p : List ℝ) :
    (∫ z in (0 : ℝ)..1, envelope p z ^ 2) ≤ coefficient * cost p := by
  have hs : (0 :: levels p).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun _ => levels_nonneg, levels_sorted p⟩
  have h := telescope hs _ le_rfl
  rw [diagonal (le_min (last_top hs).1 zero_le_one), add_zero, area_levels] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sorted_cost_le p) coefficient_pos.le)

/-- A jump from zero to 3/5 attains equality with positive cost. -/
theorem extremizer : area [3 / 5] = coefficient * cost [3 / 5] ∧ 0 < cost [3 / 5] := by
  have e := area_snoc (p := []) (x := 0) (y := 3 / 5) le_rfl (by norm_num)
    (by simp) (Or.inl rfl)
  rw [List.nil_append, area_nil, zero_add] at e
  rw [e, cost, steps, steps, add_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
  constructor
  · rw [coefficient, mul_assoc, mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  · positivity

theorem optimal {c : ℝ} (h : ∀ p : List ℝ, area p ≤ c * cost p) : coefficient ≤ c := by
  exact le_of_mul_le_mul_right (extremizer.1.ge.trans (h _)) extremizer.2

/-- Both sides together use a single closed path in spatial order. -/
theorem both_sides (p q : List ℝ) :
    area p + area q.reverse ≤ coefficient * closedCost (p ++ q) := by
  have bound := add_le_add (open_bound p) (open_bound q.reverse)
  rw [← mul_add] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (split_le p q) coefficient_pos.le)

end SquarePacking.Deficiency.OpenList
