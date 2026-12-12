module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.Tactic.Linarith

/-! # Empty disks at a shared edge

Place the endpoints at (±t/2, 0). Each disk contains a half-strip of width
one up to a computable depth. If the two depths sum to more than one, a
closed unit square fits strictly between the ends of the two half-strips,
contradicting the hitting property.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

/-- The open disk through both endpoints with centre (0,p) misses all marks. -/
def EmptyCircumdisk (S : Set (Point 2)) (t p : ℝ) : Prop :=
  ∀ z ∈ S, t ^ 2 / 4 + p ^ 2 ≤ z 0 ^ 2 + (z 1 - p) ^ 2

/-- Height at which the circle meets the upper end of the line x = 1/2. -/
def depth (t p : ℝ) := p + Real.sqrt (p ^ 2 + (t ^ 2 - 1) / 4)

/-- Signed contribution from a side of length t with inward signed
circumcentre height p. The thresholds are 1/2 ± 0.028. -/
def charge (t p : ℝ) :=
  if 1 < t ∧ t ≤ 1.2 then
    if 0.528 ≤ depth t p then (1 : ℝ) / 80
    else if depth t p ≤ 0.472 then -1 / 80 else 0
  else 0

variable {t p q : ℝ} {S : Set (Point 2)}

private theorem in_disk {x y : ℝ} (ht : 1 < t) (hx : |x| ≤ 1 / 2)
    (hy : 0 ≤ y) (hd : y < depth t p) :
    x ^ 2 + (y - p) ^ 2 < t ^ 2 / 4 + p ^ 2 := by
  let r := Real.sqrt (p ^ 2 + (t ^ 2 - 1) / 4)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ht' : 0 < (t ^ 2 - 1) / 4 := by nlinarith only [ht]
  have hr' : r ^ 2 = p ^ 2 + (t ^ 2 - 1) / 4 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) ht'.le)
  have hp : |p| < r := by
    apply (sq_lt_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs, hr']
    exact lt_add_of_pos_right _ ht'
  change y < p + r at hd
  have h : |y - p| < r := abs_lt.mpr
    ⟨by linarith only [hy, hp, le_abs_self p], by linarith only [hd]⟩
  have h₁ := (sq_lt_sq₀ (abs_nonneg _) hr).mpr h
  have h₂ := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h₁ h₂
  linarith only [hr', h₁, h₂]

/-- Heights are measured towards the respective third vertices. In these
common coordinates the second centre therefore has ordinate -q. -/
theorem depth_add_le_one (ht : 1 < t)
    (hit : ∀ Q : UnitCube 2, ∃ z ∈ S, z ∈ Q.closedTile)
    (hp : EmptyCircumdisk S t p) (hq : EmptyCircumdisk S t (-q)) :
    depth t p + depth t q ≤ 1 := by
  by_contra! h
  let cy := (depth t p - depth t q) / 2
  let Q : UnitCube 2 := ⟨![0, cy], .refl ℝ _⟩
  obtain ⟨z, hz, hzQ⟩ := hit Q
  have hx : |z 0 - 0| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hzQ 0
  have hy : |z 1 - cy| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hzQ 1
  rw [sub_zero] at hx
  unfold cy at hy
  rcases le_total 0 (z 1) with hu | hu
  · have hd : z 1 < depth t p := by linarith only [h, (abs_le.mp hy).2]
    exact (in_disk ht hx hu hd).not_ge (hp z hz)
  · have hd : -z 1 < depth t q := by linarith only [h, (abs_le.mp hy).1]
    linarith only [in_disk ht hx (neg_nonneg.mpr hu) hd, hq z hz]

theorem charge_bounds (t p : ℝ) : -1 / 80 ≤ charge t p ∧ charge t p ≤ 1 / 80 := by
  unfold charge
  split_ifs <;> norm_num

/-- A positive charge forces the opposite incidence to have a negative charge. -/
theorem charge_add_nonpos (hit : ∀ Q : UnitCube 2, ∃ z ∈ S, z ∈ Q.closedTile)
    (hp : EmptyCircumdisk S t p) (hq : EmptyCircumdisk S t (-q)) :
    charge t p + charge t q ≤ 0 := by
  by_cases ht : 1 < t ∧ t ≤ 1.2
  · have h := depth_add_le_one ht.1 hit hp hq
    simp only [charge, ite_eq_left ht]
    split_ifs <;> linarith
  · simp [charge, ht]

/-- Index incidences of triangles with sides by `ι`. Passing across a side
permutes the incidences. The coordinates of the mark set can vary with
the chosen incidence. -/
theorem sum_charge_nonpos {ι : Type*} [Fintype ι] (opp : Equiv.Perm ι)
    (length height : ι → ℝ) (same : ∀ i, length (opp i) = length i)
    (disks : ∀ i, ∃ S : Set (Point 2),
      (∀ Q : UnitCube 2, ∃ z ∈ S, z ∈ Q.closedTile) ∧
      EmptyCircumdisk S (length i) (height i) ∧
      EmptyCircumdisk S (length i) (-height (opp i))) :
    (∑ i, charge (length i) (height i)) ≤ 0 := by
  have h (i : ι) : charge (length i) (height i) +
      charge (length (opp i)) (height (opp i)) ≤ 0 := by
    obtain ⟨_, hit, hp, hq⟩ := disks i
    rw [same]
    exact charge_add_nonpos hit hp hq
  have hs := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp opp (fun i => charge (length i) (height i))] at hs
  linarith only [hs]

end SquarePacking.Piercing.Planar
