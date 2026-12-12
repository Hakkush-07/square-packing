module

public import SquarePacking.Piercing.Density.Boxes
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Tactic.Linarith

/-! # Periodic repetition of a piercing set

Translate the marks by all integer multiples of the step a - √d on each axis.
The half-open step cells partition space, and the corresponding larger boxes
contain every unit tile assigned by its lower projection endpoints.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Piercing

open HypercubePacking

variable {d : ℕ} {h : ℝ}

/-- Integer multiples of a common period along each coordinate axis. -/
def gridPeriods (d : ℕ) (h : ℝ) : (Fin d → ℤ) →+ HypercubePacking.Point d where
  toFun z i := (z i : ℝ) * h
  map_zero' := by ext; simp
  map_add' u v := by ext; simp [add_mul]

/-- The half-open cell [0,h)ᵈ. -/
def cellBox (d : ℕ) (h : ℝ) : Set (HypercubePacking.Point d) :=
  Set.univ.pi fun _ => Ico 0 h

theorem cellBox_iff (hh : 0 < h) (x : HypercubePacking.Point d) (z : Fin d → ℤ) :
    x - gridPeriods d h z ∈ cellBox d h ↔ (fun i => ⌊x i / h⌋) = z := by
  rw [cellBox, mem_univ_pi, funext_iff]
  apply forall_congr'
  intro i
  change x i - (z i : ℝ) * h ∈ Ico 0 h ↔ ⌊x i / h⌋ = z i
  rw [mem_Ico, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, sub_nonneg, add_mul, one_mul]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩

theorem cellBox_domain (d : ℕ) (hh : 0 < h) :
    IsAddFundamentalDomain (gridPeriods d h).range (cellBox d h) volume := by
  apply IsAddFundamentalDomain.mk'
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  intro x
  let z (i : Fin d) := ⌊x i / h⌋
  let v : (gridPeriods d h).range := ⟨gridPeriods d h z, ⟨z, rfl⟩⟩
  refine ⟨-v, ?_, ?_⟩
  · change -(gridPeriods d h z) + x ∈ cellBox d h
    rw [add_comm, ← sub_eq_add_neg]
    exact (cellBox_iff hh x z).mpr rfl
  · intro w hw
    obtain ⟨k, hk⟩ := (-w).property
    have he : z = k := by
      apply (cellBox_iff hh x k).mp
      rw [hk, AddSubgroup.coe_neg, sub_neg_eq_add, add_comm]
      exact hw
    apply neg_injective
    rw [neg_neg]
    exact Subtype.ext (hk.symm.trans (congrArg (gridPeriods d h) he.symm))

theorem volume_cellBox (d : ℕ) (h : ℝ) :
    volume (cellBox d h) = ENNReal.ofReal h ^ d := by
  simp [cellBox, Real.volume_pi_Ico]

/-- Repeat the original marks on the grid of step a − √d. -/
theorem repeat_grid (d : ℕ) {a : ℝ} (ha : Real.sqrt (d : ℝ) < a) :
    let h := a - Real.sqrt d
    let H := (gridPeriods d h).range
    let F := cellBox d h
    ∃ S : Finset (HypercubePacking.Point d),
      Countable H ∧ IsAddFundamentalDomain H F volume ∧ 0 < volume F ∧ volume F < ⊤ ∧
      (∀ q : UnitCube d, ∃ p ∈ S, ∃ v : H, p + (v : HypercubePacking.Point d) ∈ q.closedTile) ∧
      S.card = closedNumber d a ∧ (volume F).toReal = h ^ d := by
  intro h H F
  have hh : 0 < h := sub_pos.mpr ha
  have hc : Countable H := Set.countable_range (gridPeriods d h)
  obtain ⟨S, hS, hs⟩ := closedNumber_attained d a
  unfold F
  refine ⟨S, hc, cellBox_domain d hh, ?_, ?_, ?_, hs, ?_⟩
  · rw [volume_cellBox]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hh).ne')
  · rw [volume_cellBox]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  · intro q
    obtain ⟨u, _, hit⟩ := translated_hit hS q
    let z (i : Fin d) := ⌊u i / h⌋
    have hu := mem_univ_pi.mp ((cellBox_iff hh u z).mpr rfl)
    obtain ⟨p, hp, hq⟩ := hit (gridPeriods d h z) ⟨fun i => (hu i).1, fun i => (hu i).2.le⟩
    exact ⟨p, hp, ⟨_, ⟨z, rfl⟩⟩, hq⟩
  · rw [volume_cellBox, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le]

/-- Repeat an optimal set for side a with fundamental volume (a - √d)^d.
The cardinality counts the original marks before any coincidences modulo the lattice. -/
theorem repeat_closedNumber (d : ℕ) {a : ℝ} (ha : Real.sqrt (d : ℝ) < a) :
    ∃ (H : AddSubgroup (HypercubePacking.Point d)) (_hc : Countable H)
      (F : Set (HypercubePacking.Point d)) (S : Finset (HypercubePacking.Point d)),
      IsAddFundamentalDomain H F volume ∧ 0 < volume F ∧ volume F < ⊤ ∧
      (∀ q : UnitCube d, ∃ p ∈ S, ∃ v : H, p + (v : HypercubePacking.Point d) ∈ q.closedTile) ∧
      S.card = closedNumber d a ∧ (volume F).toReal = (a - Real.sqrt (d : ℝ)) ^ d := by
  obtain ⟨S, hc, hf, hp, ht, hit, hs, hv⟩ := repeat_grid d ha
  exact ⟨_, hc, _, S, hf, hp, ht, hit, hs, hv⟩

end SquarePacking.Piercing
