module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PeakIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Long profile discrepancy along the second trajectories

Count each retained entering cell once. Its contribution over the
span is bounded by the error over its full working interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    {R : ↥f.grid → Work} {μ : ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)

theorem total_path_measurable {v : Point → ℝ} {s : ℝ} {F : TransverseFlow v s}
    {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ} {R : Work}
    {g : Point → ℝ} (cg : Continuous g) (cp : Continuous (uncut Q R)) :
    Measurable (fun z => pathLoss g Q R (fun t => F.position t z)) := by
  have m : Measurable (fun z : Point =>
      ENNReal.ofReal |g (F.position z.2 z.1,z.2) - uncut Q R z.2|) :=
    ((cg.comp ((F.continuous_position.comp continuous_swap).prodMk continuous_snd)).sub
      (cp.comp continuous_snd)).abs.measurable.ennreal_ofReal
  exact m.lintegral_prod_right' (ν := volume.restrict (Icc R.first R.last))

include c

theorem work_contains (right : Bool) (start : s ≤ -10) (stop : L + 10 ≤ r)
    (adj : ∀ i, Adjusted (f.large i) (R i)) (i : ↥f.grid) :
    spanInterval L y right ⊆ Icc (R i).first (R i).last := by
  have a := (adj i).1.2
  have b := (adj i).2.1
  rw [(f.retained.tube i).start] at a
  rw [(f.retained.tube i).stop] at b
  apply uIcc_subset_Icc (grid_time (by linarith) (by linarith) adj i c.inner)
  have hl := c.inner.1.trans c.inner.2
  cases right <;> simp only [remote,Bool.false_eq_true,↓reduceIte,mem_Icc] <;>
    constructor <;> linarith

theorem partner_error (right : Bool) (pw : 0 < W)
    (start : s ≤ -10) (stop : L + 10 ≤ r)
    (adj : ∀ i, Adjusted (f.large i) (R i))
    {η' κ : ℝ} (ready : ∀ i, ∃ B H, (f.large i).Ready (R i) ρ η' κ B H) :
    (∫⁻ z in G, ∫⁻ t in spanInterval L y right, ENNReal.ofReal
      |pathAngle f y (second d u right p z) t - profileAt f R u y p right z t|) ≤
        ENNReal.ofReal (1 + H) *
          movingError W f.large R (magnitude P.pinwheelCompletion δ d) f.flow.position := by
  let q := magnitude P.pinwheelCompletion δ d
  let A := fun (i : ↥f.grid) (z : ℝ) => pathLoss q (f.large i) (R i)
    (fun t => f.flow.position t z)
  have hd := P.pinwheelCompletion_disjoint (c.inner.1.trans c.inner.2) (c.inner.1.trans c.inner.2)
  have hs : δ ≤ Real.pi / 8 := by
    have h := c.small
    unfold slopeCutoffAngle at h
    linarith [Real.pi_pos]
  have cg : Continuous q := ((field_regular hd c.pos hs).1.comp d.physical.continuous).norm
  have ma (i) : Measurable (A i) := by
    obtain ⟨B,H,r⟩ := ready i
    exact total_path_measurable cg (uncut_cont r hd c.pos)
  have m : Measurable (cellValue W A) := cell_measurable ma
  have cost := c.paths.labels_integral (c.launch right) c.sample m
  rw [cell_integral ma] at cost
  apply le_trans _ cost
  apply setLIntegral_mono' c.paths.measurable
  intro z hz
  obtain ⟨i,hi⟩ := c.partner_cell right hz
  change _ ≤ cellValue W A (partnerLabel f u y p right z)
  rw [cell_eval pw _ hi]
  have e (t) : profileAt f R u y p right z t = uncut (f.large i) (R i) t :=
    cell_eval pw _ hi
  simp_rw [e]
  exact lintegral_mono_set (work_contains c right start stop adj i)

end SquarePacking.WastedSpace.SharpWaste.Spans
