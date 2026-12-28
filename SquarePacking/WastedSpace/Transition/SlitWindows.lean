module

public import SquarePacking.WastedSpace.Transition.PatchClear
public import SquarePacking.WastedSpace.Transition.FullWindows
import Mathlib.Tactic.Linarith

/-! # The protected sections of both kinds of window cost zero variation -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste Charging Gap

variable {n : ℕ} {L r μ D δ ρ η κ B H : ℝ} {P : Packing (Fin n) L L}
    {Q : Tube P.pinwheelCompletion δ} {R : Work} {A : Set Point}

/-- A uniform local test before any windows have been selected. -/
def Quiet (P : Packing (Fin n) L L) (A : Set Point) (D μ : ℝ) :=
  ∀ {δ : ℝ} (Q : Tube P.pinwheelCompletion δ), Q.Basic → 0 < δ → δ ≤ Real.pi / 8 →
    2 * δ ≤ 1 → Q.D ≤ D → ∀ p ∈ A, ∀ t : ℝ,
    dist (Q.d.physical (Q.F.position t Q.a + 1, t)) p ≤ D + 4 →
      ∀ u, |u - t| ≤ 1 → |Q.mean u| ≤ μ

theorem quiet_slits {k : ℕ} (hr : 0 ≤ r) (P : Packing (Fin n) (k + r) (k + r))
    (size : 2 * D + 10 ≤ 100 * (k : ℝ) ^ (3 / 40 : ℝ))
    (level : 1 / (k : ℝ) ^ (29 / 120 : ℝ) ≤ μ) :
    Quiet P (slitReserve P) D μ := by
  intro δ Q basic hp hs slow width p active t near u time
  exact (clear_mean (by positivity) hp hs slow (by positivity)
    (reserve_clear active).2 basic width size near time).trans level

def Far {ι : Type} {tile : ι → UnitSquare} (Q : Tube tile δ) (r D : ℝ) (A : Set Point) :=
  ∀ t y : ℝ, y ∈ Spans.closedStrip Q t → ∀ p ∈ protectedSites r A Q.d,
    D + 4 < dist (Q.d.physical (y,t)) p

theorem window_zero {keep : Bool} {ν : Measure ℝ} (ready : Q.Ready R ρ η κ B H)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (slow : 2 * δ ≤ 1)
    (nm : 0 ≤ μ) (quiet : Quiet P A D μ)
    (width : ∀ t ∈ Icc R.first R.last, Q.width t ≤ D)
    (shape : tailProfile Q) (away : keep = true → Far Q r D A)
    (law : TimeMeasure ((trim Q keep μ).value R) R.first R.last ν) :
    Gap.reserve (trim Q keep μ) R ν
      (Metric.cthickening (D + 3) (protectedSites r A Q.d)) = 0 := by
  apply reserve_zero Metric.isClosed_cthickening law
  intro t ht s _ near
  have w := ready.room t ⟨by linarith [ht.1.1,ready.start],by linarith [ht.1.2,ready.stop]⟩
  have wide := ready.wide.trans w
  have size := w.trans (width t ht.1)
  let y := Q.F.position t Q.a + 1
  have ymem : y ∈ Spans.strip Q t := by
    unfold Tube.width at wide
    exact ⟨by unfold y; linarith,by unfold y; linarith⟩
  obtain ⟨p,ha,dist⟩ := Metric.mem_thickening_iff.mp
    (Metric.cthickening_subset_thickening' (by linarith [ready.wide] : 0 < D + 4)
      (show D + 3 < D + 4 by linarith) _ (ht.2 y ymem))
  cases keep
  · exact trimmed_zero nm ready.toBasic shape
      (quiet Q ready.toBasic hp hs slow size p ha.1 t dist.le) near
  exact ((away rfl t y ⟨ymem.1.le,ymem.2.le⟩ p ha).not_ge dist.le).elim

theorem full_far {k : ℕ} {P : Packing (Fin n) (k + r) (k + r)}
    {Q : Tube P.pinwheelCompletion δ} {d : TransportDirection} (hd : Q.d = d)
    (safe : ∀ t y, y ∈ Spans.closedStrip Q t → ∀ z, |z - y| ≤ D + 4 →
      let x := (k : ℝ) ^ (1 / 15 : ℝ)
      mask (profile P d (1 / x ^ 5) 0) (x ^ 10) z = 0) : Far Q r D (slitReserve P) := by
  subst d
  intro t y hy p ha
  by_contra! near
  have atPoint : |(Q.d.physical.symm p).1 - y| ≤ D + 4 := by
    rw [dist_comm,← Q.d.physical.symm.isometry.dist_eq,
      LinearIsometryEquiv.symm_apply_apply,dist_eq_norm_sub,Prod.norm_def] at near
    exact (max_le_iff.mp near).1
  have zero := safe t y hy _ atPoint
  have active := ha.1.1.1.2.1
  apply ha.2
  cases h : Q.d
  · rw [h] at zero
    exact (active.resolve_right fun q => (ne_of_gt q.1) zero).2
  · rw [h] at zero
    exact (active.resolve_left fun q => (ne_of_gt q.1) zero).2

end SquarePacking.WastedSpace.Transition
