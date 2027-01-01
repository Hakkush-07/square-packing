module

public import SquarePacking.Deficiency.WallSequence.Capped
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The actual measure of each sampled wall -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

open PhysicalWindows WallPrice

structure Control (p : ℕ → Board c) (i : Fin 4) where
  C : ℝ
  positive : 0 < C
  w : ℕ → Point → ℝ≥0∞
  meas : ∀ j, Measurable (w j)
  bound : ∀ j, (∫⁻ z, w j z) ≤ ENNReal.ofReal (C * (p j).E)
  along : ∀ j, WallVariation.Along ((p j).field i) (w j)
  lines : ∀ j, Controlled ((p j).field i ∘ Prod.swap) (w j ∘ Prod.swap)

theorem variation (p : ℕ → Board c) (i : Fin 4) : Nonempty (Control p i) := by
  obtain ⟨C, pc, available⟩ := WallVariation.density
  have each (j : ℕ) := available (p j).P (Nat.cast_nonneg _)
    (Real.rpow_pos_of_pos (p j).positive _) (p j).angle_le (direction i)
  choose w meas size along lines using each
  exact ⟨⟨C, pc, w, meas, fun j => (size j).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (p j).waste pc.le)), along, lines⟩⟩

namespace Board

variable (q : Board c) (i : Fin 4) (j : ℕ)

def shift := step j ^ 4 / q.d

def responseAt : Point → ℝ≥0∞ :=
  let e := q.E ^ (-1 / 3 : ℝ)
  let U := q.E ^ (1 / 9 : ℝ)
  response (Sum.elim q.V q.H) (shortFamily q.F q.w U (q.shift j) q.B (step q.r) (e * U))
    (WallEndpoints.left e) (WallEndpoints.right q.k e) U q.M (2 * (1 / step j ^ 2) * e)
    (across (direction i))

theorem measurable_response : Measurable (q.responseAt i j) := by
  let U := q.E ^ (1 / 9 : ℝ)
  have smooth : ContDiff ℝ 1 (fun y => q.w (y / U)) :=
    (q.weight.smooth.of_le (by norm_num)).comp (contDiff_id.div_const _)
  exact response_measurable (q.P.pinwheelCompletion_disjoint (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (Real.rpow_pos_of_pos q.positive _) q.angle_le q.F smooth U
    _ _ _ _ _ _ _ _ _

def charge (w : Point → ℝ≥0∞) :=
  account (q.tubes (direction i)) (q.jobs (direction i)) (q.E ^ (1 / 8 : ℝ))
    (q.E ^ (-1 / 2 : ℝ)) (q.responseAt i j) w (step j) (q.shift j) q.E

end Board

namespace Stable

variable (s : Stable p i A T K t u v) (control : Control p i)

def region (k : ℕ) (a : Fin t) :=
  LocalEstimates.cell (p k).radius ((s.labels k).cells a).val

theorem disjoint (k : ℕ) :
    (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (s.region k) := by
  intro a _ b _ ne
  exact cells_apart (p k).radius_pos (s.sample k).G ((s.labels k).cells a).property
    ((s.labels k).cells b).property (fun eq => ne ((s.labels k).cells.injective (Subtype.ext eq)))

theorem inside (k : ℕ) (a : Fin t) : s.region k a ⊆ half (p k).height (far i) := by
  intro y hy
  have hit := (s.sample k).inside _ ((s.labels k).cells a).property
  apply (hit y ⟨hy.1, ?_⟩).1
  simpa only [add_mul, one_mul] using hy.2.le

def projected (j k : ℕ) : Measure ℝ :=
  project ((p k).charge i j (control.w k) (-5) ((p k).k + 5)) Finset.univ
    (s.region k) (s.base k) (p k).radius

theorem charge (j k : ℕ) (cheap : (p k).highCost j i ≤ 5) :
    s.projected control j k univ ≤
      (p k).highCost j i + ENNReal.ofReal (step j * (10 + 1248 * control.C)) := by
  apply project_budget ((p k).measurable_response i j) (control.meas k) (s.disjoint k)
    (fun _ _ => measurableSet_Ico) (s.base k) (p k).radius (step_pos j).le (p k).positive
    control.positive.le (control.bound k) cheap _ (fun a _ => s.inside k a)
  exact ((p k).high_eq i j).ge

theorem total (f : Limits p i l b h) :
    liminf (fun j => liminf (fun k => s.projected control j k univ) atTop) atTop ≤
      liminf h atTop := by
  have small := ENNReal.tendsto_ofReal (step_limit.mul_const (10 + 1248 * control.C))
  rw [zero_mul, ENNReal.ofReal_zero] at small
  exact sample_budget _ _ _ f.high small id tendsto_id _
    (fun j => (f.bound j).mono fun k hk => s.charge control j k hk)

instance projected_sFinite (j k : ℕ) : SFinite (s.projected control j k) := by
  unfold projected project
  rw [← Measure.sum_fintype]
  infer_instance

end Stable

end SquarePacking.Deficiency.WallSequence
