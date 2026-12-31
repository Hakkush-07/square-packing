module

public import SquarePacking.SquareCovering.Sharp.SampleChoice
public import SquarePacking.SquareCovering.Sharp.SampleCap
public import SquarePacking.WastedSpace.SharpWaste.Spans.CellValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport the retained grid and its approximation error to the second path -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable {Q : ↥I → WindowProfile} {μ : ℝ} {Y : ℝ → ℝ} {U : Set ℝ}

open WastedSpace.SharpWaste.Charging

def entry (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a : ℝ) (Y : ℝ → ℝ) (y : ℝ) := F.label (Y y, a)

def observed (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a W : ℝ) (Y : ℝ → ℝ) (Q : ↥I → WindowProfile) (z : Point) :=
  cellValue W (fun i _ => (Q i).uncut F (edge W i) 0 z.1) (entry F a Y z.2)

namespace SpanSample

variable (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
include data

theorem entry_measurable (start : LaunchMap Y S p) : Measurable (entry F a Y) := by
  have c : Continuous F.label := continuous_iff_continuousAt.mpr
    fun z => (F.hasFDerivAt_label data.cv z).continuousAt
  exact c.measurable.comp (start.measurable.prodMk measurable_const)

theorem labels_integral (start : LaunchMap Y S p) {q : ℝ → ℝ≥0∞} (mq : Measurable q) :
    (∫⁻ z in S, q (entry F a Y z)) ≤ ENNReal.ofReal (1 + H) * ∫⁻ t, q t := by
  have c : Continuous F.label := continuous_iff_continuousAt.mpr
    fun z => (F.hasFDerivAt_label data.cv z).continuousAt
  have ar := data.reach ((data.out true).sub data.ha left_mem_uIcc)
  apply (start.integral (fun z => q (F.label (z,a)))
    (mq.comp (c.comp (continuous_id'.prodMk continuous_const)).measurable)).trans
  rw [← lintegral_indicator start.image, ← F.lintegral_section data.cv a,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro l
  dsimp only
  by_cases m : F.position a l ∈ Y '' S
  · rw [indicator_of_mem m, F.label_position]
    obtain ⟨y, hy, eq⟩ := m
    have le := (data.low y hy _ (start.step _ hy)).1
    rw [eq, F.label_position] at le
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
      linarith [(abs_le.mp (data.cost.jac l a ar)).2])) _
  rw [indicator_of_notMem m, mul_zero]
  exact zero_le

theorem observed_error (start : LaunchMap Y S p) (pw : 0 < W)
    (sub : U ⊆ Icc (-10) (L + 10))
    (left : s ≤ -12) (right : L + 13 ≤ r) (fits : OnGrid F r W Q) :
    iterated U S (fun z => ENNReal.ofReal |travel F a Y z - observed F a W Y Q z|) ≤
      ENNReal.ofReal (1 + H) * gridError F W Q F.position := by
  let C := fun (i : ↥I) (y : ℝ) => pathCost (Q i) F (edge W i) (fun v => F.position v y)
  have mc (i) : Measurable (C i) := by
    have cg := tilt_cont t L data.hp data.hs .horizontal
    have cp := (fits i).1.continuous data.hp 0
    have m : Measurable (fun z : Point => ENNReal.ofReal
        |tiltNorm t L δ .horizontal (F.position z.2 z.1, z.2) -
          (Q i).uncut F (edge W i) 0 z.2|) :=
      ((cg.comp ((F.continuous_position.comp continuous_swap).prodMk continuous_snd)).sub
        (cp.comp continuous_snd)).abs.measurable.ennreal_ofReal
    exact m.lintegral_prod_right' (ν := volume.restrict (Icc (Q i).work.first (Q i).work.last))
  have m : Measurable (cellValue W C) := cell_measurable mc
  have k := data.labels_integral start m
  rw [cell_integral mc] at k
  apply le_trans _ k
  apply setLIntegral_mono' data.line.measurable
  intro y hy
  obtain ⟨i, hi⟩ := (data.low y hy _ (start.step _ hy)).2.2.1
  change entry F a Y y ∈ labels W i at hi
  rw [cell_eval pw _ hi]
  have eq (v) : observed F a W Y Q (v, y) = (Q i).uncut F (edge W i) 0 v :=
    cell_eval pw _ hi
  simp_rw [eq]
  have work : U ⊆ Icc (Q i).work.first (Q i).work.last :=
    sub.trans (Icc_subset_Icc (by linarith [(fits i).1.first.2]) (by linarith [(fits i).1.last.1]))
  exact lintegral_mono_set work

end SpanSample

end SquarePacking.SquareCovering.Sharp
