module

public import SquarePacking.SquareCovering.Sharp.WindowLaunch
public import SquarePacking.SquareCovering.Sharp.VariationMeasure
public import SquarePacking.SquareCovering.Sharp.ColumnCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The long and short profiles on a common family of trajectories -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K s r W T e N γ J H : ℝ}
    {d : TransportDirection}

/-- The profiles used for the section estimates, grouped by direction.
The two directions may choose different grids, launches and lifetimes. -/
structure AxisProfiles (t : Fin n → UnitSquare) (L δ : ℝ) (d : TransportDirection) where
  s : ℝ
  r : ℝ
  F : TransverseFlow (d.sectionVelocity (speed t L δ)) s
  G : Finset ℤ
  I : Finset Life
  σ : ↥I → ℝ
  Q : ↥G → WindowProfile
  P : ↥I → WindowProfile

namespace AxisProfiles

variable (A : AxisProfiles t L δ d)

abbrev Index := ↥A.G ⊕ ↥A.I

def gridTube (W : ℝ) (i : ↥A.G) :=
  (A.Q i).tube A.F (edge W i) (edge W (i.val + 1)) A.s A.r 0 id

def windows (W T e : ℝ) : A.Index → CoverTube t L δ :=
  Sum.elim (A.gridTube W) (ribbons A.F A.σ A.P (2 * T * e))

def work : A.Index → Work := Sum.elim (fun i => (A.Q i).work) (tasks A.P)

theorem direction (W T e : ℝ) (i : A.Index) : (A.windows W T e i).d = d := by
  cases i <;> rfl

/-- The endpoint ledger is shared with the restart theorem. The short
width comparison holds on the entire lifetime, before the end trims. -/
structure Ready (W T e N γ ρ η κ : ℝ) : Prop where
  width : 0 < W
  taper : 0 < γ
  small : γ ≤ 1 / 10
  start : A.s ≤ -4
  stop : L + 5 ≤ A.r
  schedule : ∃ (Y : Batch e N) (S : Finset Life), CoverSchedule A.F A.r W Y S ∧
    ∀ i : ↥A.I, i.val ∈ S
  apart : ∀ (i : ↥A.I) (j : ↥A.G) (u : ℝ),
    Disjoint (Icc (A.F.position u i.val.piece.left) (A.F.position u i.val.piece.right))
      (Icc (A.F.position u (edge W j)) (A.F.position u (edge W (j.val + 1))))
  long : ∀ i, (1 - 5 * γ) * W ≤ (A.Q i).M ∧
    Funded (A.gridTube W i) (A.Q i).work ρ η κ
  short : ∀ i, Funded (ribbons A.F A.σ A.P (2 * T * e) i) (A.P i).work ρ η κ ∧
    ∃ h, W / 2 ≤ h ∧ (1 - 5 * γ) * h ≤ (A.P i).M ∧
      ∀ u ∈ Icc i.val.piece.born i.val.stop,
        A.F.position u i.val.piece.right - A.F.position u i.val.piece.left ≤ (1 + γ) * h

variable {A} (D : A.Ready W T e N γ ρ η κ)
include D

theorem Ready.paid : PaidWindows (A.windows W T e) A.work ρ η κ := by
  rintro (i|i)
  · exact (D.long i).2
  exact (D.short i).1

theorem Ready.grid : OnGrid A.F A.r W A.Q := by
  intro i
  obtain ⟨mass,paid⟩ := D.long i
  refine ⟨Funded.fits paid,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right D.small D.width.le]

theorem Ready.fit : OnLife A.F A.P := by
  intro i
  exact Funded.fits (σ₀ := A.σ i) (ψ := compareAt (2 * T * e) (A.σ i)
    ((A.P i).floor / (A.P i).M)) (D.short i).1

theorem Ready.duration (i : ↥A.I) : i.val.piece.born + 5 ≤ i.val.stop := by
  obtain ⟨_,_,_,b⟩ := (D.short i).1
  exact b.duration

theorem Ready.interior : InteriorWork A.P := by
  intro i
  obtain ⟨_,_,_,b⟩ := (D.short i).1
  exact Icc_subset_Ioo ((lt_add_one _).trans_le b.first.1)
    (b.last.2.trans_lt (sub_lt_self _ (by norm_num)))

theorem Ready.mass (i : ↥A.I) : W ≤ 4 * (A.P i).M := by
  obtain ⟨h,lo,mass,_⟩ := (D.short i).2
  linarith [mul_le_mul_of_nonneg_right D.small (show 0 ≤ h by linarith [D.width])]

theorem Ready.parallel : Parallel (A.windows W T e) := by
  obtain ⟨Y,S,schedule,mem⟩ := D.schedule
  have mixed (i : ↥A.I) (j : ↥A.G) (p : Point)
      (x : p ∈ (A.windows W T e (.inr i)).region)
      (y : p ∈ (A.windows W T e (.inl j)).region) : False :=
    disjoint_left.mp (D.apart i j p.2) ⟨x.2.2.1.le,x.2.2.2.le⟩ ⟨y.2.2.1.le,y.2.2.2.le⟩
  rintro (i|i) (j|j) _ p x y
  · obtain ⟨z,hz⟩ := (A.F.sectionEquiv p.2).surjective p.1
    have within (k : ↥A.G) (m : p ∈ (A.gridTube W k).region) : z ∈ labels W k := by
      apply And.intro
      · apply (A.F.sectionEquiv p.2).lt_iff_lt.mp
        rw [hz]
        exact m.2.2.1
      apply (A.F.sectionEquiv p.2).lt_iff_lt.mp
      rw [hz]
      exact m.2.2.2
    exact congrArg Sum.inl (Subtype.ext (by_contra fun ne =>
      disjoint_left.mp (labels_disjoint D.width ne) (within i x) (within j y)))
  · exact (mixed j i p y x).elim
  · exact (mixed i j p x y).elim
  obtain ⟨z,hz⟩ := (A.F.sectionEquiv p.2).surjective p.1
  have live (k : ↥A.I) (m : p ∈ (A.windows W T e (.inr k)).region) :
      z ∈ Ioo k.val.piece.left k.val.piece.right := by
    constructor <;> apply (A.F.sectionEquiv p.2).lt_iff_lt.mp <;> rw [hz]
    · exact m.2.2.1
    exact m.2.2.2
  exact congrArg Sum.inr (Subtype.ext (schedule.data.separate _ (mem i) _ (mem j) z p.2
    ⟨live i x,x.1,x.2.1⟩ ⟨live j y,y.1,y.2.1⟩))

end AxisProfiles

end SquarePacking.SquareCovering.Sharp
