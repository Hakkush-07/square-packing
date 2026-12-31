module

public import SquarePacking.SquareCovering.Sharp.CoverSupply
public import SquarePacking.SquareCovering.Sharp.ContactPrice
public import SquarePacking.WastedSpace.SharpWaste.Charging.SlabEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Numerical inputs and working intervals for a covering window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K B H J v : ℝ}
    {Q : CoverTube t L δ} {R : Work} {α : Type*} {Z : Windows α} {z : α}

def sweptCost (Q : CoverTube t L δ) :=
  Restart.swept Q.F (density t L 200 ∘ Q.d.physical) Q.a Q.b Q.l Q.r

def tiltAt (Q : CoverTube t L δ) (v : ℝ) :=
  sectionTilt t L δ Q.d (Q.F.position v Q.a) (Q.F.position v Q.b) v

def anchorBill (Q : CoverTube t L δ) (K ρ v : ℝ) :=
  8 * tiltAt Q v + (392 * kernelVariation * K + 72 * K + 256 / ρ) * sweptCost Q

/-- The phase is the full covering trace. The mean is the signed owner
field. The weight modulus J is independent of the board side. -/
structure CoverWindow (Q : CoverTube t L δ) (J H : ℝ) : Prop where
  order : Q.a ≤ Q.b
  duration : Q.l + 5 ≤ Q.r
  weight : Padded Q.w Q.D Q.M J
  wide : 12 ≤ Q.D
  room : ∀ u ∈ Icc Q.l Q.r, Q.D ≤ Q.width u
  floor : 0 ≤ Q.floor
  contract : ∀ x y, |Q.transform x - Q.transform y| ≤ |x - y|
  slow : ∀ u ∈ Icc Q.l Q.r, Q.width u * |Q.slope| ≤ 1 / 8
  phase : ∀ u ∈ Icc Q.l Q.r, ∃ q : ℂ, ‖q‖ = 1 ∧
    (∫ x in Icc (Q.F.position u Q.a) (Q.F.position u Q.b),
      sectionError (tracePhase t L Q.d u) q (-Q.d.sign * Q.slope) x) ≤ H

/-- Smallness tests at a single anchor in the window's lifetime. -/
structure CoverScale (Q : CoverTube t L δ) (K ρ η κ v J H : ℝ) : Prop where
  anchor : v ∈ Icc Q.l Q.r
  mass : sweptCost Q < (η / 32) * (η / 32)
  cap : 2 * tiltAt Q v + angleFactor K * sweptCost Q < δ
  flat : 2 * tiltAt Q v + angleFactor K * sweptCost Q ≤ η / 64
  small : anchorBill Q K ρ v < ρ ^ 3 / 1024
  fee : anchorBill Q K ρ v / (ρ / 2) < δ
  capped : 2 * rowError (anchorBill Q K ρ v) ρ ≤ δ
  tiny : 2 * rowError (anchorBill Q K ρ v) ρ ≤ η / 64
  accuracy : affordable (rowError (anchorBill Q K ρ v) ρ) J H Q.D Q.slope δ ρ κ Q.floor

def coverHeights (Q : CoverTube t L δ) (ρ : ℝ) :=
  heights Q.F (transverse (complete t L) Q.d 1) (level (complete t L) Q.d) Q.a Q.b Q.l Q.r ρ

def coverRuns (Q : CoverTube t L δ) (ρ B u : ℝ) :=
  let X := transverse (complete t L) Q.d 1
  let Y := level (complete t L) Q.d
  let a := Q.F.position u Q.a + 2
  let b := Q.F.position u Q.b - 2
  ∃ i j σ, Seed X Y i j a b u ρ σ ∧
    Persistence X Y (fun k => (complete t L k).inclination) i j a b u ρ σ B

structure Prepared (Q : CoverTube t L δ) (R : Work) (ρ η κ B J H : ℝ) : Prop
    extends CoverWindow Q J H where
  first : R.first ∈ Icc (Q.l + 1) (Q.l + 2)
  last : R.last ∈ Icc (Q.r - 3) (Q.r - 2)
  left : outside R.centers R.first
  right : outside R.centers R.last
  slabs : Slabs (coverHeights Q ρ) B R.centers
  cont : ∀ u ∈ R.centers, coverRuns Q ρ B u
  price : ∀ u ∈ R.centers, ∃ A U,
    BoardPrice t L Q.d (Q.F.position u Q.a + 2) (Q.F.position u Q.a + Q.D - 2) u ρ A U ∧
    rowError A ρ ≤ 2 * B
  quiet : ∀ p ∈ sweptRegion Q.F Q.a Q.b Q.l Q.r, Quiet t L Q.d p η
  capped : 2 * B ≤ δ
  tiny : 2 * B ≤ η / 64
  accuracy : affordable B J H Q.D Q.slope δ ρ κ Q.floor

theorem Prepared.timeOrder (T : Prepared Q R ρ η κ B J H) : R.first ≤ R.last := by
  linarith [T.first.2,T.last.1,T.duration]

theorem prepare_window (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (ctl : Control t L (fun p => K * density t L 12 p)) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (C : Accuracy τ ρ η κ) (D : CoverWindow Q J H) (cost : CoverScale Q K ρ η κ v J H) :
    ∃ R, Prepared Q R ρ η κ (rowError (anchorBill Q K ρ v) ρ) J H := by
  let F := rebase Q.F v
  let a := Q.F.position v Q.a
  let b := Q.F.position v Q.b
  let A := anchorBill Q K ρ v
  have ab : a ≤ b := (Q.F.strictMono_position v).monotone D.order
  have wide (u) (hu : u ∈ Icc Q.l Q.r) : F.position u a + 12 ≤ F.position u b := by
    simp only [F,a,b,rebase_position]
    exact (add_comm ..).trans_le (le_sub_iff_add_le.mp (D.wide.trans (D.room u hu)))
  have eq : runBudget t L δ K ρ Q.d F a b Q.l Q.r = A := by
    simp only [runBudget,F,a,b,rebase_swept]
    rfl
  have quiet := quiet_window c hl hk ctl hp hs F ab (by linarith [D.duration]) cost.anchor
    (fun u hu => by linarith [wide u hu]) (η := η)
  simp only [F,a,b,rebase_swept] at quiet
  have flat := quiet cost.mass cost.cap cost.flat
  have sr : ρ ≤ 1 / 10 := by linarith [C.small,C.narrow]
  have se : η ≤ 1 / 10 := by linarith [C.bounds.1]
  have choose := cover_slabs c hl hk ctl hp hs F ab cost.anchor wide flat C.trim se C.split sr
  rw [eq] at choose
  have got := choose cost.small cost.fee
  simp only [heights,F,a,b,rebase_position] at got
  obtain ⟨S,slabs,runs⟩ := got
  obtain ⟨l,lo,r,hi,out,away,_⟩ := slabs.adjust (Q.l + 2) (Q.r - 3)
  refine ⟨⟨S,l,r⟩, D, ⟨by dsimp; linarith [lo.1],lo.2⟩,⟨hi.1,by dsimp; linarith [hi.2]⟩,
    out,away,slabs,runs,?_,?_,cost.capped,cost.tiny,cost.accuracy⟩
  · intro u hu
    obtain ⟨lu,ur,_⟩ := slabs.seeds u hu
    have room := D.room u ⟨lu,by linarith⟩
    unfold Tube.width at room
    have paid := paid_rows c hl hk ctl hp hs F ab cost.anchor lu ur C.split sr (σ := 1)
      (z := Q.F.position u Q.a + 2) (R := Q.F.position u Q.a + Q.D - 2)
    rw [eq] at paid
    simp only [F,a,b,rebase_position] at paid
    have p := paid cost.small cost.fee abs_one
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have nn : 0 ≤ A :=
      (integral_nonneg p.cost.nn).trans p.cost.mass
    exact ⟨A,_,p,le_mul_of_one_le_left (by unfold rowError; positivity) (by norm_num)⟩
  simp only [sweptRegion,rebase_position] at flat
  exact flat

end SquarePacking.SquareCovering.Sharp
