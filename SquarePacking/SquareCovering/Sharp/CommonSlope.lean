module

public import SquarePacking.SquareCovering.Sharp.SelectedRows
public import SquarePacking.SquareCovering.Sharp.WindowRestart
public import SquarePacking.WastedSpace.SharpWaste.Spans.Choose
public import SquarePacking.WastedSpace.SharpWaste.Spans.ShortSlope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One signed covering slope per restarted window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}


/-- A schedule using the covering density and material velocity. -/
structure Linked {d : TransportDirection} {s : ℝ}
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (Y : System) (U N e : ℝ) : Prop where
  walls : Y.wall = F.sectionEquiv
  charge : Y.cost = swept F (density t L 200 ∘ d.physical)
  size : Y.U = U
  threshold : Y.B = N * (e * U)

variable {s r U N : ℝ} {d : TransportDirection} {Y : System} {p : Restart.Piece}
    {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}

theorem Linked.width (fit : Linked F Y U N e) (alive : live Y r p)
    {v : ℝ} (ht : v ∈ Icc p.born r) :
    F.position v p.right - F.position v p.left ∈ Icc (U / 2) (3 * U) := by
  have b := live_width (live_between alive ht)
  rw [Restart.width, fit.walls, fit.size] at b
  change F.position v p.right - F.position v p.left ∈ Icc (3 * U / 4) (9 * U / 4) at b
  exact ⟨by linarith [b.1, b.2], by linarith [b.1, b.2]⟩

theorem Linked.swept (fit : Linked F Y U N e) (alive : live Y r p) :
    Restart.swept F (density t L 200 ∘ d.physical) p.left p.right p.born r ≤ N * (e * U) := by
  rw [← fit.charge, ← fit.threshold]
  exact alive.2.2.2

def slopeCost (C N α U : ℝ) :=
  192 * (18 * (2 + 12 * Real.pi) * α + 2 * C * N / U)

/-- The term from one lifetime's restart budget is proportional to N/U. -/
theorem common_slope :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
    Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
    ∀ {s U N T α e : ℝ}
      {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
      {Y : System}, Linked F Y U N e → 6 ≤ U → 0 < e → 0 < N → 0 ≤ T → 0 < α →
      3 * U * (T * e) ≤ 1 / 2 → tiltLimit A N T α U e ≤ δ / 4 →
      3 * U * (tiltLimit A N T α U e + T * e) ≤ 1 →
    ∀ {u : Life}, live Y u.stop u.piece → u.piece.born + 2 ≤ u.stop →
    ∀ {z p : Point}, touches F u z → touches F u p →
      Eligible t L δ (3 * U) α e T z → Eligible t L δ (3 * U) α e T p →
      |signedTilt t L δ z - signedTilt t L δ p| ≤ slopeCost C N α U * e := by
  obtain ⟨C, A, pc, pa, compare⟩ := shared_slope
  refine ⟨C, A, pc, pa, ?_⟩
  intro n t L δ c hl opt hp hd s U N T α e F Y fit big pe pn nk pα slow cap scale
    u alive time z p hz hx f g
  have pu : 0 < U := by linarith
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  let a := u.piece.left
  let b := u.piece.right
  let W := fun v => F.position v b - F.position v a
  let B := swept F (density t L 200 ∘ TransportDirection.vertical.physical) a b u.piece.born u.stop
  let D := 2 * sectionTilt t L δ .vertical (F.position z.2 a) (F.position z.2 b) z.2 + A * B
  have size (v) (hv : v ∈ Icc u.piece.born u.stop) : W v ∈ Icc (U/2) (3*U) :=
    fit.width alive hv
  obtain ⟨bz, tilt, k, nc, cz⟩ := f.anchor c hl opt hp hs hz.2 (size _ hz.1).2
  obtain ⟨bp, _, q, _, cp⟩ := g.anchor c hl opt hp hs hx.2 (size _ hx.1).2
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b (by linarith)
  have budget : B ≤ N * (e * U) := fit.swept alive
  have width := (size z.2 hz.1).2
  have bd : D ≤ tiltLimit A N T α U e := by
    unfold D tiltLimit
    refine add_le_add (mul_le_mul_of_nonneg_left (tilt.trans ?_) (by norm_num))
      (mul_le_mul_of_nonneg_left budget pa.le)
    exact mul_le_mul_of_nonneg_right width (by positivity)
  let diff := |signedTilt t L δ z - signedTilt t L δ p|
  have pos : U / 2 ≤ W p.2 := (size _ hx.1).1
  have np : 0 < W p.2 := by linarith
  have small : W p.2 * diff ≤ 1 := by
    have le : diff ≤ T * e + T * e := (abs_sub ..).trans (add_le_add bz bp)
    linarith only [mul_le_mul_of_nonneg_left le np.le, slow,
      mul_le_mul_of_nonneg_right (size _ hx.1).2 (show 0 ≤ T * e by positivity)]
  have wide (v) (hv : v ∈ Icc u.piece.born u.stop) : 3 ≤ W v := by
    linarith [(size _ hv).1]
  have test := compare c hl opt hp hd .vertical F time wide z.2 hz.1 nc
    (signedTilt t L δ z) (bd.trans cap) p.2 hx.1 q (signedTilt t L δ p) small
  have nw : 0 ≤ W z.2 := by linarith [(size _ hz.1).1]
  have nd : 0 ≤ D := add_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => norm_nonneg _)) (mul_nonneg pa.le nb)
  have price : C * B * (1 + W z.2 * (D + |signedTilt t L δ z|)) ≤
      C * (N * (e * U)) * 2 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left budget pc.le) ?_ (by positivity) (by positivity)
    have key : W z.2 * (D + |signedTilt t L δ z|) ≤ 1 := by
      apply le_trans _ scale
      gcongr
    linarith
  have bound := test.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add cz price) cp) (by norm_num))
  have small' : (U / 4) ^ 2 * diff ≤ (W p.2 / 2) ^ 2 * diff :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (U / 4) ^ 2 by positivity)
  exact (small'.trans bound).trans_eq (by unfold slopeCost; field_simp; ring)

end SquarePacking.SquareCovering.Sharp
