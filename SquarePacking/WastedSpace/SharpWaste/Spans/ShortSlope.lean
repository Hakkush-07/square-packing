module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Guaranteed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two eligible sections of a restarted piece

Compare the anchor and the later fit by transporting the anchor phase.
The order of the two time coordinates does not matter.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

def slopeLoss (C N α U : ℝ) :=
  192 * (18 * (1 + 12 * Real.pi) * α + 4 * C * N / U)

def tiltLimit (A N k α U e : ℝ) :=
  2 * (3 * U * ((k + α) * e)) + A * (N * (e * U))

theorem life_slope :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle →
    ∀ {d : TransportDirection} {s U N k α e : ℝ}
      {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
      {Y : System}, Compatible F Y U N e → 6 ≤ U → 0 < e → 0 < N → 0 ≤ k → 0 < α →
      3 * U * (k * e) ≤ 1 / 2 → tiltLimit A N k α U e ≤ δ / 2 →
      2 * Real.pi * (3 * U) * (tiltLimit A N k α U e + k * e) ≤ 1 →
    ∀ {u : Life}, live Y u.stop u.piece → u.piece.born + 2 ≤ u.stop →
    ∀ {z p : Point}, touches F u z → touches F u p →
      TraceFit P d δ (3 * U) α e z → TraceFit P d δ (3 * U) α e p →
      ‖capField P.pinwheelCompletion δ (d.physical z)‖ ≤ k * e →
      ‖capField P.pinwheelCompletion δ (d.physical p)‖ ≤ k * e →
      |reading P.pinwheelCompletion δ d z - reading P.pinwheelCompletion δ d p| ≤
        slopeLoss C N α U * e := by
  obtain ⟨C,A,pc,pa,transport⟩ := packing_window
  refine ⟨C,A,pc,pa,?_⟩
  intro n L δ P hl hp hs d s U N k α e F Y fit big pe pn nk pα slow cap scale
    u alive time z p hz hx f g uz up
  have pu : 0 < U := by linarith
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  let a := u.piece.left
  let b := u.piece.right
  let W := fun t => F.position t b - F.position t a
  let tile := P.pinwheelCompletion
  let B := swept F (windowDensity tile ∘ d.physical) a b u.piece.born u.stop
  let D := 2 * anchorTilt tile δ d (F.position z.2 a) (F.position z.2 b) z.2 + A * B
  have hd := P.pinwheelCompletion_disjoint hl hl
  have size (t) (ht : t ∈ Icc u.piece.born u.stop) : W t ∈ Icc (U/2) (3*U) :=
    fit.width alive ht
  obtain ⟨bz,tilt,c,nc,cz⟩ := f.anchor hl hp hs' hz.2 (size _ hz.1).2 uz
  obtain ⟨bp,_,q,nq,cp⟩ := g.anchor hl hp hs' hx.2 (size _ hx.1).2 up
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b (by linarith)
  have budget : B ≤ N * (e * U) := fit.swept alive
  have width := (size z.2 hz.1).2
  have width' : F.position z.2 b - F.position z.2 a ≤ 3 * U := width
  have bd : D ≤ tiltLimit A N k α U e := by
    unfold D tiltLimit
    refine add_le_add (mul_le_mul_of_nonneg_left (tilt.trans ?_) (by norm_num))
      (mul_le_mul_of_nonneg_left budget pa.le)
    exact mul_le_mul_of_nonneg_right width (by positivity)
  have wide (t) (ht : t ∈ Icc u.piece.born u.stop) :
      (rebase F z.2).position t (F.position z.2 a) + 3 ≤
      (rebase F z.2).position t (F.position z.2 b) := by
    rw [rebase_position,rebase_position]
    have h := (size t ht).1
    unfold W at h
    linarith
  have tr := transport tile hd hp hs d (rebase F z.2) (hz.2.1.trans hz.2.2) time hz.1 wide
  simp only [rebase_swept,rebase_position] at tr
  obtain ⟨c',nc',move⟩ := tr (bd.trans cap) p.2 hx.1 nc (reading tile δ d z)
  let diff := |reading tile δ d z - reading tile δ d p|
  have pos : U / 2 ≤ W p.2 := (size _ hx.1).1
  have np : 0 < W p.2 := by linarith
  have small : W p.2 / 2 * diff ≤ 1 / 2 := by
    have le : diff ≤ k * e + k * e := (abs_sub ..).trans (add_le_add bz bp)
    linarith only [mul_le_mul_of_nonneg_left le np.le,slow,
      mul_le_mul_of_nonneg_right (size _ hx.1).2 (show 0 ≤ k * e by positivity)]
  have test := window_slope (x := F.position p.2 a) (by positivity) small nc' q
    _ (measurable_phaseSection hd d p.2) (norm_phaseSection tile d p.2)
  rw [show F.position p.2 a + 2 * (W p.2 / 2) = F.position p.2 b by unfold W; ring] at test
  have nw : 0 ≤ W z.2 := by linarith [(size _ hz.1).1]
  have nd : 0 ≤ D := add_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => norm_nonneg _)) (mul_nonneg pa.le nb)
  have price : C * B * (3 + 2 * Real.pi * W z.2 * (D + |reading tile δ d z|)) ≤
      C * (N * (e * U)) * 4 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left budget pc.le) ?_ (by positivity) (by positivity)
    have key : 2 * Real.pi * W z.2 * (D + |reading tile δ d z|) ≤ 1 := by
      apply le_trans _ scale
      gcongr
    linarith
  have bound := test.trans (mul_le_mul_of_nonneg_left
    (add_le_add (move.trans (add_le_add cz price)) cp) (by norm_num))
  have small' : (U / 4) ^ 2 * diff ≤ (W p.2 / 2) ^ 2 * diff :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (U / 4) ^ 2 by positivity)
  exact (small'.trans bound).trans_eq (by unfold slopeLoss; field_simp; ring)

end SquarePacking.WastedSpace.SharpWaste.Spans
