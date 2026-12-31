module

public import SquarePacking.SquareCovering.Sharp.Owner
import Mathlib.Tactic.Linarith

/-! # Local angle control for every incident tile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste


variable {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ} {f : Point → ℝ}
  {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem small_disk {x : Point} (hx : x ∈ disk p (1 / 200)) : x ∈ disk p 4 :=
  disk_mono p (by norm_num) hx

theorem close_owner (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (near : (disk p 4 ∩ (complete t L i).closedTile).Nonempty)
    {x : Point} (hx : x ∈ disk p 4) :
    orientationDist (representative t L x).angle (complete t L i).angle ≤ f p := by
  obtain ⟨y, hy, hi⟩ := near
  exact h.compare hx hy (c.label hl x) ⟨i, hi, rfl⟩

theorem incident_near (hit : p ∈ (complete t L i).closedTile) :
    (disk p 4 ∩ (complete t L i).closedTile).Nonempty :=
  ⟨p, Metric.mem_ball_self (by norm_num), hit⟩

theorem component_error (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (near : (disk p 4 ∩ (complete t L i).closedTile).Nonempty)
    {a : UnitSquare → ℝ} {K B : ℝ} (hk : 0 ≤ K) (bound : ∀ q, |a q| ≤ B)
    (lip : ∀ q r, |a q - a r| ≤ K * orientationDist q.angle r.angle) :
    |average t L a p - a (complete t L i)| ≤ K * f p :=
  average_close bound fun _ hx => (lip ..).trans
    (mul_le_mul_of_nonneg_left (close_owner c hl h near (small_disk hx)) hk)

def vector (t : Fin n → UnitSquare) (L δ : ℝ) (p : Point) : ℂ :=
  ⟨average t L (signedCap δ) p, average t L (crossCap δ) p⟩

def speed (t : Fin n → UnitSquare) (L δ : ℝ) := average t L (slopeWeight δ)

theorem cross_bound (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q : UnitSquare) :
    |crossCap δ q| ≤ δ :=
  (Complex.abs_im_le_norm (capVector δ q)).trans ((norm_capVector hp hs q).le.trans
    (min_le_right ..))

theorem vector_error (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (near : (disk p 4 ∩ (complete t L i).closedTile).Nonempty) :
    ‖vector t L δ p - capVector δ (complete t L i)‖ ≤ 18 * f p := by
  have re := component_error c hl h near (by norm_num : (0 : ℝ) ≤ 9) (abs_signedCap_le hp.le)
    (fun q r => (cap_components_le hp hs q r).1)
  have im := component_error c hl h near (by norm_num : (0 : ℝ) ≤ 9) (cross_bound hp hs)
    (fun q r => (cap_components_le hp hs q r).2)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add re im).trans (by linarith)

theorem magnitude_error (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (near : (disk p 4 ∩ (complete t L i).closedTile).Nonempty) :
    |‖vector t L δ p‖ - min (complete t L i).inclination δ| ≤ 18 * f p := by
  rw [← norm_capVector hp hs]
  exact (abs_norm_sub_norm_le ..).trans (vector_error c hl h hp hs near)

theorem speed_error (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (near : (disk p 4 ∩ (complete t L i).closedTile).Nonempty) :
    |speed t L δ p - slopeWeight δ (complete t L i)| ≤ 40 * f p :=
  component_error c hl h near (by norm_num) (abs_slopeWeight_le hp) (slopeWeight_lipschitz hp hs)

theorem speed_bound (t : Fin n → UnitSquare) (L : ℝ) (hp : 0 < δ) (p : Point) :
    |speed t L δ p| ≤ 2 * δ :=
  average_bound t L (abs_slopeWeight_le hp) p

end SquarePacking.SquareCovering.Sharp
