module

public import SquarePacking.WastedSpace.FourAngles.Advance
public import SquarePacking.WastedSpace.FourAngles.RowTop
public import SquarePacking.WastedSpace.FourAngles.ColumnTop
public import SquarePacking.WastedSpace.FourAngles.Loss
import Mathlib.Tactic.Linarith

/-! # Ordinary layers of the four-orientation staircase -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer.Scheduled

variable {f : Frame} {l : Layer f} {W δ : ℝ} (h : l.Scheduled W δ)
include h

/-- All endpoint inequalities follow from the rounding rule and the margin. -/
theorem bounds : l.Bounds W l.outgoing (l.level δ) :=
  ⟨(slopes l.next_bounds).1, h.clearance, fun _ => h.rows, fun _ => h.sides, fun _ => h.tops⟩

theorem fits :
    Fits (angles f : Set ℝ) (l.region W l.outgoing (l.level δ)) (f.m * (l.b : ℝ)) :=
  l.fits h.bounds

theorem advance {H q : ℝ} (height : 3 * f.m ≤ H)
    (tail : Fits (angles f : Set ℝ)
      (remaining f.t (W - 1 + f.t * l.rise δ) (H - l.rise δ) (l.outgoing * ·)) q) :
    Fits (angles f : Set ℝ) (remaining f.t W H ((f.s - f.t * l.v) * ·))
      (f.m * (l.b : ℝ) + (H - l.rise δ - 1) + q) := by
  rw [← l.σ_eq]
  exact l.advance h.bounds ⟨by linarith [h.wide.1, f.mlarge], by linarith [h.wide.2, f.mlarge]⟩
    h.level_range height tail

end Layer.Scheduled

/-- A packing above the cut of parameter v, with loss measured relative to
the count target for the current width and height. -/
def Fills (f : Frame) (W H v loss : ℝ) : Prop :=
  Fits (angles f : Set ℝ) (remaining f.t W H ((f.s - f.t * v) * ·))
    (budget f.m f.t f.s W H v - loss)

def charge (f : Frame) (δ u : ℝ) := f.m * f.p * (2 + u / 2) + 16 * f.m * δ

/-- One ordinary layer. Its rise and output width are chosen before the
height and the packing of the remaining region are specified. -/
theorem ordinary {f : Frame} (left : Bool) {W δ u : ℝ} (tm : f.t * f.m = 1)
    (margin : δ ∈ Icc (100 * f.t) (1 / 100)) (lo : 0 ≤ u) (hi : u ≤ 1 / 4)
    (w : W ∈ window f δ (u + side left)) :
    ∃ d ∈ Icc (3 / 4 * (f.m : ℝ)) (2 * f.m),
      W - 1 + f.t * d ∈ window f δ (nextValue left u f.p) ∧
      ∀ H loss : ℝ, 3 * f.m ≤ H →
        Fills f (W - 1 + f.t * d) (H - d) (nextValue left u f.p) loss →
        Fills f W H (u + side left) (charge f δ u + loss) := by
  obtain ⟨l,rfl,rfl,hl⟩ := schedule left tm margin lo hi w
  refine ⟨l.rise δ,hl.rise_bounds,hl.next_width,?_⟩
  intro H loss height tail
  have t : Fits (angles f : Set ℝ)
      (remaining f.t (W - 1 + f.t * l.rise δ) (H - l.rise δ) (l.outgoing * ·))
      (budget f.m f.t f.s (W - 1 + f.t * l.rise δ) (H - l.rise δ) l.next - loss) := tail
  change Fits _ _ (budget f.m f.t f.s W H l.v - (charge f δ l.u + loss))
  apply (hl.advance height t).lower
  unfold charge
  linarith only [hl.loss H]

end SquarePacking.WastedSpace.FourAngles
