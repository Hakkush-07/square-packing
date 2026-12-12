module

public import SquarePacking.Finite.TileBounds

/-! # Periodic walls and corner supplements

The field certificates below specify the hypotheses on the assembled densities.
The reduction from arbitrary tiles to the central region, one wall, or a corner,
and all arithmetic after that reduction are proved here.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite

/-- Each unit wall strip has mass equal to its depth. The corner mass here
excludes the supplement, which is counted separately even in overlaps. -/
structure Profile where
  depth : ℝ
  cornerMass : ℝ
  bonus : ℝ

def coarseProfile : Profile :=
  ⟨21 / 4, 16779288529296 / (64 * 10^10), 7 / 10000⟩

def fineProfile : Profile :=
  ⟨29 / 4, 130770025879861 / (256 * 10^10), 56 / 100000⟩

def Profile.budget (P : Profile) (a b : ℝ) : ℝ :=
  let p := a - 2 * P.depth
  let r := b - 2 * P.depth
  4 * P.cornerMass + 2 * P.depth * (p + r) + p * r +
    4 * (P.depth + 3 / 2)^2 * P.bonus

theorem budget_coarse (a b : ℝ) :
    coarseProfile.budget a b = a * b - 52518716919 / 10000000000 := by
  unfold Profile.budget coarseProfile
  ring

theorem budget_fine (a b : ℝ) :
    fineProfile.budget a b = a * b - 3680214120139 / 640000000000 := by
  unfold Profile.budget fineProfile
  ring

/-- The tile stays in the gap between opposite bands for this coordinate. -/
def BetweenBands (T a : ℝ) (x : Point → ℝ) (q : UnitSquare) : Prop :=
  ∀ p ∈ q.closedTile, T < x p ∧ x p < a - T

/-- Inward from one wall the center is within the checked box, the whole tile
is within the supplement depth, and the opposite band does not intervene. -/
def InBand (T a : ℝ) (x : Point → ℝ) (q : UnitSquare) : Prop :=
  (x q.center ≤ T + 3 / 4 ∧
    ∀ p ∈ q.closedTile, x p ≤ T + 3 / 2 ∧ x p < a - T) ∨
  (a - x q.center ≤ T + 3 / 4 ∧
    ∀ p ∈ q.closedTile, a - x p ≤ T + 3 / 2 ∧ T < x p)

theorem band_cases {T a : ℝ} (gap : 2 * T + 2 ≤ a) (x : Point → ℝ) (q : UnitSquare)
    (hoff : ∀ p ∈ q.closedTile, |x p - x q.center| < 709 / 1000) :
    BetweenBands T a x q ∨ InBand T a x q := by
  by_cases h : BetweenBands T a x q
  · exact .inl h
  right
  unfold BetweenBands at h
  obtain ⟨p, hp, h⟩ := not_forall.mp h |>.imp fun _ h => not_imp.mp h
  obtain ⟨hp₁, hp₂⟩ := abs_lt.mp (hoff p hp)
  by_cases hx : T < x p
  · have ha := le_of_not_gt (fun h' => h ⟨hx, h'⟩)
    refine .inr ⟨by linarith, fun y hy => ?_⟩
    have hy₁ := (abs_lt.mp (hoff y hy)).1
    constructor <;> linarith
  · have ha := le_of_not_gt hx
    refine .inl ⟨by linarith, fun y hy => ?_⟩
    have hy₂ := (abs_lt.mp (hoff y hy)).2
    constructor <;> linarith

/-- Local hypotheses on the field assembled from the checked arrays.
The central region has density at least one. For one wall the periodic strip
suffices, and for a corner the local check keeps just that corner's supplement. -/
structure LocalField (P : Profile) (a b : ℝ) (D : Density) : Prop where
  total : D.total = P.budget a b
  central : ∀ A ⊆ Icc P.depth (a - P.depth) ×ˢ Icc P.depth (b - P.depth),
    volume.real A ≤ D.μ.real A
  corner : ∀ q : UnitSquare, q.closedTile ⊆ rect a b →
    InBand P.depth a Prod.fst q → InBand P.depth b Prod.snd q → 1 ≤ D.mass q
  wall : ∀ q : UnitSquare, q.closedTile ⊆ rect a b →
    ((InBand P.depth a Prod.fst q ∧ BetweenBands P.depth b Prod.snd q) ∨
     (BetweenBands P.depth a Prod.fst q ∧ InBand P.depth b Prod.snd q)) → 1 ≤ D.mass q

theorem LocalField.covers {P : Profile} {a b : ℝ} {D : Density} (h : LocalField P a b D)
    (ha : 2 * P.depth + 2 ≤ a) (hb : 2 * P.depth + 2 ≤ b) : D.Covers a b := by
  intro q hq
  rcases band_cases ha Prod.fst q (fun _ hp => (offset_lt hp).1) with hx | hx <;>
    rcases band_cases hb Prod.snd q (fun _ hp => (offset_lt hp).2) with hy | hy
  · have hc : q.closedTile ⊆ Icc P.depth (a - P.depth) ×ˢ Icc P.depth (b - P.depth) :=
      fun p hp => ⟨⟨(hx p hp).1.le, (hx p hp).2.le⟩, ⟨(hy p hp).1.le, (hy p hp).2.le⟩⟩
    simpa only [Density.mass, measureReal_def, UnitSquare.volume_closedTile,
      ENNReal.toReal_one] using h.central _ hc
  · exact h.wall q hq (.inr ⟨hx, hy⟩)
  · exact h.wall q hq (.inl ⟨hx, hy⟩)
  · exact h.corner q hq hx hy

/-- The external field hypotheses for the 1/8 and 1/16 meshes, respectively. -/
def HalfIntegerField : Prop :=
  ∀ k l : ℕ, 12 ≤ k → 12 ≤ l →
    ∃ D : Density, LocalField coarseProfile (k + 1 / 2) (l + 1 / 2) D

def FineField : Prop :=
  ∀ k l : ℕ, 16 ≤ k → 16 ≤ l →
    ∃ D : Density, LocalField fineProfile (k + 1 / 2) (l + 1 / 2) D

theorem coarse_gap {k : ℕ} (hk : 12 ≤ k) : 2 * coarseProfile.depth + 2 ≤ k + 1 / 2 := by
  change 2 * (21 / 4 : ℝ) + 2 ≤ k + 1 / 2
  linarith [show (12 : ℝ) ≤ k by exact_mod_cast hk]

theorem fine_gap {k : ℕ} (hk : 16 ≤ k) : 2 * fineProfile.depth + 2 ≤ k + 1 / 2 := by
  change 2 * (29 / 4 : ℝ) + 2 ≤ k + 1 / 2
  linarith [show (16 : ℝ) ≤ k by exact_mod_cast hk]

end SquarePacking.Finite
