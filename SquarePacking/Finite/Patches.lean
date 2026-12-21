module

public import SquarePacking.Finite.Patches.Triangle
public import SquarePacking.Finite.Strips
public import SquarePacking.Finite.Endpoints
public import SquarePacking.Finite.HalfIntegers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Assembling the half-integer certificates

One component per corner, repeated wall period, supplement and central
rectangle. All comparisons are local in the tile and hold off the mesh
lines. This allows coalesced rectangles and overlapping supplements.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite

namespace Patches
open scoped ENNReal

/-- A piecewise affine chord certificate for one clipped patch. -/
def Slices (S : Set Point) (x : ℝ) : Prop :=
  ∃ (swap : Bool) (n : ℕ) (r : Fin n → Strip),
    Pairwise (fun i j => Disjoint (Ioc (r i).a (r i).b) (Ioc (r j).a (r j).b)) ∧
    (∀ i, (r i).fits (if swap then Prod.swap '' S else S)) ∧ x ≤ ∑ i, (r i).area

theorem Slices.lower {S : Set Point} {x : ℝ} (h : Slices S x) (comp : IsCompact S) :
    x ≤ volume.real S := by
  obtain ⟨swap,n,r,hd,hf,he⟩ := h
  cases swap
  · exact he.trans (Strip.sum_bound comp r hd hf)
  · have mp : MeasurePreserving (Prod.swap : Point → Point) volume volume :=
      Measure.measurePreserving_swap
    have hc := comp.image continuous_swap
    have same : volume (Prod.swap '' S) = volume S := by
      rw [← mp.measure_preimage hc.measurableSet.nullMeasurableSet,
        preimage_image_eq _ Prod.swap_injective]
    exact he.trans ((Strip.sum_bound hc r hd hf).trans_eq (congrArg ENNReal.toReal same))

variable {n : ℕ}

def Wall (R : Fin n → Patch) (q : UnitSquare) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, Slices (q.closedTile ∩ (R i).region) (x i)) ∧
    1 ≤ ∑ i, ((R i).density : ℝ) * x i

theorem wall_mass {R : Fin n → Patch} {q : UnitSquare} (h : Wall R q) :
    1 ≤ (board R).mass q := by
  obtain ⟨x,hx,he⟩ := h
  rw [Density.mass, mass]
  exact he.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((hx i).lower (q.isCompact_closedTile.inter (isCompact_Icc.prod isCompact_Icc)))
    (R i).density.coe_nonneg)

/-- The local patch list may use translated periods and a single supplement.
No condition is imposed on its values outside the current tile. -/
def Credit (f : Point → ℝ≥0∞) (q : UnitSquare) : Prop :=
  ∃ (n : ℕ) (R : Fin n → Patch),
    (∀ p ∈ q.closedTile, Regular p → value R p ≤ f p) ∧ (Triangle R q ∨ Wall R q)

theorem Credit.lower (bm : BrunnMinkowski) {f : Point → ℝ≥0∞} {q : UnitSquare}
    (h : Credit f q) (D : Density) (hm : D.μ = volume.withDensity f) : 1 ≤ D.mass q := by
  obtain ⟨n,R,hc,hq⟩ := h
  have left := hq.elim (triangle_mass R bm) wall_mass
  refine left.trans (ENNReal.toReal_mono
    (measure_ne_top_of_subset (subset_univ _) D.finite) ?_)
  rw [hm]
  exact compare R q.isClosed_closedTile.measurableSet hc

def FiniteChecks : Prop :=
  ∀ r ∈ endpoints, r.certified = true → ∃ (n : ℕ) (R : Fin n → Patch),
    (∑ i, (R i).cost) < r.count ∧
    ∀ q : UnitSquare, q.closedTile ⊆ rect r.side r.side → Triangle R q

theorem certificates (bm : BrunnMinkowski) (h : FiniteChecks) : Certificates := by
  intro r hr hc
  obtain ⟨_,R,cost,test⟩ := h r hr hc
  exact ⟨board R, (total R).trans_lt cost, fun q hq => triangle_mass R bm (test q hq)⟩

abbrev Block (p r : ℕ) := Fin 4 ⊕ Fin (2 * (p + r)) ⊕ Fin 4 ⊕ Unit

def allowance (P : Profile) (p r : ℕ) : Block p r → ℝ
  | .inl _ => P.cornerMass
  | .inr (.inl _) => P.depth
  | .inr (.inr (.inl _)) => (P.depth + 3 / 2) ^ 2 * P.bonus
  | .inr (.inr (.inr _)) => (p : ℝ) * r

structure Layout (P : Profile) (a b : ℝ) where
  p : ℕ
  r : ℕ
  width : (p : ℝ) = a - 2 * P.depth
  height : (r : ℝ) = b - 2 * P.depth
  size : Block p r → ℕ
  patches : (Σ i, Fin (size i)) → Patch
  budget : ∀ i, ∑ j, (patches ⟨i,j⟩).cost = allowance P p r i
  corner : ∀ q : UnitSquare, q.closedTile ⊆ rect a b →
    InBand P.depth a Prod.fst q → InBand P.depth b Prod.snd q → Credit (value patches) q
  wall : ∀ q : UnitSquare, q.closedTile ⊆ rect a b →
    ((InBand P.depth a Prod.fst q ∧ BetweenBands P.depth b Prod.snd q) ∨
      (BetweenBands P.depth a Prod.fst q ∧ InBand P.depth b Prod.snd q)) → Credit (value patches) q

variable {P : Profile} {a b : ℝ}

theorem Layout.total (L : Layout P a b) : (board L.patches).total = P.budget a b := by
  rw [Patches.total, Fintype.sum_sigma]
  simp_rw [L.budget]
  simp only [Block, Fintype.sum_sum_type, allowance, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, L.width, L.height, Nat.cast_one, Profile.budget]
  ring

theorem Layout.localField (L : Layout P a b) (bm : BrunnMinkowski)
    (D : Density) (he : D.μ = (board L.patches).μ)
    (hc : ∀ A ⊆ Icc P.depth (a - P.depth) ×ˢ Icc P.depth (b - P.depth),
      volume.real A ≤ D.μ.real A) : LocalField P a b D where
  total := by rw [Density.total, he]; exact L.total
  central := hc
  corner q hq hx hy := (L.corner q hq hx hy).lower bm D he
  wall q hq hw := (L.wall q hq hw).lower bm D he

def CoarseChecks : Prop :=
  ∀ k l : ℕ, 12 ≤ k → 12 ≤ l → ∃ L : Layout coarseProfile (k + 1 / 2) (l + 1 / 2),
    ∀ p ∈ Icc coarseProfile.depth (k + 1 / 2 - coarseProfile.depth) ×ˢ
        Icc coarseProfile.depth (l + 1 / 2 - coarseProfile.depth),
      Regular p → 1 ≤ value L.patches p

def FineChecks : Prop :=
  ∀ k l : ℕ, 16 ≤ k → 16 ≤ l → ∃ L : Layout fineProfile (k + 1 / 2) (l + 1 / 2),
    ∀ p, Regular p → value L.patches p = FineGrid.value (k + 1 / 2) (l + 1 / 2) p

theorem coarse (bm : BrunnMinkowski) (h : CoarseChecks) : HalfIntegerField := by
  intro k l hk hl
  obtain ⟨L,hc⟩ := h k l hk hl
  exact ⟨_,L.localField bm _ rfl (central _ (measurableSet_Icc.prod measurableSet_Icc) hc)⟩

theorem fine_local (bm : BrunnMinkowski) (h : FineChecks) {k l : ℕ}
    (hk : 16 ≤ k) (hl : 16 ≤ l) :
    LocalField fineProfile (k + 1 / 2) (l + 1 / 2) (FineGrid.density (k + 1 / 2) (l + 1 / 2)) := by
  obtain ⟨L,hs⟩ := h k l hk hl
  exact L.localField bm _ (fine_eq _ hs).symm (FineGrid.central _ _)

theorem fine (bm : BrunnMinkowski) (h : FineChecks) : FineField :=
  fun _ _ hk hl => ⟨_, fine_local bm h hk hl⟩

theorem gain (bm : BrunnMinkowski) (h : FineChecks) {k : ℕ} (hk : 16 ≤ k) :
    (k : ℝ) + 1 / 2 + 1 / (84 * (k + 1 / 2 : ℝ)) < minimumSide (k ^ 2 + k - 5) :=
  minimumSide_half_integer_gain_of_fineGrid hk (fine_local bm h hk hk)

end Patches

end SquarePacking.Finite
