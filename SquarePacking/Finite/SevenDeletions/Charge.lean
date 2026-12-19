module

public import SquarePacking.Finite.StrictCover
public import Mathlib.MeasureTheory.Function.Floor

/-! # Counting line weights and integrated projection selectors

At nonintegral sides each parameter approaches a boundary from one fixed
direction. At the integer sides the packing can first be strictly enlarged,
so a separating projection suffices even for the shifted line families.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace SquarePacking.Finite.SevenDeletions

theorem sum_mass_le {α : Type*} [MeasurableSpace α] {n : ℕ} {A : Fin n → Set α}
    {μ : Measure α} (hf : μ univ ≠ ⊤) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∑ i, μ.real (A i) ≤ μ.real univ := by
  have h (i) : μ (A i) ≠ ⊤ :=
    ((measure_mono (subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  rw [← measureReal_iUnion_fintype hd hm h]
  exact measureReal_mono (subset_univ _) hf

/-- At a coordinate congruent to the far wall, use the limit from above.
Everywhere else use the limit from below. -/
def step (L x : ℝ) (m : ℕ) : ℝ :=
  if Int.fract x = Int.fract L then 1 / (m + 1 : ℝ) else -(1 / (m + 1 : ℝ))

def approach (L : ℝ) (m : ℕ) (x : ℝ) : ℝ := x + step L x m

def owned (L : ℝ) (q : UnitSquare) : Set Point :=
  {p | ∀ᶠ m in atTop, (approach L m p.1, approach L m p.2) ∈ q.openTile}

theorem measurable_owned (L : ℝ) (q : UnitSquare) : MeasurableSet (owned L q) := by
  have hm (m : ℕ) : Measurable (approach L m) :=
    measurable_id.add (Measurable.ite (measurableSet_eq_fun measurable_id.fract measurable_const)
      measurable_const measurable_const)
  have he : owned L q = ⋃ b : ℕ, ⋂ m ≥ b,
      {p : Point | (approach L m p.1, approach L m p.2) ∈ q.openTile} := by
    ext p
    simp [owned, eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => q.isOpen_openTile.measurableSet.preimage
      (((hm m).comp measurable_fst).prodMk ((hm m).comp measurable_snd))

/-- Ownership is exclusive even if the original tiles share an edge. -/
theorem owned_sum_le {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L)
    {μ : Measure Point} (hf : μ univ ≠ ⊤) :
    ∑ i, μ.real (owned L (P.tile i)) ≤ μ.real univ := by
  apply sum_mass_le hf (fun i => measurable_owned L (P.tile i))
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨m, hu, hv⟩ := (Filter.Eventually.and hi hj).exists
  exact disjoint_left.mp (P.disjoint hij) hu hv

/-- A tag distinguishes parameter lines, transposes and ordinary area components.
An ordinary point p prescribes the value p · v in every direction v. -/
abbrev Parameter := ℕ × Point

structure Field where
  μ : Measure Parameter
  finite : μ univ ≠ ⊤
  value : Parameter → Point → ℝ
  measurable : ∀ q, MeasurableSet {z | Selector.matchesProjections (value z) q}

def Field.claim (F : Field) (q : UnitSquare) : Set Parameter :=
  {z | Selector.matchesProjections (F.value z) q}

theorem Field.disjoint (F : Field) {q r : UnitSquare} (h : Disjoint q.closedTile r.closedTile) :
    Disjoint (F.claim q) (F.claim r) :=
  disjoint_left.mpr fun _ hq hr => Selector.intersects_of_projections hq hr h

theorem Field.sum_le (F : Field) {n : ℕ} {tile : Fin n → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    ∑ i, F.μ.real (F.claim (tile i)) ≤ F.μ.real univ :=
  sum_mass_le F.finite (fun i => F.measurable (tile i)) (fun _ _ h => F.disjoint (hd h))

end SquarePacking.Finite.SevenDeletions
