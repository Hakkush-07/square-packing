module

public import SquarePacking.Finite.Directional
public import SquarePacking.Finite.SixDeletions.Views

/-! # Selector rows and reflection of a corner

A row interpolates two projection selectors. For a segment the anchor
moves and the directional shift stays fixed. Equal endpoints give a point
mass. The integer weight pays for the entire interval, including its length.
Coincident copies are merged by adding their weights.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Finite.NineDeletions

open SevenDeletions SevenDeletions.Projection SixDeletions SixDeletions.Layout

structure Row where
  first : Point → ℝ
  last : Point → ℝ
  weight : ℕ

abbrev Rows := Finset Row

def Row.value (r : Row) (t : ℝ) (v : Point) : ℝ :=
  (1 - t) * r.first v + t * r.last v

theorem Row.continuous (r : Row) (v : Point) : Continuous fun t => r.value t v := by
  unfold value
  fun_prop

def Row.charge (r : Row) (q : UnitSquare) : ℝ :=
  r.weight * volume.real (Directional.claim r.value q)

/-- A point mass is a constant row. Both the disk and normal tests
in the verifier give membership in the closed tile. -/
def Row.point (p : Point) (w : ℕ) : Row := ⟨fun v => coord v p, fun v => coord v p, w⟩

theorem Row.point_charge {p : Point} {q : UnitSquare} (w : ℕ) (h : p ∈ q.closedTile) :
    (Row.point p w).charge q = w := by
  have full : Directional.claim (Row.point p w).value q = Icc 0 1 := by
    refine Subset.antisymm inter_subset_left fun t ht => ⟨ht, fun v => ?_⟩
    have eq : (Row.point p w).value t v = coord v p := by simp only [point, value]; ring
    rw [eq]
    exact SevenDeletions.Projection.mem h v
  rw [charge, full]
  simp [point, Real.volume_real_Icc]

def mass (S : Rows) := ∑ r ∈ S, r.weight

def score (S : Rows) (q : UnitSquare) := ∑ r ∈ S, r.charge q

def Covers (S : Rows) (k T : ℕ) : Prop :=
  ∀ q : UnitSquare, q.closedTile ⊆ rect k k → Tilted q → (T : ℝ) ≤ score S q

variable {S D : Rows} {q : UnitSquare} {k T n : ℕ} {b : ℝ}

theorem sum_le (S : Rows) (tile : Fin n → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    ∑ j, score S (tile j) ≤ (mass S : ℝ) := by
  unfold score mass Row.charge
  rw [Finset.sum_comm, Nat.cast_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Directional.sum_le_one r.continuous hd)

theorem exact_side (cover : Covers S k T) (cost : mass S < n * T)
    (hn : n ≤ k ^ 2) : minimumSide n = k :=
  Directional.exact_side cover (sum_le S) cost hn

/-- The two axis projections determine the anchor, even for nonlinear selectors. -/
def anchor (f : Point → ℝ) : Point := (f (1, 0), f (0, 1))

theorem anchor_mem {f : Point → ℝ} (h : Selector.matchesProjections f q)
    (inside : q.closedTile ⊆ rect b b) : anchor f ∈ rect b b := by
  have axis (v) (hv : Axis v) : f v ∈ Icc 0 b := by
    have hq := contained.mp inside v hv
    exact Icc_subset_Icc hq.1 hq.2 (Directional.matches_iff.mp h v)
  exact ⟨axis _ (.inl rfl), axis _ (.inr rfl)⟩

open Classical in
/-- An interval only touching the corner at one endpoint contributes zero length. -/
def corner (S : Rows) (b : ℝ) : Rows :=
  S.filter fun r => ∃ t ∈ Ioo (0 : ℝ) 1, anchor (r.value t) ∈ rect b b

theorem score_corner (S : Rows) (inside : q.closedTile ⊆ rect b b) :
    score (corner S b) q = score S q := by
  classical
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro r hr hout
  have sub : Directional.claim r.value q ⊆ ({0, 1} : Set ℝ) := by
    rintro t ⟨ht, h⟩
    by_cases h₀ : t = 0
    · exact .inl h₀
    by_cases h₁ : t = 1
    · exact .inr h₁
    exact (hout (Finset.mem_filter.mpr ⟨hr, t,
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h₀), lt_of_le_of_ne ht.2 h₁⟩,
      anchor_mem (Directional.matches_iff.mpr h) inside⟩)).elim
  have hzero : volume (Directional.claim r.value q) = 0 :=
    measure_mono_null sub ((finite_singleton (1 : ℝ)).insert 0 |>.measure_zero volume)
  simp [Row.charge, measureReal_def, hzero]

/-- Reflect the selector in either or both middle axes of the target board. -/
def reflect (a : ℝ) (i j : Bool) (f : Point → ℝ) (v : Point) :=
  coord v (view a a i j (0, 0)) + f (view 0 0 i j v)

private theorem reflect_claim {a : ℝ} {i j : Bool} {f : Point → ℝ}
    (h : Selector.matchesProjections f (turn q a a i j)) :
    Selector.matchesProjections (reflect a i j f) q := by
  intro v
  let u := view 0 0 i j v
  have eq (p : Point) : coord v (view a a i j p) =
      coord v (view a a i j (0, 0)) + coord u p := by
    cases i <;> cases j <;> simp [u, coord, view, depth] <;> ring
  obtain ⟨⟨p, hp, hl⟩, r, hr, hu⟩ := h u
  rw [turn_tile] at hp hr
  refine ⟨⟨_, hp, ?_⟩, _, hr, ?_⟩
  · change coord v (view a a i j p) ≤ reflect a i j f v
    rw [eq]
    exact add_le_add_right hl _
  · change reflect a i j f v ≤ coord v (view a a i j r)
    rw [eq]
    exact add_le_add_right hu _

/-- Each copied row has at least the original weight. Reflections can reverse
the two endpoints, including when the board changes size. -/
def Row.Copied (r s : Row) (a : ℝ) (i j : Bool) : Prop :=
  r.weight ≤ s.weight ∧
  ((s.first = reflect a i j r.first ∧ s.last = reflect a i j r.last) ∨
   (s.last = reflect a i j r.first ∧ s.first = reflect a i j r.last))

private theorem Row.charge_le {r s : Row} {a : ℝ} {i j : Bool} (h : r.Copied s a i j)
    (q : UnitSquare) : r.charge (turn q a a i j) ≤ s.charge q := by
  obtain ⟨hw, ends⟩ := h
  obtain ⟨rev, eq⟩ : ∃ rev : Bool, ∀ t, s.value (depth 1 rev t) = reflect a i j (r.value t) := by
    rcases ends with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · refine ⟨false, fun t => ?_⟩
      ext v
      simp only [value, hl, hr, depth, Bool.false_eq_true, ↓reduceIte, reflect]
      ring
    · refine ⟨true, fun t => ?_⟩
      ext v
      simp only [value, hl, hr, depth, ↓reduceIte, reflect]
      ring
  have mp : MeasurePreserving (depth 1 rev) volume volume := by
    cases rev
    · exact MeasurePreserving.id volume
    · exact volume.measurePreserving_sub_left 1
  have sub : Directional.claim r.value (turn q a a i j) ⊆
      depth 1 rev ⁻¹' Directional.claim s.value q := by
    rintro t ⟨ht, hq⟩
    refine ⟨depth_range rev ht, ?_⟩
    rw [mem_ofPred_eq, eq]
    exact Directional.matches_iff.mp (reflect_claim (Directional.matches_iff.mpr hq))
  have e := mp.measure_preimage (Directional.measurable s.continuous q).nullMeasurableSet
  have fin : volume (Directional.claim s.value q) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Icc])
  apply mul_le_mul (Nat.cast_le.mpr hw) _ measureReal_nonneg (Nat.cast_nonneg _)
  exact (measureReal_mono sub (e.trans_ne fin)).trans_eq (congrArg ENNReal.toReal e)

/-- Finite row comparison checked by the driver. The injection prevents two
distinct retained rows from spending the same target mass. -/
def Copies (S D : Rows) (b a : ℝ) (i j : Bool) : Prop :=
  ∃ f : Row → Row, InjOn f ↑(corner S b) ∧
    ∀ r ∈ corner S b, f r ∈ D ∧ r.Copied (f r) a i j

theorem Copies.score_le {a : ℝ} {i j : Bool} (h : Copies S D b a i j)
    (inside : (turn q a a i j).closedTile ⊆ rect b b) :
    score S (turn q a a i j) ≤ score D q := by
  classical
  obtain ⟨f, inj, copied⟩ := h
  rw [← score_corner S inside]
  calc
    _ ≤ ∑ r ∈ corner S b, (f r).charge q :=
      Finset.sum_le_sum fun r hr => Row.charge_le (copied r hr).2 q
    _ = ∑ s ∈ (corner S b).image f, s.charge q := by rw [Finset.sum_image inj]
    _ ≤ score D q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr fun r hr => (copied r hr).1
      · exact fun s _ _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

end SquarePacking.Finite.NineDeletions
