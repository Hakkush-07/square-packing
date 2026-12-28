module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridTrim
import Mathlib.Tactic.Linarith

/-! # Every point of a trimmed window stays in its original open span -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh


open scoped Interval

/-- Trim at the walls and cut before inspecting either high interval.
The same margins work for windows returning from high occupancy. -/
def paddedStarts (pad w : ℝ) (i j : ℕ) :=
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let strip := fun t => edge G (velocity a x) pad (c i) (c j) t
  ({z ∈ Icc 0 L | G.position z (c i) ∈ Icc 0 L ∧ crossingLabel G F (c i) z ∈ Msh.labels} ∩
    {z ∈ spanInterval L y side | z + w ∈ spanInterval L y side ∩ Icc 0 L}) ∩
    Ioo (strip 0) (L - strip L - w) ∩ (Iio (y - strip y - w) ∪ Ioi (y + strip y))

theorem padded_measurable (pair : TransversePair (f true).flow (f false).flow)
    (pad w : ℝ) (i j : ℕ) : MeasurableSet (Msh.paddedStarts pad w i j) := by
  have m : MeasurableSet (spanInterval L y side) := measurableSet_uIcc
  have pos := ((f false).flow.continuous_trajectory (Msh.labelsAt i)).measurable
  have cross := (pair.crossing_continuous (Msh.labelsAt i)).measurable
  exact (((measurableSet_Icc.inter ((pos measurableSet_Icc).inter (cross Msh.fixed.1))).inter
    (m.inter ((measurable_id'.add measurable_const) (m.inter measurableSet_Icc)))).inter
    measurableSet_Ioo).inter (measurableSet_Iio.union measurableSet_Ioi)

theorem trimmed_padded {pad w : ℝ} {i j : ℕ} :
    Msh.trimmed pad w i j ⊆ Msh.paddedStarts pad w i j :=
  fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩

/-- Only the two walls and the cut matter for this path test.
It also applies to starts outside the fixed set of labels. -/
theorem interior_path {β w pad z t : ℝ} {i j : ℕ}
    (hy : y ∈ Icc 0 L) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (na : 0 ≤ velocity a x) (small : velocity a x ≤ 1 / 4)
    (tilt : 4 * |β| ≤ velocity a x) (np : 0 ≤ pad)
    (first : z ∈ spanInterval L y side) (last : z + w ∈ spanInterval L y side)
    (outer : let e := edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt j)
             z ∈ Ioo (e 0) (L - e L - w))
    (mid : let d := edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt j) y
           z < y - d - w ∨ y + d < z)
    (dt : t ∈ Icc 0 w) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let r := crossingLabel G F (c i) (z + t)
    ∀ u ∈ uIcc (leafTime F G (c i) r) (leafTime F G (c j) r),
      F.sectionPath r u ∈ rect L L ∧ F.position u r ∈ insideSpan L y side := by
  intro F G c label u hu
  have hp := (shape.1.trans_le shape.2.1).trans_le shape.single.1
  have pair : TransversePair F G := matched_transverse f hl hp hs false
  have slow (z) : |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ velocity a x := by
    simpa only [TransportDirection.sectionVelocity,abs_neg] using
      (shape.slow hl hs δ (.inl rfl) z).trans tilt
  let strip := fun q => edge G (velocity a x) pad (c i) (c j) q
  have init : leafX F G (c i) label = z + t := pair.leaf_inverse _ _
  have width (q) : 0 ≤ strip q := by unfold strip CoverGrid.edge height; positivity
  have span (v : ℝ) (hv : v ∈ uIcc (leafTime F G (c i) label) (leafTime F G (c j) label)) :
      F.position v label ∈ Icc 0 L ∧ F.position v label ∈ insideSpan L y side := by
    have stay (q) (out : strip q < |z + t - q|) :
        |F.position v label - (z + t)| < |z + t - q| := by
      rw [← init] at out ⊢
      exact CoverGrid.no_crossing pair na small slow np out v hv
    have left (q) (lo : q + strip q < z + t) : q < F.position v label := by
      have far := stay q (lt_of_lt_of_le (by linarith : strip q < z + t - q) (le_abs_self _))
      rw [abs_of_pos (by linarith [width q] : 0 < z + t - q)] at far
      linarith [(abs_lt.mp far).1]
    have right (q) (hi : z + t < q - strip q) : F.position v label < q := by
      have far := stay q (lt_of_lt_of_le (by linarith : strip q < -(z + t - q)) (neg_le_abs _))
      rw [abs_of_neg (by linarith [width q] : z + t - q < 0)] at far
      linarith [(abs_lt.mp far).2]
    have low : strip 0 < z := outer.1
    have high : z < L - strip L - w := outer.2
    have x0 := left 0 (by linarith [dt.1])
    have x1 := right L (by linarith [dt.2])
    refine ⟨⟨x0.le,x1.le⟩,?_⟩
    have choice : z < y - strip y - w ∨ y + strip y < z := mid
    cases side
    · rw [spanInterval,uIcc_of_ge (remote_order hy).1] at last
      have away := choice.resolve_right (by linarith [width y,last.2,dt.1,dt.2])
      exact ⟨x0,right y (by linarith [dt.2])⟩
    rw [spanInterval,uIcc_of_le (remote_order hy).2] at first
    have away := choice.resolve_left (by linarith [width y,first.1,dt.1,dt.2])
    exact ⟨left y (by linarith [dt.1]),x1⟩
  have first_pos := (span _ left_mem_uIcc).1
  have last_pos := (span _ right_mem_uIcc).1
  rw [pair.along] at first_pos last_pos
  have first_t : leafTime F G (c i) label ∈ Icc 0 L := (Msh.retained i).2.1 _ first_pos
  have last_t : leafTime F G (c j) label ∈ Icc 0 L := (Msh.retained j).2.1 _ last_pos
  exact ⟨⟨(span u hu).1,uIcc_subset_Icc first_t last_t hu⟩,(span u hu).2⟩

theorem padded_path {β w pad z t : ℝ} {i j : ℕ}
    (hy : y ∈ Icc 0 L) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (na : 0 ≤ velocity a x) (small : velocity a x ≤ 1 / 4)
    (tilt : 4 * |β| ≤ velocity a x) (np : 0 ≤ pad)
    (mem : z ∈ Msh.paddedStarts pad w i j) (dt : t ∈ Icc 0 w) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let r := crossingLabel G F (c i) (z + t)
    ∀ u ∈ uIcc (leafTime F G (c i) r) (leafTime F G (c j) r),
      F.sectionPath r u ∈ rect L L ∧ F.position u r ∈ insideSpan L y side :=
  Msh.interior_path hy hl hs shape na small tilt np mem.1.1.2.1 mem.1.1.2.2.1
    mem.1.2 mem.2 dt

theorem trimmed_path {β w pad z t : ℝ} {i j : ℕ}
    (hy : y ∈ Icc 0 L) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (na : 0 ≤ velocity a x) (small : velocity a x ≤ 1 / 4)
    (tilt : 4 * |β| ≤ velocity a x) (np : 0 ≤ pad)
    (mem : z ∈ Msh.trimmed pad w i j) (dt : t ∈ Icc 0 w) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let r := crossingLabel G F (c i) (z + t)
    ∀ u ∈ uIcc (leafTime F G (c i) r) (leafTime F G (c j) r),
      F.sectionPath r u ∈ rect L L ∧ F.position u r ∈ insideSpan L y side :=
  Msh.padded_path hy hl hs shape na small tilt np (Msh.trimmed_padded mem) dt

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
