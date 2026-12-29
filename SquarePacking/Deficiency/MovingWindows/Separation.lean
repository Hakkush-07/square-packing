module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Parallel
public import SquarePacking.WastedSpace.SharpWaste.TubeJacobian
public import SquarePacking.WastedSpace.SharpWaste.PackingFlow
public import SquarePacking.Transport.FlowTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separation of parallel moving windows

The windows need not be based at the same section. An inverse flow
label stays constant along every trajectory of the same field. Thus
one comparison of walls suffices for the entire time interval. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
  {α β : Type*} {Q : α → Tube tile δ} {S : β → Tube tile δ}

theorem constant_label {v : Point → ℝ} {t₀ : ℝ} (F : TransverseFlow v t₀)
    (hv : ContDiff ℝ 1 v) {y : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (v (y t, t)) t) (t u : ℝ) :
    F.label (y t, t) = F.label (y u, u) := by
  have zero (s : ℝ) : HasDerivAt (fun r => F.label (y r, r)) 0 s := by
    let z := fun r => (y r, r)
    have dz : HasDerivAt z (v (z s), 1) s := (hy s).prodMk (hasDerivAt_id' s)
    have d := (F.hasFDerivAt_label hv (z s)).comp_hasDerivAt s dz
    simpa [Function.comp_def, inverseLabelDifferential, z] using d
  exact is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t u

variable (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
  (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)

include hd hp hs

theorem wall_order {A B : Tube tile δ} (axis : A.d = B.d) {x y t : ℝ}
    (start : A.F.position t x ≤ B.F.position t y) (u : ℝ) :
    A.F.position u x ≤ B.F.position u y := by
  obtain ⟨_, _, flow⟩ := packing_flow
  have hv := (flow tile hd hp hs A.d).1
  have vel (s : ℝ) : HasDerivAt (fun r => B.F.position r y)
      (A.d.sectionVelocity (capVelocity tile δ) (B.F.position s y, s)) s := by
    rw [axis]
    exact B.F.velocity s y
  have h : x ≤ A.F.label (B.F.position t y, t) :=
    (A.F.strictMono_position t).le_iff_le.mp
      (start.trans_eq (A.F.position_label (B.F.position t y, t)).symm)
  rw [constant_label A.F hv vel t u] at h
  exact ((A.F.strictMono_position u).monotone h).trans_eq (A.F.position_label (B.F.position u y, u))

private theorem overlap {A B : Tube tile δ} (axis : A.d = B.d) {p : Point}
    (ha : p ∈ A.region) (hb : p ∈ B.region) (t : ℝ) :
    A.F.position t A.a < B.F.position t B.b := by
  by_contra! h
  exact (not_lt.mpr (wall_order hd hp hs axis.symm h p.2)) (ha.2.2.1.trans hb.2.2.2)

/-- For the long windows it suffices to check their open intervals
on a single section such as the incoming grid. -/
theorem parallel_at (t : ℝ) (dis : ∀ i j, (Q i).d = (Q j).d →
    (Q i).F.position t (Q i).a < (Q j).F.position t (Q j).b →
    (Q j).F.position t (Q j).a < (Q i).F.position t (Q i).b → i = j) : Parallel Q := by
  intro i j d p hi hj
  exact dis i j d (overlap hd hp hs d hi hj t) (overlap hd hp hs d.symm hj hi t)

omit hd hp hs in
private theorem grid_index {u v c h : ℝ} {m n : ℤ} (ph : 0 < h)
    (hu : u = c + m * h) (hv : v = c + n * h)
    (uv : u < v + h) (vu : v < u + h) : m = n := by
  rcases lt_trichotomy m n with lt | eq | gt
  · have le : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt lt
    linarith only [hu, hv, vu, mul_le_mul_of_nonneg_right le ph.le]
  · exact eq
  have le : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt gt
  linarith only [hu, hv, uv, mul_le_mul_of_nonneg_right le ph.le]

/-- Any subset of the short grid is allowed. The offsets in the two
directions need not agree, and touching walls have no interior in common. -/
theorem lattice_parallel {U h : ℝ} (pu : 0 < U) (ph : 0 < h)
    (X Y : TransportDirection → ℝ) (m n : β → ℤ)
    (once : ∀ i j, (S i).d = (S j).d → m i = m j → n i = n j → i = j)
    (time : ∀ i, (S i).l = Y (S i).d + n i * h)
    (stop : ∀ i, (S i).r = (S i).l + h)
    (start : ∀ i, (S i).F.position (S i).l (S i).a = X (S i).d + m i * U)
    (width : ∀ i, (S i).width (S i).l = U) : Parallel S := by
  intro i j axis p hi hj
  have eq : n i = n j := by
    apply grid_index (v := (S j).l) ph (time i) (by rw [axis]; exact time j)
    · exact (hi.1.trans hj.2.1).trans_eq (stop j)
    exact (hj.1.trans hi.2.1).trans_eq (stop i)
  have same : (S i).l = (S j).l := by rw [time i, time j, axis, eq]
  apply once i j axis _ eq
  have wi := width i
  have wj := width j
  unfold Tube.width at wi wj
  apply grid_index (v := (S j).F.position (S j).l (S j).a) pu (start i)
    (by rw [axis]; exact start j)
  · have lt := overlap hd hp hs axis hi hj (S j).l
    rw [same]
    linarith only [lt, wj]
  have lt := overlap hd hp hs axis.symm hj hi (S i).l
  rw [← same]
  linarith only [lt, wi]

/-- The distortion budget of the original interval controls both the
clearance for short steps and the space left for the long weight. -/
theorem inset (A : Tube tile δ) {x U t B : ℝ} (hu : 0 ≤ U) (gap : 2 * U ≤ A.a - x)
    (order : A.a ≤ A.b) (anchor : A.anchor ∈ Icc A.l A.r) (ht : t ∈ Icc A.l A.r)
    (cost : windowCost A.F x A.b A.l A.r (A.d.sectionVelocity (capVelocity tile δ)) ≤ B)
    (small : B ≤ U) :
    A.F.position t x + U ≤ A.F.position t A.a ∧ A.b - A.a - 2 * B ≤ A.width t := by
  obtain ⟨_, _, flow⟩ := packing_flow
  have hv := (flow tile hd hp hs A.d).1
  have inside : A.a ∈ Icc x A.b := ⟨by linarith, order⟩
  have wide := inside.1.trans inside.2
  have d := (tube_le_window A.F hv wide anchor ht).trans cost
  have left := abs_le.mp ((position_variation A.F hv t inside).trans d)
  have right := abs_le.mp ((window_width A.F hv wide anchor ht).trans cost)
  unfold Tube.width
  exact ⟨by linarith [left.1], by linarith [left.2, right.1]⟩

/-- Exclude short left anchors in the original retained interval.
Only the left edge of the long working window needs to move inward. -/
theorem separated (long : Parallel Q) (short : Parallel S)
    (x : α → ℝ) (U : ℝ) (width : ∀ j, (S j).width (S j).l ≤ U)
    (clearance : ∀ i j, (Q i).d = (S j).d →
      (Q i).F.position (S j).l (x i) + U ≤ (Q i).F.position (S j).l (Q i).a)
    (outside : ∀ i j, (Q i).d = (S j).d →
      (S j).F.position (S j).l (S j).a ∉
        Ioo ((Q i).F.position (S j).l (x i)) ((Q i).F.position (S j).l (Q i).b)) :
    Parallel (Sum.elim Q S) := by
  have clear (i j) (axis : (Q i).d = (S j).d) (p) (hi : p ∈ (Q i).region)
      (hj : p ∈ (S j).region) : False := by
    apply outside i j axis
    refine ⟨?_, overlap hd hp hs axis.symm hj hi _⟩
    have w := width j
    unfold Tube.width at w
    linarith only [w, clearance i j axis, overlap hd hp hs axis hi hj (S j).l]
  rintro (i | i) (j | j) d p hi hj
  · exact congrArg Sum.inl (long i j d p hi hj)
  · exact (clear i j d p hi hj).elim
  · exact (clear j i d.symm p hj hi).elim
  exact congrArg Sum.inr (short i j d p hi hj)

end SquarePacking.Deficiency.MovingWindows
