module

public import SquarePacking.CubePacking.Sixteen.Position

/-! # An incident shifted mark without a light-count restriction -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open TwentyTwo Nineteen Finset
set_option linter.concreteInstances false

private theorem far {R : Mat} {x y z : ℝ} (o : Ordered R x y z)
    (hm : ¬Inside R (x - 1 / 2) y z)
    (he : ¬Inside R (x - 1 / 2) (y - 1 / 2) z) :
    37 / 100 ≤ y ∧ 3 / 10 ≤ z ∧ Inside R (x - 3 / 5) (y - 3 / 5) (z - 1 / 2) := by
  have hx : 1 / 2 ≤ x := by
    by_contra! h
    obtain ⟨hy, _⟩ := o.inner_bounds h.le hm
    apply he
    apply inside_ball o.frame
    have h₁ := mul_nonneg (sub_nonneg.mpr o.yx) (show 0 ≤ 1 - x - y by linarith [o.yx])
    have h₂ := mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr (o.yx.trans h.le))
    nlinarith only [h₁, h₂, pow_le_pow_left₀ o.pos o.zy 2, o.yx, h]
  have hu : |x - 1 / 2| ≤ margin R 0 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith [o.wallX]
  have ux := offset_six o.frame hx o.wallX
  rcases le_total (1 / 2) y with hy | hy
  · have hv : |y - 1 / 2| ≤ margin R 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hy)]
      linarith [o.wallY]
    have hz : 3 / 10 ≤ z := by
      by_contra! h
      exact he (boxZ o.frame hu hv (by rw [abs_of_nonneg o.pos]; exact h.le))
    refine ⟨by linarith, hz, ?_⟩
    have uy := offset_six o.frame hy o.wallY
    rcases le_total z (1 / 2) with h | h
    · exact boxZ o.frame ux uy (by rw [abs_le]; constructor <;> linarith)
    exact inside_inner o.frame ux uy (by
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [o.wallZ])
  have hball := o.miss_disk hx hm
  have disk : (393 / 1000 : ℝ) ^ 2 < (y - 1 / 2) ^ 2 + z ^ 2 :=
    lt_of_not_ge fun hn => he (inside_disk_393 o.frame hu hn)
  have hzy := pow_le_pow_left₀ o.pos o.zy 2
  have high : 37 / 100 ≤ y := by
    by_contra! hn
    have h : 1 / 4 ≤ y := by
      by_contra! h
      nlinarith only [hball, hzy, pow_le_pow_left₀ (o.pos.trans o.zy) h.le 2]
    nlinarith only [disk, hzy, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hn.le), hn]
  have hz : 3 / 10 ≤ z := by
    by_contra! hn
    nlinarith only [disk, sq_within (x := y - 1 / 2) (r := 13 / 100)
      (by linarith) (by linarith), pow_le_pow_left₀ o.pos hn.le 2]
  exact ⟨high, hz, inside_disk_393 o.frame ux (by
    linarith only [sq_within (x := y - 3 / 5) (r := 23 / 100) (by linarith) (by linarith),
      sq_within (x := z - 1 / 2) (r := 1 / 5) (by linarith) (by linarith [o.zy])])⟩

theorem radial_radius {q : UnitCube} {p : Point3} (hit : p ∈ q.closedTile) (v : Vertex) :
    ∑ i, (radial v q.center i - radial v p i)^2 ≤ 3 / 4 := by
  have hh := congrArg (· ^ 2) (q.orientation.symm.norm_map (WithLp.toLp 2 (p - q.center)))
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hh
  change ∑ j, (q.coord p j)^2 = ∑ j, (p j - q.center j)^2 at hh
  have eq (i) : (radial v q.center i - radial v p i)^2 = (p i - q.center i)^2 := by
    unfold radial sign
    split <;> ring
  simp_rw [eq]
  rw [← hh]
  calc
    _ ≤ ∑ _ : Direction, (1 / 2 : ℝ)^2 := sum_le_sum fun i _ =>
      sq_le_sq.mpr (by simpa using (UnitCube.mem_closedTile.mp hit i))
    _ = _ := by norm_num [Fin.sum_univ_three]

private theorem incident_at {q : UnitCube} (C : Chart q)
    (hy : 37 / 100 ≤ C.y) (hz : 3 / 10 ≤ C.z) {e} (he : edgePoint e ∈ q.closedTile) :
    edge C.v (along e) = e := by
  by_contra ne
  obtain ⟨j, hj, diff⟩ := (show ∀ v e, edge v (along e) ≠ e → ∃ j, j ≠ along e ∧
    v.val.testBit j.val ≠ (base e).val.testBit j.val by decide +kernel) _ _ ne
  have bad : radial C.v (edgePoint e) j = -(1/2) := by
    simp only [edgePoint, radial, hj, ↓reduceIte, sign]
    cases a : C.v.val.testBit j.val <;> cases b : (base e).val.testBit j.val <;>
      simp_all only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] <;> norm_num
  have zero : radial C.v (edgePoint e) (along e) = 0 := by simp [radial, edgePoint]
  have two := (sum_le_sum_of_subset_of_nonneg
    (subset_univ ({j, along e} : Finset Direction)) (fun i _ _ => sq_nonneg _)).trans
      (radial_radius he C.v)
  rw [sum_insert (by simpa using hj), sum_singleton, bad, zero, sub_zero] at two
  have bound (k : Direction) (h : k ≠ C.p 2) : 37 / 100 ≤ radial C.v q.center k := by
    obtain ⟨a, rfl⟩ := C.p.surjective k
    have ha : a ≤ 1 := by
      have : a ≠ 2 := fun eq => h (by rw [eq])
      fin_cases a <;> first | decide | exact (this rfl).elim
    exact hy.trans (C.sorted ha)
  by_cases eq : j = C.p 2
  · have h := bound (along e) (by rw [← eq]; exact hj.symm)
    have hz' : 3 / 10 ≤ radial C.v q.center j := eq.symm ▸ hz
    nlinarith [sq_nonneg (radial C.v q.center j - 3 / 10),
      sq_nonneg (radial C.v q.center (along e) - 37 / 100)]
  have h := bound j eq
  nlinarith [sq_nonneg (radial C.v q.center (along e)),
    sq_nonneg (radial C.v q.center j - 37 / 100)]

/-- Retain the ordered chart for applying the motion and rectangle tests.
For a whole corner triple any of its owned incident edges suffices. -/
def Leading (q : UnitCube) (v : Vertex) (i : Direction) : Prop :=
  tripleAt q v ∨ ∃ C : Chart q, i = C.p 2 ∧ (v = C.v ∨ v = other C.v i)

/-- Even a tile with additional shifted marks can be assigned an edge.
If the leading midpoint is missed, all owned midpoints are incident at
the corner of the compulsory triple. -/
theorem natural_edge [Orientation.Cover] (q : UnitCube) (hq : q.closedTile ⊆ container 3)
    (active : mids q ≠ ∅) (nf : ∀ f, ¬Seventeen.onFace q f) :
    ∃ v i, shifted v i ∈ q.closedTile ∧ edgePoint (edge v i) ∈ q.closedTile ∧ Leading q v i := by
  obtain ⟨C⟩ := Chart.exists_chart q
  have o := C.ordered hq
  have hm : ¬Inside C.matrix (C.x - 1 / 2) C.y C.z := fun h => nf _ (C.on_face h)
  by_cases main : Inside C.matrix (C.x - 1 / 2) (C.y - 1 / 2) C.z
  · obtain ⟨v, hv, hit⟩ := C.on_shift (o.light_hit.resolve_left hm)
    refine ⟨v, C.p 2, hit, ?_, .inr ⟨C, rfl, hv⟩⟩
    rcases hv with rfl | rfl
    · apply C.mem; simpa using main
    · rw [edge_other]; apply C.mem; simpa using main
  have otherHits := (o.edge_or_shifts hm).resolve_left main
  obtain ⟨hy, hz, hh⟩ := far o hm main
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr active
  have hit := mem_mids.mp he
  suffices full : tripleAt q C.v from
    ⟨C.v, along e, full _, by rwa [incident_at C hy hz hit], .inl full⟩
  intro j
  obtain ⟨k, hk⟩ := C.p.surjective j
  rw [← hk]
  apply C.mem
  fin_cases k
  · simpa using otherHits.1
  · simpa using otherHits.2
  · simpa using hh


end SquarePacking.CubePacking.Sixteen
