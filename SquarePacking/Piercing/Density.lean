module

public import SquarePacking.Piercing.Density.Average
public import SquarePacking.Piercing.Density.Limits
public import SquarePacking.Piercing.Density.Repeat

/-! # Periodic characterization of the piercing density

Translating a periodic cover gives a lower bound on its density from every
finite box. Conversely, repeating optimal finite sets gives periodic covers
whose densities converge to the finite-box supremum.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open HypercubePacking MeasureTheory Filter Topology

/-- A finite motif repeated over a countable group of periods with a fundamental
domain of positive finite volume. Repeated representatives can only add cost. -/
structure PeriodicCover (d : ℕ) where
  periods : AddSubgroup (HypercubePacking.Point d)
  countable : Countable periods
  cell : Set (HypercubePacking.Point d)
  fundamental : IsAddFundamentalDomain periods cell volume
  positive : 0 < volume cell
  finite : volume cell < ⊤
  marks : Finset (HypercubePacking.Point d)
  hit : ∀ q : UnitCube d, ∃ p ∈ marks, ∃ v : periods,
    p + (v : HypercubePacking.Point d) ∈ q.closedTile

variable {d : ℕ}

/-- Number of representatives per unit volume of a period cell. -/
def PeriodicCover.cost (P : PeriodicCover d) : ℝ := P.marks.card / (volume P.cell).toReal

/-- An axis-aligned grid period with one half-open cell containing all the marks. -/
def PeriodicCover.GridCell (P : PeriodicCover d) (r : ℝ) : Prop :=
  P.periods = (gridPeriods d r).range ∧ P.cell = cellBox d r ∧ ∀ p ∈ P.marks, p ∈ P.cell

theorem density_le_periodic (P : PeriodicCover d) : density d ≤ P.cost := by
  let := P.countable
  exact density_le_of_forall d fun _ h =>
    closedNumber_le_periodic P.periods P.cell P.fundamental P.positive P.finite P.marks P.hit h

theorem periodic_of_box (d : ℕ) {a : ℝ} (ha : Real.sqrt d < a) :
    ∃ P : PeriodicCover d, P.cost = (closedNumber d a : ℝ) / (a - Real.sqrt d) ^ d := by
  obtain ⟨H, hc, F, S, hf, hp, ht, hit, hs, hv⟩ := repeat_closedNumber d ha
  refine ⟨⟨H, hc, F, hf, hp, ht, S, hit⟩, ?_⟩
  simp only [PeriodicCover.cost, hs, hv]

/-- Move every mark into the half-open cell. Taking the image of the
finite set identifies coincident representatives and can only reduce cost. -/
theorem grid_of_box (d : ℕ) {a : ℝ} (ha : Real.sqrt d < a) :
    ∃ P : PeriodicCover d, P.GridCell (a - Real.sqrt d) ∧
      P.cost ≤ (closedNumber d a : ℝ) / (a - Real.sqrt d) ^ d := by
  classical
  let r := a - Real.sqrt d
  have hr : 0 < r := sub_pos.mpr ha
  obtain ⟨S, hc, hf, hp, ht, hit, hs, hv⟩ := repeat_grid d ha
  let z (p : HypercubePacking.Point d) (i : Fin d) := ⌊p i / r⌋
  let shift (p : HypercubePacking.Point d) : (gridPeriods d r).range :=
    ⟨gridPeriods d r (z p), z p, rfl⟩
  let rep (p : HypercubePacking.Point d) := p - (shift p).val
  have cover (q : UnitCube d) :
      ∃ p ∈ S.image rep, ∃ v : (gridPeriods d r).range, p + v.val ∈ q.closedTile := by
    obtain ⟨p, h, v, hq⟩ := hit q
    refine ⟨rep p, Finset.mem_image_of_mem rep h, shift p + v, ?_⟩
    unfold rep
    rw [AddSubgroup.coe_add, ← add_assoc, sub_add_cancel]
    exact hq
  refine ⟨⟨_, hc, _, hf, hp, ht, S.image rep, cover⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
  · intro p h
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
    exact (cellBox_iff hr q (z q)).mpr rfl
  · change ((S.image rep).card : ℝ) / (volume (cellBox d r)).toReal ≤ _
    rw [hv]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_image_le.trans_eq hs))
      (pow_nonneg hr.le d)

private theorem repeated_limit (d : ℕ) :
    Tendsto (fun a : ℝ => (closedNumber d a : ℝ) / (a - Real.sqrt d) ^ d)
      atTop (𝓝 (density d)) := by
  have lim : Tendsto (fun a : ℝ => (1 - Real.sqrt d / a) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.const_div_atTop (Real.sqrt d))).pow d
  have h := (tendsto_closed_density d).div lim one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [Pi.div_apply,
    show 1 - Real.sqrt d / a = (a - Real.sqrt d) / a by rw [sub_div, div_self ha.ne'],
    div_pow, div_div_div_cancel_right₀ (pow_ne_zero d ha.ne')]

/-- To bound the density from below it suffices to treat normalized grid
periods above any prescribed threshold. -/
theorem le_density_of_grid {b : ℝ} (R : ℝ)
    (h : ∀ (P : PeriodicCover d) (r : ℝ), R < r → P.GridCell r → b ≤ P.cost) :
    b ≤ density d := by
  apply ge_of_tendsto (repeated_limit d)
  filter_upwards [eventually_gt_atTop (Real.sqrt d),
    eventually_gt_atTop (R + Real.sqrt d)] with a ha hr
  obtain ⟨P, hP, hc⟩ := grid_of_box d ha
  exact (h P _ (lt_sub_iff_add_lt.mpr hr) hP).trans hc

/-- Finite-box density equals the infimum over periodic covers of all of space. -/
theorem density_eq_inf_periodic (d : ℕ) : density d = ⨅ P : PeriodicCover d, P.cost := by
  obtain ⟨P, _⟩ := periodic_of_box d (lt_add_one (Real.sqrt d))
  let : Nonempty (PeriodicCover d) := ⟨P⟩
  refine le_antisymm (le_ciInf density_le_periodic) ?_
  apply ge_of_tendsto (repeated_limit d)
  filter_upwards [eventually_gt_atTop (Real.sqrt d)] with a ha
  obtain ⟨Q, hQ⟩ := periodic_of_box d ha
  have hb : BddBelow (Set.range (PeriodicCover.cost (d := d))) := by
    refine ⟨density d, ?_⟩
    rintro _ ⟨R, rfl⟩
    exact density_le_periodic R
  exact (ciInf_le hb Q).trans_eq hQ

end SquarePacking.Piercing
