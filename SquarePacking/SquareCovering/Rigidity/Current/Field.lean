module

public import SquarePacking.SquareCovering.Rigidity.Current.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The phase field in the target and across its walls -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {n m : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {d : TransportDirection}

def wall (L : ℝ) (p : Point) :=
  (Icc 0 L).indicator (fun _ => gridPhase (min L (max 0 p.2))) p.1

theorem wall_measurable (L : ℝ) : Measurable (wall L) := by
  have e : Measurable (fun p : Point => gridPhase (min L (max 0 p.2))) :=
    continuous_gridPhase.measurable.comp
      (measurable_const.min (measurable_const.max measurable_snd))
  convert e.indicator (measurable_fst (measurableSet_Icc (a := 0) (b := L))) using 1
  funext p
  by_cases h : p.1 ∈ Icc 0 L
  · rw [wall, indicator_of_mem h, indicator_of_mem (mem_preimage.mpr h :
      p ∈ Prod.fst ⁻¹' Icc 0 L)]
  rw [wall, indicator_of_notMem h, indicator_of_notMem (show p ∉ Prod.fst ⁻¹' Icc 0 L from h)]

theorem wall_bound (L : ℝ) (p : Point) : ‖wall L p‖ ≤ 1 := by
  by_cases e : p.1 ∈ Icc 0 L
  · rw [wall, indicator_of_mem e, norm_gridPhase]
  rw [wall, indicator_of_notMem e, norm_zero]
  exact zero_le_one

theorem physical_rect (d : TransportDirection) (L : ℝ) (p : Point) :
    d.physical p ∈ rect L L ↔ p ∈ rect L L := by
  cases d with
  | vertical => rfl
  | horizontal => exact and_comm

def assigned (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) (p : Point) :=
  ∑ i, (owned t L i).indicator (carrier d m (t i)) p

open scoped Classical in
def field (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) (p : Point) :=
  if p ∈ rect L L then assigned t L m d (d.physical p) else wall L p

theorem on_owner (m : ℕ) (d : TransportDirection) {p : Point} {i : Fin n}
    (hp : d.physical p ∈ owned t L i) :
    field t L m d p = carrier d m (t i) (d.physical p) := by
  have e := (physical_rect d L p).mp (owned_subset t L i hp).1
  rw [field, ite_eq_left e, assigned, Finset.sum_eq_single i, indicator_of_mem hp]
  · exact fun j _ h => indicator_of_notMem
      (fun hj => disjoint_left.mp (owned_disjoint t L h) hj hp) _
  · simp

theorem field_bound (c : Covers t (rect L L)) (m : ℕ) (d : TransportDirection) (p : Point) :
    ‖field t L m d p‖ ≤ 1 := by
  by_cases e : p ∈ rect L L
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (c.union_owned.symm ▸ (physical_rect d L p).mpr e :
      d.physical p ∈ ⋃ i, owned t L i)
    rw [on_owner m d hi]
    exact carrier_le ..
  rw [field, ite_eq_right e]
  exact wall_bound ..

theorem field_measurable (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) :
    Measurable (field t L m d) := by
  have a : Measurable (assigned t L m d) := by
    apply Finset.measurable_sum
    intro i _
    have v : Continuous (value (d.sectionTile (t i)) 1) :=
      (continuous_const.mul (continuous_jump _)).add (continuous_gridPhase.comp continuous_snd)
    have cc : Continuous (carrier d m (t i)) :=
      continuous_const.mul (v.comp d.physical.symm.continuous)
    exact cc.measurable.indicator (measurable_owned ..)
  exact Measurable.ite (measurableSet_Icc.prod measurableSet_Icc)
    (a.comp d.physical.continuous.measurable) (wall_measurable L)

def potential (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) :=
  smooth d m (field t L m d)

theorem potential_regular (c : Covers t (rect L L)) (hm : 0 < (m : ℝ))
    (d : TransportDirection) : ContDiff ℝ 1 (potential t L m d) :=
  smooth_regular d hm (local_of_bound (field_measurable ..) (field_bound c m d))

theorem potential_le (c : Covers t (rect L L)) (hm : 0 < (m : ℝ))
    (d : TransportDirection) (p : Point) : ‖potential t L m d p‖ ≤ 1 :=
  smooth_le d hm (field_bound c m d) p

theorem potential_incoming (hm : 0 < (m : ℝ)) (d : TransportDirection)
    {x : ℝ} (hx : x ∈ Ioo (m : ℝ) (L - m)) :
    potential t L m d (x, -2 * m) = 1 := by
  apply smooth_constant d hm
  intro p hp
  obtain ⟨X, Y⟩ := profile_support d hm hp
  have horiz : p.1 ∈ Icc (0 : ℝ) L := by
    change |p.1 - x| ≤ (m : ℝ) / 2 at X
    constructor <;> linarith only [(abs_le.mp X).1, (abs_le.mp X).2, hx.1, hx.2, hm]
  have neg : p.2 < 0 := by
    change |p.2 - -2 * (m : ℝ)| ≤ (m : ℝ) / 2 at Y
    linarith only [(abs_le.mp Y).2, hm]
  have pos : 0 ≤ L := horiz.1.trans horiz.2
  rw [field, ite_eq_right (fun e => neg.not_ge e.2.1), wall, indicator_of_mem horiz,
    max_eq_left neg.le, min_eq_right pos]
  simp [gridPhase]

theorem potential_edges (hm : 0 < (m : ℝ)) (d : TransportDirection) (y : ℝ) :
    potential t L m d (-m, y) = 0 ∧ potential t L m d (L + m, y) = 0 := by
  have outside (x : ℝ) (hx : x = -m ∨ x = L + m) : potential t L m d (x, y) = 0 := by
    apply smooth_constant d hm
    intro p hp
    have X : |p.1 - x| ≤ (m : ℝ) / 2 := (profile_support d hm hp).1
    have off : p.1 ∉ Icc (0 : ℝ) L := by
      intro e
      rcases hx with rfl | rfl <;> linarith only [(abs_le.mp X).1, (abs_le.mp X).2, e.1, e.2, hm]
    rw [field, ite_eq_right (fun e => off e.1), wall, indicator_of_notMem off]
  exact ⟨outside _ (Or.inl rfl), outside _ (Or.inr rfl)⟩

/-- An interior window sees exactly the owner integral, with the
same kernel as in the Fourier test. -/
theorem potential_interior (hm : 0 < (m : ℝ)) (d : TransportDirection) {z : Point}
    (hz : z ∈ Ioo (m : ℝ) (L - m) ×ˢ Ioo (m : ℝ) (L - m)) :
    potential t L m d z = average t L m d (d.physical z) := by
  let k := kernel m (d.physical z)
  have eq (p : Point) : profile d m (z - p) • field t L m d p =
      assigned t L m d (d.physical p) * (k (d.physical p) : ℂ) := by
    by_cases e : profile d m (z - p) = 0
    · have v := profile_at d m z p
      unfold k
      rw [← v, e, zero_smul, Complex.ofReal_zero, mul_zero]
    obtain ⟨a, b⟩ := profile_support d hm e
    have inside : p ∈ rect L L := by
      constructor
      · constructor <;> linarith only [(abs_le.mp a).1, (abs_le.mp a).2, hz.1.1, hz.1.2, hm]
      · constructor <;> linarith only [(abs_le.mp b).1, (abs_le.mp b).2, hz.2.1, hz.2.2, hm]
    rw [field, ite_eq_left inside, profile_at, Complex.real_smul, mul_comm]
  let F (i : Fin n) (p : Point) := carrier d m (t i) p * (k p : ℂ)
  have ki : Integrable k := kernel_integrable hm _
  have each (i : Fin n) : Integrable ((owned t L i).indicator (F i)) := by
    have v : Continuous (value (d.sectionTile (t i)) 1) :=
      (continuous_const.mul (continuous_jump _)).add (continuous_gridPhase.comp continuous_snd)
    have cc : Continuous (carrier d m (t i)) :=
      continuous_const.mul (v.comp d.physical.symm.continuous)
    have fi : Integrable (F i) := by
      have mc := cc.aestronglyMeasurable (μ := volume)
      apply ki.mono' (mc.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ki.aestronglyMeasurable))
      apply ae_of_all
      intro p
      change ‖carrier d m (t i) p * (k p : ℂ)‖ ≤ k p
      have nn : 0 ≤ k p := kernel_nonneg ..
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg nn]
      exact mul_le_of_le_one_left nn (carrier_le ..)
    exact fi.indicator (measurable_owned ..)
  have split (p : Point) :
      assigned t L m d p * (k p : ℂ) = ∑ i, (owned t L i).indicator (F i) p := by
    rw [assigned, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p ∈ owned t L i <;> simp [F, h]
  unfold potential smooth
  simp_rw [eq]
  rw [(physical_preserves d).integral_comp (physical_emb d)
    (fun p => assigned t L m d p * (k p : ℂ))]
  simp_rw [split]
  rw [integral_finsetSum _ (fun i _ => each i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (measurable_owned ..)

end Current

end Rigidity

end SquarePacking.SquareCovering
