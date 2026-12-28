module

public import SquarePacking.WastedSpace.Transition.ZeroReserve
public import SquarePacking.WastedSpace.Transition.Trim
import Mathlib.Tactic.Linarith

/-! # Angular averages near the protected slit holes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste Charging Gap

variable {k n : ℕ} {r R δ μ : ℝ} {P : Packing (Fin n) (k + r) (k + r)}
    {p : Point} {Q : Tube P.pinwheelCompletion δ}

theorem clear_angle (hl : 0 ≤ (k : ℝ) + r) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (nm : 0 ≤ μ) (safe : clear P μ R p) (d : TransportDirection) {z : Point}
    (near : dist (d.physical z) p + 1 ≤ R) :
    |sectionAngle P.pinwheelCompletion δ d z| ≤ μ := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  rw [sectionAngle_eq,← Real.norm_eq_abs]
  have eq : (∫ y, angleKernel y * μ) = μ := by rw [integral_mul_const,kernel_mass,one_mul]
  apply le_trans _ eq.le
  apply norm_integral_le_of_norm_le (kernel_int.mul_const μ)
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (angleKernel_nonneg y)]
  by_cases nz : angleKernel y = 0
  · simp [nz]
  apply mul_le_mul_of_nonneg_left _ (angleKernel_nonneg _)
  have h : d.physical z - y ∈ box p R := by
    have w : ‖y‖ ≤ 1 := by
      have a := kernel_small nz .vertical
      change |y.1| ≤ 1 / 200 ∧ |y.2| ≤ 1 / 200 at a
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (by linarith [a.1]) (by linarith [a.2])
    have e : dist (d.physical z - y) p ≤ R := by
      apply (dist_triangle _ (d.physical z) _).trans
      rw [dist_eq_norm_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
      linarith
    rwa [dist_eq_norm_sub,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
      Prod.fst_sub,Prod.snd_sub,← mem_box_iff] at e
  rw [rawAngle,abs_mul,abs_neg,show |d.sign| = 1 by
    cases d <;> norm_num [TransportDirection.sign],one_mul]
  by_cases mem : ∃ i, d.physical z - y ∈ (P.pinwheelCompletion i).openTile
  · obtain ⟨i,hi⟩ := mem
    rw [tileField_of_mem _ hd _ hi,Function.comp_apply]
    have tilt := safe i ⟨_,h,(P.pinwheelCompletion i).openTile_subset_closedTile hi⟩
    rcases le_total δ μ with le | le
    · exact (abs_signedCap_le hp.le _).trans le
    rw [signedCap_eq hs (tilt.le.trans le),UnitSquare.abs_signedAngle]
    exact tilt.le
  rw [tileField_of_outside _ _ (not_exists.mp mem),abs_zero]
  exact nm

/-- The box includes the full support, the kernel and the neighboring
slab endpoints. The mean need only be controlled on this short interval. -/
theorem clear_mean {t D : ℝ} (hl : 0 ≤ (k : ℝ) + r) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (slow : 2 * δ ≤ 1) (nm : 0 ≤ μ) (safe : clear P μ R p)
    (basic : Q.Basic) (width : Q.D ≤ D) (room : 2 * D + 10 ≤ R)
    (near : dist (Q.d.physical (Q.F.position t Q.a + 1, t)) p ≤ D + 4)
    {s : ℝ} (time : |s - t| ≤ 1) :
    |Q.mean s| ≤ μ := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have speed (q) : ‖Q.d.sectionVelocity (capVelocity P.pinwheelCompletion δ) q‖ ≤ 1 :=
    (Q.speed hd hp hs q).trans slow
  have mv := (Q.F.lipschitz_trajectory (L := 1) (by simpa using speed) Q.a).dist_le_mul s t
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at mv
  let f := fun x : ℝ => sectionAngle P.pinwheelCompletion δ Q.d (Q.F.position s Q.a + x,s)
  have cf : Continuous f := (sectionAngle_smooth hd hp Q.d).continuous.comp
    ((continuous_const.add continuous_id').prodMk continuous_const)
  rw [← sub_zero (Q.mean s)]
  apply basic.weight.toSectionWeight.error cf
  intro x hx
  rw [sub_zero]
  apply clear_angle hl hp hs nm safe
  have move : dist (Q.d.physical (Q.F.position s Q.a + x,s))
      (Q.d.physical (Q.F.position t Q.a + 1, t)) ≤ D + 2 := by
    rw [Q.d.physical.isometry.dist_eq,dist_eq_norm_sub,Prod.norm_def,max_le_iff]
    simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    constructor
    · exact abs_le.mpr (by constructor <;> linarith [abs_le.mp mv,hx.1,hx.2])
    linarith [basic.wide]
  linarith only [room,move,near,dist_triangle (Q.d.physical (Q.F.position s Q.a + x,s))
    (Q.d.physical (Q.F.position t Q.a + 1, t)) p]

end SquarePacking.WastedSpace.Transition
