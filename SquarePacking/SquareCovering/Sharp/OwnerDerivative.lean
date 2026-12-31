module

public import SquarePacking.SquareCovering.Sharp.OwnerLine
public import SquarePacking.SquareCovering.Sharp.Material
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The smooth part of the charge on a section of the completed cover -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ e M x y : ℝ}
    {d : TransportDirection} {p : Point} {i j : BoardIndex n} {α : Type*}
    {W : Windows α} {G : Family (complete t L) η}

theorem lateral_cover {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L) (q : Quiet t L d p η)
    (ne : 0 ≤ e) :
    ∃ U : ℝ → ℝ, IntegrableOn U (side p.1) ∧ (∀ x, 0 ≤ U x) ∧
      (∫ x in side p.1, U x) ≤ (localCount 1).toReal * (4 * ρ * e) ∧
      ∀ x ∈ side p.1, e ≤ U x ∨ ∀ i, meetLine t L d p x i →
        |x - transverse (complete t L) d 1 i| ≤ 1 / 2 - ρ := by
  obtain ⟨A,size,mem,_⟩ := completed_count c hl opt (d.physical p) zero_le_one
  have bound : (A.card : ℝ) ≤ (localCount 1).toReal := by
    simpa using ENNReal.toReal_mono (localCount_ne_top _) size
  let X := transverse (complete t L) d 1
  let f (i : BoardIndex n) (x : ℝ) := spill (X i - 1 / 2) ρ e x + spill (X i + 1 / 2) ρ e x
  have nn (i x) : 0 ≤ f i x := add_nonneg (spill_nn ne ..) (spill_nn ne ..)
  have r := C.split
  have sp (c : ℝ) := spill_cost ne r.le c (side p.1)
  have int (i) (_ : i ∈ A) : IntegrableOn (f i) (side p.1) :=
    ((sp _).1.add (sp _).1).integrableOn
  refine ⟨fun x => ∑ i ∈ A, f i x, integrable_finsetSum _ int,
    fun x => Finset.sum_nonneg fun i _ => nn i x, ?_, ?_⟩
  · rw [integral_finsetSum _ int]
    apply le_trans (b := ∑ _i ∈ A, 4 * ρ * e)
    · apply Finset.sum_le_sum
      intro i _
      unfold f
      rw [integral_add (sp _).1.integrableOn (sp _).1.integrableOn]
      linarith only [(sp (X i - 1 / 2)).2,(sp (X i + 1 / 2)).2]
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right bound (by positivity)
  intro x hx
  by_cases h : ∀ i, meetLine t L d p x i → |x - X i| ≤ 1 / 2 - ρ
  · exact Or.inr h
  push Not at h
  obtain ⟨i,hi,bad⟩ := h
  obtain ⟨_,hq,hc⟩ := hi.near hx
  have inA : i ∈ A := (mem i).mpr
    (mem_disk_comm.mp ((complete t L i).disk_subset_center_disk hc 1 (mem_disk_comm.mp hq)))
  have tilt := hi.tilt hx q
  obtain ⟨y,_,m⟩ := hi
  have lo : |x - X i| ≤ 1 / 2 + η / 64 := by
    simpa only [transverse_center] using (cover_extent tilt m).1
  left
  apply le_trans _ (Finset.single_le_sum (f := fun i => f i x) (fun i _ => nn i x) inA)
  unfold f
  rcases lt_abs.mp bad with b | b
  · apply le_trans _ (le_add_of_nonneg_left (spill_nn ne ..))
    rw [spill,indicator_of_mem]
    constructor <;> linarith [abs_le.mp lo,C.bounds.1,C.trim]
  apply le_trans _ (le_add_of_nonneg_right (spill_nn ne ..))
  rw [spill,indicator_of_mem]
  constructor <;> linarith [abs_le.mp lo,C.bounds.1,C.trim]

theorem owner_derivative (t : Fin n → UnitSquare) (L : ℝ) (hp : 0 < δ)
    (d : TransportDirection) (p : Point) :
    IntegrableOn (ownerLine t L δ d p) (side p.1) ∧
      |fderiv ℝ (average t L (signedCap δ) ∘ d.physical) p (0, 1)| ≤
        ∫ x in side p.1, |ownerLine t L δ d p x| := by
  let g (z : Point) := rate d p z * raw t L (signedCap δ) (d.physical z)
  have ig : Integrable g ((volume.restrict (side p.1)).prod (volume.restrict (side p.2))) := by
    rw [box_measure]
    exact (integrableOn_box (rate_cont d p) _ _).mul_bdd
      ((raw_measurable t L _).comp d.physical.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun _ => abs_signedCap_le hp.le _)
  refine ⟨ig.integral_prod_left,?_⟩
  have zero (z) (hz : z ∉ box p (1 / 50)) : g z = 0 := by
    suffices rate d p z = 0 by simp [g,this]
    by_contra nz
    have h := rate_near (x := z.1) (y := z.2) nz
    exact hz (mem_box_iff.mpr (by
      rw [abs_sub_comm,abs_sub_comm z.2]
      exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩))
  have eq : (∫ x in side p.1, ownerLine t L δ d p x) = ∫ z, g z := by
    unfold ownerLine
    rw [← integral_prod g ig,box_measure,setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  have diff := (average_regular t L (abs_signedCap_le hp.le)).differentiable (by simp)
  have der := (diff (d.physical p)).hasFDerivAt.comp p
    d.physical.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  apply le_trans _ (abs_integral_le_integral_abs (f := ownerLine t L δ d p))
  rw [eq,der.fderiv]
  change |fderiv ℝ (average t L (signedCap δ)) (d.physical p) (d.physical (0, 1))| ≤ _
  rw [average, fderiv_convolution_apply _ (raw_local t L (abs_signedCap_le hp.le)),
    ← integral_physical d]
  exact le_rfl

theorem normal_charge (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (A : Accuracy τ ρ η κ) (hp : 0 < δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M)
    (S : Active W (complete t L) d p ρ η) (q : Quiet t L d p η)
    (full : LongContacts W G ρ) (ne : 0 ≤ e)
    (osc : ∀ x ∈ side p.1, ∀ i, meetLine t L d p x i → ∀ j, meetLine t L d p x j →
      |signedCap δ (complete t L j) - signedCap δ (complete t L i)| ≤ e) :
    |fderiv ℝ (average t L (signedCap δ) ∘ d.physical) p (0, 1)| ≤ G.density δ d p +
      M * (((localCount 1).toReal * (4 * ρ) + 2 * η) * e) := by
  obtain ⟨U,iu,nu,bound,alt⟩ := lateral_cover A c hl opt q ne
  obtain ⟨iL,cmp⟩ := owner_derivative t L hp d p
  have const : IntegrableOn (fun _ => 2 * η * e) (side p.1) :=
    integrableOn_const measure_Icc_lt_top.ne
  have iy : IntegrableOn (fun x => M * (U x + 2 * η * e)) (side p.1) :=
    (iu.add const).const_mul M
  have ig := G.lines_int δ d p
  have test := setIntegral_mono_on iL.abs (ig.integrableOn.add iy) measurableSet_Icc
    (fun x hx => owner_line_bound c hl A hp.le nm bd S q full hx ne (nu x) (osc x hx) (alt x hx))
  apply (cmp.trans test).trans
  simp only [Pi.add_apply]
  rw [integral_add ig.integrableOn iy, integral_const_mul, integral_add iu const,
    setIntegral_const,smul_eq_mul]
  apply add_le_add (setIntegral_le_integral ig (ae_of_all _ (G.lines_nn δ d p)))
  apply mul_le_mul_of_nonneg_left _ nm
  rw [side, length_side _ (by norm_num)]
  unfold side at bound
  linarith only [bound,mul_nonneg A.trim.le ne]

end SquarePacking.SquareCovering.Sharp
