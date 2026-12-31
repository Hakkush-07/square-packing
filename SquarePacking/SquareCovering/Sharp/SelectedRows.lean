module

public import SquarePacking.SquareCovering.Sharp.LongSelection
public import SquarePacking.SquareCovering.Sharp.EligibleRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Restriction of an eligible trace and separation for the entire lifetime -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}


theorem Eligible.anchor (fit : Eligible t L δ R α e T z)
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) {a b : ℝ} (hit : z.1 ∈ Icc a b) (len : b - a ≤ R) :
    let σ := signedTilt t L δ z
    |σ| ≤ T * e ∧ sectionTilt t L δ .vertical a b z.2 ≤ (b - a) * ((T + α) * e) ∧
    ∃ k : ℂ, ‖k‖ = 1 ∧ (∫ x in Icc a b, sectionError (tracePhase t L .vertical z.2) k σ x) ≤
      (2 + 12 * Real.pi) * α * e * R ^ 2 := by
  intro σ
  have sub : Icc a b ⊆ rowSpan z.1 R :=
    Icc_subset_Icc (by linarith [hit.2]) (by linarith [hit.1])
  refine ⟨(Complex.abs_re_le_norm _).trans fit.band.2, ?_, ?_⟩
  · have ii := ((vector_continuous t L hp hs).norm.comp
      (continuous_id'.prodMk (continuous_const (y := z.2)))).integrableOn_Icc
      (a := a) (b := b) (μ := volume)
    have le (y) (hy : y ∈ Icc a b) : ‖vector t L δ (y, z.2)‖ ≤ (T + α) * e := by
      linarith only [(norm_sub_norm_le _ _).trans (fit.uniform y (sub hy)), fit.band.2]
    apply (setIntegral_mono_on ii (integrableOn_const measure_Icc_lt_top.ne)
      measurableSet_Icc le).trans_eq
    rw [setIntegral_const, Real.volume_real_Icc_of_le (hit.1.trans hit.2), smul_eq_mul]
  obtain ⟨k, nk, err⟩ := fit.fit
  have ii := integrableOn_sectionError_bounded (trace_measurable t L .vertical z.2)
    (trace_norm c hl opt _ _) nk σ (I := rowSpan z.1 R) measure_Icc_lt_top.ne
  exact ⟨k, nk, (setIntegral_mono_set ii (ae_of_all _ fun _ => norm_nonneg _)
    (Eventually.of_forall sub)).trans err⟩

variable {s r a b j k x C : ℝ}
  {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}

/-- A collision at any time would place a flat vertical trajectory
inside the large box at the time of the eligible trace. -/
theorem Eligible.disjoint (fit : Eligible t L δ R α (1 / x ^ 24) T z)
    (hx : 110 ≤ x) (ha : 0 < α) (small : C / (α * 10 ^ 2) ≤ x) (short : R ≤ 3 * x ^ 8)
    (keep : LongWindow t L δ x C .vertical F r a b)
    (time : z.2 ∈ Icc s r) (test : z.2 ∈ Icc (-10) (L + 10))
    (hit : z.1 ∈ Icc (F.position z.2 j) (F.position z.2 k))
    (len : F.position z.2 k - F.position z.2 j ≤ R) :
    ∀ u, Disjoint (Icc (F.position u j) (F.position u k))
      (Icc (F.position u a) (F.position u b)) := by
  intro u
  rw [← section_image, ← section_image]
  apply Set.disjoint_left.mpr
  rintro p ⟨v, hv, rfl⟩ ⟨w, hw, eq⟩
  obtain rfl := (F.bijective u).injective eq
  obtain ⟨y, hy, flat⟩ := keep.flat
  have ox : 1 ≤ x := by linarith
  have px : 0 < x := by linarith
  have mono := (F.strictMono_position z.2).monotone
  have wide := (abs_le.mp (keep.width _ time)).2
  rw [keep.length] at wide
  have gap : |z.1 - F.position z.2 y| ≤ 5 * x ^ 24 := by
    have low : 1 / x ^ 11 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ox)
    have mid := one_le_pow₀ ox (n := 24)
    have up := power_mono ox (by decide : 8 ≤ 24)
    apply abs_le.mpr
    constructor <;> linarith only [low, mid, up, wide, short, len, hit.1, hit.2,
      mono hv.1, mono hv.2, mono hw.1, mono hw.2, mono hy.1, mono hy.2]
  let q := (F.position z.2 y, z.2)
  have near : z ∈ box q (5 * x ^ 24) :=
    mem_box_iff.mpr ⟨gap, by simp only [q, sub_self, abs_zero]; positivity⟩
  have sub : box z (10 * 10 / (1 / x ^ 24)) ⊆ box q (x ^ 25) := by
    apply (box_overlap near).trans
    apply box_mono
    rw [div_div_eq_mul_div, div_one, pow_succ' x 24]
    linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x ^ 24),
      show 0 < x ^ 24 by positivity]
  obtain ⟨v, cost⟩ := flat _ test
  apply fit.separated
  refine ⟨v, ?_⟩
  have ii := character_distance (measurable_character t L .vertical)
    (fun _ => norm_axialPhase ..) v q (x ^ 25)
  have bound := (setIntegral_mono_set ii (ae_of_all _ fun _ => norm_nonneg _)
    (Eventually.of_forall sub)).trans cost
  apply (mul_le_mul_of_nonneg_left bound (sq_nonneg (1 / x ^ 24))).trans
  rw [show (1 / x ^ 24) ^ 2 * (C * x ^ 45) = C / x ^ 3 by field_simp]
  exact (div_le_iff₀ (by positivity)).mpr (((div_le_iff₀ (by positivity)).mp
    (small.trans (le_self_pow₀ ox (by decide : (3 : ℕ) ≠ 0)))).trans_eq (mul_comm ..))

end SquarePacking.SquareCovering.Sharp
