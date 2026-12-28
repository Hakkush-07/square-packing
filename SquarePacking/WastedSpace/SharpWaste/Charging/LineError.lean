module

public import SquarePacking.WastedSpace.SharpWaste.Charging.KernelStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of replacing the covered values by a single jump

On vacant points one pays only the cap size. Other errors are
localized either to a lateral strip or to the narrow band at the jump.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ}

def scalar (tile : ι → UnitSquare) (δ : ℝ) := tileField tile (signedCap δ ∘ tile)

def lineIntegral (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) (p : Point) (x : ℝ) :=
  ∫ y in side p.2, rate d p (x, y) * scalar tile δ (d.physical (x, y))

def spill (c η e : ℝ) := (Icc (c - η) (c + η)).indicator (fun _ => e)

theorem spill_nn (ne : 0 ≤ e) (c η y : ℝ) : 0 ≤ spill c η e y :=
  indicator_nonneg (fun _ _ => ne) _

theorem spill_cost (ne : 0 ≤ e) (nh : 0 ≤ η) (c : ℝ) (S : Set ℝ) :
    Integrable (spill c η e) ∧ (∫ y in S, spill c η e y) ≤ 2 * η * e := by
  have hi : Integrable (spill c η e) := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  refine ⟨hi,(setIntegral_le_integral hi (ae_of_all _ (spill_nn ne c η))).trans_eq ?_⟩
  rw [spill, integral_indicator measurableSet_Icc, setIntegral_const, length_side _ nh,smul_eq_mul]

theorem scalar_bound (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 ≤ δ) (z : Point) : |scalar tile δ z| ≤ δ :=
  abs_tileField_le tile hd _ hp (fun i => abs_signedCap_le hp (tile i)) z

theorem line_error (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 ≤ δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M)
    (hc : c ∈ side p.2) (ha : |a| ≤ δ) (hb : |b| ≤ δ)
    (nh : 0 ≤ η) (ne : 0 ≤ e) (nu : 0 ≤ U)
    (model : ∀ y, |y - p.2| ≤ 1 / 100 → ∀ i, d.physical (x, y) ∈ (tile i).openTile →
      |signedCap δ (tile i) - jumpStep c a b y| ≤ U + spill c η e y) :
    |lineIntegral tile δ d p x| ≤ |b - a| * kernel d p x c +
      M * (δ * emptyLength tile d p x + U + 2 * η * e) := by
  let f := fun y => rate d p (x, y) * scalar tile δ (d.physical (x, y))
  let g := fun y => rate d p (x, y) * jumpStep c a b y
  let h := fun y => δ * vacancy tile d (x, y) + U + spill c η e y
  have fi : IntegrableOn f (side p.2) :=
    ((rate_cont d p).comp (continuous_const.prodMk continuous_id')).integrableOn_Icc.mul_bdd
      ((measurable_tileField tile hd _).comp
        (d.physical.continuous.measurable.comp
          (measurable_const.prodMk measurable_id'))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => scalar_bound hd hp _)
  obtain ⟨gi, ge⟩ := step_int d p x hc a b
  have vi := (int_vacancy tile d p x).const_mul δ
  have ui : IntegrableOn (fun _ => U) (side p.2) := integrableOn_const measure_Icc_lt_top.ne
  obtain ⟨si, bound⟩ := spill_cost ne nh c (side p.2)
  have hi : IntegrableOn h (side p.2) := (vi.add ui).add si.integrableOn
  have cmp (y) : |f y - g y| ≤ M * h y := by
    have nn := mul_nonneg hp (vacancy_range tile d (x, y)).1
    have n := spill_nn ne c η y
    have nhy : 0 ≤ h y := add_nonneg (add_nonneg nn nu) n
    unfold f g
    rw [← mul_sub, abs_mul]
    by_cases z : rate d p (x, y) = 0
    · rw [z, abs_zero, zero_mul]; exact mul_nonneg nm nhy
    apply mul_le_mul (bd ..) _ (abs_nonneg _) nm
    have near : |y - p.2| ≤ 1 / 100 := by
      rw [abs_sub_comm]; exact (rate_near z).2.trans (by norm_num)
    unfold h scalar
    by_cases hit : ∃ i, d.physical (x, y) ∈ (tile i).openTile
    · obtain ⟨i,m⟩ := hit
      rw [tileField_of_mem tile hd _ m, Function.comp_apply]
      linarith only [model y near i m,nn]
    rw [tileField_of_outside tile _ (not_exists.mp hit),vacant (not_exists.mp hit),zero_sub,
      abs_neg, mul_one]
    unfold jumpStep
    split <;> linarith
  have distance := (abs_integral_le_integral_abs (f := fun y => f y - g y)
    (μ := volume.restrict (side p.2))).trans
    (integral_mono (fi.sub gi).abs (hi.const_mul M) cmp)
  rw [integral_sub fi gi,integral_const_mul] at distance
  have hh : (∫ y in side p.2, h y) ≤ δ * emptyLength tile d p x + U + 2 * η * e := by
    unfold h
    rw [integral_add (f := fun y => δ * vacancy tile d (x, y) + U) (vi.add ui) si.integrableOn,
      integral_add vi ui, integral_const_mul,
      setIntegral_const, smul_eq_mul, side, length_side _ (by norm_num)]
    exact add_le_add (add_le_add le_rfl (by linarith only [nu])) bound
  have r := (abs_add_le (∫ y in side p.2, g y)
    ((∫ y in side p.2, f y) - ∫ y in side p.2, g y)).trans
      (add_le_add ge.le (distance.trans (mul_le_mul_of_nonneg_left hh nm)))
  rwa [add_sub_cancel] at r

end SquarePacking.WastedSpace.SharpWaste.Charging
