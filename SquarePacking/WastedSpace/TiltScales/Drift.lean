module

public import SquarePacking.WastedSpace.GridThreshold.PhaseTransport
public import SquarePacking.WastedSpace.BoundaryCost
public import SquarePacking.Fourier.DetectorMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the drift of the least inclination

The reference frequency is the secant of the smallest inclination a.
Only tiles of other inclinations pay an angular energy cost. Gaps and
the error of the smoothed slope are charged to waste.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

variable {n : ℕ} {L a : ℝ} (P : Packing (Fin n) L L)

def rate (a : ℝ) := 1 - 1 / Real.cos a

def rest (a : ℝ) (q : UnitSquare) :=
  if q.inclination = a then 0 else q.inclination ^ 2

theorem rest_nonneg (a : ℝ) (q : UnitSquare) : 0 ≤ rest a q := by
  unfold rest
  split <;> positivity

def otherEnergy (a : ℝ) := ∑ i, rest a (P.tile i)

theorem other_nonneg (a : ℝ) : 0 ≤ otherEnergy P a :=
  Finset.sum_nonneg fun _ _ => rest_nonneg _ _

theorem rate_bounds {x : ℝ} (hx : |x| ≤ 1 / 1024) :
    -(x ^ 2) ≤ rate x ∧ rate x ≤ 0 := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have half : 1 / 2 ≤ Real.cos x := by nlinarith [sq_abs x,abs_nonneg x]
  have p : 0 < Real.cos x := by linarith
  rw [rate, le_sub_comm, div_le_iff₀ p, sub_nonpos, le_div_iff₀ p]
  constructor
  · linarith only [hc,mul_le_mul_of_nonneg_left half (sq_nonneg x)]
  · simpa using Real.cos_le_one x

private theorem drift {θ v V w : ℝ} {q : UnitSquare} (ha : 0 ≤ a)
    (least : a ≤ q.inclination) (small : q.inclination ≤ 1 / 1024)
    (eq : |θ| = q.inclination) (err : |v - Real.tan θ| ≤ V * w) :
    |1 - Real.cos θ - v * Real.sin θ - rate a| ≤ V * w + 2 * rest a q := by
  have t := eq.trans_le small
  have ca : |rate θ - rate a| ≤ 2 * rest a q := by
    rw [rest]
    split
    · rename_i e
      simp only [rate,← e,← eq,Real.cos_abs,sub_self,abs_zero,mul_zero,le_refl]
    · have ht := rate_bounds t
      have hz := rate_bounds (show |a| ≤ 1/1024 by rw [abs_of_nonneg ha]; exact least.trans small)
      have u := pow_le_pow_left₀ ha least 2
      have v : θ^2 = q.inclination^2 := by rw [← eq,sq_abs]
      exact abs_le.mpr ⟨by linarith [sq_nonneg a], by linarith [sq_nonneg a]⟩
  have c : Real.cos θ ≠ 0 := by
    have p := abs_le.mp t
    exact (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_gt_three])).ne'
  rw [show 1 - Real.cos θ - v * Real.sin θ - rate a =
      (rate θ - rate a) - (v - Real.tan θ)*Real.sin θ by
    unfold rate
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith only [Real.sin_sq_add_cos_sq θ]]
  apply (abs_sub ..).trans
  rw [abs_mul,add_comm]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans err) ca

def density (a V : ℝ) (p : Point) :=
  let tile := P.pinwheelCompletion
  ENNReal.ofReal V * localWaste (⋃ i, (tile i).closedTile)ᶜ 10 p +
    2 * (gapIndicator tile p + ENNReal.ofReal (P.weightDensity (rest a ∘ P.tile) p))

theorem density_meas (a V : ℝ) : Measurable (density P a V) :=
  (measurable_const.mul (measurable_localWaste _ _)).add
    (measurable_const.mul ((measurable_gapIndicator _).add
      (P.measurable_weightDensity _).ennreal_ofReal))

theorem density_mass (hL : 0 ≤ L) (a : ℝ) {V : ℝ} (hV : 0 < V) :
    (∫⁻ p, density P a V p) =
      ENNReal.ofReal ((V * (diskArea 10).toReal + 2) * P.waste + 2 * otherEnergy P a) := by
  have hw := P.volume_pinwheelCompletion_uncovered hL
  have he := P.waste_nonneg hL hL
  have hr := other_nonneg P a
  let w := rest a ∘ P.tile
  have nn (p) : 0 ≤ P.weightDensity w p :=
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => rest_nonneg ..) _
  have energy : (∫⁻ p, ENNReal.ofReal (P.weightDensity w p)) =
      ENNReal.ofReal (otherEnergy P a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (P.integrable_weightDensity w) (ae_of_all _ nn),
      P.integral_weightDensity]
    rfl
  let tile := P.pinwheelCompletion
  have gap : (∫⁻ p, gapIndicator tile p) = ENNReal.ofReal P.waste := by
    rw [gapIndicator, lintegral_indicator
      (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl]
    simpa only [lintegral_const,one_mul,Measure.restrict_apply_univ] using hw
  have m : Measurable (fun p => ENNReal.ofReal V *
      localWaste (⋃ i, (tile i).closedTile)ᶜ 10 p) :=
    measurable_const.mul (measurable_localWaste _ _)
  unfold density
  dsimp only
  rw [lintegral_add_left m,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (measurable_gapIndicator _),
    lintegral_localWaste,hw,gap,energy,
    ← ENNReal.ofReal_toReal (diskArea_ne_top 10),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul hV.le,
    ← ENNReal.ofReal_add he hr,← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

/-- The phase difference along a surviving segment depends only on
the waste and the angular energy away from the reference inclination. -/
theorem along_path :
    ∃ V > (0 : ℝ), ∀ {n : ℕ} {L a r : ℝ} (P : Packing (Fin n) L L) (d : TransportDirection),
      0 ≤ L → 0 ≤ a → a ≤ 1 / 1024 → (∀ i, a ≤ (P.tile i).inclination) →
      0 < r → 2 * r ≤ 1 / 2 → r ≤ Real.pi / 32 →
      (∀ i, (P.tile i).inclination ≤ min (1 / 1024) (r / 2)) →
      let tile := P.pinwheelCompletion
      ∀ {s τ l : ℝ} (F : TransverseFlow (d.velocity tile r) s),
        l ∈ F.survivingLabels d tile τ → ∀ y ∈ Icc (0 : ℝ) L,
        (∀ t ∈ Icc (0 : ℝ) y, F.position t l ∈ Icc (0 : ℝ) L) →
        ‖d.phase tile (F.position y l, y) - gridPhase (rate a * y)‖ₑ ≤
          ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Iic y,
            density P a V (d.physical (F.sectionPath l t)) := by
  obtain ⟨V,hV,slope⟩ := exists_gridPhaseSlope_error
  refine ⟨V,hV,?_⟩
  intro n L a r P d hL ha ha' least hr vel cut cap tile s τ l F hl y hy good
  let path := F.sectionPath l
  let W (t) := if t ∈ Icc (0:ℝ) y then density P a V (d.physical (path t)) else ⊤
  have hd := P.pinwheelCompletion_disjoint hL hL
  have hcut : r / 2 ≤ slopeCutoffAngle := by unfold slopeCutoffAngle;linarith [Real.pi_pos]
  have small (i) : (tile i).inclination ≤ slopeCutoffAngle := by
    cases i with
    | inl j => exact ((cap j).trans (min_le_right ..)).trans hcut
    | inr z =>
      have h : (tile (.inr z)).inclination = 0 :=
        gridSquare_inclination (z.1.gridIndex z.2)
      exact h.le.trans ((half_pos hr).le.trans hcut)
  have estimate := F.phase_increment_le hd hl
    (fun p => (d.norm_velocity_le tile hr p).trans vel) (fun _ i _ => small i)
    (v := fun _ => rate a) continuous_const (W := W) (a := 0) (c := y)
  have gap (t) (h : ∀ i, path t ∉ (d.sectionTile (tile i)).closedTile) :
      ENNReal.ofReal |1 - rate a| ≤ W t := by
    have out : d.physical (path t) ∉ ⋃ i, (tile i).closedTile := by
      intro m
      obtain ⟨i,hi⟩ := mem_iUnion.mp m
      exact h i (by rwa [d.closedTile_sectionTile])
    have g : gapIndicator P.pinwheelCompletion (d.physical (path t)) = 1 :=
      indicator_of_mem (show d.physical (path t) ∈ _ᶜ from out) _
    have z := rate_bounds (show |a| ≤ 1/1024 by rwa [abs_of_nonneg ha])
    have b : |1 - rate a| ≤ 2 := abs_le.mpr ⟨by linarith,by nlinarith⟩
    apply (ENNReal.ofReal_le_ofReal b).trans
    unfold W
    split
    · simp only [density,g,ENNReal.ofReal_ofNat,mul_add,mul_one]
      exact le_add_left (le_add_right le_rfl)
    exact le_top
  have inside (t i) (m : path t ∈ (d.sectionTile (tile i)).openTile) :
      let θ := (d.sectionTile (tile i)).angle
      ENNReal.ofReal |1 - Real.cos θ - (-d.velocity tile r (path t))*Real.sin θ - rate a| ≤
        W t := by
    have hm : d.physical (path t) ∈ (tile i).openTile := by rwa [d.openTile_sectionTile] at m
    unfold W
    split
    · rename_i mem
      cases i with
      | inr z =>
        have b : d.physical (path t) ∈ rect L L := by
          have h : path t ∈ rect L L := ⟨good t mem,mem.1,mem.2.trans hy.2⟩
          cases d <;> first | exact h | exact ⟨h.2,h.1⟩
        exact (Set.disjoint_left.mp (z.1.openTile_disjoint_rect L L z.2) hm b).elim
      | inl i =>
        let p := d.physical (path t)
        let w := localWaste (⋃ j, (tile j).closedTile)ᶜ 10 p
        have err : |-d.velocity tile r (path t) -
            Real.tan (d.sectionTile (P.tile i)).angle| ≤ V * w.toReal := by
          rw [d.abs_velocity_tan_error]
          have b := slope tile hd (half_pos hr) hcut (.inl i) p
            ((P.tile i).openTile_subset_closedTile hm) ((cap i).trans (min_le_right ..))
          rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at b
        have z := drift ha (least i) ((cap i).trans (min_le_left ..))
          (d.abs_sectionTile_angle _) err
        apply (ENNReal.ofReal_le_ofReal z).trans
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) (rest_nonneg ..)),
          ENNReal.ofReal_mul hV.le,ENNReal.ofReal_toReal (show w ≠ ⊤ from localWaste_ne_top _ _ _),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
        simp only [density,P.weightDensity_of_mem _ (i := i) hm,Function.comp_apply]
        exact add_le_add le_rfl (mul_le_mul_right (le_add_left le_rfl) _)
    exact le_top
  have h := estimate gap inside hy.1
  have base := d.pinwheel_phase_on_boundary P hL hL (x := F.position 0 l)
    (by cases d <;> exact good 0 ⟨le_rfl,hy.1⟩) (Or.inl rfl)
  simp only [TransverseFlow.sectionPath,base,gridPhase_zero,one_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_comm y] at h
  apply h.trans
  refine mul_le_mul_right (le_trans ?_
    (lintegral_mono_set (Ioc_subset_Iic_self : Ioc 0 y ⊆ Iic y))) _
  apply setLIntegral_mono' measurableSet_Ioc
  intro t m
  unfold W
  rw [ite_eq_left (show t ∈ Icc (0:ℝ) y from Ioc_subset_Icc_self m)]

end SquarePacking.WastedSpace.TiltScales
