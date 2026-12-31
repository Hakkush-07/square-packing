module

public import SquarePacking.SquareCovering.Sharp.RowBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Proving persistence at every seed from the section tilt and swept excess -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K a b l r s u z : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
variable {A R σ : ℝ}

/-- Charge the pitch and inclination tests to this density along the
section. The coefficient 256/ρ handles narrow projected overlaps. -/
def sectionPrice (t : Fin n → UnitSquare) (L δ K ρ : ℝ) (d : TransportDirection)
    (σ u x : ℝ) :=
  4 * ‖vector t L δ (d.physical (σ * x, u))‖ +
    (72 * K + 256 / ρ) * density t L 12 (d.physical (σ * x, u))

theorem section_paid (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (ctl : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (sign : |σ| = 1)
    (D : SectionFee (sectionPrice t L δ K ρ d σ u) a b ρ A)
    (cap : A / (ρ / 2) < δ) :
    CoverPaid (transverse (complete t L) d σ) (level (complete t L) d)
      (fun k => (complete t L k).inclination) a b u ρ A (sectionPrice t L δ K ρ d σ u) := by
  let tile := complete t L
  let X := transverse tile d σ
  let Y := level tile d
  let H := sectionPrice t L δ K ρ d σ u
  have pr := D.pos
  have localData (i) (hx : X i ∈ Icc a b) (hy : |Y i - u| ≤ 1) :
      let h := fee H ρ (X i)
      (∀ j, |X j - X i| ≤ 2 → |Y j - Y i| ≤ 2 → (tile j).inclination ≤ h) ∧ ∃ G,
        CoverPatch (fun k => X k - X i) (fun k => Y k - Y i) G h ρ ∧
        G i ∧ ∀ j, |X j - X i| ≤ 2 → |Y j - Y i| ≤ 2 → G j := by
    intro h
    obtain ⟨x, hh, minimum⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc (X i) (X i + ρ / 2)).Nonempty from ⟨X i,le_rfl,by linarith⟩) D.cont.continuousOn
    have feeBound : H x ≤ h := fee_dominates D.cont pr (fun _ hw => minimum hw)
    have nn : 0 ≤ h := (D.nn _).trans feeBound
    have tiny : h < δ := (D.fee_le hx).trans_lt cap
    have sm : 256 * h ≤ ρ := by
      have feeSmall : h < ρ ^ 2 / 256 := D.fee_small hx
      nlinarith [D.narrow]
    let p : Point := (σ * x, u)
    let r := density t L 12 (d.physical p)
    have nr : 0 ≤ r := ENNReal.toReal_nonneg
    have paid : 4 * ‖vector t L δ (d.physical p)‖ + (72 * K + 256 / ρ) * r ≤ h := feeBound
    have unit : σ ^ 2 = 1 := by rw [← sq_abs,sign,one_pow]
    have left : |transverse tile d 1 i - p.1| ≤ 1 / 10 := by
      have eq : transverse tile d 1 i = σ * X i := by
        unfold X transverse
        rw [← mul_assoc, ← pow_two,unit]
      rw [eq, show p.1 = σ * x from rfl, ← mul_sub, abs_mul, sign, one_mul]
      exact abs_le.mpr (by constructor <;> linarith [hh.1,hh.2,D.narrow])
    have mass : r ≤ ρ / 256 * h := by
      have low : 256 / ρ * r ≤ h := by
        linarith only [paid, norm_nonneg (vector t L δ (d.physical p)), mul_nonneg hk nr]
      rw [div_mul_eq_mul_div, div_le_iff₀ pr] at low
      linarith only [low]
    have tilt (j) (m : (disk (d.physical p) 4 ∩ (tile j).closedTile).Nonempty) :
        (tile j).inclination ≤ h / 4 := by
      have obs : |‖vector t L δ (d.physical p)‖ - min (tile j).inclination δ| ≤ 18 * (K * r) :=
        magnitude_error c hl ctl hp hs m
      have le : min (tile j).inclination δ ≤ h / 4 := by
        linarith only [paid, (abs_le.mp obs).1, show 0 ≤ 256 / ρ * r by positivity]
      exact (min_le_iff.mp le).resolve_right (by linarith)
    obtain ⟨G,patch,hi,more⟩ := cover_patch_at c hl pr D.narrow nn sm mass tilt left hy
    refine ⟨?_,G,?_,hi,?_⟩
    · intro j dx dy
      have center : d.physical (d.sectionTile (tile j)).center = (tile j).center := by
        cases d <;> rfl
      have near : (tile j).center ∈ disk (d.physical p) 4 := by
        rw [← center]
        apply inner_disk
        · rw [transverse_center]
          simp only [X,transverse,← mul_sub, abs_mul,sign,one_mul] at dx
          apply (abs_sub_le _ (transverse tile d 1 i) _).trans
          simp only [transverse,one_mul] at left ⊢
          linarith
        rw [level_center]
        exact (abs_sub_le _ (Y i) _).trans (by change |Y j - Y i| + _ ≤ _; linarith)
      have cost := tilt j ⟨_,near,(tile j).openTile_subset_closedTile (tile j).center_mem_openTile⟩
      linarith
    · have p' := (patch.swap.signed sign).swap
      simpa only [X,tile,transverse,one_mul,mul_sub] using p'
    intro j dx dy
    apply more j _ dy
    simp only [X,transverse,← mul_sub, abs_mul,sign,one_mul] at dx
    simpa only [tile,transverse,one_mul] using dx
  exact ⟨D,fun i hx hy => (localData i hx hy).2,fun i hx hy => (localData i hx hy).1,
    fun i hx hy => (localData i hx hy).1 i (by simp) (by simp)⟩

def runBudget (t : Fin n → UnitSquare) (L δ K ρ : ℝ) (d : TransportDirection)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (a b l r : ℝ) :=
  8 * sectionTilt t L δ d a b s + (392 * kernelVariation * K + 72 * K + 256 / ρ) *
    Restart.swept F (density t L 200 ∘ d.physical) a b l r

theorem paid_rows (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (ctl : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (ab : a ≤ b)
    (anchor : s ∈ Icc l r) (lu : l ≤ u) (ur : u + 1 ≤ r)
    (pr : 0 < ρ) (sr : ρ ≤ 1 / 10)
    (small : runBudget t L δ K ρ d F a b l r < ρ ^ 3 / 1024)
    (cap : runBudget t L δ K ρ d F a b l r / (ρ / 2) < δ)
    (sign : |σ| = 1)
    (margin : ∀ x ∈ Icc z (R + 1), σ * x ∈ Icc (F.position u a + 1) (F.position u b - 1)) :
    CoverPaid (transverse (complete t L) d σ) (level (complete t L) d)
      (fun k => (complete t L k).inclination) z R u ρ (runBudget t L δ K ρ d F a b l r)
        (sectionPrice t L δ K ρ d σ u) := by
  let g := fun x : ℝ => d.physical (x, u)
  have cg : Continuous g := d.physical.continuous.comp (continuous_id'.prodMk continuous_const)
  have cf := ((vector_continuous t L hp hs).comp cg).norm
  have cw := (continuous_density t L 12).comp cg
  have vel (q) : ‖d.sectionVelocity (speed t L δ) q‖ ≤ 1 :=
    (velocity_norm t L hp d q).trans (by linarith [Real.pi_le_four])
  have nc : 0 ≤ 72 * K + 256 / ρ := by positivity
  apply section_paid c hl hk ctl hp hs sign _ cap
  refine ⟨(continuous_const.mul cf |>.add (continuous_const.mul cw)).comp
    (continuous_const.mul continuous_id'), fun _ =>
      add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
        (mul_nonneg nc ENNReal.toReal_nonneg),pr,sr,small,?_⟩
  have top : ∀ x ∈ Icc z (R + 1), σ * x ∈ Icc (F.position u a) (F.position u b) :=
    fun x hx => ⟨by linarith [(margin x hx).1], by linarith [(margin x hx).2]⟩
  have first := (reflected_integral cf (fun _ => norm_nonneg _) sign top).trans
    (cover_tilt_integral c hl hk ctl hp hs F anchor ⟨lu, by linarith⟩)
  have second := (reflected_integral cw (fun _ => ENNReal.toReal_nonneg) sign margin).trans
    (cover_buffer F vel t L d ab lu ur)
  have cf' : Continuous (fun x => ‖vector t L δ (d.physical (σ * x, u))‖) :=
    cf.comp (continuous_const.mul continuous_id')
  have cw' : Continuous (fun x => density t L 12 (d.physical (σ * x, u))) :=
    cw.comp (continuous_const.mul continuous_id')
  unfold sectionPrice
  rw [integral_add (cf'.integrableOn_Icc.const_mul _) (cw'.integrableOn_Icc.const_mul _),
    integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left second nc)).trans_eq (by unfold runBudget; ring)

end SquarePacking.SquareCovering.Sharp
