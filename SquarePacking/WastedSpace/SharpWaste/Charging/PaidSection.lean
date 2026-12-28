module

public import SquarePacking.WastedSpace.SharpWaste.Charging.TiltIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single integral budget for all steps along a row

The section cost pays for tile inclinations as well as spacing
errors. No lower bound on the budget is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {a r t ρ A C δ s : ℝ} {d : TransportDirection}

structure Paid (X Y θ : ι → ℝ) (a r t ρ A : ℝ) (H : ℝ → ℝ) : Prop where
  cost : SectionFee H a r ρ A
  patches : Patches X Y a r t ρ H
  angle : ∀ i, X i ∈ Icc a r → |Y i - t| ≤ 1 → θ i ≤ fee H ρ (X i)

theorem Controls.paid (control : Controls tile δ C) (hc : 1 ≤ C)
    (dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (sign : |s| = 1) (D : SectionFee (lineCost tile δ C d s t) a r ρ A)
    (small : A / (ρ / 2) < δ) :
    Paid (transverse tile d s) (level tile d) (fun i => (tile i).inclination)
      a r t ρ A (lineCost tile δ C d s t) := by
  refine ⟨D, control.patches hc dis sign D small, ?_⟩
  intro i hx hy
  let x := transverse tile d s i
  have cap : min (tile i).inclination δ ≤ fee (lineCost tile δ C d s t) ρ x := by
    apply fee_dominates D.cont D.pos
    intro u hu
    apply control _ _ _ _ ((tile i).openTile_subset_closedTile (tile i).center_mem_openTile)
    rw [← d.physical.symm.dist_map, LinearIsometryEquiv.symm_apply_apply,
      Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    refine ⟨?_, hy.trans (by norm_num)⟩
    have sq : s ^ 2 = 1 := by rw [← sq_abs, sign, one_pow]
    have eq : s * x = (d.physical.symm (tile i).center).1 := by
      change s * (s * _) = _
      rw [← mul_assoc, ← pow_two, sq, one_mul]
    rw [← eq, ← mul_sub, abs_mul, sign, one_mul]
    exact abs_le.mpr ⟨by linarith [hu.2, D.narrow], by linarith [hu.1]⟩
  exact (min_le_iff.mp cap).resolve_right ((D.fee_le hx).trans_lt small).not_ge

theorem paid_section :
    ∃ K > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ a b l r t : ℝ} (F : TransverseFlow v t₀), a ≤ b → t₀ ∈ Icc l r →
      l ≤ t → t + 1 ≤ r →
      let A := 2 * anchorTilt tile δ d a b t₀ +
        K * Restart.swept F (windowDensity tile ∘ d.physical) a b l r
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 10 → A < ρ ^ 3 / 1024 → A / (ρ / 2) < δ →
      ∀ {s u z : ℝ}, |s| = 1 →
      (∀ x ∈ Icc u (z + 1), s * x ∈ Icc (F.position t a + 1) (F.position t b - 1)) →
      ∃ H, Paid (transverse tile d s) (level tile d) (fun i => (tile i).inclination)
        u z t ρ A H := by
  obtain ⟨C, hc, control⟩ := density_controls
  obtain ⟨K, hk, total⟩ := tilt_integral
  refine ⟨K + C, by linarith, ?_⟩
  intro ι tile hd δ hp hs d v t₀ a b l r t F ab anchor lt tr A ρ pr sr small cap s u z sign margin
  obtain ⟨cm, _, bound⟩ := field_regular hd hp hs
  have speed (p) : ‖v p‖ ≤ 1 := by
    have n := (bound (d.physical p)).2.trans (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using n
  let g := fun x : ℝ => d.physical (x, t)
  have cg : Continuous g := d.physical.continuous.comp (continuous_id'.prodMk continuous_const)
  have cf := (cm.comp cg).norm
  have cw := (buffer_continuous tile).comp cg
  have nc : 0 ≤ C := by linarith
  refine ⟨_, (control tile hd hp hs).paid hc hd sign ⟨?_, ?_, pr, sr, small, ?_⟩ cap⟩
  · exact (cf.add (continuous_const.mul cw)).comp (continuous_const.mul continuous_id')
  · exact fun _ => add_nonneg (norm_nonneg _) (mul_nonneg nc (buffer_nonneg _ _))
  have cf' : Continuous (fun x => ‖capField tile δ (d.physical (s * x, t))‖) :=
    cf.comp (continuous_const.mul continuous_id')
  have cw' : Continuous (fun x => C * buffer tile (d.physical (s * x, t))) :=
    continuous_const.mul (cw.comp (continuous_const.mul continuous_id'))
  unfold lineCost density
  rw [integral_add cf'.integrableOn_Icc cw'.integrableOn_Icc,
    integral_const_mul]
  have top : ∀ x ∈ Icc u (z + 1), s * x ∈ Icc (F.position t a) (F.position t b) :=
    fun x hx => ⟨by linarith [(margin x hx).1], by linarith [(margin x hx).2]⟩
  have first := (reflected_integral cf (fun _ => norm_nonneg _) sign top).trans
    (total tile hd hp hs d F anchor ⟨lt, by linarith⟩)
  have second := (reflected_integral cw (fun _ => buffer_nonneg _ _) sign margin).trans
    (buffer_integral F speed tile d ab lt tr)
  exact (add_le_add first (mul_le_mul_of_nonneg_left second nc)).trans_eq (by unfold A; ring)

end SquarePacking.WastedSpace.SharpWaste.Charging
