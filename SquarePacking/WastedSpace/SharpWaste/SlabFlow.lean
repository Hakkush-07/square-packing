module

public import SquarePacking.WastedSpace.SharpWaste.RegularLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Material slabs based at a variable point

Rebase a single global flow at the height of each point. This
makes the slab cost continuous in the center without having to
select a trajectory family measurably at each height.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {s : ℝ}

def rebase (F : TransverseFlow v s) (t : ℝ) : TransverseFlow v t where
  position u x := F.position u (F.label (x, t))
  initial x := F.position_label (x, t)
  velocity u x := F.velocity u (F.label (x, t))
  bijective u := (F.bijective u).comp (F.sectionEquiv t).symm.bijective

def slabMass (F : TransverseFlow v s) (w : Point → ℝ) (R H : ℝ) (p : Point) :=
  Restart.swept (rebase F p.2) w (p.1 - R) (p.1 + R) (p.2 - H) (p.2 + H)

private theorem variable_integral {α : Type} [TopologicalSpace α]
    {f : α → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {a b : α → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => ∫ y in a x..b x, f x y) := by
  have prim (c : α → ℝ) (hc : Continuous c) :
      Continuous (fun x => ∫ y in (0 : ℝ)..c x, f x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hc
  refine ((prim b hb).sub (prim a ha)).congr fun x => ?_
  have h : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id')
  exact intervalIntegral.integral_interval_sub_left (h.intervalIntegrable ..)
    (h.intervalIntegrable ..)

theorem continuous_slabMass (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) {R : ℝ} (pr : 0 < R) (H : ℝ) :
    Continuous (slabMass F w R H) := by
  have cl : Continuous F.label :=
    continuous_iff_continuousAt.mpr fun p => (F.hasFDerivAt_label hv p).continuousAt
  have pos (g : Point → ℝ) (cg : Continuous g) :
      Continuous (fun p : Point × ℝ => (rebase F p.1.2).position p.2 (g p.1)) :=
    F.continuous_position.comp (continuous_snd.prodMk
      (cl.comp ((cg.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))))
  unfold slabMass Restart.swept
  apply variable_integral _ (continuous_snd.sub continuous_const)
    (continuous_snd.add continuous_const)
  have a := pos _ (continuous_fst.sub (continuous_const (y := R)))
  have b := pos _ (continuous_fst.add (continuous_const (y := R)))
  have f : Continuous (Function.uncurry fun (p : Point × ℝ) y => w (y, p.2)) :=
    cw.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  refine (variable_integral f a b).congr fun p => ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [intervalIntegral.integral_of_le ((rebase F p.1.2).strictMono_position p.2 |>.monotone
    (by linarith : p.1.1 - R ≤ p.1.1 + R)), ← integral_Icc_eq_integral_Ioc]
  rfl

theorem slabMass_row (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) (nw : ∀ p, 0 ≤ w p) (iw : Integrable w)
    {R H : ℝ} (pr : 0 < R) (ph : 0 < H) (t : ℝ) :
    Integrable (fun x => slabMass F w R H (x, t)) ∧
    (∫ x, slabMass F w R H (x, t)) =
      2 * R * ∫ p in {p : Point | p.2 ∈ Icc (t - H) (t + H)}, w p := by
  have lr : t - H ≤ t + H := by linarith
  let m := labelMass (rebase F t) w (t - H) (t + H)
  have eq : (fun x => slabMass F w R H (x, t)) = neighborhoodCost m R := by
    ext x
    exact (label_mass (rebase F t) hv cw (x - R) (x + R) lr).2.symm
  obtain ⟨ii, mass⟩ := section_mass (rebase F t) hv cw nw iw lr
  obtain ⟨_, j, cost⟩ := neighborhood_cost
    (continuous_labelMass (rebase F t) hv cw lr).measurable ii pr
  rw [eq, ← mass]
  exact ⟨j, cost⟩

end SquarePacking.WastedSpace.SharpWaste
