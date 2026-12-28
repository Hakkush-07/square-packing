module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SmoothDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite smooth estimate for the constant test

The derivative along a translated sample includes the motion
of the left wall. Its contribution is small uniformly in time.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ} {G : Family tile η}
    {α : Type*} {W : Windows α} {z : α}

def localLoss (A M J ρ η δ : ℝ) :=
  M * (holeFactor η δ + (patchCount * (4 * ρ) + 2 * η) * A) + 2 * δ * J

theorem localLoss_nn {A J : ℝ} (na : 0 ≤ A) (nm : 0 ≤ M) (nj : 0 ≤ J)
    (pr : 0 < ρ) (pe : 0 < η) (hp : 0 < δ) : 0 ≤ localLoss A M J ρ η δ := by
  have := patchCount_nn
  unfold localLoss holeFactor
  positivity

def Family.price (G : Family tile η) (δ loss : ℝ) (d : TransportDirection) (p : Point) :=
  G.density δ d p + loss * wasteAt tile (d.physical p)

theorem Family.price_nn (G : Family tile η) (δ : ℝ) {loss : ℝ} (hl : 0 ≤ loss)
    (d : TransportDirection) (p : Point) : 0 ≤ G.price δ loss d p :=
  add_nonneg (integral_nonneg (G.lines_nn δ d p)) (mul_nonneg hl (wasteAt_nonneg ..))

theorem Covered.derivative {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M)
    (S : Covered G d p ρ) (ne : 0 ≤ e)
    (osc : ∀ x ∈ side p.1, ∀ i, touch tile d p x i → ∀ j, touch tile d p x j →
      |signedCap δ (tile j) - signedCap δ (tile i)| ≤ e) :
    |fderiv ℝ (sectionAngle tile δ d) p (0, 1)| ≤ G.density δ d p +
      M * (holeFactor η δ * wasteAt tile (d.physical p) + (patchCount * (4 * ρ) + 2 * η) * e) := by
  obtain ⟨U,iu,nu,bound,alt⟩ := lateral_of_tilt C hd S.tilt ne
  obtain ⟨iL,cmp⟩ := smooth_derivative hd hp d p
  obtain ⟨iv,hv⟩ := empty_area hd p d
  have z := iv.const_mul (holeFactor η δ)
  have const : IntegrableOn (fun _ => 2 * η * e) (side p.1) :=
    integrableOn_const measure_Icc_lt_top.ne
  have iz : IntegrableOn (fun x => holeFactor η δ * emptyLength tile d p x + U x) (side p.1) :=
    z.add iu
  have iy : IntegrableOn (fun x => M * (holeFactor η δ * emptyLength tile d p x +
      U x + 2 * η * e)) (side p.1) := (iz.add const).const_mul M
  have ig := G.lines_int δ d p
  have test := setIntegral_mono_on iL.abs (ig.integrableOn.add iy) measurableSet_Icc
    (fun x hx => S.line_bound C hd hp.le nm bd hx ne (nu x) (osc x hx) (alt x hx))
  apply (cmp.trans test).trans
  simp only [Pi.add_apply]
  rw [integral_add ig.integrableOn iy, integral_const_mul, integral_add iz const,integral_add z iu,
    integral_const_mul, setIntegral_const,smul_eq_mul]
  apply add_le_add (setIntegral_le_integral ig (ae_of_all _ (G.lines_nn δ d p)))
  apply mul_le_mul_of_nonneg_left _ nm
  have hη := C.trim
  have f : 0 ≤ holeFactor η δ := by unfold holeFactor; positivity
  rw [side, length_side _ (by norm_num)]
  unfold side at bound hv
  linarith only [mul_le_mul_of_nonneg_left hv f,bound,mul_nonneg hη.le ne]

theorem Active.derivative {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M)
    (S : Active W tile d p ρ η) (full : Complete W G ρ) (ne : 0 ≤ e)
    (osc : ∀ x ∈ side p.1, ∀ i, touch tile d p x i → ∀ j, touch tile d p x j →
      |signedCap δ (tile j) - signedCap δ (tile i)| ≤ e) :
    |fderiv ℝ (sectionAngle tile δ d) p (0, 1)| ≤ G.density δ d p +
      M * (holeFactor η δ * wasteAt tile (d.physical p) + (patchCount * (4 * ρ) + 2 * η) * e) := by
  exact (S.covered C full).derivative C hd hp nm bd ne osc

theorem smooth_price :
    ∃ A M J : ℝ, 0 < A ∧ 0 < M ∧ 0 < J ∧ ∀ {α : Type*} {ι : Type} {tile : ι → UnitSquare}
      {W : Windows α} {ρ η κ τ δ : ℝ} {G : Family tile η},
      Accuracy τ ρ η κ → (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 → Complete W G ρ → ∀ {d p}, Active W tile d p ρ η →
      ∀ v : ℝ, |v| ≤ 2 * δ → |fderiv ℝ (sectionAngle tile δ d) p (v, 1)| ≤
        G.price δ (localLoss A M J ρ η δ) d p := by
  obtain ⟨A,ha,osc⟩ := local_oscillation
  obtain ⟨M,hm,bd⟩ := rate_bound
  obtain ⟨J,hj,grad⟩ := field_gradients
  refine ⟨A,M,J,ha,hm,hj,?_⟩
  intro α ι tile W ρ η κ τ δ G C hd hp hs full d p S v hv
  have nw := wasteAt_nonneg tile (d.physical p)
  have test := S.derivative C hd hp hm.le bd full (mul_nonneg ha.le nw) (osc tile hd hp hs d p)
  have dr : |fderiv ℝ (sectionAngle tile δ d) p (v, 0)| ≤
      J * wasteAt tile (d.physical p) * (2 * δ) := by
    rw [sectionAngle_rate hd hp,← Real.norm_eq_abs]
    apply (ContinuousLinearMap.le_opNorm ..).trans
    rw [d.physical.norm_map,Prod.norm_mk, norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul (grad tile hd hp hs _).1 hv (abs_nonneg _) (by positivity)
  rw [show (v, (1 : ℝ)) = ((v, 0) : Point) + (0, 1) by simp, map_add]
  apply ((abs_add_le ..).trans (add_le_add dr test)).trans_eq
  unfold Family.price localLoss
  ring

end SquarePacking.WastedSpace.SharpWaste.Charging
