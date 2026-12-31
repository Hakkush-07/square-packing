module

public import SquarePacking.SquareCovering.Sharp.WindowTests
public import SquarePacking.SquareCovering.Sharp.ReflectedAnchor
public import SquarePacking.SquareCovering.Sharp.PairedGrid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a common tilt cap, taper and restart threshold -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

structure LaunchScale (x α δ N T B D J C R β θ g : ℝ) : Prop where
  large : 110 ≤ x
  small : 1 / x ^ 17 ≤ δ / 4
  grid : B / (α * 10 ^ 2) ≤ x
  schedule : D * N * (1 / x ^ 24) ≤ 1/4
  wide : 6 ≤ x ^ 8
  room : 3 * x ^ 8 + 1 ≤ 2 * (1 / (1 / x ^ 24))
  fit : 3 * x ^ 8 ≤ 1 / (1 / x ^ 24)
  slow : 3 * x ^ 8 * (T * (1 / x ^ 24)) ≤ 1/2
  tilt : tiltLimit J N T α (x ^ 8) (1 / x ^ 24) ≤ δ/4
  reflected : tiltLimit R N T α (x ^ 8) (1 / x ^ 24) ≤ δ/4
  shorter : 3 * x ^ 8 * (tiltLimit J N T α (x ^ 8) (1 / x ^ 24) + T * (1 / x ^ 24)) ≤ 1
  band : (T + α) * (1 / x ^ 24) ≤ δ/2
  tiny : (T + α)^2 * (1 / x ^ 24) ≤ α
  floor : 2 * α + 2 * slopeCost C N α (x ^ 8) + 4 * g ≤ θ * β

theorem launch_scale {δ N T β θ g : ℝ} (pd : 0 < δ) (pt : 0 < T) (pb : 0 < β)
    (_pth : 0 < θ) (slack : 4 * g < θ * β) (B D J C R : ℝ) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧ α ≤ 1/4 ∧ 3*α ≤ 2*β ∧
      ∀ᶠ x : ℝ in atTop, LaunchScale x α δ N T B D J C R β θ g := by
  have cut : ∀ᶠ α : ℝ in 𝓝[>] 0,
      2*α + 2*(192*(18*(2+12*Real.pi)*α)) + 4*g < θ*β := by
    have c : Continuous (fun a : ℝ => 2*a + 2*(192*(18*(2+12*Real.pi)*a)) + 4*g) :=
      by fun_prop
    exact (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using slack))
  filter_upwards [cut,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)), eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : 0 < 2*β/3))] with α early ha low high
  change 0 < α at ha
  let F := 2*α + 2*(192*(18*(2+12*Real.pi)*α)) + 4*g
  have rem : 0 < θ*β - F := sub_pos.mpr early
  refine ⟨ha,low.le,by linarith,?_⟩
  let j := fun A => 6*(T+α)+A*N
  have pp : 0 < δ/4 := by positivity
  filter_upwards [eventually_ge_atTop 110,eventually_ge_atTop (B/(α*10^2)),
      small_power pp 17 (by decide),small_product (by norm_num : (0:ℝ) < 1/4) (D*N) 24 (by decide),
      small_product (by norm_num : (0:ℝ) < 1/2) (3*T) 16 (by decide),
      small_product pp (j J) 16 (by decide),small_product pp (j R) 16 (by decide),
      small_product one_pos (3*(j J+T)) 8 (by decide),
      small_product (by positivity : 0 < δ/2) (T+α) 24 (by decide),
      small_product ha ((T+α)^2) 24 (by decide),small_product rem (2*192*(2*C*N)) 8 (by decide)]
      with x hx large tiny sch slow low refl close band square ferr
  have px : 0 < x := by linarith only [hx]
  have big : 6 ≤ x^8 := by
    linarith only [hx,le_self_pow₀ (by linarith : 1 ≤ x) (by decide : (8:ℕ) ≠ 0)]
  have w : 3*x^8 ≤ 1/(1/x^24) := by
    rw [one_div_one_div,show x^24 = x^16*x^8 by ring]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [big,power_mono (by linarith : 1 ≤ x) (by decide : 8 ≤ 16)]) (by positivity)
  have same (A : ℝ) :
      tiltLimit A N T α (x^8) (1/x^24) = j A * (1/x^16) := by
    unfold tiltLimit j
    field_simp
    ring
  refine ⟨hx,tiny.le,large,sch.le,big,?_,w,?_,(same J).trans_le low.le,
    (same R).trans_le refl.le,?_,band.le,square.le,?_⟩
  · linarith only [w,big]
  · exact le_trans (le_of_eq (by field_simp)) slow.le
  · rw [same]
    have aux : T * (1 / x^24) ≤ T * (1 / x^16) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (power_mono (by linarith) (by decide : 16 ≤ 24))) pt.le
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl aux) (by positivity)).trans
    exact le_trans (le_of_eq (by field_simp)) close.le
  · unfold slopeCost
    unfold F at ferr
    rw [div_eq_mul_one_div]
    linarith only [ferr]

end SquarePacking.SquareCovering.Sharp
