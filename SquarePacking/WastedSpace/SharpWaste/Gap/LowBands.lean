module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BandTolerance
public import SquarePacking.WastedSpace.SharpWaste.Gap.RestartRuns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The low directional derivative on every band of the principal scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real
open Typical ThreeAngles Spans.Joint FourAngles

/-- Uniform small-error form of (11). At fixed fractional part and
band-width factor, prescribe the error before taking the board limit.
The taper only depends on the side and the fractional part. -/
theorem low_bands {r H ε : ℝ} (hr : 0 < r) (hu : r < 1) (ph : 0 ≤ H) (pe : 0 < ε) :
    ∃ σ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        LowBands P (rootScale L) (optimizer r) H ε := by
  let a := optimizer r
  let c := √(2 * a) / 2
  let D := 2 * √(2 * a)
  let S := 2 * (1 - r) / a ^ 2
  let M := coefficientAt r + 1
  have pa : 0 < a := optimizer_pos hu
  have pc : 0 < c := by unfold c; positivity
  have pd : 0 < D := by unfold D; positivity
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  have pm : 0 < M := add_pos (mul_pos (by norm_num) pa) zero_lt_one
  obtain ⟨θ,pt,uniform⟩ := band_tolerance pa pc pd pm ph ps.le pe
  obtain ⟨m,large⟩ := exists_nat_gt (max 4 (max (1 / a) (10 * (S + 1) / θ)))
  obtain ⟨four,high⟩ := max_lt_iff.mp large
  obtain ⟨step,mesh⟩ := max_lt_iff.mp high
  have four' : 4 ≤ m := by exact_mod_cast four.le
  have nm : 0 < (m : ℝ) := by linarith
  have ma : 1 ≤ (m : ℝ) * a := (div_le_iff₀ pa).mp step.le
  have η : 10 * (S + 1) / m ≤ θ :=
    (div_le_iff₀' nm).mpr ((div_le_iff₀ pt.1).mp mesh.le)
  have ζ : 1 / (m : ℝ) ≤ θ := (div_le_iff₀' nm).mpr
    (le_trans (by linarith : 1 ≤ 10 * (S + 1)) ((div_le_iff₀ pt.1).mp mesh.le))
  obtain ⟨e,ce,σ,cs,q,cq,τ,_,run⟩ := restart_runs hr hu (le_refl 1) pt.1 four' ma
  have grow := root_grows hr
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  refine ⟨σ,cs.1,?_⟩
  filter_upwards [run,size.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 1),grow.eventually (eventually_ge_atTop (1 / θ)),
    grow.eventually (eventually_ge_atTop D),grow.eventually (eventually_ge_atTop (4 * a / c)),
    grow.eventually (eventually_ge_atTop (6 * a / q))] with k board hl hx big rad wide tall
  intro L n P three low
  let x := rootScale L
  have nl : 0 ≤ L := zero_le_one.trans hl
  have px : 0 < x := zero_lt_one.trans_le hx
  have root : L ^ (3 / 5 : ℝ) = x ^ 18 := (root_laws hl).2.1
  have wx : L ^ (1 / 5 : ℝ) = x ^ 6 := by
    rw [show x = rootScale L from rfl,rootScale,← Real.rpow_mul_natCast nl]
    norm_num
  obtain ⟨δ,p,σ',e',positive,hp,cap,_,sp,ep,clock,pw,_,_,_,_,_,_,_,_,_,_,_,runs⟩ :=
    board P three low
  obtain ⟨height,angles,⟨_,_,_,_,_,_,_,_,_,bundle⟩,_⟩ := clock
  obtain ⟨_,_,small,_,single⟩ :=
    clock_angles pa hx rad wide wx (cap_from_bundle bundle).1 height angles
  obtain ⟨sep,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,f,R,budget,_,_,_,_,fields⟩ := runs
  have cut : 3 * (2 * a / x ^ 12) ≤ q * (1 / x ^ 6) := by
    have key := (div_le_iff₀' cq.1).mp (tall.trans (le_self_pow₀ hx (by decide : 6 ≠ 0)))
    field_simp
    linarith only [key]
  have capW : P.waste ≤ M * x ^ 18 := by
    rw [← root]
    exact low.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (cs.2.trans (ce.2.trans pt.2))) (by positivity))
  exact uniform budget nl root hx big capW hp cap cq.1.le sep height single small cut
    ⟨sp.1.le,sp.2.trans (ep.2.trans ce.2)⟩ ⟨by positivity,η⟩ ⟨ce.1.le,ce.2⟩
    ⟨by positivity,ζ⟩ pw.1 (fun j => (fields j).2)

end SquarePacking.WastedSpace.SharpWaste.Gap
