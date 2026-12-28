module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StretchScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An arbitrarily small physical transport cost on the chosen scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Filter Real

/-- Choose the stride at fixed d. The covering multiplicity may be
chosen afterwards, as long as it stays bounded in the board limit. -/
theorem transport_small {a S W err : ℝ} {d : ℕ}
    (pa : 0 < a) (ps : 0 < S) (nw : 0 ≤ W) (pe : 0 < err) (pd : 0 < d) :
    ∀ᶠ stride : ℕ in atTop, ∀ K ≥ (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      let m := stride * d
      let η := 10 * (S + 1) / m
      ∀ {n : ℕ} {L δ p τ clip : ℝ} (P : Packing (Fin n) L L),
      L = x ^ 30 → 0 < δ → δ ≤ slopeCutoffAngle → 0 < p →
      p * x ^ 6 ≤ 2 * √(2 * a) → τ ∈ Ioc 0 (1 / (m * a)) → clip ≤ 1 →
      P.waste ≤ W * x ^ 18 →
      ∀ I : Finset ℕ, I.card * (stride / (m : ℝ)) ≤ 2 * (a / x ^ 12 * (S * x ^ 24)) →
      BandMesh.transportCost P δ (η * x ^ 24) (τ * x ^ 12) p (4 * a / x ^ 12) clip K I ≤
        ENNReal.ofReal (err * x ^ 24) := by
  obtain ⟨V,pv,flux⟩ := total_flux
  let J := 2 * a * S * d
  let C := 4608 * J * a * (10 * (S + 1))
  have grow : Tendsto (fun k : ℕ => ((k * d : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k pd) tendsto_id)
  filter_upwards [eventually_gt_atTop 0,grow.eventually (eventually_ge_atTop (1 / a)),
    grow.eventually (eventually_ge_atTop (C / (err / 2)))] with stride pk fine large
  intro K nk
  let B := 18 * J * stretchFactor a + (9 * V + 2 * phaseConstant * K) * W
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (B / (err / 2))]
    with x hx size
  intro m η n L δ p τ clip P scale hp hs pp tilt time cap mass I count
  have px := zero_lt_one.trans_le hx
  have pm : 0 < (m : ℝ) := by unfold m; positivity
  have unit : τ ≤ 1 := time.2.trans ((div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀ pa).mp fine |>.trans_eq (one_mul _).symm))
  have ht : 4608 * J * a * η ≤ err / 2 := by
    rw [show 4608 * J * a * η = C / m by unfold η C; ring]
    exact (div_le_iff₀ pm).mpr (((div_le_iff₀ (by positivity)).mp large).trans_eq (mul_comm ..))
  have hb : B ≤ x ^ 6 * (err / 2) :=
    (div_le_iff₀ (by positivity)).mp (size.trans (le_self_pow₀ hx (by decide)))
  have hl : 0 ≤ L := by rw [scale]; positivity
  have cut : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have many : (I.card : ℝ) ≤ J * x ^ 12 := by
    rw [show (stride : ℝ) / m = 1 / d by unfold m; push_cast; field_simp,
      ← mul_div_assoc,mul_one] at count
    apply ((div_le_iff₀ (by positivity)).mp count).trans_eq
    unfold J
    field_simp
  apply (transport_scale hx scale pa pp tilt (by unfold η; positivity) time.1.le unit
    (by unfold J; positivity) pv.le nw nk cap mass many (flux P hl hp cut .vertical)).trans
  apply ENNReal.ofReal_le_ofReal
  change B * x ^ 18 + 4608 * J * a * η * x ^ 24 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg px.le 18),
    mul_le_mul_of_nonneg_right ht (pow_nonneg px.le 24)]

end SquarePacking.WastedSpace.SharpWaste.Gap
