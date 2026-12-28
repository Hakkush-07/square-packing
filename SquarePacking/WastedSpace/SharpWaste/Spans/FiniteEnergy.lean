module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaleLimit
public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaledJump
public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaledEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A span test from the actual energy and return inequalities

The tolerance covers both the initial loss of energy and the
uniform error after division. There is no assumed limit for any
of the three normalized charges.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

structure Parameters (x ε s B T η σ Z k C U V M : ℝ) : Prop where
  pos : 0 < x
  eps : 0 < ε
  shift : 0 < s
  cap : 0 ≤ B
  var : 0 < T
  angle : 0 < η
  energy : 0 < σ
  loss : 5 * σ ≤ tolerance ε / 4
  width : 0 ≤ Z
  stage : 0 ≤ k
  short : 0 ≤ C
  missing : 0 ≤ U
  long : 0 ≤ V
  waste : 0 ≤ M
  small : s * (2 * M + 2 * ε) ≤ 1 / 4
  fee : phaseFee x (B / x ^ 6) ≤ 1 / 2

structure Accuracy (x ε s B T η σ Z k C U V M : ℝ) : Prop
    extends Parameters x ε s B T η σ Z k C U V M where
  room : Within ε M (fullEnergy s B T η (4 * σ / η ^ 2) Z k C U V M (1 / x))
    (tolerance ε / 4)

theorem normalized_energy {x ε s B T η σ Z k C U V M : ℝ}
    (a : Parameters x ε s B T η σ Z k C U V M)
    {A δ ξ waste r d u : ℝ} (pd : 0 < d) (nu : 0 ≤ u) {peak mass jump : ℝ≥0∞}
    (ha : A ∈ Icc ε (2 * M + 2 * ε)) (cut : δ ≤ 1 / x) (fee : ξ ≤ s)
    (nw : 0 ≤ waste) (low : waste ≤ M * x ^ 18)
    (bill : (peak + mass) / ENNReal.ofReal (x ^ 18) ≤ ENNReal.ofReal (2 * M + ε))
    (energy : ENNReal.ofReal (s * x ^ 12) * ENNReal.ofReal (2 * (1 - r) - 5 * σ) ≤
      separateBudget x (s * x ^ 12) (s * A) d u s B (s ^ 2) η σ ξ waste V peak jump)
    (back : 2 * jump ≤ jumpBudget x (s * x ^ 12) B T η σ Z k δ C U s waste mass) :
    2 * (1-r) - 5*σ ≤ separateEnergy d u (1 / x) s B (4 * σ / η ^ 2) V M A
      (normalized (x ^ 18) peak) (scaledJump (1 / x) s B T η (4 * σ / η ^ 2) Z k C U M
        (normalized (x ^ 18) mass)) := by
  have px := a.pos
  have pe : 0 < x ^ 18 := by positivity
  have pos := a.eps.trans_le ha.1
  have limit : 0 ≤ 2 * M + ε := add_nonneg (mul_nonneg (by norm_num) a.waste) a.eps.le
  have f := finite_charge pe limit ((ENNReal.div_le_div_right
    (show peak ≤ peak + mass from le_add_right le_rfl) _).trans bill)
  have v := finite_charge pe limit ((ENNReal.div_le_div_right
    (show mass ≤ peak + mass from le_add_left le_rfl) _).trans bill)
  let P := peak.toReal / x ^ 18
  let N := mass.toReal / x ^ 18
  have np : 0 ≤ P := div_nonneg ENNReal.toReal_nonneg pe.le
  have nn : 0 ≤ N := div_nonneg ENNReal.toReal_nonneg pe.le
  have eq : peak.toReal = P * x ^ 18 := (div_mul_cancel₀ _ pe.ne').symm
  have eq' : mass = ENNReal.ofReal (N * x ^ 18) := by
    rw [show N * x ^ 18 = mass.toReal from div_mul_cancel₀ _ pe.ne',ENNReal.ofReal_toReal v.1]
  have ns : 0 ≤ 4 * σ / η ^ 2 := div_nonneg (mul_nonneg (by norm_num) a.energy.le) (sq_nonneg _)
  have j := scaledJump_nn (by positivity : 0 ≤ 1 / x) a.shift a.cap a.var a.angle ns
    a.width a.stage a.short a.missing a.waste nn
  have b := jump_scale_le px a.shift a.cap a.var a.angle a.energy.le a.width a.stage
    a.short a.missing a.waste nn cut low eq' back
  rw [f.2.2,v.2.2]
  exact energy_scale_le px a.shift a.cap ns a.long a.waste pos np j pd nu eq rfl nw low fee energy b

theorem finite_energy {x ε s B T η σ Z k C U V M : ℝ}
    (a : Accuracy x ε s B T η σ Z k C U V M)
    {A δ ξ waste r : ℝ} {peak mass jump : ℝ≥0∞}
    (ha : A ∈ Icc ε (2 * M + 2 * ε)) (cut : δ ≤ 1 / x) (fee : ξ ≤ s)
    (nw : 0 ≤ waste) (low : waste ≤ M * x ^ 18)
    (bill : (peak + mass) / ENNReal.ofReal (x ^ 18) ≤ ENNReal.ofReal (2 * M + ε))
    (energy : ENNReal.ofReal (s * x ^ 12) * ENNReal.ofReal (2 * (1 - r) - 5 * σ) ≤
      pathBudget x (s * x ^ 12) (s * A) (distance A) s B (s ^ 2) η σ ξ waste V peak jump)
    (back : 2 * jump ≤ jumpBudget x (s * x ^ 12) B T η σ Z k δ C U s waste mass) :
    SpanTest r ε A (x ^ 18) (peak + mass) := by
  have px := a.pos
  have pe : 0 < x ^ 18 := by positivity
  have pos := a.eps.trans_le ha.1
  have limit : 0 ≤ 2 * M + ε := add_nonneg (mul_nonneg (by norm_num) a.waste) a.eps.le
  have sum := normal_sum (le_refl (peak + mass)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bill)
  have u := finite_charge pe limit ((ENNReal.div_le_div_right
    (show peak ≤ peak + mass from le_add_right le_rfl) _).trans bill)
  have v := finite_charge pe limit ((ENNReal.div_le_div_right
    (show mass ≤ peak + mass from le_add_left le_rfl) _).trans bill)
  have e := normalized_energy a.toParameters (distance_pos pos) (distance_pos pos).le
    ha cut fee nw low bill energy back
  have hi := e.trans (a.room A ha (normalized (x ^ 18) peak)
    ⟨ENNReal.toReal_nonneg,by rw [u.2.2]; exact u.2.1⟩
    (normalized (x ^ 18) mass) ⟨ENNReal.toReal_nonneg,by rw [v.2.2]; exact v.2.1⟩).le
  have cost := mul_le_mul_of_nonneg_left sum (mul_nonneg pos.le (price_pos pos).le)
  unfold SpanTest
  linarith only [hi,cost,a.loss]

end SquarePacking.WastedSpace.SharpWaste.Spans
