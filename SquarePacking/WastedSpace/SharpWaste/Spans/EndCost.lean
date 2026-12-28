module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The profile cap at the sampled end of every long window

If even one profile exceeds the split threshold at a regular
sample, all its entering labels contribute to the material error.
Charge these bad times before selecting the row or column.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

theorem uncut_cont {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H : ℝ}
    {Q : Tube tile δ} {R : Work} (data : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) : Continuous (uncut Q R) := by
  have cf := sectionAngle_smooth hd hp Q.d
  have cm : Continuous Q.mean := continuous_wallMean _ _ data.weight.toSectionWeight cf.continuous
  exact continuous_patched data.slabs.separated (cm.sub continuous_const).abs

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
variable {R : ↥f.grid → Work} {μ : ℝ}

def overshoot (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (R : ↥f.grid → Work) (μ : ℝ) (i : ↥f.grid) :=
  {y ∈ Icc 0 L | μ < uncut (f.large i) (R i) y ∧
    ∀ z, |traceLine P.pinwheelCompletion δ (across d) y z| ≤ μ / 2}

theorem overshoot_measurable (hl : 0 ≤ L) (hp : 0 < δ) (i : ↥f.grid)
    {η κ B H : ℝ} (data : (f.large i).Ready (R i) ρ η κ B H) :
    MeasurableSet (overshoot f R μ i) := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cls : IsClosed {y | ∀ z, |traceLine P.pinwheelCompletion δ (across d) y z| ≤ μ / 2} := by
    rw [ofPred_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_le _ continuous_const
    exact ((contDiff_signedField _ hd hp).continuous.comp
      ((across d).physical.continuous.comp (continuous_id'.prodMk continuous_const))).abs
  exact measurableSet_Icc.inter ((measurableSet_lt measurable_const
    (uncut_cont data hd hp).measurable).inter cls.measurableSet)

theorem overshoot_cost (source : GridSource f) (pw : 0 < W)
    (near : ∀ i, Icc 0 L ⊆ Icc (R i).first (R i).last)
    (time : Icc 0 L ⊆ Icc s r) (i : ↥f.grid)
    (mi : MeasurableSet (overshoot f R μ i)) :
    ENNReal.ofReal (W * (μ / 2)) * volume (overshoot f R μ i) ≤
      ∫⁻ z in labels W i, pathLoss (magnitude P.pinwheelCompletion δ d)
        (f.large i) (R i) (fun t => f.flow.position t z) := by
  let A := overshoot f R μ i
  rw [ENNReal.ofReal_mul pw.le,mul_assoc,
    show ENNReal.ofReal W = volume (labels W i) by rw [labels,Real.volume_Ioo,cell_width],
    mul_comm,← setLIntegral_const,← setLIntegral_const]
  apply setLIntegral_mono' measurableSet_Ioo
  intro z hz
  apply le_trans _ (lintegral_mono_set (show A ⊆ Icc (R i).first (R i).last from
    fun _ m => near i m.1))
  apply setLIntegral_mono' mi
  intro t ht
  have ok : OnGrid f t (f.flow.position t z) := ⟨i,by rwa [f.flow.label_position]⟩
  have eq := source _ _ ok t (time ht.1)
  have step : move f.flow t t (f.flow.position t z) = f.flow.position t z := by
    rw [move,f.flow.label_position]
  dsimp only at eq
  rw [step] at eq
  have low : magnitude P.pinwheelCompletion δ d (f.flow.position t z,t) ≤ μ / 2 := by
    rw [eq]
    have q := ht.2.2 (f.flow.position t z)
    cases d <;> exact q
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (by linarith [ht.2.1]) (neg_le_abs _)

end SquarePacking.WastedSpace.SharpWaste.Spans
