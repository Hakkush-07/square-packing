module

public import SquarePacking.WastedSpace.SharpWaste.Spans.RetainPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both initial marginals of a path pair

The second starting map may use either displacement on the
positive sign group. The other group uses the opposite one.
The same transport lemma then applies to either coordinate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

structure LaunchMap (F : ℝ → ℝ) (G : Set ℝ) (p : ℝ) : Prop where
  measurable : Measurable F
  image : MeasurableSet (F '' G)
  step : ∀ z ∈ G, |F z - z| = p ∨ F z = z
  integral : ∀ q : ℝ → ℝ≥0∞, Measurable q → (∫⁻ z in G, q (F z)) ≤ ∫⁻ z in F '' G, q z

theorem launch_id {G : Set ℝ} (mg : MeasurableSet G) (p : ℝ) : LaunchMap id G p := by
  refine ⟨measurable_id,by simpa,fun _ _ => .inr rfl,?_⟩
  intro q _
  rw [image_id]
  exact le_rfl

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

theorem signShift_step (u : ℝ → ℝ) (h z : ℝ) : |signShift u h z - z| = |h| := by
  unfold signShift
  split <;> simp

theorem launch_shift {J₀ : ℝ} (line : SampleLine u g w S x a b T η ε σ L J₀)
    (px : 0 < x) (ph : 0 < η) (mg : MeasurableSet G) (sub : G ⊆ S)
    {l : ℝ} (le : |l| = p) (sm : p ≤ J₀) : LaunchMap (signShift u l) G p := by
  have move := le.trans_le sm
  have mf := line.measurable_shift l
  have mi := mg.image_of_measurable_injOn mf ((line.inj px ph move).mono sub)
  refine ⟨mf,mi,fun z _ => .inl ((signShift_step u l z).trans le),?_⟩
  intro q mq
  rw [← lintegral_indicator mi]
  apply le_trans _ (line.shift_integral px ph move (mq.indicator mi))
  apply le_trans _ (lintegral_mono_set sub)
  exact setLIntegral_mono' mg fun z hz => (indicator_of_mem (mem_image_of_mem _ hz) q).symm.le

variable {F : ℝ → ℝ}

theorem PathData.safe_image (data : PathData f u cost S G x y a p σ H)
    (start : LaunchMap F G p) (t) (ht : t ∈ F '' G) :
    Safe f.flow cost y p H (p / x) t := by
  obtain ⟨z,hz,rfl⟩ := ht
  exact (data.members hz (start.step z hz)).1

theorem PathData.marginal (data : PathData f u cost S G x y a p σ H)
    (start : LaunchMap F G p) (hy : y ∈ Icc s r) (nn : 0 ≤ H)
    {t : ℝ} (ht : t ∈ Icc s r) {q : ℝ → ℝ≥0∞} (mq : Measurable q) :
    (∫⁻ z in G, q (move f.flow y t (F z))) ≤ ENNReal.ofReal (1 + 4 * H) * ∫⁻ z, q z := by
  have c : Continuous f.flow.label := continuous_iff_continuousAt.mpr
    fun p => (f.flow.hasFDerivAt_label data.smooth p).continuousAt
  have m : Measurable (move f.flow y t) :=
    (f.flow.continuous_position.comp (continuous_const.prodMk
      (c.comp (continuous_id'.prodMk continuous_const)))).measurable
  exact (start.integral (fun z => q (move f.flow y t z)) (mq.comp m)).trans
    (safe_marginal data.budget data.smooth hy start.image (data.safe_image start)
      nn data.small ht q)

theorem PathData.labels_integral (data : PathData f u cost S G x y a p σ H)
    (start : LaunchMap F G p) (hy : y ∈ Icc s r) {q : ℝ → ℝ≥0∞} (mq : Measurable q) :
    (∫⁻ z in G, q (f.flow.label (F z,y))) ≤ ENNReal.ofReal (1 + H) * ∫⁻ z, q z := by
  have c : Continuous f.flow.label := continuous_iff_continuousAt.mpr
    fun p => (f.flow.hasFDerivAt_label data.smooth p).continuousAt
  exact (start.integral (fun z => q (f.flow.label (z,y)))
    (mq.comp (c.comp (continuous_id'.prodMk continuous_const)).measurable)).trans
    (safe_label data.budget data.smooth hy start.image (data.safe_image start) q)

end SquarePacking.WastedSpace.SharpWaste.Spans
