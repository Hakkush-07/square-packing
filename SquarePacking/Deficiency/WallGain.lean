module

public import SquarePacking.Deficiency.WallVariation
public import SquarePacking.Deficiency.WallPeaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The local gain inequality on a sampled span

The phase comparison, two actual peak cutoffs, variation, high
profile and moving approximation all use the same retained pairs.
Only the low-to-high jump term remains to be priced by W16. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallGain

open WastedSpace.SharpWaste

open Filter Spans Charging WallShift PhysicalWindows
open WallPhase (Endpoint)
open WallEndpoints (left right horizon label_scales)

/-- The local comparison for either axis. In applications b₀ = a e, H = k e,
D₀ is the scale in the secant weight, and V is the local mass from
WallVariation.density. The W4 test is supplied by WallEndpoints.samples. -/
theorem local_gain (K D : ℝ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let u := E ^ (-1 / 6 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    let d := e ^ 2
    ∀ {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}, 0 ≤ L → P.waste ≤ E →
    let tile := P.pinwheelCompletion
    let l := left e
    let r := right L e
    ∀ {dir : TransportDirection} {W U Y ξ J A ρ γ b α η : ℝ} {I : Finset ℤ}
      {Q : ↥I → Tube tile δ} {R : ↥I → Work}
      {F : TransverseFlow (dir.sectionVelocity (capVelocity tile δ)) l},
      Grid F r W U Y e α β K J A ρ ξ D b γ I Q →
      0 < W → γ ≤ 1 / 10 → 0 ≤ ξ → profiles Q R l r K ρ η →
      ∀ {ν μ : ℝ}, longitudinal Q R W ν μ ≠ ∞ →
      ∀ {Z T X M : Set ℝ} {cost : ℝ → ℝ} {y t a c p q k σ τ H b₀ : ℝ},
      y ≤ t → 0 ≤ σ → 0 ≤ τ → MeasurableSet Z → MeasurableSet T →
      MeasurableSet X → MeasurableSet M →
      Endpoint tile dir δ d L k σ τ y p M Z → Endpoint tile dir δ d L k σ τ t q M T →
      (∀ z ∈ Icc a c, rowSpan z (C * E) ⊆ M) →
      (∀ z ∈ M, rowSpan z (1 / d) ⊆ Icc 0 L) →
      0 ≤ k * d → k * d ≤ δ → 3 * (k * d) ≤ μ → k * d ≤ H / 2 →
      0 < H → H ≤ 1 / 2 → 0 ≤ b₀ →
      EntryBudget tile δ dir F r cost →
      (∀ z ∈ Icc 0 L \ X, Safe F cost y (1 / d) u (1 / d * u) z) →
      (∀ z ∈ Icc 0 L \ X, ∃ i, ∀ x, move F y x z ∈ strip (Q i) x) →
      let g := magnitude tile δ (across dir)
      ∀ {w : Point → ℝ≥0∞} {V lam D₀ : ℝ} {joint : ℝ≥0∞},
      Measurable w → WallVariation.Along g w → Controlled (g ∘ Prod.swap) (w ∘ Prod.swap) →
      (∫⁻ a in Icc y t ×ˢ M, w a) ≤ ENNReal.ofReal V →
      2 * u ≤ lam → lam ≤ 1 → 0 < D₀ →
      let target := |q - p| * lam
      0 < target → target ≤ 1 / 8 →
      let h := shift (orient (across dir) q - orient (across dir) p) lam d
      let g₁ := g ∘ flight F y id
      let g₂ := g ∘ flight F y (fun z => z + h)
      (∀ N : Set Point, MeasurableSet N →
        (∀ z ∈ N, z.1 ∈ Icc (-10) (L + 10) ∧ z.2 ∈ Icc 0 L \ X ∧ z.2 + h ∈ Icc 0 L \ X ∧
          g₁ z ∈ Icc b₀ H ∧ g₂ z ∈ Icc b₀ H) →
        (∫⁻ z in N, ENNReal.ofReal |g₂ z - g₁ z|) ≤ joint) →
      ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Icc a c ∧
        volume (Icc a c \ S) ≤ 2 * (volume X + ENNReal.ofReal (6 * V / H)) ∧
        (∀ z ∈ S, z ∈ Icc 0 L \ X ∧ z + h ∈ Icc 0 L \ X) ∧
        (∀ z ∈ S, ∀ x ∈ Icc y t, g₁ (x,z) ∈ Icc 0 H ∧ g₂ (x,z) ∈ Icc 0 H) ∧
        let diff := ENNReal.ofReal (12 * |h|) * ENNReal.ofReal V
        let phase := ENNReal.ofReal (4 * u) * volume S +
          (ENNReal.ofReal (4 / (2 - lam)) *
            (ENNReal.ofReal (WallPhase.error σ τ u q) * volume (Icc a c) +
              2 * (volume X + volume Z + 3 * volume T)) + ENNReal.ofReal (4 / d))
        let peak := ENNReal.ofReal μ * volume S + ENNReal.ofReal (1 + u) *
          (ENNReal.ofReal (1 / 2) * WallPeaks.high Q R W μ y t M +
            ENNReal.ofReal (2 * ξ * ((diskArea 200).toReal * P.waste)))
        let travel := ENNReal.ofReal (1 + u) *
          ENNReal.ofReal ((2 * W + 2) * B * ((diskArea 200).toReal * P.waste))
        pairMass (Icc y t) S g₁ g₂ Spans.difference ≤ diff ∧
        ENNReal.ofReal target * volume S ≤
          ENNReal.ofReal (target / D₀) * peak +
            (ENNReal.ofReal (D₀ / 8 + b₀ / 2) * pairMass (Icc y t) S g₁ g₂ (jumpPart b₀) +
              (ENNReal.ofReal (2 * b₀ + 2 * H ^ 3) * diff +
                ENNReal.ofReal H * (joint + travel)) +
              (ENNReal.ofReal (1 / 4) * phase + ENNReal.ofReal (4 * target * H) * diff)) := by
  obtain ⟨C₁, pc, phase⟩ := WallPhase.sampled_gain K D
  obtain ⟨C₂, pd, enlarge⟩ := WallVariation.enlargement
  obtain ⟨B, _, pb, _, profile⟩ := WallProfiles.w17
  refine ⟨C₁ + C₂, B, by positivity, pb, ?_⟩
  filter_upwards [phase, profile K D, label_scales zero_lt_one 1 1] with E compare approx scale
  intro δ u e β d n L P hl waste tile l r dir W U Y ξ J A ρ γ b α η I Q R F grid
    pw sg nf data ν μ fin Z T X M cost y t a c p q k σ τ H b₀ order ns nt mz mt mx mm
    first last room inner nk bd low small ph sh nb budget safe follow g w V lam D₀ joint
    mw along lines mass ll sl pD target pt st h g₁ g₂ test
  obtain ⟨one,hp,cut,pu,su,_,_,_,pe,_⟩ := scale
  have pE : 0 < E := zero_lt_one.trans_le one
  have pi : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at cut
    unfold slopeCutoffAngle at cut
    linarith [Real.pi_pos]
  have dpos : 0 < d := sq_pos_of_pos pe
  have size : 1 / d ≤ E := by
    unfold d e
    rw [one_div,← Real.rpow_mul_natCast pE.le,← Real.rpow_neg pE.le]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  change 0 < u at pu
  have nl : 0 ≤ lam := le_trans (by positivity) ll
  have step : |h| = lam / d :=
    (signed_step dpos nl (orient (across dir) q - orient (across dir) p)).1
  have near : |h| ≤ 1 / d := step.le.trans (div_le_div_of_nonneg_right sl dpos.le)
  have large : 2 * (1 / d * u) ≤ |h| := by
    rw [step,show 2 * (1 / d * u) = 2 * u / d by ring]
    exact div_le_div_of_nonneg_right ll dpos.le
  have frame := (horizon hl e).2.2.2.2
  have early : l ≤ -10 := (frame (left_mem_Icc.mpr (by linarith only [hl]))).1
  have late : L + 10 ≤ r := (frame (right_mem_Icc.mpr (by linarith only [hl]))).2
  have hy : y ∈ Icc (-10) (L + 10) :=
    ⟨by linarith only [(first.time hl).1],by linarith only [(first.time hl).2]⟩
  have ht : t ∈ Icc (-10) (L + 10) :=
    ⟨by linarith only [(last.time hl).1],by linarith only [(last.time hl).2]⟩
  have pad₁ (z) (hz : z ∈ Icc a c) : rowSpan z (C₁ * E) ⊆ M :=
    fun v hv => room z hz ⟨by linarith only [hv.1,mul_pos pd pE],
      by linarith only [hv.2,mul_pos pd pE]⟩
  have pad₂ (z) (hz : z ∈ Icc a c) : rowSpan z (C₂ * E) ⊆ M :=
    fun v hv => room z hz ⟨by linarith only [hv.1,mul_pos pc pE],
      by linarith only [hv.2,mul_pos pc pE]⟩
  have inside (z) (hz : z ∈ Icc a c) : z ∈ Icc 0 L ∧ z + h ∈ Icc 0 L := by
    have m := inner z (pad₁ z hz ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right
      (by positivity)⟩)
    exact ⟨m ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by positivity)⟩,
      m ⟨by linarith only [(abs_le.mp near).1],by linarith only [(abs_le.mp near).2]⟩⟩
  obtain ⟨S,ms,sub,loss,pair,top,var⟩ := WallVariation.retained hl hp pi first budget
    (frame hy) (frame ht) pu su dpos near large ph nk small mx safe measurableSet_Icc mm inside
    (fun z hz x _ v hv => (enlarge P hl hp pi waste size F y z x hv near).1.trans (pad₂ z hz))
    mw mass along lines
  refine ⟨S,ms,sub,loss,pair,top,var,?_⟩
  have phaseCost := compare (P := P) (lam := lam) hl waste grid order ns nt mz mt mx
    first last pad₁ inner
    budget safe follow nl (by linarith only [sl]) ms sub pair
  obtain ⟨meas,nn,peak,total,path⟩ := WallPeaks.peaks (h := h) grid hl hp pi early late
    data pw sg nf fin first last nk bd low budget ms mm
    (fun z hz => safe _ (pair z hz).2) (fun z hz => follow _ (pair z hz).2)
    (fun z hz => pad₂ z (sub hz) (enlarge P hl hp pi waste size F y z t
      (a := z + h) (by simpa using near) near).2)
  have travel := path.trans (mul_le_mul_right ((approx (P := P) hl grid pw sg data).1) _)
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨_,_,flow⟩ := packing_flow
  have hv := (flow _ hd hp pi dir).1
  have cg : Continuous g :=
    ((field_regular hd hp pi).1.comp (across dir).physical.continuous).norm
  have mx₁ : Measurable g₁ := cg.measurable.comp (flight_measurable hv measurable_id)
  have mx₂ : Measurable g₂ := cg.measurable.comp (flight_measurable hv (measurable_id'.add_const h))
  have both := joint_bound mx₁ mx₂ measurableSet_Icc ms nb
    (fun z hz x hx => ⟨(top z hz x hx).1.2,(top z hz x hx).2.2⟩)
    (fun N mn ok => test N mn fun z hz =>
      ⟨Icc_subset_Icc hy.1 ht.2 (ok z hz).1,(pair _ (ok z hz).2.1).1,
        (pair _ (ok z hz).2.1).2,(ok z hz).2.2⟩)
  obtain ⟨lb,ub⟩ := gain_comparison (F := F) (P := WallPeaks.traceAt Q R F W y h)
    hd hp pi y t h ms meas pt st pD nb ph.le sh (fun z _ => nn z)
    (fun z hz x hx => ⟨peak z hz x hx,top z hz x hx⟩) phaseCost
  exact lb.trans (add_le_add (mul_le_mul_right total _) (add_le_add
    (ub.trans (add_le_add le_rfl (add_le_add (mul_le_mul_right var _)
      (mul_le_mul_right (add_le_add both travel) _))))
    (add_le_add le_rfl (mul_le_mul_right var _))))

end SquarePacking.Deficiency.WallGain
