module

public import SquarePacking.Deficiency.WallPrice.Residual
public import SquarePacking.Deficiency.WallGain
public import SquarePacking.Deficiency.WallJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a packing to one priced span

Use the two grids at once for the mask. The proof starts with
WallEndpoints.samples and takes the variation density from the
same axis as the long profiles. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter Spans Charging PhysicalWindows WallShift WallReturn
open WallEndpoints (label_scales left right horizon)
open WallPhase (Endpoint)

/-- All admissible spans on either axis at one scale. The constants
may depend on the fixed cutoff and grid parameters. -/
def Priced (w : ℝ → ℝ) (γ s τ α Y err K D C B C₁ V E : ℝ) :=
    let δ := E ^ (-1 / 12 : ℝ)
    let u := E ^ (-1 / 6 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    let d := e ^ 2
    let β := E ^ (-1 / 8 : ℝ)
    let W := E ^ (1 / 8 : ℝ)
    let U := E ^ (1 / 9 : ℝ)
    let lam := s ^ 4
    let h := lam / d
    let H := e / s ^ 2
    ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → P.waste ≤ E →
    let tile := P.pinwheelCompletion
    let l := left e
    let r := right L e
    ∀ {F : Flows tile δ l} {dir : TransportDirection} {ξ J A ρ b η : ℝ}
      {I I₁ I₂ : Finset ℤ} {Q : ↥I → Tube tile δ} {R : ↥I → Work}
      {Q₁ : ↥I₁ → Tube tile δ} {Q₂ : ↥I₂ → Tube tile δ},
      Grid (F .vertical) r W U Y e α β K J A ρ ξ D b γ I₁ Q₁ →
      Grid (F .horizontal) r W U Y e α β K J A ρ ξ D b γ I₂ Q₂ →
      Grid (F dir) r W U Y e α β K J A ρ ξ D b γ I Q →
      profiles Q R l r K ρ η →
      ∀ {ν μ M cap v B₀ : ℝ}, longitudinal Q R W ν μ ≠ ∞ →
      22 ≤ γ * U → 0 < ξ → 0 < M → H ≤ cap → cap + ξ * e ≤ v ^ 2 →
      ∀ {energy : ℝ}, (∫⁻ z, ENNReal.ofReal (min ‖capField tile δ z‖ (v ^ 2) ^ 2)) ≤
        ENNReal.ofReal energy →
      let axis := across dir
      let g := magnitude tile δ axis
      let resp := response (Sum.elim Q₁ Q₂) (shortFamily F w U h B₀ ξ (e * U)) l r U M cap axis
      ∀ {f : Point → ℝ≥0∞}, Measurable f → WallVariation.Along g f →
      Controlled (g ∘ Prod.swap) (f ∘ Prod.swap) → (∫⁻ p, f p) ≠ ∞ →
      ∀ {Z T O : Set ℝ} {y t p q k σ θ a c a' c' : ℝ} {m : ℕ},
      y ≤ t → 0 ≤ σ → 0 ≤ θ → MeasurableSet Z → MeasurableSet T →
      let I₀ := Icc a c
      let G := Icc a' c'
      let J₀ := WallReturn.heights a' c' h m
      Endpoint tile dir δ d L k σ θ y p G Z → Endpoint tile dir δ d L k σ θ t q G T →
      0 ≤ k * d → k * d ≤ δ → 3 * (k * d) ≤ μ → k * d ≤ H / 2 → H ≤ 1 / 2 →
      (∀ z ∈ I₀, rowSpan z (C * E) ⊆ G) → 0 < m → J₀ ⊆ O →
      (∀ z ∈ O, rowSpan z (1 / d) ⊆ Icc 0 L) →
      let z := |q - p|
      s ^ 2 ≤ z → z * s ^ 2 ≤ 1 →
      let D₀ := Real.sqrt (8 * z)
      let len := volume I₀
      let bad := ENNReal.ofReal (err * (E / e))
      let mass := ∫⁻ a in Icc y t ×ˢ G, f a
      let high := WallPeaks.high Q R W μ y t G
      let pay := ∫⁻ a in Icc y t ×ˢ J₀, resp a
      let floor := ENNReal.ofReal (2 * ξ * ((diskArea 200).toReal * P.waste))
      let joint := ENNReal.ofReal (err * P.waste / d)
      let travel := ENNReal.ofReal (1 + u) *
        ENNReal.ofReal ((2 * W + 2) * B * ((diskArea 200).toReal * P.waste))
      let phase := ENNReal.ofReal (4 * u) * len +
        (ENNReal.ofReal (4 / (2 - lam)) *
          (ENNReal.ofReal (WallPhase.error σ θ u q) * len +
            2 * (bad + volume Z + 3 * volume T)) + ENNReal.ofReal (4 / d))
      let translation := ENNReal.ofReal (C₁ * U * P.waste)
      let total := translation +
        ENNReal.ofReal ((ξ * e)⁻¹) * ENNReal.ofReal energy
      let dist := (ENNReal.ofReal (2 * (2 * δ * h)) + ENNReal.ofReal (2 * (2 * (1 / d * u)))) *
        ENNReal.ofReal (V * P.waste)
      let rate := (2 * ξ + (1 / s ^ 2 + 1) / M + τ) / s ^ 2
      let extra := displacement u rate H (ENNReal.ofReal (err * E ^ 2)) len
        (ENNReal.ofReal (12 * h) * mass) (fee F axis h (2 * δ) cap J₀) (total / (2 * m))
        ((translation + ENNReal.ofReal cap * flux F axis h) + dist)
      ENNReal.ofReal (4 * D₀) * len ≤
        ENNReal.ofReal (E / e) * (∫⁻ a in O, account Q R W μ resp f s h E y t a) +
          residual s z D₀ e u μ len bad high pay mass floor extra joint travel phase

/-- The physical price of a nonzero change of slope. Pairs abandoned
by the endpoint tests are accounted for at the prescribed tolerance.
Both signs pay the same response, on the same enlarged interval. -/
theorem physical {w : ℝ → ℝ} {γ ε s τ : ℝ} (weight : Weight w γ ε)
    (ps : 0 < s) (small : 3 * s ≤ 1) (pt : 0 < τ) :
    ∃ α₀ > (0 : ℝ), ∀ {α Y err : ℝ}, 0 < α → α ≤ α₀ → 10 ≤ Y → 0 < err →
    ∀ K D : ℝ, ∃ C B C₁ V : ℝ, 0 < C ∧ 0 < B ∧ 0 < C₁ ∧ 0 < V ∧
    ∀ᶠ E : ℝ in atTop,
      Priced w γ s τ α Y err K D C B C₁ V E := by
  have sa : s ^ 2 ≤ 3 / 4 := by nlinarith
  have sl : s ^ 4 ≤ 1 := pow_le_one₀ ps.le (by linarith)
  obtain ⟨α₀, pa, sample⟩ := WallEndpoints.samples weight (sq_pos_of_pos ps) sa
    (by positivity : 0 ≤ 1 / s ^ 2) pt
  obtain ⟨C₁, V, pc₁, pv, jump⟩ := WallJump.w16
  obtain ⟨C₂, pc₂, moveBound⟩ := WallVariation.enlargement
  refine ⟨α₀, pa, ?_⟩
  intro α Y err pos tol big per K D
  obtain ⟨C, B, pc, pb, gain⟩ := WallGain.local_gain K D
  refine ⟨C + C₂, B, C₁, V, by positivity, pb, pc₁, pv, ?_⟩
  have slow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul 2
  rw [mul_zero] at slow
  simp only [← neg_div] at slow
  filter_upwards [gain, sample pos tol big per, label_scales zero_lt_one 1 Y,
    slow.eventually (ge_mem_nhds (by positivity : 0 < s ^ 4))] with E gain sample scales slow
  unfold Priced
  intro δ u e d β W U lam h H n L P hl waste tile l r F dir ξ J A ρ b η I I₁ I₂ Q R Q₁ Q₂
    grid₁ grid₂ grid data ν μ M cap v B₀ long wide px pM cover capSize energy moment
    axis g resp f mf along lines finite Z T O y t p q k σ θ a c a' c' m order ns nt mz mt I₀ G J₀
    first last nk bound low tiny sh room pm inside board z lo hi D₀ len bad mass high pay
    floor joint travel phase translation total dist rate extra
  obtain ⟨one, hp, cut, pu, su, _, _, _, pe, _⟩ := scales
  have pE := zero_lt_one.trans_le one
  have pi : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at cut
    unfold slopeCutoffAngle at cut
    linarith [Real.pi_pos]
  change 0 < e at pe
  change 0 < u at pu
  have pw : 0 < W := Real.rpow_pos_of_pos pE _
  have pU : 0 < U := Real.rpow_pos_of_pos pE _
  have pd : 0 < d := sq_pos_of_pos pe
  have ph : 0 < H := by positivity
  have pz : 0 < z := (sq_pos_of_pos ps).trans_le lo
  have pD : 0 < D₀ := by positivity
  have Dsq : D₀ ^ 2 = 8 * z := Real.sq_sqrt (by positivity)
  have short := (jump_scale ps small lo hi pD Dsq).2.2.2.2.le
  have step : 1 / d ≤ E := by
    unfold d e
    rw [one_div, ← Real.rpow_mul_natCast pE.le, ← Real.rpow_neg pE.le]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  let shift₀ := shift (orient axis q - orient axis p) lam d
  have size : |shift₀| = h := (WallShift.signed_step pd (by positivity : 0 ≤ lam) _).1
  have near : |shift₀| ≤ 1 / d := size.le.trans (div_le_div_of_nonneg_right sl pd.le)
  have smaller : Icc (-5 : ℝ) (L + 5) ⊆ Icc (-10) (L + 10) :=
    Icc_subset_Icc (by norm_num) (by linarith)
  have hy := smaller (first.time hl)
  have ht := smaller (last.time hl)
  have frame := (horizon hl e).2.2.2.2
  obtain ⟨X, N, mx, mn, lost, miss, ⟨cost, budget, safe⟩, follow, test, read⟩ :=
    sample P hl waste F dir y hy
  have pad (x) (hx : x ∈ I₀) : rowSpan x (C * E) ⊆ G := fun v hv =>
    room x hx ⟨by linarith only [hv.1, mul_pos pc₂ pE], by linarith only [hv.2, mul_pos pc₂ pE]⟩
  have nH : 0 < h := by positivity
  have wider : G ⊆ J₀ := by
    unfold J₀ WallReturn.heights
    exact Icc_subset_Icc (sub_le_self _ (by positivity)) (le_add_of_nonneg_right (by positivity))
  have inner (x) (hx : x ∈ G) := board x (inside (wider hx))
  have fin : mass ≠ ∞ := ne_top_of_le_ne_top finite (setLIntegral_le_lintegral _ _)
  have hEq : 1 / s ^ 2 * e = H := by unfold H; ring
  have pair := fun (N : Set Point) (mn : MeasurableSet N) => test mn near
  rw [hEq] at pair
  change 2 * u ≤ lam at slow
  obtain ⟨S, ms, sub, omitted, kept, top, change, lower⟩ :=
    gain (joint := joint) hl waste grid pw weight.narrow px.le data long order ns nt mz mt mx
      measurableSet_Icc
      first last pad inner nk bound low tiny ph sh (by positivity : 0 ≤ s ^ 2 * e)
      budget safe (follow grid) mf along lines (ENNReal.ofReal_toReal fin).ge
      slow sl (mul_pos pD pe) (mul_pos pz (by positivity : 0 < lam)) short pair
  have ext (x) (hx : x ∈ S) (time : ℝ) (_ : time ∈ Icc y t) :
      move (F dir) y time (x + shift₀) ∈ G := by
    have enlarged := (moveBound P hl hp pi waste step (F dir) y x time
      (a := x + shift₀) (h := 0) (by simpa using near) (by simpa using (one_div_pos.mpr pd).le)).1
    have move_in : move (F dir) y time (x + shift₀) ∈ rowSpan x (C₂ * E) :=
      enlarged (by simp [rowSpan])
    exact room x (sub hx) ⟨by linarith only [move_in.1, mul_pos pc pE],
      by linarith only [move_in.2, mul_pos pc pE]⟩
  have live (x) (hx : x ∈ J₀) : x ∈ Icc l r ∧ x + h ∈ Icc l r := by
    have inBoard (z) (hz : z ∈ rowSpan x (1 / d)) : z ∈ Icc l r := by
      obtain ⟨le, ge⟩ := board x (inside hx) hz
      exact frame ⟨by linarith, by linarith⟩
    have lenStep : h ≤ 1 / d := size.symm.le.trans near
    exact ⟨inBoard _ ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩,
      inBoard _ ⟨by linarith, by linarith⟩⟩
  have safePair (x) (hx : x ∈ S) := And.intro (safe x (kept x hx).1) (safe _ (kept x hx).2)
  have detect (x) (hx : x ∈ S) (b) (hb : b ∈ Icc y t) (boardX : b ∈ Icc 0 L)
      (out : (b, x + shift₀) ∉ N)
      (hit : 2 * (s ^ 2 * e) ≤ g (flight (F dir) y (fun a => a + shift₀) (b, x))) :
      let z := flight (F dir) y (fun a => a + shift₀) (b, x)
      free (Sum.elim Q₁ Q₂) l r U axis z ∧ g z - rate * (s ^ 2 * e) ≤
        endpoint tile δ (fun a => w (a / U)) U (U - 12) (∫ a, w a) ξ (e * U) M cap axis z := by
    intro z
    have highZ : g z ≤ H := (top x hx b hb).2.2
    have range : g z ∈ Icc (2 * s ^ 2 * e) (1 / s ^ 2 * e) :=
      ⟨by rw [mul_assoc]; exact hit, highZ.trans_eq hEq.symm⟩
    obtain ⟨ok, pay⟩ := read grid₁ grid₂ (b, x + shift₀) ⟨boardX, (kept x hx).2⟩ out range
    refine ⟨ok, ?_⟩
    rw [show rate * (s ^ 2 * e) = (2 * ξ + (1 / s ^ 2 + 1) / M + τ) * e by
      unfold rate; field_simp]
    exact pay px.le pM (highZ.trans cover)
  have live' : ∀ z ∈ WallReturn.heights a' c' |shift₀| m, z ∈ Icc l r ∧ z + |shift₀| ∈ Icc l r := by
    rw [size]
    exact live
  have w16 := jump P hl hp pi weight pU wide px pe pM (ph.le.trans cover)
    capSize moment (linked grid₁ grid₂ axis) budget (frame hy) (frame ht)
    (Icc_subset_Icc (first.time hl).1 (last.time hl).2) pu su (one_div_pos.mpr pd)
    near (by positivity : 0 ≤ s ^ 2 * e) (by positivity : 0 ≤ rate) ms mn
    safePair ext top detect pm live' B₀
  have same : flux F axis shift₀ = flux F axis h := by
    unfold flux
    rw [size, abs_of_pos nH]
  rw [same, size] at w16
  have smooth : ContDiff ℝ 1 (fun y => w (y / U)) :=
    (weight.smooth.of_le (by norm_num)).comp (contDiff_id.div_const _)
  have mr : Measurable resp := response_measurable (P.pinwheelCompletion_disjoint hl hl)
    hp pi F smooth U h (U - 12) (∫ x, w x) (B₀ / U) ξ (e * U) M cap axis
  change |shift₀| = lam / d at size
  have change' := change
  have lower' := lower
  rw [size, ENNReal.ofReal_toReal fin] at change' lower'
  have paid := combine (Q := Q) (T := R) (W := W) (μ := μ) ps small lo hi pD Dsq pe pE pu.le
    mr mf inside (wider.trans inside) ms sub fin omitted change' w16 lower'
  apply paid.trans
  apply add_le_add le_rfl
  apply residual_mono lost
  · unfold extra displacement
    gcongr
  · unfold phase
    change volume X ≤ bad at lost
    have sublen : volume S ≤ len := measure_mono sub
    gcongr

end SquarePacking.Deficiency.WallPrice
