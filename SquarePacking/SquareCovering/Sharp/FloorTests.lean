module

public import SquarePacking.SquareCovering.Sharp.AnchorPayment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform row tests at the scale of a single window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

/-- The two floors can be arbitrarily small fractions of their local scales.
Here b is the actual swept excess for long windows and the width times e
for a restarted window. In particular b may vanish. -/
theorem floor_tests {K C A γ ρ η κ R f : ℝ} (pk : 0 < K) (pc : 0 < C)
    (pa : 0 < A) (pg : 0 < γ) (sg : γ ≤ 1 / 10) (pr : 0 < ρ)
    (ph : 0 < η) (pu : 0 < κ) (pR : 0 < R) (pf : 0 < f) :
    ∃ y > (0 : ℝ), ∀ δ ∈ Ioc 0 y, ∃ b₀ > (0 : ℝ),
      ∀ {b E Z h σ I : ℝ}, b ∈ Icc 0 b₀ → E ∈ Icc 0 (R * b) → Z ∈ Icc 0 (R * b) →
      10 ≤ γ * h → 1 ≤ h * y → h * b ≤ 1 → h * |σ| ≤ R * b →
      I ≤ y * (h * b) → paymentTests K C A δ γ ρ η κ E Z h σ I (f * b) := by
  have kv := variation_nonneg
  let a := 8 * R + (392 * kernelVariation * K + 72 * K + 256 / ρ) * R
  let D := rowError a ρ
  let J := 3 / γ
  let H := C * R * (1 + (2 * R + A * R + R))
  have na : 0 ≤ a := by unfold a; positivity
  have nd : 0 ≤ D := by unfold D rowError; positivity
  have pj : 0 < J := by unfold J; positivity
  have nh : 0 ≤ H := by unfold H; positivity
  let M := 4 * (J * (4 * D) + 2 * (J * (1 + H + 12 * D + R) +
      2 * D * (8 * D + 2 * R) + (J + 12 * D) * R)) + 2 * (J + 15) * (2 * D)
  have nm : 0 ≤ M := by unfold M; positivity
  let y := κ * (ρ * f / 4) / (M + 1)
  have py : 0 < y := by unfold y; positivity
  refine ⟨y,py,?_⟩
  rintro δ ⟨pd,sd⟩
  have pos : 0 ≤ angleFactor K := by unfold angleFactor; positivity
  have pick (B c : ℝ) (h : 0 < c) : ∀ᶠ b : ℝ in 𝓝[>] 0, B * b < c :=
    ((tendsto_const_nhds (x := B)).mul
      (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (by simpa only [mul_zero] using h : B * 0 < c))
  obtain ⟨b₀, pb, by', h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ :=
    ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    ((pick 1 y py).and ((pick (40 * kernelVariation * K * R) 10 (by norm_num)).and
    ((pick ((1+γ)*R) (1/8) (by norm_num)).and ((pick (2*R+A*R) (δ/4) (by positivity)).and
    ((pick R (η/32 * (η/32)) (by positivity)).and
    ((pick (2*R+angleFactor K*R) δ pd).and
    ((pick (2*R+angleFactor K*R) (η/64) (by positivity)).and
    ((pick a (ρ^3/1024) (by positivity)).and ((pick (a/(ρ/2)) δ pd).and
    ((pick (2*D) δ pd).and (pick (2*D) (η/64) (by positivity))))))))))))).exists
  change 0 < b₀ at pb
  refine ⟨b₀,pb,?_⟩
  rintro b E Z h σ I ⟨nb,bb⟩ ⟨ne,be⟩ ⟨nz,bz⟩ wide large thin slow err
  have posh : 0 < h := pos_of_mul_pos_right (by linarith : 0 < γ*h) pg.le
  have b1 : b ≤ y := by linarith only [bb,by']
  have b2 : b ≤ 1 := (show b ≤ h*b from le_mul_of_one_le_left nb
    (by linarith only [wide,mul_le_mul_of_nonneg_right sg posh.le])).trans thin
  have sh : |σ| ≤ y * (R*b) := by
    linarith only [mul_le_mul_of_nonneg_right large (abs_nonneg σ),
      mul_le_mul_of_nonneg_left slow py.le]
  let w := 8*Z + (392 * kernelVariation * K + 72 * K + 256 / ρ) * E
  let B := rowError w ρ
  have nw : 0 ≤ w := by unfold w; positivity
  have nw' : w ≤ a*b := by
    apply le_trans (b := 8*(R*b) + (392*kernelVariation*K+72*K+256/ρ)*(R*b))
    · unfold w; gcongr
    unfold a; exact le_of_eq (by ring)
  have nB : 0 ≤ B := by unfold B rowError; positivity
  have bB : B ≤ D*b := by
    unfold B D rowError
    rw [div_mul_eq_mul_div,mul_assoc]
    gcongr
  have bY := bB.trans (mul_le_mul_of_nonneg_left b1 nd)
  have bD := bB.trans (mul_le_of_le_one_right nd b2)
  have lift : 2*Z + angleFactor K * E ≤ (2*R+angleFactor K*R)*b₀ := by
    linarith only [bz,mul_le_mul_of_nonneg_left be pos,
      mul_le_mul_of_nonneg_left bb (show 0 ≤ 2*R+angleFactor K*R by positivity)]
  have wa := nw'.trans (mul_le_mul_of_nonneg_left bb na)
  have wb := bB.trans (mul_le_mul_of_nonneg_left bb nd)
  refine ⟨wide,?_,?_,?_,?_,lift.trans_lt h5,lift.trans h6.le,wa.trans_lt h7,?_,?_,?_,?_⟩
  · apply le_trans _ wide
    linarith only [h1,mul_le_mul_of_nonneg_left
      (be.trans (mul_le_mul_of_nonneg_left bb pR.le))
      (show 0 ≤ 40 * kernelVariation * K by positivity)]
  · linarith only [h2,mul_le_mul_of_nonneg_left
      (slow.trans (mul_le_mul_of_nonneg_left bb pR.le)) (show 0 ≤ 1+γ by positivity)]
  · linarith only [h3,bz,mul_le_mul_of_nonneg_left be pa.le,
      mul_le_mul_of_nonneg_left bb (show 0 ≤ 2*R+A*R by positivity)]
  · exact (be.trans (mul_le_mul_of_nonneg_left bb pR.le)).trans_lt h4
  · rw [div_mul_eq_mul_div] at h8
    exact (div_le_div_of_nonneg_right wa (by positivity)).trans_lt h8
  · change 2*B ≤ δ; linarith only [wb,h9]
  · change 2*B ≤ η/64; linarith only [wb,h10]
  have scale : 1 + h * (2*Z + A*E + |σ|) ≤ 1 + (2*R+A*R+R) := by
    linarith only [slow,mul_le_mul_of_nonneg_left b2 pR.le,
      mul_le_mul_of_nonneg_left bz posh.le,mul_le_mul_of_nonneg_left be
        (show 0 ≤ h*A by positivity),mul_le_mul_of_nonneg_left thin
        (show 0 ≤ 2*R + A*R by positivity)]
  have phase := add_le_add err (mul_le_mul (mul_le_mul_of_nonneg_left be pc.le)
    scale (by positivity) (by positivity))
  let l := 3 / (γ*h)
  have nl : 0 < l := by unfold l; positivity
  have lj : l * h = J := by unfold l J; field_simp
  have lc : l ≤ J*y := by
    rw [← lj]
    linarith only [mul_le_mul_of_nonneg_left large nl.le]
  let d := h - γ*h
  have dn : 0 ≤ d := sub_nonneg.mpr (mul_le_of_le_one_left posh.le (by linarith only [sg]))
  have dh : d ≤ h := sub_le_self _ (by positivity)
  have dl : d*l ≤ J := (mul_le_mul_of_nonneg_right dh nl.le).trans_eq (by rw [mul_comm,lj])
  have ds := (mul_le_mul_of_nonneg_right dh (abs_nonneg σ)).trans slow
  let Q := I + C * E * (1 + h * (2*Z + A*E + |σ|))
  have lq : l * Q ≤ J*y*b + J*y*(H*b) := by
    have q : Q ≤ y*(h*b) + H*b := phase.trans_eq (by unfold H; ring)
    apply (mul_le_mul_of_nonneg_left q nl.le).trans
    rw [mul_add,show l * (y*(h*b)) = J*y*b by rw [← lj]; ring]
    gcongr
  have d1 := mul_le_mul lc (mul_le_mul_of_nonneg_left bB (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)
  have d2 := mul_le_mul lc (add_le_add
    (mul_le_mul_of_nonneg_left bB (by norm_num : (0:ℝ) ≤ 12)) ds)
    (by positivity) (by positivity)
  have d3 := mul_le_mul (mul_le_mul_of_nonneg_left bB (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add (mul_le_mul_of_nonneg_left bY (by norm_num : (0:ℝ) ≤ 8))
      (mul_le_mul_of_nonneg_left (ds.trans (mul_le_mul_of_nonneg_left b1 pR.le))
        (by norm_num : (0:ℝ) ≤ 2))) (by positivity) (by positivity)
  have d4 := mul_le_mul (add_le_add dl (mul_le_mul_of_nonneg_left bD
    (by norm_num : (0:ℝ) ≤ 12))) sh (by positivity) (by positivity)
  have d5 := mul_le_mul (add_le_add lc (mul_le_mul_of_nonneg_left sd (by norm_num : (0:ℝ) ≤ 15)))
    (mul_le_mul_of_nonneg_left bB (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)
  change affordable B l Q d σ δ ρ κ (f*b)
  unfold affordable
  apply le_trans (b := M*y*b)
  · unfold WastedSpace.SharpWaste.Charging.rowLoss endpointError M
    linarith only [d1,d2,d3,d4,d5,lq]
  have eq : y * (M+1) = κ * (ρ*f/4) := div_mul_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right
    (show M*y ≤ κ * (ρ*f/4) by linarith only [py,eq]) nb]

end SquarePacking.SquareCovering.Sharp
