module

public import SquarePacking.SquareCovering.Sharp.SlabCost
public import SquarePacking.WastedSpace.SharpWaste.LabelWidth
import all SquarePacking.WastedSpace.SharpWaste.SeparatedPairs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Tilt comparison for arbitrary pairs with bounded area marginals -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

/-- The slab threshold is fixed before the radius of the two row tests.
An exceptional row can be charged at either endpoint, whereas the slab
cost depends only on the first point. -/
theorem covering_pairs {α T B ε : ℝ} (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (nt : 0 ≤ T) (hb : 1 ≤ B) (pos : 0 < ε) :
    ∃ H M e₀ : ℝ, 0 < H ∧ 10 ≤ M ∧ 0 < e₀ ∧
      ∀ {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      ∀ {δ e : ℝ}, 0 < δ → δ ≤ 1 / 4 → 0 < e → e ≤ e₀ → H * e ≤ δ / 4 →
      let g := fun z => ‖vector t L δ z‖
      let valid := fun z => g z ∈ Icc (3 * α * e) (T * e) ∧ horizontalFlat (complete t L) M e α z
      ∀ {μ : Measure (Point × Point)} {D : ℝ≥0∞}, μ.map Prod.fst ≤ D • volume →
        μ.map Prod.snd ≤ D • volume →
      (∀ᵐ z ∂μ, valid z.1 ∧ valid z.2 ∧ z.2.1 = z.1.1 ∧ |z.2.2 - z.1.2| ≤ B / e ^ 2) →
      (∫⁻ z, ENNReal.ofReal |g z.1 - g z.2| ∂μ) ≤
        2 * D * ENNReal.ofReal (ε * (n - L ^ 2 : ℝ) / e ^ 2) := by
  obtain ⟨K, pk, control⟩ := mass_control
  have pb : 0 < B := by linarith
  have nj : 0 ≤ slabFactor B := by unfold slabFactor; positivity
  let N := 1 + T * slabFactor B / (ε / 2)
  have pn : 0 < N := by unfold N; positivity
  have threshold : T * slabFactor B / N ≤ ε / 2 := by
    rw [div_le_iff₀ pn, mul_comm _ N]
    exact (div_le_iff₀ (by positivity : 0 < ε / 2)).mp (le_add_of_nonneg_left zero_le_one)
  let H := slabCap K T N
  have ph : 0 < H := slabCap_pos pk.le nt pn
  let M := max 10 (1 + B * H)
  have hm : 10 ≤ M := le_max_left ..
  have pm : 0 < M := by linarith
  let C := rowConstant K M α
  let A := C / rowTolerance α
  let V := slabConstant K T N * slabFactor B
  let U := startFactor K
  let J := 4 + 32 * T
  have pc : 0 < C := rowConstant_pos pk.le pm _
  have pt := rowTolerance_pos ha
  have pa : 0 < A := div_pos pc pt
  have nv : 0 ≤ V := mul_nonneg (slabConstant_nonneg pk.le nt pn) nj
  have nu : 0 ≤ U := by have := variation_nonneg; unfold U startFactor; positivity
  have nn : 0 ≤ J := by unfold J; positivity
  let F := (1 + 12 * J) * (C + V) + T * (A + U)
  have pf : 0 < F := by unfold F; positivity
  refine ⟨max H (T + α), M, min (1 / 4) (ε / 2 / F),
    ph.trans_le (le_max_left ..), hm, by positivity, ?_⟩
  intro n t L c hl opt δ e hp hs pe he room g valid μ D left right data
  obtain ⟨se, small⟩ := le_min_iff.mp he
  have scale : F * e ≤ ε / 2 := (mul_comm ..).trans_le ((le_div_iff₀ pf).mp small)
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have h := control hl c
  obtain ⟨S, R, ms, size, ir, nr, cost, bridge⟩ := covering_slabs c hl opt pk.le h nt pn hp hs
    pe se ((mul_le_mul_of_nonneg_right (le_max_left ..) pe.le).trans room) (le_max_right 10 _) hb
  have hs' : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have room' : (T + α) * e ≤ δ / 2 :=
    ((mul_le_mul_of_nonneg_right (le_max_right ..) pe.le).trans room).trans (by linarith)
  have le : e ≤ 1 := by linarith
  let f := rowFitCost t L K M e α
  have nf := rowFitCost_nonneg t L M α pk.le pe
  obtain ⟨ii, total⟩ := row_fit_cost c hl opt pk.le h pm pe le α
  let X := {z | rowTolerance α * e ≤ f z}
  have bound : volume (toMeasurable volume X) ≤
      ENNReal.ofReal (A * (n - L ^ 2 : ℝ) / e ^ 2) := by
    rw [measure_toMeasurable]
    apply (tail_volume ii nf (mul_pos pt pe)).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right total (mul_pos pt pe).le).trans_eq
    unfold A C
    field_simp
  let d := fun z => (1 + 12 * J) * (f z + R z)
  have nd (z) : 0 ≤ d z := mul_nonneg (by positivity) (add_nonneg (nf _) (nr _))
  have top : (∫ z, d z) ≤ (1 + 12 * J) * (C * (n - L ^ 2 : ℝ) / e + ∫ z, R z) := by
    unfold d f
    rw [integral_const_mul, integral_add ii ir]
    exact mul_le_mul_of_nonneg_left (add_le_add total le_rfl) (by positivity)
  apply le_trans _ (mul_le_mul_right (pair_error pe pn nt nn pa.le pc.le nu nv nj ne
    threshold scale cost size) (2 * D))
  apply le_trans _ (mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal top)
    (mul_le_mul_right ((measure_union_le _ S).trans (add_le_add bound le_rfl))
      (ENNReal.ofReal (T * e)))) (2 * D))
  apply two_marginals left right ((measurableSet_toMeasurable volume X).union ms)
    ((ii.add ir).const_mul _) nd
  filter_upwards [data] with z hz
  obtain ⟨⟨band, flat⟩, ⟨band', flat'⟩, same, time⟩ := hz
  refine ⟨abs_le.mpr ⟨by linarith [band'.2, show 0 ≤ g z.1 from norm_nonneg _],
    by linarith [band.2, show 0 ≤ g z.2 from norm_nonneg _]⟩, ?_⟩
  intro x y
  have good (p) (out : p ∉ toMeasurable volume X ∪ S) : f p ≤ rowTolerance α * e :=
    le_of_not_ge fun h => out (Or.inl (subset_toMeasurable volume X h))
  have fit (p : Point) := covering_row (z := p) c hl opt pk.le h hm pe le ha ha' hp hs' room'
  apply (bridge _ (fun h => x (Or.inr h)) band.2 _ same time
    (fit _ band flat (good _ x))
    (fit _ band' flat' (good _ y))).trans
  change f z.1 + f z.2 + 6 * J * (f z.1 + 2 * f z.2 + R z.1) ≤ d z.1 + d z.2
  unfold d
  have n₁ : 0 ≤ f z.1 := nf _
  linarith only [mul_nonneg nn n₁, nr z.1, nr z.2, mul_nonneg nn (nr z.1),
    mul_nonneg nn (nr z.2)]

end SquarePacking.SquareCovering.Sharp
