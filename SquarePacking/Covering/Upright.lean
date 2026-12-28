module

public import SquarePacking.Covering.Cuts
public import SquarePacking.Covering.Duality
public import SquarePacking.Transport.SectionGeometry

/-! # The exact cost when only upright squares are tested

The interior lattice is an optimal cover, also for real sides.
Compare its cost with the half-open corner grid at the same side.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering

private theorem upright_hit {n : ℕ} {L : ℝ} (upper : L ≤ (n : ℝ) + 1)
    {q : UnitSquare} (fit : q.closedTile ⊆ board L) (up : orientation q.angle = 0) :
    ∃ z ∈ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n, ((z.1 : ℝ), (z.2 : ℝ)) ∈ q.closedTile := by
  let near (x : ℝ) := ⌊x + 1 / 2⌋
  have err (x : ℝ) : (near x : ℝ) - x ∈ Icc (-(1 / 2)) (1 / 2) := by
    unfold near
    constructor <;> linarith [Int.floor_le (x + 1 / 2), Int.lt_floor_add_one (x + 1 / 2)]
  let z := (near q.center.1, near q.center.2)
  have hit : ((z.1 : ℝ), (z.2 : ℝ)) ∈ q.closedTile := by
    rw [← q.closedTile_canonical]
    simp only [UnitSquare.canonical, UnitSquare.closedTile, UnitSquare.coord,
      UnitSquare.signedAngle, up, Real.Angle.toReal_zero, zero_div, Real.cos_zero, Real.sin_zero,
      mul_zero, mul_one, zero_add, add_zero, mem_preimage, mem_prod]
    exact ⟨err _, err _⟩
  have bound (i : ℤ) (h : (i : ℝ) ∈ Ioo 0 L) : i ∈ Finset.Icc (1 : ℤ) n := by
    have lo : 0 < i := by exact_mod_cast h.1
    have hi : i < (n : ℤ) + 1 := by exact_mod_cast h.2.trans_le upper
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact ⟨z, Finset.mem_product.mpr ⟨bound _ (fit hit).1, bound _ (fit hit).2⟩, hit⟩

theorem upright_budget {n : ℕ} {L : ℝ} (lower : (n : ℝ) < L) (upper : L ≤ (n : ℝ) + 1) :
    budget L {0} = (n : ℝ) ^ 2 := by
  apply le_antisymm
  · let G := Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n
    let point (z : ℤ × ℤ) : Measure Point := Measure.dirac ((z.1 : ℝ), (z.2 : ℝ))
    let μ := ∑ z ∈ G, point z
    have sum (S) : μ.real S = ∑ z ∈ G, (point z).real S := by
      simp only [measureReal_def, μ, sum_apply,
        ENNReal.toReal_sum (fun z _ => measure_ne_top (point z) S)]
    have cov : Covers L {0} μ := by
      intro q hq
      obtain ⟨z, mem, hit⟩ := upright_hit upper hq.1 hq.2
      rw [sum]
      exact (Measure.dirac_real_apply_of_mem hit).ge.trans
        (Finset.single_le_sum (f := fun z => (point z).real q.closedTile)
          (fun _ _ => measureReal_nonneg) mem)
    refine (budget_le cov).trans ((measureReal_mono (subset_univ _)).trans ?_)
    rw [sum]
    have one (z : ℤ × ℤ) : (point z).real univ = 1 :=
      Measure.dirac_real_apply_of_mem (mem_univ _)
    simp [one, G, Finset.card_product, Int.card_Icc, sq]
  · obtain ⟨μ, fin, cov, eq⟩ := (minimum_cover ((Nat.cast_nonneg _).trans lower.le) {0}).1
    have h : TestsOn (box 0 L 0 L) {0} μ := fun q hq hu => cov q ⟨hq, hu⟩
    have fit : Cut.Fits true 0 L 0 n := by simpa [Cut.Fits] using lower
    have sub : Cut.interval true 0 n ⊆ Ioo 0 L := by
      simp only [Cut.interval, ite_true, zero_add]
      exact fun _ hx => ⟨hx.1, hx.2.trans_lt lower⟩
    rw [← eq, sq]
    exact (Cut.corner h rfl fit fit).trans (measureReal_mono (prod_mono sub sub))

theorem upright_integer {N : ℕ} (hN : 1 ≤ N) :
    saving N {0} = 2 * (N : ℝ) - 1 := by
  have eq : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  rw [saving, upright_budget (n := N - 1) (by linarith) (by linarith), eq]
  ring

theorem upright_through {N : ℕ} {L : ℝ} (pos : 0 < L) (le : L ≤ N) :
    saving L {0} ≤ 2 * (N : ℝ) - 1 := by
  let n := ⌈L⌉₊ - 1
  have eq : (n : ℝ) = ⌈L⌉₊ - (1 : ℝ) := by
    rw [show n = ⌈L⌉₊ - 1 from rfl, Nat.cast_sub (Nat.ceil_pos.mpr pos), Nat.cast_one]
  have lo : (n : ℝ) < L := by linarith [Nat.ceil_lt_add_one pos.le]
  have hi : L ≤ (n : ℝ) + 1 := by linarith [Nat.le_ceil L]
  have top : (⌈L⌉₊ : ℝ) ≤ N := Nat.cast_le.mpr (Nat.ceil_le.mpr le)
  rw [saving, upright_budget lo hi]
  nlinarith [pow_le_pow_left₀ pos.le hi 2]

end SquarePacking.Covering
