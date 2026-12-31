module

public import SquarePacking.SquareCovering.Sharp.StripFamily
public import SquarePacking.WastedSpace.SharpWaste.Charging.JumpDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the slab intersections before charging the smooth derivative -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ : ℝ}
    {F G : Family (complete t L) η} {α : Type*}

/-- Each point of a charged strip has exactly two incident tiles. -/
theorem PrivateStrips.density_eq (hl : 0 ≤ L) (f : PrivateStrips F) :
    ∀ᵐ p ∂volume, p ∈ strips F → excessDensity t L p = 1 := by
  filter_upwards [completed_density t hl] with p h hp
  obtain ⟨k, hk, pk⟩ := mem_iUnion₂.mp hp
  classical
  let s := ({k.lower, k.upper} : Finset (BoardIndex n))
  let a (i) := (complete t L i).closedTile.indicator (1 : Point → ℝ) p
  have hit := (f k hk).exact_pair (F.valid k hk) pk
  have outside (i) (hi : i ∉ s) : a i = 0 := indicator_of_notMem
    (fun m => hi (by simpa [s] using (hit i).mp m)) _
  have lo : a k.lower = 1 := indicator_of_mem ((hit _).mpr (Or.inl rfl)) _
  have up : a k.upper = 1 := indicator_of_mem ((hit _).mpr (Or.inr rfl)) _
  change (∑' i, a i) = _ at h
  rw [tsum_eq_sum outside] at h
  simp only [s, Finset.sum_pair (F.valid k hk).distinct, lo, up] at h
  linarith

def unusedExcess (F : Family (complete t L) η) (p : Point) :=
  excessDensity t L p - (strips F).indicator (1 : Point → ℝ) p

theorem density_on_remainder (c : Covers t (rect L L)) {p : Point}
    (hp : p ∈ exceptional t L) : 1 ≤ excessDensity t L p := by
  obtain ⟨i, hit⟩ := mem_iUnion.mp hp
  rw [c.density_eq]
  apply le_trans _ (Finset.single_le_sum
    (f := fun j => (remainder t L j).indicator (1 : Point → ℝ) p)
    (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ i))
  rw [indicator_of_mem hit, Pi.one_apply]

theorem unused_nonneg (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (F : Family (complete t L) η) (p : Point) : 0 ≤ unusedExcess F p := by
  rw [unusedExcess, sub_nonneg]
  by_cases h : p ∈ strips F
  · rw [indicator_of_mem h]
    exact density_on_remainder c (strips_exceptional hl F h)
  rw [indicator_of_notMem h]
  exact c.density_nonneg p

theorem PrivateStrips.unused (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (f : PrivateStrips F) :
    Integrable (unusedExcess F) ∧
      (∫ p, unusedExcess F p) = (n - L ^ 2 : ℝ) - overlapArea F := by
  have vol := f.volume_eq (completed_cover c hl)
  have fin : volume (strips F) ≠ ⊤ := vol.trans_ne ENNReal.ofReal_ne_top
  have int : Integrable ((strips F).indicator (1 : Point → ℝ)) :=
    (integrable_indicator_iff (measurable_strips F)).mpr (integrableOn_const fin)
  have base := c.integral_density hl
  refine ⟨base.1.sub int, ?_⟩
  unfold unusedExcess
  rw [integral_sub base.1 int, base.2.1, integral_indicator (measurable_strips F)]
  simp only [Pi.one_def, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    vol, ENNReal.toReal_ofReal (f.nonneg (completed_cover c hl))]

/-- Both normals use the same unused density. The marked contacts are
removed geometrically, before applying an integral estimate. -/
theorem unused_bound (c : Covers t (rect L L)) (hl : 0 ≤ L) (W : Windows α)
    (f : PrivateStrips F) (g : PrivateStrips G)
    (slabs : ∀ k ∈ F.keys, ∃ i u, SlabUse W (complete t L) k i u)
    (smooth : ∀ k ∈ G.keys, SmoothUse W (complete t L) k) :
    overlapArea G ≤ ∫ p, unusedExcess F p := by
  have cov := completed_cover c hl
  have vol := g.volume_eq cov
  have fin : volume (strips G) ≠ ⊤ := vol.trans_ne ENNReal.ofReal_ne_top
  have int : Integrable ((strips G).indicator (1 : Point → ℝ)) :=
    (integrable_indicator_iff (measurable_strips G)).mpr (integrableOn_const fin)
  have h : (∫ p, (strips G).indicator (1 : Point → ℝ) p) ≤ ∫ p, unusedExcess F p := by
    apply integral_mono int (f.unused c hl).1
    intro p
    by_cases m : p ∈ strips G
    · have miss := disjoint_left.mp (f.disjoint W slabs smooth).symm m
      rw [indicator_of_mem m, unusedExcess, indicator_of_notMem miss, sub_zero]
      exact density_on_remainder c (strips_exceptional hl G m)
    rw [indicator_of_notMem m]
    exact unused_nonneg c hl F p
  simpa only [integral_indicator (measurable_strips G), Pi.one_def, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, vol, ENNReal.toReal_ofReal (g.nonneg cov)] using h

/-- For the constant test the line kernels can be integrated exactly.
Their full mass is paid by the unused excess, with the squared length
loss from the two inner endpoints of the affine face difference. -/
theorem unused_jump (c : Covers t (rect L L)) (hl : 0 ≤ L) (W : Windows α)
    (f : PrivateStrips F) (g : PrivateStrips G)
    (slabs : ∀ k ∈ F.keys, ∃ i u, SlabUse W (complete t L) k i u)
    (smooth : ∀ k ∈ G.keys, SmoothUse W (complete t L) k)
    {u : ℝ} (pu : 0 ≤ u) (long : ∀ k ∈ G.keys, u ≤ G.width k) (δ : ℝ) :
    u ^ 2 * ((∫ p, G.density δ .vertical p) + (∫ p, G.density δ .horizontal p)) ≤
      2 * ((n - L ^ 2 : ℝ) - overlapArea F) := by
  rw [G.two_directions, ← (f.unused c hl).2]
  exact (g.jump_le (completed_cover c hl) pu long δ).trans
    (mul_le_mul_of_nonneg_left (unused_bound c hl W f g slabs smooth) (by norm_num))

end SquarePacking.SquareCovering.Sharp
