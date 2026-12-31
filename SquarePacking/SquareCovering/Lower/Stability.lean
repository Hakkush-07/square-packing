module

public import SquarePacking.SquareCovering.Lower.Limits
import all SquarePacking.Geometry.OrientationStability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local control of angles in a plane cover -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SquarePacking.SquareCovering

/-- Travel along the contact chain in the limiting tiling. Each step
charges an actual strip of overlap to the local exceptional set. -/
private theorem linear {ι : ℕ → Type*} {tile : ∀ j, ι j → UnitSquare}
    {p : Point} (L : DiskPackingLimit tile p 10)
    {B : ℕ → Set Point} (bad : ∀ j, OverlapsIn (tile j) (B j))
    (cover : ∀ j x, ∃ i, x ∈ (tile j i).closedTile) :
    ∃ K : ℝ, ∀ᶠ j in atTop, ∀ a b : Fin L.count,
      (tile (L.subseq j) (L.label j a)).center ∈ disk p 5 →
      (tile (L.subseq j) (L.label j b)).center ∈ disk p 5 →
      orientationDist (tile (L.subseq j) (L.label j a)).angle
        (tile (L.subseq j) (L.label j b)).angle ≤
        K * (localWaste (B (L.subseq j)) 12 p).toReal := by
  classical
  let q (j : ℕ) (i : Fin L.count) := tile (L.subseq j) (L.label j i)
  let w (j : ℕ) := localWaste (B (L.subseq j)) 12 p
  have hcover (j : ℕ) : disk p 10 ⊆ ⋃ i, (q j i).closedTile := by
    rw [← sdiff_eq_empty, show disk p 10 \ ⋃ i, (q j i).closedTile = _ from L.uncovered_eq j]
    exact eq_empty_of_forall_notMem fun x h => h.2 (mem_iUnion.mpr (cover _ x))
  have hchain {a b : Fin L.count}
      (chain : Relation.ReflTransGen (fun i k => SharesSegment (disk p 10)
        (L.limitTile i) (L.limitTile k)) a b) :
      ∃ C : ℝ, ∀ᶠ j in atTop, orientationDist (q j a).angle (q j b).angle ≤ C * (w j).toReal := by
    induction chain with
    | refl => exact ⟨0, Eventually.of_forall fun j => by simp [orientationDist]⟩
    | @tail i k _ hs ih =>
      rcases eq_or_ne i k with rfl | hik
      · exact ih
      obtain ⟨C, hC⟩ := ih
      obtain ⟨ℓ, _, hgap⟩ := eventually_overlap (isOpen_disk p 10) hik hs
        L.converges L.disjoint hcover
      refine ⟨C + 2 / ℓ ^ 2, ?_⟩
      filter_upwards [hC, hgap] with j hj hG
      obtain ⟨G, hlen⟩ := hG
      have sub : disk p 10 ∩ ((q j i).openTile ∩ (q j k).openTile) ⊆
          disk p 12 ∩ B (L.subseq j) := inter_subset_inter
        (disk_mono _ (by norm_num)) (bad _ ((L.label j).injective.ne hik))
      have fin := localWaste_ne_top (B (L.subseq j)) 12 p
      have hstep := G.orientationDist_le (ne_top_of_le_ne_top fin (measure_mono sub))
      unfold orientationDist at hstep
      rw [hlen, dist_comm] at hstep
      have step : orientationDist (q j i).angle (q j k).angle ≤ 2 / ℓ ^ 2 * (w j).toReal :=
        hstep.trans (mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono fin (measure_mono sub)) (by positivity))
      rw [add_mul]
      exact (orientationDist_triangle _ (q j i).angle _).trans (add_le_add hj step)
  have hpair (a b : Fin L.count) : ∃ C : ℝ, ∀ᶠ j in atTop,
      (q j a).center ∈ disk p 5 → (q j b).center ∈ disk p 5 →
      orientationDist (q j a).angle (q j b).angle ≤ C * (w j).toReal := by
    by_cases h : (L.limitTile a).center ∈ disk p 10 ∧ (L.limitTile b).center ∈ disk p 10
    · obtain ⟨C, hC⟩ := hchain (contact_chain_of_disk_cover L.limitTile p (by norm_num) L.covers
        ⟨_, h.1, (L.limitTile a).center_mem_openTile⟩ ⟨_, h.2, (L.limitTile b).center_mem_openTile⟩)
      exact ⟨C, hC.mono fun _ hj _ _ => hj⟩
    · refine ⟨0, ?_⟩
      filter_upwards [L.eventually_centers_inside a, L.eventually_centers_inside b]
        with j ha hb hqa hqb
      exact (h ⟨ha hqa, hb hqb⟩).elim
  choose C hC using hpair
  obtain ⟨K, hK⟩ := (finite_range (fun z : Fin L.count × Fin L.count => C z.1 z.2)).bddAbove
  refine ⟨K, eventually_all.mpr fun a => eventually_all.mpr fun b => ?_⟩
  filter_upwards [hC a b] with j hj ha hb
  exact (hj ha hb).trans (mul_le_mul_of_nonneg_right (hK ⟨(a, b), rfl⟩) ENNReal.toReal_nonneg)

universe u

private theorem at_origin :
    ∃ C > (0 : ℝ), ∀ (ι : Type u) (t : ι → UnitSquare) (B : Set Point),
      MeasurableSet B → OverlapsIn t B → (∀ p, ∃ i, p ∈ (t i).closedTile) →
      ∀ a b, (t a).center ∈ disk 0 5 → (t b).center ∈ disk 0 5 →
      orientationDist (t a).angle (t b).angle ≤ C * (localWaste B 12 0).toReal := by
  classical
  by_contra! hn
  choose ι t B mb bad cover a b ha hb far using
    fun j : ℕ => hn (2 * ((j : ℝ) + 1)) (by positivity)
  have bd (j : ℕ) : (localWaste (B j) 12 0).toReal ≤ 1 / (j + 1 : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    linarith only [far j, orientationDist_le_pi_div_four (t j (a j)).angle (t j (b j)).angle,
      Real.pi_lt_four]
  have small (j : ℕ) : (localWaste (B j) 12 0).toReal ≤ 1 / 2 :=
    (bd j).trans (div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le one_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) |>.trans_eq
        (one_div_one (G := ℝ))) (by norm_num))
  have zero : Tendsto (fun j => localWaste (B j) 12 0) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun j : ℕ => ENNReal.ofReal (1 / (j + 1 : ℝ) / 2)) ?_ (fun _ => zero_le) ?_
    · simpa using ENNReal.tendsto_ofReal
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
    · exact fun j => (ENNReal.le_ofReal_iff_toReal_le (localWaste_ne_top _ _ _)
        (by positivity)).mpr (bd j)
  obtain ⟨L⟩ := limit_of_covers bad mb small cover zero
  obtain ⟨K, hK⟩ := linear L bad cover
  obtain ⟨N, hN⟩ := exists_nat_gt K
  obtain ⟨j, hj, hlarge⟩ := (hK.and (L.increasing.tendsto_atTop.eventually
    (eventually_ge_atTop N))).exists
  let n := L.subseq j
  obtain ⟨i, hi⟩ := (L.label_range j (a n)).mpr (disk_mono _ (by norm_num) (ha n))
  obtain ⟨k, hk⟩ := (L.label_range j (b n)).mpr (disk_mono _ (by norm_num) (hb n))
  have close := hj i k (hi ▸ ha n) (hk ▸ hb n)
  rw [hi, hk] at close
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hlarge
  have hcoef : K ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (far n).not_ge (close.trans (mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg))

/-- Only the area occupied by overlapping interiors enters the estimate.
Counting this area once suffices, regardless of multiplicity. -/
theorem exists_angle_control :
    ∃ C > (0 : ℝ), ∀ (ι : Type u) (t : ι → UnitSquare) (B : Set Point),
      MeasurableSet B → OverlapsIn t B → (∀ p, ∃ i, p ∈ (t i).closedTile) →
      ∀ p a b, (disk p 4 ∩ (t a).closedTile).Nonempty →
        (disk p 4 ∩ (t b).closedTile).Nonempty →
        orientationDist (t a).angle (t b).angle ≤ C * (localWaste B 12 p).toReal := by
  obtain ⟨C, hc, bound⟩ := at_origin.{u}
  refine ⟨C, hc, fun ι t B mb bad cover p a b ha hb => ?_⟩
  let q i := (t i).translate (-p)
  let U := (fun x => x + p) ⁻¹' B
  have mu : MeasurableSet U := mb.preimage (measurable_id.add_const p)
  have ub : OverlapsIn q U := by
    intro i k ne x h
    exact bad ne (by simpa [q, UnitSquare.mem_openTile_translate] using h)
  have cv (x : Point) : ∃ i, x ∈ (q i).closedTile := by
    simpa [q] using cover (x + p)
  have cen (i : ι) (hi : (disk p 4 ∩ (t i).closedTile).Nonempty) :
      (q i).center ∈ disk 0 5 := by
    simpa [q, UnitSquare.translate] using
      (mem_disk_add p (-p) (t i).center 5).mpr (center_in_five hi)
  have eq : localWaste U 12 0 = localWaste B 12 p := by
    unfold localWaste
    rw [Measure.volume_eq_prod, ← measure_preimage_add_right
      ((volume : Measure ℝ).prod volume) p (disk p 12 ∩ B)]
    congr 1
    ext x
    simp only [mem_preimage, mem_inter_iff, U]
    rw [show x + p ∈ disk p 12 ↔ x ∈ disk 0 12 by simpa using mem_disk_add 0 p x 12]
  have h := bound ι q U mu ub cv a b (cen a ha) (cen b hb)
  rw [eq] at h
  exact h

end SquarePacking.SquareCovering
