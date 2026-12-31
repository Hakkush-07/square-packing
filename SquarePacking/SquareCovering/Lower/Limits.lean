module

public import SquarePacking.SquareCovering.Lower.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covers with vanishing local overlap converge to tilings -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SquarePacking.SquareCovering

/-- Any two overlapping interiors are charged to `B`. The count can
be arbitrarily high on this set. -/
def OverlapsIn {ι : Type*} (tile : ι → UnitSquare) (B : Set Point) : Prop :=
  ∀ ⦃i k⦄, i ≠ k → (tile i).openTile ∩ (tile k).openTile ⊆ B

private theorem nearby {ι : Type*} {t : ι → UnitSquare} {B : Set Point}
    (bad : OverlapsIn t B) (mb : MeasurableSet B) (small : (localWaste B 12 0).toReal ≤ 1 / 2)
    (cover : ∀ p, ∃ i, p ∈ (t i).closedTile) :
    ∃ s : Finset ι, (s.card : ℝ) ≤ 2 * (diskArea 12).toReal ∧
      (∀ i, i ∈ s ↔ (t i).center ∈ disk 0 (10 + 1)) ∧
      disk 0 10 ⊆ ⋃ i ∈ s, (t i).closedTile := by
  classical
  let S := {i | (t i).center ∈ disk 0 (10 + 1)}
  let U (i : ι) := (t i).openTile \ B
  have sub (i : ι) (hi : i ∈ S) : (t i).openTile ⊆ disk 0 12 := by
    intro x hx
    have hc := (t i).closedTile_subset_disk ((t i).openTile_subset_closedTile hx)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hc hi).trans_eq (by norm_num))
  have area (i : ι) (hi : i ∈ S) : 1 / 2 ≤ volume.real (U i) := by
    have cmp := measureReal_mono (μ := volume)
      (inter_subset_inter_left B (sub i hi)) (localWaste_ne_top B 12 0)
    have eq : U i = (t i).openTile \ ((t i).openTile ∩ B) := by unfold U; grind
    rw [eq, measureReal_sdiff inter_subset_left ((t i).isOpen_openTile.measurableSet.inter mb)
      (by simp)]
    have one : volume.real (t i).openTile = 1 := by simp [measureReal_def]
    change volume.real (disk 0 12 ∩ B) ≤ 1 / 2 at small
    linarith only [cmp, small, one]
  have bd (s : Finset ι) (hs : (↑s : Set ι) ⊆ S) :
      (s.card : ℝ) ≤ 2 * (diskArea 12).toReal := by
    have hd : Pairwise fun i k => Disjoint (U i) (U k) := by
      intro i j h
      exact disjoint_left.mpr fun _ hi hj => hi.2 (bad h ⟨hi.1, hj.1⟩)
    have h := measureReal_mono (μ := volume) (show (⋃ i ∈ s, U i) ⊆ disk 0 12 from
      iUnion₂_subset fun i hi => sdiff_subset.trans (sub i (hs hi))) (by simp)
    rw [measureReal_biUnion_finset (fun _ _ _ _ h => hd h)
      (fun i _ => (t i).isOpen_openTile.measurableSet.diff mb)
      (fun i _ => ne_top_of_le_ne_top (by simp) (measure_mono (sdiff_subset (t := B)
        (s := (t i).openTile)))), measureReal_def, volume_disk] at h
    have k := (Finset.sum_le_sum (s := s) fun i h => area i (hs h)).trans h
    rw [Finset.sum_const, nsmul_eq_mul] at k
    linarith only [k]
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (diskArea 12).toReal)
    obtain ⟨s, hs, size⟩ := Set.Infinite.exists_subset_card_eq inf n
    exact hn.not_ge (size ▸ bd s hs)
  refine ⟨fin.toFinset, bd _ (by simp), fun _ => fin.mem_toFinset, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := cover x
  exact mem_iUnion₂.mpr ⟨i, fin.mem_toFinset.mpr (mem_disk_comm.mp
    ((t i).disk_subset_center_disk hi 10 (mem_disk_comm.mp hx))), hi⟩

/-- A common open neighborhood would force a positive amount of overlap
along the entire tail of the sequence. -/
private theorem limit_disjoint {ι : Type*} {t : ℕ → ι → UnitSquare} {Q : ι → UnitSquare}
    {B : ℕ → Set Point} (bad : ∀ j, OverlapsIn (t j) (B j))
    (zero : Tendsto (fun j => localWaste (B j) 12 0) atTop (𝓝 0))
    (inside : ∀ j i, (t j i).center ∈ disk 0 (10 + 1))
    (ht : ∀ i, Tendsto (fun j => (t j i).parameters) atTop (𝓝 (Q i).parameters)) :
    Pairwise fun i k => Disjoint (Q i).openTile (Q k).openTile := by
  have keep (i : ι) {p : Point} (hp : p ∈ (Q i).openTile) :
      ∀ᶠ z : ℕ × Point in atTop ×ˢ 𝓝 p, z.2 ∈ (t z.1 i).openTile :=
    (UnitSquare.tendsto_coord ((ht i).comp tendsto_fst) tendsto_snd).eventually
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show (Q i).coord p ∈ _ from hp))
  intro i k ne
  apply disjoint_left.mpr
  intro p hi hk
  obtain ⟨A, hA, V, hV, hit⟩ := eventually_prod_iff.mp ((keep i hi).and (keep k hk))
  have hle : ∀ᶠ j in atTop, volume {x | V x} ≤ localWaste (B j) 12 0 := by
    filter_upwards [hA] with j hj
    apply measure_mono
    intro x hx
    have h := hit hj hx
    have hc := (t j i).closedTile_subset_disk ((t j i).openTile_subset_closedTile h.1)
    exact ⟨(dist_triangle _ _ _).trans_lt ((add_lt_add hc (inside j i)).trans_eq
      (by norm_num)), bad j ne h⟩
  exact (volume.measure_pos_of_mem_nhds hV).not_ge (ge_of_tendsto zero hle)

theorem limit_of_covers {ι : ℕ → Type*} {t : ∀ j, ι j → UnitSquare} {B : ℕ → Set Point}
    (bad : ∀ j, OverlapsIn (t j) (B j)) (mb : ∀ j, MeasurableSet (B j))
    (small : ∀ j, (localWaste (B j) 12 0).toReal ≤ 1 / 2)
    (cover : ∀ j p, ∃ i, p ∈ (t j i).closedTile)
    (zero : Tendsto (fun j => localWaste (B j) 12 0) atTop (𝓝 0)) :
    Nonempty (DiskPackingLimit t 0 10) := by
  classical
  choose s hcard hmem hcover using fun j => nearby (bad j) (mb j) (small j) (cover j)
  let M := ⌊2 * (diskArea 12).toReal⌋₊
  have hb (j : ℕ) : (s j).card ≤ M := Nat.le_floor (hcard j)
  let size (j : ℕ) : Fin (M + 1) := ⟨(s j).card, Nat.lt_succ_of_le (hb j)⟩
  obtain ⟨n, hn⟩ := Finite.exists_infinite_fiber size
  obtain ⟨ψ, hψ, hsize⟩ := Nat.exists_strictMono_subsequence (P := fun j => size j = n) fun k => by
    obtain ⟨j, hj, hkj⟩ := (infinite_coe_iff.mp hn).exists_gt k
    exact ⟨j, hkj, hj⟩
  let enum (j : ℕ) : Fin n.val ≃ s (ψ j) := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe _).trans (congrArg Fin.val (hsize j)))).symm
  let label (j : ℕ) := (enum j).toEmbedding.trans (Function.Embedding.subtype _)
  let patch (j : ℕ) (i : Fin n.val) := t (ψ j) (label j i)
  have hrange (j : ℕ) (i : ι (ψ j)) : i ∈ range (label j) ↔ i ∈ s (ψ j) := by
    refine ⟨fun ⟨k, hk⟩ => hk ▸ (enum j k).property, fun hi => ?_⟩
    exact ⟨(enum j).symm ⟨i, hi⟩, congrArg Subtype.val ((enum j).apply_symm_apply ⟨i, hi⟩)⟩
  have hu (j : ℕ) : (⋃ i, (patch j i).closedTile) = ⋃ i ∈ s (ψ j), (t (ψ j) i).closedTile := by
    ext x
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨i, hi⟩ => ⟨label j i, (enum j i).property, hi⟩, ?_⟩
    rintro ⟨i, hi, hx⟩
    obtain ⟨k, rfl⟩ := (hrange j i).mpr hi
    exact ⟨k, hx⟩
  obtain ⟨Q, φ, hφ, ht⟩ := exists_subseq_tile_parameters patch 0 (10 + 1)
    (fun j i => (hmem _ _).mp (enum j i).property)
  refine ⟨⟨n.val, ψ ∘ φ, hψ.comp hφ, fun j => label (φ j),
    fun j i => (hrange _ i).trans (hmem _ _), Q, ht, ?_, ?_⟩⟩
  · apply limit_disjoint (B := B ∘ (ψ ∘ φ)) _ (zero.comp (hψ.comp hφ).tendsto_atTop) _ ht
    · exact fun j _ _ h => bad _ ((label (φ j)).injective.ne h)
    · exact fun j i => (hmem _ _).mp (enum _ i).property
  · apply covered_of_tendsto_waste_zero (isOpen_disk 0 10) ht
    have eq (j : ℕ) : disk 0 10 \ ⋃ i, (patch j i).closedTile = ∅ := by
      rw [hu]
      exact sdiff_eq_empty.mpr (hcover _)
    simpa only [eq, measure_empty] using
      (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := atTop (α := ℕ)))

end SquarePacking.SquareCovering
