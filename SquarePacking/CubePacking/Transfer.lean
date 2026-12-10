module

public import SquarePacking.CubePacking.BoundaryArea
public import SquarePacking.CubePacking.CapCompensation
public import SquarePacking.CubePacking.Deficiency
public import SquarePacking.CubePacking.IntrinsicSquare
public import SquarePacking.CubePacking.Normalization
public import SquarePacking.CubePacking.Reflection
public import SquarePacking.CubePacking.WallScore

/-! # The counting argument for the square-to-cube deficiency transfer

This file reduces the exact transfer inequality to estimates on one unit cube. All
hypotheses about a packing or about unused mass are discharged by the reduction.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking

/-- The remaining score estimates at a wall, with the selected section at distance `7/8`. -/
structure BoundaryEstimates (q : UnitCube) (k : ℕ) (z : ℝ) (η : ℝ := 1 / 3) : Prop where
  half_le : 1 / 2 ≤ q.centralScore k
  square_or_score : q.containsSquareAt z ∨ 1 / 2 + η ≤ q.centralScore k

/-- The geometric hypotheses of the transfer for a single side length. -/
structure LocalEstimates (k : ℕ) (η : ℝ := 1 / 3) : Prop where
  central (q : UnitCube) (h : q.closedTile ⊆ container k)
    (hl : 1 ≤ q.center 2) (hu : q.center 2 ≤ (k : ℝ) - 1) : 1 ≤ q.centralScore k
  lower (q : UnitCube) (h : q.closedTile ⊆ container k)
    (hl : q.center 2 < 1) : BoundaryEstimates q k (7 / 8) η

theorem LocalEstimates.upper {k : ℕ} {η : ℝ} (H : LocalEstimates k η) (q : UnitCube)
    (h : q.closedTile ⊆ container k) (hu : (k : ℝ) - 1 < q.center 2) :
    BoundaryEstimates q k (k - 7 / 8 : ℝ) η := by
  have hc : (q.reflect k).center 2 < 1 := by change (k : ℝ) - q.center 2 < 1; linarith
  obtain ⟨hs, hcases⟩ := H.lower (q.reflect k) (q.reflect_contained h) hc
  rw [q.centralScore_reflect] at hs hcases
  exact ⟨hs, hcases.imp_left q.containsSquareAt_of_reflect⟩

/-- The single-cube alternative of Section 6 on its sorted, positive orientation domain. -/
def BoundaryDichotomy : Prop :=
  ∀ q : UnitCube, Antitone q.verticalRow → 0 < q.verticalRow 2 →
    (∀ p ∈ q.closedTile, 0 ≤ p 2) → q.center 2 < 1 →
    q.containsSquareAt (7 / 8) ∨ 5 / 6 ≤ q.boundaryScore

/-- Sorting the intrinsic axes covers every orientation. A horizontal edge already
gives an inscribed square at the selected height. -/
theorem BoundaryDichotomy.atWall (H : BoundaryDichotomy) (q : UnitCube)
    (hf : ∀ p ∈ q.closedTile, 0 ≤ p 2) (hc : q.center 2 < 1) :
    q.containsSquareAt (7 / 8) ∨ 5 / 6 ≤ q.boundaryScore := by
  obtain ⟨q', hcenter, htile, hn, hs⟩ := q.exists_sorted
  have hf' (p : Point3) (hp : p ∈ q'.closedTile) : 0 ≤ p 2 := hf p (htile ▸ hp)
  have hc' : q'.center 2 < 1 := hcenter ▸ hc
  have h : q'.containsSquareAt (7 / 8) ∨ 5 / 6 ≤ q'.boundaryScore := by
    rcases eq_or_lt_of_le (hn 2) with hzero | hpos
    · exact Or.inl (q'.containsSquareAt_of_horizontal_edge (hn 0) (hn 1) hzero.symm hf' hc'.le)
    · exact H q' hs hpos hf' hc'
  simpa only [UnitCube.containsSquareAt, UnitCube.sectionAt, UnitCube.boundaryScore, htile] using h

/-- A central cube recovers the volume of both caps from the cutting sections. -/
theorem UnitCube.one_le_centralScore (q : UnitCube) {k : ℕ}
    (hl : 1 ≤ q.center 2) (hu : q.center 2 ≤ (k : ℝ) - 1) : 1 ≤ q.centralScore k := by
  apply q.one_le_centralScore_of_caps _ (q.upperCap_le_half_section hu)
  have hc : (q.reflect 0).center 2 ≤ -1 := by change 0 - q.center 2 ≤ -1; linarith
  have h := (q.reflect 0).upperCap_le_half_section hc
  simpa only [q.upperCap_reflect, q.section_area_reflect, zero_sub, neg_neg] using h

theorem BoundaryDichotomy.localEstimates (H : BoundaryDichotomy) {k : ℕ} (hk : 3 ≤ k) :
    LocalEstimates k where
  central q _ hl hu := q.one_le_centralScore hl hu
  lower q h hc := by
    have hf (p : Point3) (hp : p ∈ q.closedTile) : 0 ≤ p 2 := (h hp).1 2
    constructor <;> rw [q.centralScore_eq_boundaryScore hk hc]
    · exact q.half_le_boundaryScore hf hc.le
    · convert H.atWall q hf hc using 2
      norm_num

private theorem boundary_counts {ι : Type*} [Fintype ι] {x : ℝ} {k : ℕ}
    (P : Packing ι x) (hx : 0 ≤ x) (hxk : x < k)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile)
    (near : ι → Prop) [DecidablePred near] (z : ℝ)
    [DecidablePred fun i => near i ∧ (P.tile i).containsSquareAt z]
    (harea : ∀ i, near i → 1 ≤ volume.real ((P.tile i).sectionAt z)) :
    (∑ i, if near i then (1 : ℝ) else 0) ≤ (k : ℝ) ^ 2 - 1 ∧
    (∑ i, if near i ∧ (P.tile i).containsSquareAt z then (1 : ℝ) else 0) ≤
        SquarePacking.strictPackingNumber k := by
  classical
  let s := Finset.univ.filter near
  let g := Finset.univ.filter fun i => near i ∧ (P.tile i).containsSquareAt z
  have near_of_mem (i : s) : near i.val := (Finset.mem_filter.mp i.prop).2
  let Ps := P.ofEmbedding (Function.Embedding.subtype (· ∈ s))
  have hA := Ps.sum_sectionArea_le hx (fun i j hij => hd (Subtype.val_injective.ne hij)) z
  have hs : (s.card : ℝ) ≤ x ^ 2 := by
    calc
      (s.card : ℝ) = ∑ _ : s, (1 : ℝ) := by simp
      _ ≤ ∑ i : s, volume.real ((Ps.tile i).sectionAt z) :=
        Finset.sum_le_sum fun i _ => harea i (near_of_mem i)
      _ ≤ x ^ 2 := hA
  have hlt : s.card < k ^ 2 := by
    exact_mod_cast hs.trans_lt (pow_lt_pow_left₀ hxk hx (by decide : 2 ≠ 0))
  have hg := (P.ofEmbedding (Function.Embedding.subtype (· ∈ g))).card_le_planar_strictPackingNumber
    hx hxk (fun i j hij => hd (Subtype.val_injective.ne hij)) z
    (fun i => (Finset.mem_filter.mp i.prop).2.2)
  rw [Finset.sum_boole, Finset.sum_boole]
  constructor
  · change (s.card : ℝ) ≤ (k : ℝ) ^ 2 - 1
    have hsucc : (s.card : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by exact_mod_cast hlt
    linarith
  · exact_mod_cast (show g.card ≤ SquarePacking.strictPackingNumber k by simpa using hg)

/-- A boundary tile without a unit square pays an additional score `η`.
Counting both boundary layers transfers twice that gain to the strict deficit. -/
theorem Packing.strict_count_bound_of_penalty {ι : Type*} [Fintype ι] {x η : ℝ} {k : ℕ}
    (hk : 3 ≤ k) (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) (H : LocalEstimates k η)
    (P : Packing ι x) (hx : 0 ≤ x) (hxk : x < k)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile) :
    1 + 2 * η * SquarePacking.cStar k < (k : ℝ) ^ 3 - Fintype.card ι := by
  classical
  let low (i : ι) := (P.tile i).center 2 < 1
  let high (i : ι) := (k : ℝ) - 1 < (P.tile i).center 2
  let z : ℝ := 7 / 8
  let w : ℝ := k - z
  have hbox (i : ι) : (P.tile i).closedTile ⊆ container k :=
    (P.contained i).trans (Icc_subset_Icc le_rfl fun _ => hxk.le)
  have hl (i) (h : low i) := H.lower _ (hbox i) h
  have hu (i) (h : high i) := H.upper _ (hbox i) h
  obtain ⟨hL, hG⟩ := boundary_counts P hx hxk hd low z
    (fun i hi => (P.tile i).one_le_lower_section_area (hbox i) (le_of_lt hi))
  obtain ⟨hU, hJ⟩ := boundary_counts P hx hxk hd high w
    (fun i hi => (P.tile i).one_le_upper_section_area (hbox i) (le_of_lt hi))
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have charge (i : ι) : (1 : ℝ) ≤ (P.tile i).centralScore k +
      (1 / 2 - η) * ((if low i then 1 else 0) + (if high i then 1 else 0)) +
      η * ((if low i ∧ (P.tile i).containsSquareAt z then 1 else 0) +
        (if high i ∧ (P.tile i).containsSquareAt w then 1 else 0)) := by
    by_cases l : low i
    · have u : ¬ high i := by dsimp [high, low] at *; linarith
      by_cases g : (P.tile i).containsSquareAt z
      · simp [l, u, g]; linarith [(hl i l).half_le]
      · have hb := (hl i l).square_or_score.resolve_left g
        simp [l, u, g]; linarith
    · by_cases u : high i
      · by_cases g : (P.tile i).containsSquareAt w
        · simp [l, u, g]; linarith [(hu i u).half_le]
        · have hb := (hu i u).square_or_score.resolve_left g
          simp [l, u, g]; linarith
      · have hc := H.central _ (hbox i) (le_of_not_gt l) (le_of_not_gt u)
        simp [l, u]; linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => charge i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hmass := P.sum_centralScore_lt (by omega : 2 ≤ k) hx hxk hd
  have hD : (SquarePacking.packingDeficiency k : ℝ) + SquarePacking.strictPackingNumber k =
      (k : ℝ) ^ 2 := by
    exact_mod_cast Nat.sub_add_cancel (SquarePacking.strictPackingNumber_le_sq k)
  rw [SquarePacking.packingDeficiency_eq_cStar_add_one (by omega), Nat.cast_add, Nat.cast_one] at hD
  have hnear := mul_le_mul_of_nonneg_left (add_le_add hL hU) (sub_nonneg.mpr hη')
  have hgood := mul_le_mul_of_nonneg_left (add_le_add hG hJ) hη
  nlinarith only [hsum, hmass, hnear, hgood, congrArg (η * ·) hD]

/-- One deletion still requires the full side for `k ≥ 3`. Only the baseline strip mass
and the counting planes enter this argument. -/
theorem minimumSide_cube_sub_one_of_strip {k : ℕ} (hk : 3 ≤ k) :
    minimumSide (k ^ 3 - 1) = k := by
  have H : LocalEstimates k 0 := by
    refine ⟨fun q _ hl hu => q.one_le_centralScore hl hu, ?_⟩
    intro q h hc
    have hf (p : Point3) (hp : p ∈ q.closedTile) : 0 ≤ p 2 := (h hp).1 2
    have hm := q.half_le_boundaryScore hf hc.le
    rw [← q.centralScore_eq_boundaryScore hk hc] at hm
    exact ⟨hm, Or.inr (by simpa using hm)⟩
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hxk⟩ :=
    minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (show 0 < k by omega))
  obtain ⟨_, hy, hyk, Q, hd⟩ := P.exists_closed_disjoint hx hxk
  have h := Q.strict_count_bound_of_penalty hk le_rfl (by norm_num) H hy hyk hd
  simp only [mul_zero, zero_mul, add_zero, Fintype.card_fin] at h
  have hn : strictPackingNumber k + 1 < k ^ 3 := by
    exact_mod_cast (show (strictPackingNumber k : ℝ) + 1 < (k : ℝ) ^ 3 by linarith)
  apply (minimumSide_eq_integer_iff (by omega) (Nat.sub_le ..)).mpr
  omega

/-- At score `5/6` the gain over a boundary square is `1/3`. -/
theorem Packing.strict_count_bound {ι : Type*} [Fintype ι] {x : ℝ} {k : ℕ} (hk : 3 ≤ k)
    (H : LocalEstimates k) (P : Packing ι x) (hx : 0 ≤ x) (hxk : x < k)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile) :
    3 * Fintype.card ι + 2 * SquarePacking.packingDeficiency k + 1 < 3 * k ^ 3 := by
  have h := P.strict_count_bound_of_penalty hk (by norm_num) (by norm_num) H hx hxk hd
  rw [SquarePacking.packingDeficiency_eq_cStar_add_one (by omega)]
  exact_mod_cast (show (3 : ℝ) * Fintype.card ι + 2 * (SquarePacking.cStar k + 1 : ℝ) + 1 <
    3 * (k : ℝ) ^ 3 by linarith)

/-- Proposition 2.1, applied to a packing realizing the largest strict cube count. -/
theorem strict_deficiency_transfer_of_local {k : ℕ} (hk : 3 ≤ k) (H : LocalEstimates k) :
    2 * SquarePacking.packingDeficiency k + 1 < 3 * packingDeficiency k := by
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hxk⟩ :=
    minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (by omega : 0 < k))
  obtain ⟨_, hy, hyk, Q, hd⟩ := P.exists_closed_disjoint hx hxk
  have h := Q.strict_count_bound hk H hy hyk hd
  rw [Fintype.card_fin] at h
  have hs := strictPackingNumber_le_cube k
  unfold packingDeficiency
  omega

/-- The exact floor in Theorem 1.1 follows from the local geometric estimates. -/
theorem cStar_transfer_of_local {k : ℕ} (hk : 3 ≤ k) (H : LocalEstimates k) :
    (2 * SquarePacking.cStar k + 3) / 3 ≤ cStar k := by
  have h := strict_deficiency_transfer_of_local hk H
  rw [packingDeficiency_eq_cStar_add_one (by omega),
    SquarePacking.packingDeficiency_eq_cStar_add_one (by omega)] at h
  omega

end SquarePacking.CubePacking
