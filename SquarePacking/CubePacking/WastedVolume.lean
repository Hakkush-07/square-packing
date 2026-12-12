module

public import SquarePacking.CubePacking.Dichotomy
public import SquarePacking.HypercubePacking.Deficiency
import Mathlib.Tactic.FinCases

/-! # Wasted volume in a cube at a real side length

Use just the lower wall, so the two ends of a short container never interfere.
The single-cube estimates apply at the same two heights for every real side.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SquarePacking.CubePacking

private theorem UnitCube.one_le_boundaryScore (q : UnitCube) (hc : 1 ≤ q.center 2) :
    1 ≤ q.boundaryScore := by
  have hr : (q.reflect 0).center 2 ≤ -1 := by change 0 - q.center 2 ≤ -1; linarith
  have hcap := (q.reflect 0).upperCap_le_half_section hr
  simp only [q.upperCap_reflect, q.section_area_reflect, zero_sub, neg_neg] at hcap
  let S := q.closedTile ∩ {p | 1 ≤ p 2}
  have hu : q.lowerCap 1 ∪ S = q.closedTile := by
    ext p
    change ((p ∈ q.closedTile ∧ p 2 < 1) ∨ (p ∈ q.closedTile ∧ 1 ≤ p 2)) ↔ p ∈ q.closedTile
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      exact (lt_or_ge (p 2) 1).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
  have h := measureReal_union_le (μ := volume) (q.lowerCap 1) S
  rw [hu, show volume.real q.closedTile = 1 by simp [measureReal_def]] at h
  change 1 ≤ volume.real S + _
  linarith

private theorem Packing.sum_boundaryScore_le {ι : Type*} [Fintype ι] {x : ℝ}
    (P : Packing ι x) (hx : 1 ≤ x)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile) :
    ∑ i, (P.tile i).boundaryScore ≤ x ^ 2 * (x - 1 / 2) := by
  let lo : Point3 := ![0, 0, 1]
  let hi : Point3 := fun _ => x
  have hbox : lo ≤ hi := by intro j; fin_cases j <;> simp [lo, hi] <;> linarith
  have hm : MeasurableSet {p : Point3 | 1 ≤ p 2} :=
    measurableSet_le measurable_const (measurable_pi_apply 2)
  have hV := sum_volumeReal_le (T := Icc lo hi) isCompact_Icc.measure_ne_top
    (fun i => (P.tile i).isClosed_closedTile.measurableSet.inter hm)
    (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
    (fun i p hp => show p ∈ Icc lo hi from
      ⟨fun j => by
        fin_cases j
        · exact (P.contained i hp.1).1 0
        · exact (P.contained i hp.1).1 1
        · exact hp.2, (P.contained i hp.1).2⟩)
  rw [measureReal_def, Real.volume_Icc_pi_toReal hbox, Fin.prod_univ_three] at hV
  change _ ≤ (x - 0) * (x - 0) * (x - 1) at hV
  have hA := P.sum_sectionArea_le (by linarith) hd 1
  simp only [UnitCube.boundaryScore, Finset.sum_add_distrib, ← Finset.sum_div]
  linarith

private theorem Packing.one_wall_count (cover : Dichotomy.Covered)
    {ι : Type*} [Fintype ι] {x : ℝ} (P : Packing ι x)
    (hx : 1 ≤ x) (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile) :
    (x ^ 2 - SquarePacking.packingNumber x x) / 3 ≤ x ^ 3 - Fintype.card ι := by
  classical
  let near (i : ι) := (P.tile i).center 2 < 1
  let good (i : ι) := near i ∧ (P.tile i).containsSquareAt (7 / 8)
  let n := Finset.univ.filter near
  let g := Finset.univ.filter good
  let N := P.ofEmbedding (Function.Embedding.subtype (· ∈ n))
  let G := P.ofEmbedding (Function.Embedding.subtype (· ∈ g))
  have hn : (n.card : ℝ) ≤ x ^ 2 := calc
    (n.card : ℝ) = ∑ _ : n, (1 : ℝ) := by simp
    _ ≤ ∑ i : n, volume.real ((N.tile i).sectionAt (7 / 8)) :=
      Finset.sum_le_sum fun i _ => (P.tile i.val).one_le_lower_section_area (P.contained i.val)
        ((Finset.mem_filter.mp i.prop).2 : near i.val).le
    _ ≤ x ^ 2 := N.sum_sectionArea_le (by linarith) (fun _ _ h => hd (Subtype.val_injective.ne h)) _
  have hsq := G.inscribedSquares (fun _ _ h => hd (Subtype.val_injective.ne h)) (7 / 8)
    (fun i => ((Finset.mem_filter.mp i.prop).2 : good i.val).2)
  have hg : (g.card : ℝ) ≤ SquarePacking.packingNumber x x := by
    exact_mod_cast (show g.card ≤ SquarePacking.packingNumber x x by
      simpa using hsq.card_le_packingNumber (by linarith) (by linarith))
  have charge (i : ι) : (1 : ℝ) ≤ (P.tile i).boundaryScore +
      (if near i then 1 else 0) / 6 + (if good i then 1 else 0) / 3 := by
    by_cases h : near i
    · have hf (p : Point3) (hp : p ∈ (P.tile i).closedTile) := (P.contained i hp).1 2
      by_cases hg : (P.tile i).containsSquareAt (7 / 8)
      · simp [good, h, hg]
        linarith [(P.tile i).half_le_boundaryScore hf h.le]
      · have hscore := ((boundaryDichotomy cover).atWall (P.tile i) hf h).resolve_left hg
        simp [good, h, hg]
        linarith
    · simpa [good, h] using (P.tile i).one_le_boundaryScore (le_of_not_gt h)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => charge i
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  change (Fintype.card ι : ℝ) ≤ (∑ i, (P.tile i).boundaryScore) + n.card / 6 + g.card / 3 at hsum
  nlinarith only [P.sum_boundaryScore_le hx hd, hsum, hn, hg]

/-- For every real side at least one, the wasted volume in a cube is at least
one third of the wasted area in the corresponding square. -/
theorem minimumWaste_three_transfer (cover : Dichotomy.Covered) {x : ℝ} (hx : 1 ≤ x) :
    SquarePacking.minimumWaste x / 3 ≤ HypercubePacking.minimumWaste 3 x := by
  let M := SquarePacking.packingNumber x x
  let n := HypercubePacking.packingNumber 3 x
  obtain ⟨P⟩ := HypercubePacking.packingNumber_attained 3 x
  have hx₀ : 0 ≤ x := by linarith
  have hnext : x < SquarePacking.minimumSide (M + 1) := by
    by_contra! h
    have hn := (SquarePacking.nonempty_packing_iff hx₀ hx₀).mp
      (SquarePacking.minimumSide_le_iff.mp h).2
    change M + 1 ≤ M at hn
    omega
  change (x * x - (M : ℝ)) / 3 ≤ x ^ 3 - (n : ℝ)
  have hy : ∀ᶠ y in 𝓝[>] x, (y * y - (M : ℝ)) / 3 ≤ y ^ 3 - (n : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hnext] with y hy
    obtain ⟨z, _, hzy, Q, hd⟩ := P.exists_closed_disjoint hx₀ hy.1
    let Q' : Packing (Fin n) y := ⟨Q.tile,
      fun i => (Q.contained i).trans (Icc_subset_Icc le_rfl fun _ => hzy.le), Q.disjoint⟩
    have hy₀ : 0 ≤ y := hx₀.trans hy.1.le
    have hcount : SquarePacking.packingNumber y y ≤ M := by
      by_contra! h
      have hfeas := (SquarePacking.nonempty_packing_iff hy₀ hy₀).mpr
        (show M + 1 ≤ SquarePacking.packingNumber y y by omega)
      exact hy.2.not_ge (SquarePacking.minimumSide_le_iff.mpr ⟨hy₀, hfeas⟩)
    have h := Q'.one_wall_count cover (hx.trans hy.1.le) hd
    simp only [Fintype.card_fin] at h
    have hr : (SquarePacking.packingNumber y y : ℝ) ≤ M := by exact_mod_cast hcount
    nlinarith only [hr, h]
  exact le_of_tendsto_of_tendsto
    ((show Continuous (fun y : ℝ => (y * y - (M : ℝ)) / 3) by fun_prop).continuousWithinAt)
    ((show Continuous (fun y : ℝ => y ^ 3 - (n : ℝ)) by fun_prop).continuousWithinAt) hy

end SquarePacking.CubePacking
