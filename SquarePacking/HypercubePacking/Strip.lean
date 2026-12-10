module

public import SquarePacking.HypercubePacking.Deficiency
public import SquarePacking.HypercubePacking.Separation
public import Mathlib.MeasureTheory.Measure.Real

/-! # The strip measure for one deletion in arbitrary dimension

We single out the first physical coordinate. The packing estimates below allow
independent orientations and shared tile faces in the original packing.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

variable {m : ℕ}

/-- The horizontal section at height `z`, in the remaining `m` coordinates. -/
def UnitCube.sectionAt (q : UnitCube (m + 1)) (z : ℝ) : Set (Point m) :=
  Fin.cons (α := fun _ : Fin (m + 1) => ℝ) z ⁻¹' q.closedTile

theorem UnitCube.measurableSet_sectionAt (q : UnitCube (m + 1)) (z : ℝ) :
    MeasurableSet (q.sectionAt z) :=
  (q.isClosed_closedTile.preimage (continuous_const.finCons continuous_id)).measurableSet

/-- The central slab has volume density one and surface density one half on its two faces. -/
def UnitCube.centralScore (q : UnitCube (m + 1)) (k : ℕ) : ℝ :=
  volume.real (q.closedTile ∩ {p | p 0 ∈ Icc 1 ((k : ℝ) - 1)}) +
    (volume.real (q.sectionAt 1) + volume.real (q.sectionAt ((k : ℝ) - 1))) / 2

private theorem sum_volumeReal_le {α ι : Type*} [MeasureSpace α] [Fintype ι]
    {S : ι → Set α} {T : Set α} (hT : volume T ≠ ∞)
    (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hs : ∀ i, S i ⊆ T) : ∑ i, volume.real (S i) ≤ volume.real T := by
  rw [← measureReal_iUnion_fintype hd hm (fun i => (measure_mono (hs i)).trans_lt hT.lt_top |>.ne)]
  exact measureReal_mono (iUnion_subset hs) hT

namespace Packing

variable {ι : Type*} {x : ℝ}

theorem sum_sectionArea_le [Fintype ι] (P : Packing (m + 1) ι x) (hx : 0 ≤ x)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile)
    (z : ℝ) : ∑ i, volume.real ((P.tile i).sectionAt z) ≤ x ^ m := by
  have h := sum_volumeReal_le (T := container m x) isCompact_Icc.measure_ne_top
    (fun i => (P.tile i).measurableSet_sectionAt z)
    (fun i j hij => (hd hij).preimage (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) z))
    (fun i p hp => by
      have hp' := P.contained i hp
      exact ⟨fun j => hp'.1 j.succ, fun j => hp'.2 j.succ⟩)
  simpa [measureReal_def, volume_container, ← ENNReal.ofReal_pow hx,
    ENNReal.toReal_ofReal (pow_nonneg hx m)] using h

theorem sum_centralScore_lt [Fintype ι] [NeZero m] {k : ℕ} (hk : 2 ≤ k)
    (P : Packing (m + 1) ι x) (hx : 0 ≤ x) (hxk : x < k)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile) :
    ∑ i, (P.tile i).centralScore k < (k : ℝ) ^ m * (k - 1) := by
  let lo : Point (m + 1) := Fin.cons 1 0
  let hi : Point (m + 1) := Fin.cons ((k : ℝ) - 1) (fun _ => x)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hbox : lo ≤ hi := Fin.forall_fin_succ.mpr ⟨by change 1 ≤ (k : ℝ) - 1; linarith, fun _ => hx⟩
  have hV := sum_volumeReal_le (T := Icc lo hi) isCompact_Icc.measure_ne_top
    (fun i => (P.tile i).isClosed_closedTile.measurableSet.inter
      (measurableSet_Icc.preimage (measurable_pi_apply 0)))
    (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
    (fun i p hp => by
      obtain ⟨hc, hz⟩ := hp
      have h := P.contained i hc
      exact ⟨Fin.forall_fin_succ.mpr ⟨hz.1, fun j => h.1 j.succ⟩,
        Fin.forall_fin_succ.mpr ⟨hz.2, fun j => h.2 j.succ⟩⟩)
  rw [measureReal_def, Real.volume_Icc_pi_toReal hbox, Fin.prod_univ_succ] at hV
  simp only [lo, hi, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hV
  have h₁ := P.sum_sectionArea_le hx hd 1
  have h₂ := P.sum_sectionArea_le hx hd ((k : ℝ) - 1)
  simp only [UnitCube.centralScore, Finset.sum_add_distrib, ← Finset.sum_div]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxk hx (NeZero.ne m))
    (show (0 : ℝ) < k - 1 by linarith))
  change ∑ i, volume.real ((P.tile i).closedTile ∩ {p | p 0 ∈ Icc 1 ((k : ℝ) - 1)}) ≤ _ at hV
  nlinarith only [hV, h₁, h₂]

/-- Tiles in one boundary group cost at least one unit of area on its counting plane. -/
private theorem boundary_count [Fintype ι] [NeZero m] {k : ℕ} (P : Packing (m + 1) ι x)
    (hx : 0 ≤ x) (hxk : x < k)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile)
    (near : ι → Prop) [DecidablePred near] (z : ℝ)
    (hnear : ∀ i, near i → 1 ≤ volume.real ((P.tile i).sectionAt z)) :
    (∑ i, if near i then (1 : ℝ) else 0) ≤ (k : ℝ) ^ m - 1 := by
  classical
  let s := Finset.univ.filter near
  let Q := P.ofEmbedding (Function.Embedding.subtype (· ∈ s))
  have h := Q.sum_sectionArea_le hx (fun i j hij => hd (Subtype.val_injective.ne hij)) z
  have hs : (s.card : ℝ) ≤ x ^ m := calc
    (s.card : ℝ) = ∑ _ : s, (1 : ℝ) := by simp
    _ ≤ ∑ i : s, volume.real ((Q.tile i).sectionAt z) :=
      Finset.sum_le_sum fun i _ => hnear i (Finset.mem_filter.mp i.prop).2
    _ ≤ _ := h
  have hnat : s.card < k ^ m := by
    exact_mod_cast hs.trans_lt (pow_lt_pow_left₀ hxk hx (NeZero.ne m))
  have hreal : (s.card : ℝ) + 1 ≤ (k : ℝ) ^ m := by exact_mod_cast hnat
  rw [Finset.sum_boole]
  change (s.card : ℝ) ≤ _
  linarith

end Packing

/-- Local estimates in the two boundary layers and central slab of the one-deletion proof. -/
structure StripEstimates (m k : ℕ) : Prop where
  central (q : UnitCube (m + 1)) (hq : q.closedTile ⊆ container (m + 1) k)
    (hl : 1 ≤ q.center 0) (hu : q.center 0 ≤ (k : ℝ) - 1) : 1 ≤ q.centralScore k
  lower (q : UnitCube (m + 1)) (hq : q.closedTile ⊆ container (m + 1) k) (hl : q.center 0 < 1) :
    1 / 2 ≤ q.centralScore k ∧ 1 ≤ volume.real (q.sectionAt (7 / 8))
  upper (q : UnitCube (m + 1)) (hq : q.closedTile ⊆ container (m + 1) k)
    (hu : (k : ℝ) - 1 < q.center 0) :
    1 / 2 ≤ q.centralScore k ∧ 1 ≤ volume.real (q.sectionAt ((k : ℝ) - 7 / 8))

theorem minimumSide_pow_sub_one_of_strip [NeZero m] {k : ℕ} (hk : 3 ≤ k)
    (H : StripEstimates m k) : minimumSide (m + 1) (k ^ (m + 1) - 1) = k := by
  classical
  apply (minimumSide_eq_integer_iff (by omega) (Nat.sub_le ..)).mpr
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hxk⟩ := minimumSide_lt_iff.mp
    (minimumSide_strictPackingNumber (d := m + 1) (show 0 < k by omega))
  obtain ⟨y, hy, hyk, Q, hd⟩ := P.exists_closed_disjoint hx hxk
  have hbox (i) := (Q.contained i).trans (Icc_subset_Icc le_rfl fun _ => hyk.le)
  let low i := (Q.tile i).center 0 < 1
  let high i := (k : ℝ) - 1 < (Q.tile i).center 0
  have hl i (hi : low i) := H.lower (Q.tile i) (hbox i) hi
  have hu i (hi : high i) := H.upper (Q.tile i) (hbox i) hi
  have hL := Q.boundary_count hy hyk hd low _ (fun i hi => (hl i hi).2)
  have hU := Q.boundary_count hy hyk hd high _ (fun i hi => (hu i hi).2)
  have hscore := Q.sum_centralScore_lt (by omega : 2 ≤ k) hy hyk hd
  have charge i : (1 : ℝ) ≤ (Q.tile i).centralScore k +
      ((if low i then 1 else 0) + (if high i then 1 else 0)) / 2 := by
    by_cases l : low i <;> by_cases u : high i
    · simp [l, u]; linarith [(hl i l).1]
    · simp [l, u]; linarith [(hl i l).1]
    · simp [l, u]; linarith [(hu i u).1]
    · simpa [l, u] using H.central _ (hbox i) (le_of_not_gt l) (le_of_not_gt u)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => charge i
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hreal : (strictPackingNumber (m + 1) k : ℝ) + 1 < (k : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    linarith only [hsum, hscore, hL, hU]
  have hn : strictPackingNumber (m + 1) k + 1 < k ^ (m + 1) := by exact_mod_cast hreal
  omega

/-- A lower bound on the area of each middle section of a side-two box bounds
the number of tiles in any strictly smaller box. -/
theorem middle_section_count [NeZero m] {b : ℝ}
    (H : ∀ q : UnitCube (m + 1), q.closedTile ⊆ container (m + 1) 2 →
      b ≤ volume.real (q.sectionAt 1)) :
    (strictPackingNumber (m + 1) 2 : ℝ) * b < (2 : ℝ) ^ m := by
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hxk⟩ := minimumSide_lt_iff.mp
    (minimumSide_strictPackingNumber (d := m + 1) (by decide : 0 < 2))
  obtain ⟨y, hy, hyk, Q, hd⟩ := P.exists_closed_disjoint hx hxk
  norm_num at hyk
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => H (Q.tile i)
    ((Q.contained i).trans (Icc_subset_Icc le_rfl fun _ => hyk.le))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (hsum.trans (Q.sum_sectionArea_le hy hd 1)).trans_lt
    (pow_lt_pow_left₀ hyk hy (NeZero.ne m))

/-- At side two the middle-section constant yields one deletion in every dimension
at least two, including when the horizontal section itself is one-dimensional. -/
theorem minimumSide_pow_sub_one_of_middle [NeZero m]
    (H : ∀ q : UnitCube (m + 1), q.closedTile ⊆ container (m + 1) 2 →
      2 / (1 + Real.sqrt 2) ≤ volume.real (q.sectionAt 1)) :
    minimumSide (m + 1) (2 ^ (m + 1) - 1) = 2 := by
  have h := middle_section_count H
  have hp : 2 ≤ (2 : ℝ) ^ m := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (NeZero.pos m)
  have hr : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), sq_nonneg (Real.sqrt 2 - 3 / 2)]
  rw [← mul_div_assoc, div_lt_iff₀ (show 0 < 1 + Real.sqrt 2 by positivity)] at h
  have hs : (strictPackingNumber (m + 1) 2 : ℝ) + 1 < (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) (sub_nonneg.mpr hr.le)]
  have hn : strictPackingNumber (m + 1) 2 + 1 < 2 ^ (m + 1) := by exact_mod_cast hs
  apply (minimumSide_eq_integer_iff (by decide : 0 < 2) (Nat.sub_le ..)).mpr
  omega

end SquarePacking.HypercubePacking
