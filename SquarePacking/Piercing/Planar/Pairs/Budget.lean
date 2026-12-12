module

public import SquarePacking.Piercing.Planar.Pairs.Area
public import SquarePacking.Piercing.Planar.Separation
public import SquarePacking.Piercing.Numbers
import Mathlib.Tactic.Linarith

/-! # How much area is lost to nearby pairs

Remove one mark from a close pair and repeat until the remaining marks
are separated. At each removal the sum of the three covered areas drops
by at most 3 − 0.003. The surviving marks admit disjoint disks.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Set
open scoped ENNReal

variable {L : ℝ} {p q : Point 2} {S : Finset (Point 2)}

def region (R : Frame) (S : Finset (Point 2)) : Set (Point 2) :=
  ⋃ p ∈ S, (square R p).closedTile

theorem region_finite (R : Frame) (S : Finset (Point 2)) : volume (region R S) ≠ ⊤ :=
  (measure_biUnion_lt_top S.finite_toSet (fun p _ =>
    show volume (square R p).closedTile < ⊤ by simp)).ne

theorem region_le (R : Frame) (S : Finset (Point 2)) :
    volume.real (region R S) ≤ S.card := by
  simpa [region, measureReal_def] using measureReal_biUnion_finset_le (μ := volume)
    S (fun p => (square R p).closedTile)

theorem region_ge (R : Frame) (hL : 2 ≤ L) (h : IsUnavoidable L S) :
    (L - 2) ^ 2 ≤ volume.real (region R S) := by
  let C : Set (Point 2) := Icc (fun _ => 1) (fun _ => L - 1)
  have sub : C ⊆ region R S := by
    intro x hx
    have cont : (square R x).closedTile ⊆ container 2 L := by
      intro p hp
      have bound (j : Fin 2) : 0 ≤ p j ∧ p j ≤ L := by
        have h₁ : 1 ≤ x j := hx.1 j
        have h₂ : x j ≤ L - 1 := hx.2 j
        have hd := square_distance hp j
        constructor <;> linarith only [abs_le.mp hd, h₁, h₂]
      exact ⟨fun j => (bound j).1, fun j => (bound j).2⟩
    obtain ⟨p, hp, hit⟩ := h _ cont
    exact mem_iUnion₂.mpr ⟨p, hp, (mem_square_comm R p x).mp hit⟩
  have vol : volume.real C = (L - 2) ^ 2 := by
    simp [C, measureReal_def, Real.volume_Icc_pi, show L - 1 - 1 = L - 2 by ring,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hL)]
  exact vol.ge.trans (measureReal_mono sub (region_finite _ _))

private theorem min_overlap {x y : ℝ} (hx : |x| ≤ 0.99) (hy : |y| ≤ 0.99)
    (h : x ^ 2 + y ^ 2 < (1.14 : ℝ) ^ 2) : 0.003 ≤ overlap |x| |y| := by
  rw [overlap, max_eq_left (by linarith), max_eq_left (by linarith)]
  have aux {a b : ℝ} (ha : 0.9 < |a|) (hb : a ^ 2 + b ^ 2 < (1.14 : ℝ) ^ 2) :
      |b| ≤ 0.7 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith only [hb, sq_abs a, pow_le_pow_left₀ (by norm_num) ha.le 2]
  rcases le_or_gt |x| 0.9 with h₁ | h₁
  · rcases le_or_gt |y| 0.9 with h₂ | h₂
    · nlinarith only [h₁, h₂, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    · have hs := aux h₂ (by rwa [add_comm] : y ^ 2 + x ^ 2 < (1.14 : ℝ) ^ 2)
      nlinarith only [hs, hy, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hy)]
  · have hs := aux h₁ h
    nlinarith only [hx, hs, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hs)]

private theorem insert_bound (R : Frame) (hq : q ∈ S) (p : Point 2) :
    volume.real (region R (insert p S)) + volume.real ((square R p).closedTile ∩
      (square R q).closedTile) ≤ volume.real (region R S) + 1 := by
  classical
  have u : region R (insert p S) = region R S ∪ (square R p).closedTile := by
    simp [region, union_comm]
  have sub : (square R p).closedTile ∩ (square R q).closedTile ⊆
      region R S ∩ (square R p).closedTile :=
    fun _ h => ⟨mem_iUnion₂.mpr ⟨q, hq, h.2⟩, h.1⟩
  have h := measureReal_union_add_inter (μ := volume) (s := region R S)
    (square R p).isClosed_closedTile.measurableSet (region_finite _ _) (by simp)
  have le := measureReal_mono (μ := volume) sub
    (ne_top_of_le_ne_top (region_finite R S) (measure_mono inter_subset_left))
  rw [u]
  exact (add_le_add_right le _).trans_eq (by simpa [measureReal_def] using h)

def areaSum (R : Fin 3 → Frame) (S : Finset (Point 2)) :=
  ∑ i, volume.real (region (R i) S)

theorem area_budget (R : Fin 3 → Frame)
    (close : ∀ {p q : Point 2}, (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < (1.14 : ℝ) ^ 2 →
      ∃ i, ∀ j, |project (R i) p j - project (R i) q j| ≤ 0.99)
    (hL : 0 ≤ L) (hs : ∀ p ∈ S, p ∈ container 2 L) :
    areaSum R S ≤ 2.997 * S.card + 0.003 * ((L + 1.14) ^ 2 / (Real.pi * 0.57 ^ 2)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (1.14 : ℝ) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
    · have cap := (le_div_iff₀ (by positivity : 0 < Real.pi * 0.57 ^ 2)).mpr
        (separated_card hL S hs sep)
      rw [areaSum, Fin.sum_univ_three]
      linarith only [cap, region_le (R 0) S, region_le (R 1) S, region_le (R 2) S]
    push Not at sep
    obtain ⟨p, hp, q, hq, ne, near⟩ := sep
    let T := S.erase p
    have eq : insert p T = S := Finset.insert_erase hp
    have le := ih T (Finset.erase_ssubset hp) (fun z hz => hs _ (Finset.mem_of_mem_erase hz))
    have count : (T.card : ℝ) + 1 = S.card := by exact_mod_cast Finset.card_erase_add_one hp
    let loss (i) := volume.real ((square (R i) p).closedTile ∩ (square (R i) q).closedTile)
    have step (i) : volume.real (region (R i) S) + loss i ≤ volume.real (region (R i) T) + 1 := by
      rw [← eq]
      exact insert_bound _ (show q ∈ T from Finset.mem_erase.mpr ⟨ne.symm, hq⟩) _
    obtain ⟨i, hi⟩ := close near
    have saving : 0.003 ≤ ∑ j, loss j := by
      refine le_trans ?_ (Finset.single_le_sum (f := loss) (fun j _ => measureReal_nonneg)
        (Finset.mem_univ i))
      rw [show loss i = _ from pair_area (R i) p q]
      exact min_overlap (hi 0) (hi 1) (by rwa [project_sq])
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at total
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one] at total
    unfold areaSum at le ⊢
    linarith only [saving, total, le, count]

end SquarePacking.Piercing.Planar
