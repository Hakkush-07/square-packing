module

public import SquarePacking.WastedSpace.Staircase.Populations
public import SquarePacking.WastedSpace.TiltScales.Population
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the orientations after deleting surplus tiles

A deletion can remove at most one tile from any specified population.
We keep the three lower bounds simultaneously. Since they account for
nearly all the area, they give useful upper bounds as well.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace

open Staircase

/-- The population at the smaller tilt has order L^(9/5), while the
population at the larger tilt has the prescribed order Z. -/
def HasTiltPopulations {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (Z : ℝ) : Prop :=
  let v := L ^ (1 / 5 : ℝ)
  P.UsesAtMost 3 ∧ ∃ β γ : ℝ, 0 < -β ∧ -β < γ ∧ γ < Real.pi / 4 ∧
    -β * v ^ 2 ∈ Icc (1 / 2 : ℝ) 4 ∧ γ * v ∈ Icc (1 : ℝ) 6 ∧
    (∀ i, (P.tile i).angle ∈ ({0, β, γ} : Set ℝ)) ∧
    let N₁ := P.orientationCount (orientation 0)
    let N₂ := P.orientationCount (orientation β)
    let N₃ := P.orientationCount (orientation γ)
    0 < N₁ ∧ N₁ + N₂ + N₃ = n ∧
      v ^ 9 / 2 ≤ N₂ ∧ (N₂ : ℝ) ≤ 5 * v ^ 9 ∧
      Z / 12 ≤ N₃ ∧ (N₃ : ℝ) ≤ 80 * Z

namespace TiltScales

private def copies {m : ℕ} (f : Fin m → UnitSquare) (θ : ℝ) : ℝ :=
  ∑ i, if (f i).angle = θ then (1 : ℝ) else 0

private theorem copies_trim {m n : ℕ} (f : Fin m → UnitSquare) (le : n ≤ m) (θ : ℝ) :
    copies f θ - (m - (n : ℝ)) ≤ copies (f ∘ Fin.castLE le) θ := by
  let g (i : Fin m) := 1 - (if (f i).angle = θ then (1 : ℝ) else 0)
  have a : ∑ i, g (Fin.castLE le i) ≤ ∑ i, g i := by
    rw [← Finset.sum_image (Fin.castLE_injective le).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by unfold g; split <;> norm_num)
  simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at a
  simp only [copies, Function.comp_apply]
  linarith only [a]

/-- Trim to n tiles, charging the entire surplus against each lower bound. -/
private theorem trim {L : ℝ} {A : Set ℝ} {b : ℝ} {p : ℝ → ℝ} {n : ℕ}
    (s : Supplies A (box L L) b p) (hl : 0 ≤ L) (hn : (n : ℝ) ≤ b) :
    ∃ P : Packing (Fin n) L L, (∀ i, (P.tile i).angle ∈ A) ∧
      ∀ θ, p θ - (L ^ 2 - n) ≤ copies P.tile θ := by
  obtain ⟨m,P,hm,ha,hc⟩ := s.toPacking
  have le : n ≤ m := by exact_mod_cast hn.trans hm
  have area : (m : ℝ) ≤ L ^ 2 := by simpa [sq] using P.card_le_area hl hl
  refine ⟨⟨P.tile ∘ Fin.castLE le, fun i => P.contained _,
    fun _ _ hij => P.disjoint ((Fin.castLE_injective le).ne hij)⟩, fun _ => ha _, fun θ => ?_⟩
  apply le_trans _ (copies_trim P.tile le θ)
  exact sub_le_sub (hc θ) (by linarith only [area])

private theorem count_eq {L β γ : ℝ} {n : ℕ} (P : Packing (Fin n) L L)
    (bp : 0 < -β) (bg : -β < γ) (gu : γ < Real.pi / 4)
    (ang : ∀ i, (P.tile i).angle ∈ ({0, β, γ} : Set ℝ)) :
    (∀ θ ∈ ({0, β, γ} : Set ℝ), copies P.tile θ = P.orientationCount (orientation θ)) ∧
    P.orientationCount (orientation 0) + P.orientationCount (orientation β) +
      P.orientationCount (orientation γ) = n := by
  classical
  have rep (x : ℝ) (hx : x ∈ ({0, β, γ} : Set ℝ)) : (orientation x).toReal = 4 * x := by
    apply Real.Angle.toReal_coe_eq_self_iff.mpr
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
  have eq (θ : ℝ) (hθ : θ ∈ ({0, β, γ} : Set ℝ)) :
      copies P.tile θ = P.orientationCount (orientation θ) := by
    have iff (i) : (P.tile i).angle = θ ↔ orientation (P.tile i).angle = orientation θ := by
      refine ⟨congrArg orientation, fun e => ?_⟩
      have a := congrArg Real.Angle.toReal e
      rw [rep _ (ang i), rep _ hθ] at a
      linarith
    simp [copies, Packing.orientationCount, iff]
  refine ⟨eq, Nat.cast_injective (R := ℝ) ?_⟩
  rw [Nat.cast_add, Nat.cast_add, ← eq 0 (by simp), ← eq β (by simp), ← eq γ (by simp)]
  unfold copies
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have step (i) : (if (P.tile i).angle = 0 then (1 : ℝ) else 0) +
      (if (P.tile i).angle = β then 1 else 0) + (if (P.tile i).angle = γ then 1 else 0) = 1 := by
    have a := ang i
    simp only [mem_insert_iff, mem_singleton_iff] at a
    have a₁ : β ≠ 0 := by linarith
    have a₂ : γ ≠ 0 := by linarith
    have a₃ : β ≠ γ := by linarith
    rcases a with e | e | e <;> simp [e, a₁, a₂, a₃, a₁.symm, a₂.symm, a₃.symm]
  simp [step]

private theorem separation {v β γ : ℝ} (hv : 4000000 ≤ v)
    (bs : -β * v ^ 2 ∈ Icc (1 / 2 : ℝ) 4) (gs : γ * v ∈ Icc (1 : ℝ) 6) :
    0 < -β ∧ -β < γ ∧ γ < Real.pi / 4 := by
  have vp : 0 < v := by linarith
  refine ⟨pos_of_mul_pos_left (by linarith [bs.1] : 0 < -β * v ^ 2) (sq_nonneg v), ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg v)
    linarith only [hv, bs.2, mul_le_mul_of_nonneg_right gs.1 vp.le]
  · apply lt_of_mul_lt_mul_right _ vp.le
    linarith only [hv, gs.2, mul_le_mul_of_nonneg_right Real.pi_gt_three.le vp.le]

private theorem populations {L v Z : ℝ} {n : ℕ} (eq : v ^ 5 = L) (hv : 4000000 ≤ v)
    (lo : v ^ 6 ≤ Z) (hi : Z ≤ v ^ 7)
    (enough : 1840 * v ^ 3 ≤ L ^ 2 - n) (loss : L ^ 2 - n ≤ 5000 * v ^ 3) :
    ∃ P : Packing (Fin n) L L, HasTiltPopulations P Z := by
  classical
  have vp : 0 < v := by linarith
  have lp : 0 < L := eq ▸ pow_pos vp 5
  have e : v ^ 10 = L ^ 2 := by rw [← eq]; ring
  obtain ⟨β,γ,D,bs,gs,dl,du,s⟩ := quintic_populations hv lo hi
  obtain ⟨bp,bg,gu⟩ := separation hv bs gs
  rw [eq, e] at s
  obtain ⟨P,ang,hc⟩ := trim s lp.le (show (n : ℝ) ≤ _ by linarith only [enough])
  obtain ⟨cnt,sum⟩ := count_eq P bp bg gu ang
  have three : P.UsesAtMost 3 := by
    refine ⟨{orientation 0,orientation β,orientation γ}, (Finset.card_insert_le ..).trans
      (by have h := Finset.card_insert_le (orientation β) {orientation γ}
          rw [Finset.card_singleton] at h
          omega),
      fun i => ?_⟩
    have a := ang i
    simp only [mem_insert_iff, mem_singleton_iff] at a
    rcases a with h | h | h <;> simp [h]
  have root : L ^ (1 / 5 : ℝ) = v := by
    rw [← eq, ← Real.rpow_natCast_mul vp.le]
    norm_num
  refine ⟨P, ?_⟩
  unfold HasTiltPopulations
  rw [root]
  refine ⟨three, β, γ, bp, bg, gu, bs, gs, ang, ?_⟩
  have ca := (hc 0).trans_eq (cnt 0 (by simp))
  have cb := (hc β).trans_eq (cnt β (by simp))
  have cg := (hc γ).trans_eq (cnt γ (by simp))
  have a₁ : β ≠ 0 := by linarith
  have a₂ : γ ≠ 0 := by linarith
  have a₃ : β ≠ γ := by linarith
  simp only [Pi.add_apply, atAngle, ite_true, ite_false, a₁, a₂, a₃, Ne.symm a₁,
    Ne.symm a₂, Ne.symm a₃, add_zero, zero_add] at ca cb cg
  have h3 : 60000 ≤ v ^ 3 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4000000) hv 3]
  have small : 12 * (L ^ 2 - n) ≤ v ^ 6 := by
    linarith only [loss,mul_le_mul_of_nonneg_right h3 (show 0 ≤ v ^ 3 by positivity)]
  have v69 : 1000 * v ^ 6 ≤ v ^ 9 := by
    linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ v ^ 6 by positivity),
      show 0 ≤ v ^ 6 by positivity]
  have z9 : 100 * Z ≤ v ^ 9 := by
    have v2 : 100 ≤ v ^ 2 := by nlinarith
    linarith only [hi,mul_le_mul_of_nonneg_right v2 (show 0 ≤ v ^ 7 by positivity)]
  refine ⟨?_, sum, ?_⟩
  · apply Nat.cast_pos (α := ℝ) |>.mp
    linarith only [ca,small,du,e,v69,z9,mul_le_mul_of_nonneg_right hv
      (show 0 ≤ v ^ 9 by positivity),show 0 < v ^ 9 by positivity]
  · have total := congrArg (Nat.cast (R := ℝ)) sum
    rw [Nat.cast_add,Nat.cast_add] at total
    have area : (n : ℝ) ≤ L ^ 2 := by simpa [sq] using P.card_le_area lp.le lp.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [ca,cb,cg,total,area,small,dl,du,lo,v69,z9,show 0 < v ^ 6 by positivity]

end TiltScales

/-- A prescribed total and a prescribed order of the count at the larger
tilt, with no restriction on the fractional part of L. -/
theorem prescribed_tilt_populations {L Z : ℝ} {n : ℕ} (large : 4000000 ^ 5 ≤ L)
    (lo : L ^ (6 / 5 : ℝ) ≤ Z) (hi : Z ≤ L ^ (7 / 5 : ℝ))
    (enough : 1840 * L ^ (3 / 5 : ℝ) ≤ L ^ 2 - n)
    (loss : L ^ 2 - n ≤ 5000 * L ^ (3 / 5 : ℝ)) :
    ∃ P : Packing (Fin n) L L, HasTiltPopulations P Z := by
  let v := L ^ (1 / 5 : ℝ)
  have lp : 0 ≤ L := by linarith
  have eq : v ^ 5 = L := by unfold v; rw [← Real.rpow_mul_natCast lp]; norm_num
  have hv : 4000000 ≤ v := by
    apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (Real.rpow_nonneg lp _)
    rwa [eq]
  apply TiltScales.populations eq hv
  all_goals unfold v; rw [← Real.rpow_mul_natCast lp]; norm_num; first | assumption | linarith

/-- The full range of counts in Section 8 of the three-orientation paper.
Taking Z = L^ν gives every exponent from 6/5 through 7/5. -/
theorem three_orientation_population_range {L Z : ℝ} (large : 4000000 ^ 5 ≤ L)
    (lo : L ^ (6 / 5 : ℝ) ≤ Z) (hi : Z ≤ L ^ (7 / 5 : ℝ)) :
    ∃ (n : ℕ) (P : Packing (Fin n) L L),
      P.waste ≤ 1841 * L ^ (3 / 5 : ℝ) ∧ HasTiltPopulations P Z := by
  let R := L ^ (3 / 5 : ℝ)
  have lp : 1 ≤ L := by linarith
  have rp : 1 ≤ R := Real.one_le_rpow lp (by norm_num)
  have small : R ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le lp (by norm_num : (3 / 5 : ℝ) ≤ 1)
  let n := ⌊L ^ 2 - 1840 * R⌋₊
  have h : (n : ℝ) ≤ L ^ 2 - 1840 * R :=
    Nat.floor_le (by nlinarith [mul_le_mul_of_nonneg_left large (by linarith : 0 ≤ L)])
  have h' : L ^ 2 - 1840 * R < n + 1 := Nat.lt_floor_add_one _
  have bound : L ^ 2 - n ≤ 1841 * R := by linarith
  obtain ⟨P,p⟩ := prescribed_tilt_populations (n := n) large lo hi
    (by change 1840 * R ≤ _; linarith) (by change _ ≤ 5000 * R; linarith)
  refine ⟨n,P,?_,p⟩
  simpa only [Packing.waste, Fintype.card_fin, sq, R] using bound

/-- Exactly one extra square at a fixed multiple of the threshold increment.
Even with this prescribed total, the whole range of larger populations is available. -/
theorem one_extra_population_range {k : ℕ} (large : (4000000 : ℝ) ^ 5 ≤ k) :
    let x := (k : ℝ) ^ (1 / 5 : ℝ)
    let L := (k : ℝ) + 2000 / x ^ 2
    ∀ Z : ℝ, L ^ (6 / 5 : ℝ) ≤ Z → Z ≤ L ^ (7 / 5 : ℝ) →
      ∃ P : Packing (Fin (k ^ 2 + 1)) L L,
        P.waste ≤ 4000 * L ^ (3 / 5 : ℝ) ∧ HasTiltPopulations P Z := by
  intro x L Z lo hi
  have kp : (1 : ℝ) ≤ k := by linarith
  have eq : x ^ 5 = (k : ℝ) := by
    unfold x; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k)]; norm_num
  have hv : 4000000 ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    rwa [eq]
  let r := 2000 / x ^ 2
  have xp : 0 < x := by linarith
  have rp : 0 < r := by unfold r; positivity
  have ru : r ≤ 1 := (div_le_iff₀ (pow_pos xp 2)).mpr (by nlinarith)
  have re : (k : ℝ) * r = 2000 * x ^ 3 := by
    rw [← eq]
    unfold r
    field_simp
  have kl : (k : ℝ) ≤ L := le_add_of_nonneg_right rp.le
  have lk : L ≤ 2 * k := by change (k : ℝ) + r ≤ _; linarith
  have xe : x ^ 3 = (k : ℝ) ^ (3 / 5 : ℝ) := by
    unfold x; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k)]; norm_num
  have l₁ : x ^ 3 ≤ L ^ (3 / 5 : ℝ) := by
    rw [xe]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) kl (by norm_num)
  have l₂ : L ^ (3 / 5 : ℝ) ≤ 2 * x ^ 3 := by
    rw [xe]
    apply le_trans (Real.rpow_le_rpow (zero_le_one.trans (kp.trans kl)) lk
      (by norm_num : (0 : ℝ) ≤ 3/5))
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have area : L ^ 2 - ↑(k ^ 2 + 1 : ℕ) = 4000 * x ^ 3 + r ^ 2 - 1 := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    change ((k : ℝ) + r) ^ 2 - _ = _
    linarith only [re]
  have enough : 1840 * L ^ (3 / 5 : ℝ) ≤ L ^ 2 - ↑(k ^ 2 + 1 : ℕ) := by
    linarith only [l₂,area,sq_nonneg r,show 1 ≤ x ^ 3 from one_le_pow₀ (by linarith)]
  have loss : L ^ 2 - ↑(k ^ 2 + 1 : ℕ) ≤ 4000 * L ^ (3 / 5 : ℝ) := by
    linarith [pow_le_pow_left₀ rp.le ru 2]
  obtain ⟨P,p⟩ := prescribed_tilt_populations (large.trans kl) lo hi enough
    (loss.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  exact ⟨P,by simpa only [Packing.waste,Fintype.card_fin,sq] using loss,p⟩

end SquarePacking.WastedSpace
