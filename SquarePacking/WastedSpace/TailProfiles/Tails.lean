module

public import SquarePacking.WastedSpace.TailProfiles.Bands
import Mathlib.Tactic.Linarith

/-! # From disjoint bands to the separated tail inequality -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open Real

variable {n : ℕ} {L M A : ℝ} {Y : Finset ℝ}

private theorem cover_counts (P : Packing (Fin n) L L) (hm : 1 ≤ M) :
    ∃ S : Finset ℝ, Separated S ∧ (∀ s ∈ S, Valid M s) ∧
      ∀ y : ℝ, 0 < y → 1 ≤ M * (√y) ^ 3 →
        √(P.tiltTail y) ≤ ∑ s ∈ S, (if y ≤ s ^ 2 then √(population P s) else 0) := by
  classical
  let R := (Finset.univ.image fun i => √((P.tile i).inclination)).filter (Valid M)
  have ok (x) (hx : x ∈ R) : Valid M x := (Finset.mem_filter.mp hx).2
  obtain ⟨S, sub, sep, all⟩ := cover R (fun x hx => (ok _ hx).1)
  refine ⟨S, sep, fun s hs => ok s (sub hs), ?_⟩
  intro y yp low
  let F := S.filter (fun s => y ≤ s ^ 2)
  let B (s : ℝ) := Finset.univ.filter (fun i =>
    s ^ 2 / 4 < (P.tile i).inclination ∧ (P.tile i).inclination ≤ s ^ 2)
  have inc : (Finset.univ.filter (fun i => y ≤ (P.tile i).inclination)) ⊆ F.biUnion B := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have nn := yp.trans_le h
    have mem : √((P.tile i).inclination) ∈ R := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
        sqrt_pos.mpr nn, sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩, low.trans ?_⟩
      · linarith [(P.tile i).inclination_le, pi_le_four]
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt h) 3) (zero_le_one.trans hm)
    obtain ⟨s, hs, lt, le⟩ := all _ mem
    have u := (sqrt_le_iff.mp le).2
    have sp := (ok s (sub hs)).1
    have a := pow_lt_pow_left₀ lt sp.le (by decide : 2 ≠ 0)
    rw [mul_pow, sq_sqrt nn.le] at a
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, h.trans u⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, u⟩⟩
  have count : P.tiltTail y ≤ ∑ s ∈ F, population P s :=
    (Finset.card_le_card inc).trans Finset.card_biUnion_le
  rw [← Finset.sum_filter, sqrt_le_left (by positivity)]
  apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => sqrt_nonneg _))
  simp_rw [sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast count

/-- A single constant for all finite sets of separated thresholds above M^(-2/3). -/
def TailBound (C : ℝ) :=
  ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {M : ℝ}, 0 ≤ L → 1 ≤ M → P.waste ≤ M →
    ∀ Y : Finset ℝ, Separated Y → (∀ y ∈ Y, 0 < y ∧ 1 ≤ M * (√y) ^ 3) →
      ∑ y ∈ Y, mass y * √(P.tiltTail y) ≤ C * M

theorem tail_bound (ha : 0 ≤ A) (localize : Localized A) :
    TailBound (10 * (A * (20 + A))) := by
  intro L n P M hl hm hw Y sep ok
  obtain ⟨S, disj, valid, counts⟩ := cover_counts P hm
  calc
    _ ≤ ∑ y ∈ Y, ∑ s ∈ S,
        (if y ≤ s ^ 2 then mass y else 0) * √(population P s) := by
      apply Finset.sum_le_sum
      intro y hy
      have h := mul_le_mul_of_nonneg_left (counts y (ok y hy).1 (ok y hy).2) (mass_nonneg y)
      simpa only [Finset.mul_sum, mul_ite, ite_mul, mul_zero, zero_mul] using h
    _ ≤ ∑ s ∈ S, 10 * (√(s ^ 3) * √(population P s)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro s hs
      have h := mass_sum sep (fun y hy => (ok _ hy).1) (s ^ 2)
      rw [← Finset.sum_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      simpa only [mass, sqrt_sq (valid s hs).1.le] using h
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc 10]
      exact mul_le_mul_of_nonneg_left (bands ha localize P hl hm hw disj valid) (by norm_num)

end SquarePacking.WastedSpace.TailProfiles
