module

public import SquarePacking.WastedSpace.TailProfiles.Patch
public import SquarePacking.WastedSpace.TailProfiles.Outer
public import SquarePacking.WastedSpace.TiltScales.Tails.Patches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the upright tiles between prescribed bands -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open Set Staircase

variable {A : Set ℝ} {B H k : ℕ}

/-- Fill the part of the vertical strip above the patch with a grid. -/
private theorem strip {b : ℝ} {p : ℝ → ℝ}
    (a : Supplies A (box B H) b p) (zero : 0 ∈ A) (hk : H ≤ k) :
    Supplies A (box B k) (b + B * ((k : ℝ) - H)) (p + atAngle 0 (B * ((k : ℝ) - H))) := by
  have h : (H : ℝ) ≤ k := by exact_mod_cast hk
  let U := {z | z ∈ box B k ∧ (H : ℝ) < z.2}
  have up : ∀ z ∈ box B (↑(k - H)), (0 + z.1, H + z.2) ∈ U := by
    rintro z ⟨l,r,s,t⟩
    rw [Nat.cast_sub hk] at t
    simp only [U, mem_ofPred_eq, zero_add]
    exact ⟨⟨l,r,by positivity,by linarith⟩,by linarith⟩
  have g : Supplies A U (B * ((k : ℝ) - H)) (atAngle 0 (B * ((k : ℝ) - H))) := by
    have g := Supplies.move ((Fits.grid (mem_singleton (0 : ℝ)) B (k - H)).single zero) 0 H up
    rwa [Nat.cast_sub hk] at g
  have full := a.add g (T := box B k) (by
    rintro z ⟨l,r,s,t⟩
    exact ⟨l,r,s,t.trans_le h⟩) (fun _ h => h.1) (fun _ u v => (not_lt_of_ge u.2.2.2.le) v.2)
  exact full

/-- The deficit in the upright population exactly cancels the nominal
areas Z. This also handles coincident auxiliary angles. -/
theorem fill {S : Finset ℝ} {Z t u width : ℝ → ℝ} (zero : 0 ∈ A)
    (bands : ∀ b ∈ S, 0 ≤ width b ∧ ∃ B H : ℕ, (B : ℝ) ≤ width b ∧ H ≤ k ∧
      Supplies A (box B H) (B * (H : ℝ) - 1400 * u b)
        (atAngle (t b) (Z b - 200 * u b ^ 2) + atAngle 0 (B * (H : ℝ) - Z b)))
    {M : ℕ} (wide : ∑ b ∈ S, width b ≤ M) :
    Supplies A (box M k) (M * (k : ℝ) - 1400 * ∑ b ∈ S, u b)
      (atAngle 0 (M * (k : ℝ) - ∑ b ∈ S, Z b) +
        ∑ b ∈ S, atAngle (t b) (Z b - 200 * u b ^ 2)) := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    simpa using (Fits.grid (mem_singleton (0 : ℝ)) M k).single zero
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha] at wide ⊢
    obtain ⟨_, B, H, bw, hk, s⟩ := bands a (Finset.mem_insert_self ..)
    have le : B ≤ M := by
      have w : 0 ≤ ∑ b ∈ S, width b :=
        Finset.sum_nonneg fun b h => (bands b (Finset.mem_insert_of_mem h)).1
      exact_mod_cast (show (B : ℝ) ≤ M by linarith)
    have u' := ih (fun _ h => bands _ (Finset.mem_insert_of_mem h))
      (M := M - B) (by rw [Nat.cast_sub le]; linarith)
    have two := Tails.beside u' (strip s zero hk)
    rw [Nat.cast_sub le, sub_add_cancel] at two
    apply two.lower (by linarith)
    intro x
    simp only [Pi.add_apply, atAngle]
    split_ifs <;> exact le_of_eq (by ring)

def angles (S : Finset ℝ) (t g : ℝ → ℝ) (β γ : ℝ) :=
  insert 0 (insert β (insert γ (S.image t ∪ S.image g)))

def ledger (S : Finset ℝ) (Z t u : ℝ → ℝ) (β area core error : ℝ) :=
  atAngle 0 (core - ∑ b ∈ S, Z b) +
    (∑ b ∈ S, atAngle (t b) (Z b - 200 * u b ^ 2)) +
    atAngle β (area - core - error)

theorem assemble {S : Finset ℝ} {v : ℝ} {Z t u width : ℝ → ℝ} (hv : 4000000 ≤ v)
    (wide : ∑ b ∈ S, width b ≤ v ^ 5 / 2)
    (parts : ∀ b ∈ S, 0 ≤ width b ∧ ∃ (B H : ℕ) (γ : ℝ),
      (B : ℝ) ≤ width b ∧ (H : ℝ) ≤ v ^ 5 / 2 ∧
      ∀ {A : Set ℝ}, 0 ∈ A → t b ∈ A → γ ∈ A →
        Supplies A (box B H) (B * (H : ℝ) - 1400 * u b)
          (atAngle (t b) (Z b - 200 * u b ^ 2) + atAngle 0 (B * (H : ℝ) - Z b))) :
    ∃ (A : Finset ℝ) (β core : ℝ), A.card ≤ 3 + 2 * S.card ∧ |β| < 1 / v ^ 2 ∧
      0 ∈ A ∧ β ∈ A ∧ (∀ b ∈ S, t b ∈ A) ∧
      Supplies (A : Set ℝ) (box (v ^ 5) (v ^ 5))
        ((v ^ 5) ^ 2 - (1400 * ∑ b ∈ S, u b + 2402 * v ^ 3))
        (ledger S Z t u β ((v ^ 5) ^ 2) core (220 * v ^ 6)) := by
  classical
  obtain ⟨k, β, γ, large, small, shell⟩ := outer hv
  choose! B H g data using fun b hb => (parts b hb).2
  let A := angles S t g β γ
  have card : A.card ≤ 3 + 2 * S.card := by
    unfold A angles
    have z : (S.image t ∪ S.image g).card ≤ S.card + S.card :=
      (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    exact (Finset.card_insert_le ..).trans (by
      have a := Finset.card_insert_le γ (S.image t ∪ S.image g)
      have b := Finset.card_insert_le β (insert γ (S.image t ∪ S.image g))
      omega)
  have z : 0 ∈ A := by simp [A, angles]
  have m : β ∈ A := by simp [A, angles]
  have other : γ ∈ A := by simp [A, angles]
  have main (b) (h : b ∈ S) : t b ∈ A := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))))
  refine ⟨A, β, (k : ℝ) ^ 2, card, small, z, m, main, shell z m other ?_⟩
  rw [sq]
  refine fill z ?_ (wide.trans large)
  intro b hb
  obtain ⟨bw, hh, make⟩ := data b hb
  have mem : g b ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))))
  exact ⟨(parts b hb).1, _, _, bw, by exact_mod_cast hh.trans large, make z (main b hb) mem⟩

end SquarePacking.WastedSpace.TailProfiles
