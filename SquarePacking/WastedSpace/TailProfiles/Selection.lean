module

public import SquarePacking.WastedSpace.TailProfiles.Limit

/-! # Realizing countably many targets with a growing orientation allowance -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.TailProfiles

open Tails Set

variable {K : ℝ} {c : ℝ → ℝ} {g : ℝ → ℕ}

private theorem prefixes (p : Profile c) (bd : Budget c K) :
    ∃ F : ℕ → Finset ℝ, (∀ n, ∀ j ∈ F n, c j ≠ 0) ∧
      ∀ j, c j ≠ 0 → ∀ᶠ n in atTop, j ∈ F n := by
  rcases (Function.support c).eq_empty_or_nonempty with empty | ne
  · refine ⟨fun _ => ∅, by simp, fun j hj => ?_⟩
    have mem : j ∈ Function.support c := hj
    simp [empty] at mem
  obtain ⟨f, eq⟩ := (bd.countable p).exists_eq_range ne
  refine ⟨fun n => (Finset.range n).image f, ?_, ?_⟩
  · intro n j hj
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hj
    change f m ∈ Function.support c
    rw [eq]
    exact mem_range_self _
  · intro j hj
    have mem : j ∈ Function.support c := hj
    rw [eq] at mem
    obtain ⟨m, rfl⟩ := mem
    filter_upwards [eventually_gt_atTop m] with n hn
    exact Finset.mem_image_of_mem f (Finset.mem_range.mpr hn)

/-- A diverging cap always suffices. A profile supported on q exponents
can also be realized with a constant cap of 3 + 2q. -/
def Enough (c : ℝ → ℝ) (g : ℝ → ℕ) :=
  Tendsto g atTop atTop ∨ ∃ F : Finset ℝ, Function.support c ⊆ (F : Set ℝ) ∧
    ∀ᶠ L in atTop, 3 + 2 * F.card ≤ g L

/-- No rate of divergence and no monotonicity of g are required. -/
theorem select (p : Profile c) (bd : Budget c K) (grow : Enough c g) :
    ∃ S : ℝ → Finset ℝ, Exhausts S c ∧ ∀ᶠ L in atTop,
      Prepared c K L (S L) ∧ 3 + 2 * (S L).card ≤ g L ∧
        ((3 + 2 * (S L).card : ℕ) : ℝ) ≤ cost L := by
  classical
  obtain ⟨F, pos, cover⟩ := prefixes p bd
  let R (L : ℝ) (n : ℕ) := Prepared c K L (F n) ∧ 3 + 2 * (F n).card ≤ g L ∧
    ((3 + 2 * (F n).card : ℕ) : ℝ) ≤ cost L
  have big : Tendsto cost atTop atTop := tendsto_rpow_atTop (by norm_num)
  have few (n : ℕ) : ∀ᶠ L in atTop, 3 + 2 * (F n).card ≤ g L := by
    rcases grow with h | ⟨T, sub, large⟩
    · exact h.eventually_ge_atTop _
    have card : (F n).card ≤ T.card :=
      Finset.card_le_card (fun b hb => sub (pos n b hb))
    filter_upwards [large] with L hl
    omega
  have ready (n : ℕ) : ∀ᶠ L in atTop, R L n :=
    (finite p bd (pos n)).and
      ((few n).and (big.eventually_ge_atTop _))
  let j (L : ℝ) := Nat.findGreatest (R L) ⌊L⌋₊
  have inc : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [ready n, eventually_ge_atTop (n : ℝ)] with L ok hl
    exact Nat.le_findGreatest (Nat.le_floor hl) ok
  refine ⟨fun L => F (j L), fun b hb => inc.eventually (cover b hb), ?_⟩
  filter_upwards [ready 0] with L ok
  exact Nat.findGreatest_spec (Nat.zero_le _) ok

end SquarePacking.WastedSpace.TailProfiles
