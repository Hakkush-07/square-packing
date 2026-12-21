module

public import SquarePacking.Piercing.SideThree.Twenty.Axial

/-! # A finite partition for all nineteen-point configurations

Use a common positive separation from the three cuts, allowing equality
at every cut. A class may cover more test positions than any one point in it.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.SideThree.Twenty
open HypercubePacking Filter Topology

def code (x : ℝ) : ℤ :=
  if x < -1 / 2 then -3 else if x = -1 / 2 then -2 else if x < 0 then -1 else
  if x = 0 then 0 else if x < 1 / 2 then 1 else if x = 1 / 2 then 2 else 3

private theorem code_neg (x : ℝ) : code (-x) = -code x := by
  unfold code
  split_ifs <;> norm_num <;> grind

def Gap (ε x : ℝ) : Prop :=
  ∀ a ∈ ([-1 / 2, 0, 1 / 2] : List ℝ), x = a ∨ ε ≤ |x - a|

private theorem separated (x : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Gap ε x := by
  have aux (a : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x = a ∨ ε ≤ |x - a| := by
    by_cases h : x = a
    · exact Eventually.of_forall fun _ => .inl h
    exact ((eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr h))).filter_mono
      nhdsWithin_le_nhds).mono fun _ ht => .inr ht.le
  filter_upwards [aux (-1 / 2), aux 0, aux (1 / 2)] with ε a b c
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

def plane : Fin 6 → ℤ → ℤ → Prop
  | 0, x, y => 2 ≤ x ∧ 2 ≤ y
  | 1, x, y => 2 ≤ x ∧ (|y| < 2 ∨ (2 < x ∧ y = -2))
  | 2, x, y => -2 < x ∧ x ≤ 2 ∧ -2 < y ∧ y ≤ 2
  | 3, x, y => |x| ≤ 2 ∧ -2 < y ∧ y ≤ 2 ∧ (x ≠ -2 ∨ y = 2) ∧ (x ≠ 2 ∨ y ≠ 2)
  | 4, x, y => |x| < 2 ∨ (0 < y ∧ y < 2)
  | 5, x, y => |x| ≤ 2 ∧ |y| ≤ 2 ∧ (|x| ≠ 2 ∨ x * y ≤ 0) ∧ (|y| ≠ 2 ∨ 0 ≤ x * y)

abbrev Cell := Fin 3 → ℤ

def accepts (n : Fin 6) (outer : Bool) (p : Cell) : Prop :=
  plane n (p 0) (p 1) ∧ (if outer then 2 ≤ p 2 else -2 < p 2 ∧ p 2 ≤ 2)

def encode (p : Point 3) : Cell := fun i => code (p i - 3 / 2)

def signed (σ : Equiv.Perm (Fin 3)) (flip : Fin 3 → Bool) (p : Cell) : Cell :=
  fun i => if flip i then -p (σ.symm i) else p (σ.symm i)

theorem encode_view (p : Point 3) (σ flip) :
    encode (normalizePoint σ flip p) = signed σ flip (encode p) := by
  ext i
  have eq : 3 - p (σ.symm i) - 3 / 2 = -(p (σ.symm i) - 3 / 2) := by ring
  cases hi : flip i <;>
    simp only [encode, normalizePoint, signed, hi, Bool.false_eq_true, ↓reduceIte, eq, code_neg]

/-- Twelve real tests, for any sufficiently small positive gap. -/
def SlabChecks : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∀ n outer, ∃ r : Test,
    ∀ p : Point 3, (∀ i, Gap ε (p i - 3 / 2)) →
      r.hit (p 0 - 3 / 2) (p 1 - 3 / 2) (p 2 - 3 / 2) → accepts n outer (encode p)

/-- Integer-only enumeration. The 19 rows may repeat. -/
def LabelChecks : Prop :=
  ∀ C : Fin 19 → Cell, (∀ i j, -3 ≤ C i j ∧ C i j ≤ 3) →
    (∀ σ flip n outer, ∃ i, accepts n outer (signed σ flip (C i))) →
      ∃ σ flip, ∀ i, let p := signed σ flip (C i)
                     (∀ j, |p j| ≤ 2) →
                       p 1 = -2 ∨ (p 0 = -2 ∧ p 1 < 2) ∨ (p 0 = 2 ∧ p 1 = 2)

theorem AxialCover.cells (checks : SlabChecks) {S : Finset (Point 3)} (h : AxialCover S)
    (n : Fin 6) (outer : Bool) : ∃ p ∈ S, accepts n outer (encode p) := by
  have gap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ S, ∀ i, Gap ε (p i - 3 / 2) := by
    rw [eventually_all_finset]
    intro p _
    exact eventually_all.mpr fun i => separated _
  obtain ⟨ε, hg, hp, hs⟩ :=
    (gap.and ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1 / 100)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨r, hr⟩ := checks ε hp hs.le n outer
  obtain ⟨p, hm, ht⟩ := h.test r
  exact ⟨p, hm, hr p (hg p hm) ht⟩

private theorem decode (x : ℝ) (hx : |x - 3 / 2| ≤ 1 / 2) :
    |code (x - 3 / 2)| ≤ 2 ∧ (code (x - 3 / 2) = -2 → x = 1) ∧
    (code (x - 3 / 2) = 2 → x = 2) ∧ (code (x - 3 / 2) < 2 → x < 2) := by
  rw [abs_le] at hx
  unfold code
  split_ifs <;> norm_num <;> grind

theorem AxialCover.layout (slabs : SlabChecks) (labels : LabelChecks)
    {S : Finset (Point 3)} (h : AxialCover S) (size : S.card = 19) :
    ∃ σ flip, TwoFaceLayout (S.image (normalizePoint σ flip)) := by
  let e := (S.equivFinOfCardEq size).symm
  let C (i : Fin 19) := encode (e i)
  have bd (i j) : -3 ≤ C i j ∧ C i j ≤ 3 := by unfold C encode code; split_ifs <;> decide
  have hit (σ flip n outer) : ∃ i, accepts n outer (signed σ flip (C i)) := by
    obtain ⟨p, hp, hh⟩ := (h.view σ flip).cells slabs n outer
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [encode_view] at hh
    exact ⟨e.symm ⟨q, hq⟩, by simpa only [C, Equiv.apply_symm_apply] using hh⟩
  obtain ⟨σ, flip, hl⟩ := labels C bd hit
  refine ⟨σ, flip, fun p hp hc => ?_⟩
  have hg (i) := decode _ (hc i)
  have eq : ∃ i, signed σ flip (C i) = encode p := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨e.symm ⟨q, hq⟩, by simp only [C, encode_view, Equiv.apply_symm_apply]⟩
  obtain ⟨i, hi⟩ := eq
  have H := hl i
  dsimp only at H
  rw [hi] at H
  rcases H (fun i => (hg i).1) with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ((hg 1).2.1 h)
  · exact .inr (.inl ⟨(hg 0).2.1 h,(hg 1).2.2.2 h'⟩)
  · exact .inr (.inr ⟨(hg 0).2.2.1 h,(hg 1).2.2.1 h'⟩)

end SquarePacking.Piercing.SideThree.Twenty
