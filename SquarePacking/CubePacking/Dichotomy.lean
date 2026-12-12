module

public import SquarePacking.CubePacking.Dichotomy.Coverage
public import SquarePacking.CubePacking.Transfer.Counting

/-! # The square-or-score dichotomy at the boundary of a cube packing -/

@[expose] public section

namespace SquarePacking.CubePacking

/-- A cube at the lower wall contains a unit square at height `7/8`, or its
boundary score is at least `5/6`, in the sorted positive orientation. -/
theorem boundaryDichotomy (cover : Dichotomy.Covered) : BoundaryDichotomy := by
  intro q hs hc hf ht
  let a := q.verticalRow 0
  let b := q.verticalRow 1
  let c := q.verticalRow 2
  have hba : b ≤ a := hs (show (0 : Fin 3) ≤ 1 by decide)
  have hcb : c ≤ b := hs (show (1 : Fin 3) ≤ 2 by decide)
  have hc' : 0 < c := hc
  have hb := hc'.trans_le hcb
  have ha := hb.trans_le hba
  have hu : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    simpa only [Fin.sum_univ_three] using q.sum_sq_verticalRow
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  have hg : q.verticalRow = ![a, b, c] := by ext i; fin_cases i <;> rfl
  have hn : ∀ i : Fin 3, 0 ≤ (![a, b, c] : Point3) i := by
    intro i
    fin_cases i
    · exact ha.le
    · exact hb.le
    · exact hc'.le
  have hfloor : (a + b + c) / 2 ≤ q.center 2 := by
    simpa only [Fin.sum_univ_three] using q.height_above_floor hf
  have hroot : Dichotomy.Box.root.contains b c := by
    simpa only [Dichotomy.Box.contains, Dichotomy.Box.root, Nat.cast_zero, Nat.cast_one,
      mul_one, zero_add]
      using And.intro hb.le ⟨hba.trans ha₁, hc'.le, hcb.trans (hba.trans ha₁)⟩
  have outcome := Dichotomy.Box.cover_sound hc' hcb hba hu
    (q := .root) (by decide) hroot (show Dichotomy.Box.cover 12 .root = true from cover)
  have useCapacity (k : ℝ) (H : Supports ![a, b, c] k) (hp : 7 / 4 - (a + b + c) ≤ k)
      (hm : 1 / 4 ≤ k ∨ ScoreTest a b c ((a + b + c) / 2 - 1 / 8 + k / 2)) :
      q.containsSquareAt (7 / 8) ∨ 5 / 6 ≤ q.boundaryScore := by
    by_cases fit : 2 * |7 / 8 - q.center 2| ≤ k
    · exact Or.inl (H.inscribe q hg hn fit)
    -- The floor rules out losing the square below the selected height. Above it,
    -- leaving the range of the frame forces enough depth for the score test.
    · have hneg : 7 / 8 - q.center 2 ≤ 0 := by
        by_contra! h
        rw [abs_of_pos h] at fit
        linarith only [fit, hfloor, hp]
      rw [abs_of_nonpos hneg] at fit
      rcases hm with hlarge | hscore
      · exfalso
        linarith only [fit, ht, hlarge]
      · apply Or.inr
        exact q.five_sixths_of_scoreTest hg ha hb hc' ht.le (by linarith only [fit]) hscore
  rcases outcome with hflat | hbottom | ⟨k, hcapacity, hp, hm⟩
  · obtain ⟨hcapacity, hlarge, hp⟩ := supports_of_flat hc' hcb hba hu hflat
    exact useCapacity _ hcapacity hp (Or.inl hlarge)
  · apply Or.inr
    exact q.five_sixths_of_scoreTest hg ha hb hc' ht.le (by linarith only [hfloor]) hbottom
  · exact useCapacity k hcapacity hp hm

/-- A unit cube above the floor with center below height one satisfies the dichotomy
at height `7/8` for every orientation. -/
theorem UnitCube.square_or_five_sixths (q : UnitCube) (cover : Dichotomy.Covered)
    (hf : ∀ p ∈ q.closedTile, 0 ≤ p 2)
    (hc : q.center 2 < 1) : q.containsSquareAt (7 / 8) ∨ 5 / 6 ≤ q.boundaryScore :=
  (boundaryDichotomy cover).atWall q hf hc

end SquarePacking.CubePacking
