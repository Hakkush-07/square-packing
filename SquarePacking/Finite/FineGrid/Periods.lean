module

public import SquarePacking.Finite.FineGrid.Cells
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The finite strips that suffice for all fine wall envelopes -/

@[expose] public section
namespace SquarePacking.Finite.FineGrid

/-- Maximum allowed sum in 23 consecutive cells, before dividing by `16 * scale`. -/
def windowUnits : ℕ := 3245252697835

def runWeight (w : ℕ → ℕ → ℕ) (n s m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, w (s + j) (n - 1 - (s + j))

/-- A finite check over every possible starting cell of an aligned 23-cell window. -/
def AlignedBound (w : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ s : Fin (n - 22), runWeight w n s 23 ≤ windowUnits

/-- Three interior periods suffice in both coordinate directions. -/
structure WindowCertificate : Prop where
  horizontal : AlignedBound xWallWeight 280
  vertical : AlignedBound yWallWeight 280

private theorem envelope_congr {f g : ℕ → ℕ} (h : ∀ i < 23, f i = g i) :
    envelopeWeight f = envelopeWeight g :=
  congrArg (· + supplementWeight * 2)
    (Finset.sup_congr rfl fun i hi => h i (Finset.mem_range.mp hi))

/-- Before the far corner, its depth is immaterial. After the near corner,
inserting a full period at that end preserves the weight of the cell. -/
private structure PeriodicWall (w : ℕ → ℕ → ℕ) : Prop where
  far : ∀ l r r', 116 ≤ r → 116 ≤ r' → w l r = w l r'
  period : ∀ l r, 116 ≤ l → w (l + 16) r = w l r

private theorem samePhase {l : ℕ} (h : 116 ≤ l) :
    Fin.ofNat 16 (l + 16 - 116) = Fin.ofNat 16 (l - 116) := by
  apply Fin.ext
  change (l + 16 - 116) % 16 = (l - 116) % 16
  rw [show l + 16 - 116 = l - 116 + 16 by omega, Nat.add_mod_right]

private theorem corner_weights {l r l' r' : ℕ}
    (hb : min l r < 116) (he : min l r = min l' r') :
    xWallWeight l r = xWallWeight l' r' ∧ yWallWeight l r = yWallWeight l' r' := by
  constructor <;> apply envelope_congr <;> intro i hi <;>
    simp only [baseWeight, ← he, dite_eq_left hb, dite_eq_left (show i < 116 by omega)]

private theorem period_weights {l r l' r' : ℕ} (ha : 116 ≤ min l r) (hb : 116 ≤ min l' r')
    (hp : Fin.ofNat 16 (l - 116) = Fin.ofNat 16 (l' - 116)) :
    xWallWeight l r = xWallWeight l' r' ∧ yWallWeight l r = yWallWeight l' r' := by
  constructor <;> apply envelope_congr <;> intro i hi <;>
    simp only [baseWeight, dite_eq_right ha.not_gt, dite_eq_right hb.not_gt,
      dite_eq_left (show i < 116 by omega), hp]

private theorem periodic_walls : PeriodicWall xWallWeight ∧ PeriodicWall yWallWeight := by
  have far (l r r' : ℕ) (hr : 116 ≤ r) (hr' : 116 ≤ r') :
      xWallWeight l r = xWallWeight l r' ∧ yWallWeight l r = yWallWeight l r' := by
    by_cases hl : l < 116
    · exact corner_weights ((min_le_left ..).trans_lt hl) (by omega)
    · exact period_weights (le_min (not_lt.mp hl) hr) (le_min (not_lt.mp hl) hr') rfl
  have period (l r : ℕ) (hl : 116 ≤ l) :
      xWallWeight (l + 16) r = xWallWeight l r ∧ yWallWeight (l + 16) r = yWallWeight l r := by
    by_cases hr : r < 116
    · exact corner_weights ((min_le_right ..).trans_lt hr) (by omega)
    · exact period_weights (le_min (by omega) (not_lt.mp hr)) (le_min hl (not_lt.mp hr))
        (samePhase hl)
  exact ⟨⟨fun l r s hr hs => (far l r s hr hs).1, fun l r hl => (period l r hl).1⟩,
    ⟨fun l r s hr hs => (far l r s hr hs).2, fun l r hl => (period l r hl).2⟩⟩

/-- Remove one interior period. A run starting before cell 132 stays clear
of the far corner. Every later run can move back 16 cells without reaching the near corner. -/
private theorem add_period {w : ℕ → ℕ → ℕ} (p : PeriodicWall w) {n : ℕ}
    (hn : 280 ≤ n) (h : AlignedBound w n) : AlignedBound w (n + 16) := by
  intro s
  have hs := s.isLt
  by_cases low : s.val < 132
  · refine le_trans (le_of_eq ?_) (h ⟨s.val, by omega⟩)
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    change w (s.val + j) (n + 16 - 1 - (s.val + j)) = w (s.val + j) (n - 1 - (s.val + j))
    exact p.far _ _ _ (by omega) (by omega)
  · let r : Fin (n - 22) := ⟨s.val - 16, by omega⟩
    refine le_trans (le_of_eq ?_) (h r)
    apply Finset.sum_congr rfl
    intro j _
    change w (s.val + j) (n + 16 - 1 - (s.val + j)) =
      w (s.val - 16 + j) (n - 1 - (s.val - 16 + j))
    rw [show n + 16 - 1 - (s.val + j) = n - 1 - (s.val - 16 + j) by omega]
    simpa only [show s.val - 16 + j + 16 = s.val + j by omega] using
      p.period (s.val - 16 + j) (n - 1 - (s.val - 16 + j)) (by omega)

/-- Every run on the two-period strip also occurs on the three-period strip.
Insert the extra period beyond the run if it starts in the near corner, and before it otherwise. -/
private theorem two_of_three {w : ℕ → ℕ → ℕ} (p : PeriodicWall w)
    (three : AlignedBound w 280) : AlignedBound w 264 := by
  intro s
  have hs := s.isLt
  by_cases low : s.val < 116
  · refine le_trans (le_of_eq ?_) (three ⟨s.val, by omega⟩)
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    change w (s.val + j) (264 - 1 - (s.val + j)) = w (s.val + j) (280 - 1 - (s.val + j))
    exact p.far _ _ _ (by omega) (by omega)
  · refine le_trans (le_of_eq ?_) (three ⟨s.val + 16, by omega⟩)
    apply Finset.sum_congr rfl
    intro j _
    change w (s.val + j) (264 - 1 - (s.val + j)) =
      w (s.val + 16 + j) (280 - 1 - (s.val + 16 + j))
    rw [show 280 - 1 - (s.val + 16 + j) = 264 - 1 - (s.val + j) by omega]
    simpa only [show s.val + j + 16 = s.val + 16 + j by omega] using
      (p.period (s.val + j) (264 - 1 - (s.val + j)) (by omega)).symm

private theorem all_periods {w : ℕ → ℕ → ℕ} (p : PeriodicWall w)
    (three : AlignedBound w 280) {k : ℕ} (hk : 16 ≤ k) :
    AlignedBound w (16 * k + 8) := by
  by_cases h : k = 16
  · subst k
    exact two_of_three p three
  have bound : 17 ≤ k := by omega
  clear h hk
  induction k, bound using Nat.le_induction with
  | base => exact three
  | succ k hk ih =>
    rw [show 16 * (k + 1) + 8 = (16 * k + 8) + 16 by omega]
    exact add_period p (by omega) ih

theorem WindowCertificate.aligned (h : WindowCertificate) {k : ℕ} (hk : 16 ≤ k) :
    AlignedBound xWallWeight (16 * k + 8) ∧ AlignedBound yWallWeight (16 * k + 8) :=
  ⟨all_periods periodic_walls.1 h.horizontal hk, all_periods periodic_walls.2 h.vertical hk⟩

end SquarePacking.Finite.FineGrid
