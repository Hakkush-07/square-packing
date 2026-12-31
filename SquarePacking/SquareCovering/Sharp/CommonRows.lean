module

public import SquarePacking.SquareCovering.Sharp.PhaseRise
public import SquarePacking.WastedSpace.SharpWaste.Spans.FlatSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reserve a single set of heights for both signs and both spans -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a b x u y H p J E T η A ε σ Δ ρ : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {S : Set ℝ} {w : ℝ → ℝ} {right : Bool}

variable {K W Z Y B μ κ α e : ℝ} {I : Finset ℤ} {Q : ↥I → WindowProfile}
    {V : Set ℝ} {ends : Bool → ℝ}

def rowLoss (Y Z E K : ℝ) := 3 * (Y + Z + (E / K + E))

structure SafeRow (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a : ℝ) (D : ℝ → ℝ) (K W : ℝ) (I : Finset ℤ) (ends : Bool → ℝ)
    (V : Set ℝ) (y : ℝ) : Prop where
  inside : y ∈ Icc 0 L
  clean : y ∉ V
  peak : D (F.label (y, a)) ≤ K
  grid : ∃ i : ↥I, F.label (y, a) ∈ labels W i
  terminal : ∀ right, EndMatch F a (ends right) right y

theorem common_rows (budget : TransportBound t L δ H .horizontal F r D)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (cv : ContDiff ℝ 1 (TransportDirection.horizontal.sectionVelocity (speed t L δ)))
    (sub : Icc (-10 : ℝ) (L + 10) ⊆ Icc s r) (ha : a ∈ Icc 0 L)
    (cost : (∫ y, D y) ≤ E) (pk : 0 < K) (out : ∀ right, OuterEnd t L (ends right) right)
    (grid : GridCover F r W Z I) (nz : 0 ≤ Z) (ny : 0 ≤ Y) (bad : volume V ≤ ENNReal.ofReal Y)
    (pp : 0 < p) (room : p + 2 * E < J) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (rowLoss Y Z E K) ∧
      ∀ y ∈ Icc J (L - J), y ∉ U → ∀ z, |z - y| = p ∨ z = y →
        SafeRow F a D K W I ends V z := by
  have ar := sub ((out true).sub ha left_mem_uIcc)
  have ne := (integral_nonneg budget.nonneg).trans cost
  obtain ⟨R, _, size, cov⟩ := grid a ar
  let high := F.position a '' {u | K ≤ D u}
  have limit : volume high ≤ ENNReal.ofReal (E / K + E) := by
    refine (budget.image cv (measurableSet_le measurable_const budget.measurable) ar).trans ?_
    rw [ENNReal.ofReal_add (by positivity) ne]
    exact add_le_add ((tail_volume budget.integrable budget.nonneg pk).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right cost pk.le)))
      (ENNReal.ofReal_le_ofReal cost)
  let edges := range (fun i : ℤ => F.position a (edge W i))
  have clean : ∀ᵐ z : ℝ, z ∉ edges ∧
      ∀ j, move F a (ends j) z ∈ Ioo 0 L → EndMatch F a (ends j) j z :=
    (ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq, edges] using (countable_range
      (fun i : ℤ => F.position a (edge W i))).measure_zero volume)).and
        (ae_all_iff.mpr fun j => (out j).match_ae cv a)
  let N := {z | ¬ (z ∉ edges ∧ ∀ j, move F a (ends j) z ∈ Ioo 0 L → EndMatch F a (ends j) j z)}
  have null : volume N = 0 := ae_iff.mp clean
  have size' : volume (V ∪ R ∪ high ∪ N) ≤ ENNReal.ofReal (Y + Z + (E / K + E)) := by
    apply (measure_union_le ..).trans
    rw [null, add_zero, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ny nz]
    exact (measure_union_le ..).trans
      (add_le_add ((measure_union_le ..).trans (add_le_add bad size)) limit)
  obtain ⟨U, m, c, keep⟩ := remove_shifts (by positivity) size' p
  refine ⟨U, m, c, ?_⟩
  intro y hy no z step
  have keep' := keep y no z step
  simp only [mem_union, not_or] at keep'
  obtain ⟨⟨⟨good, ok⟩, cap⟩, exc⟩ := keep'
  obtain ⟨off, term⟩ := not_not.mp exc
  have near : |z - y| ≤ p := step.elim (fun h => h.le) (fun h => by simp [h, pp.le])
  have middle : 2 * E < z ∧ z < L - 2 * E := by
    constructor <;> linarith [hy.1, hy.2, (abs_le.mp near).1, (abs_le.mp near).2]
  have inside : z ∈ Icc 0 L := ⟨by linarith [middle.1], by linarith [middle.2]⟩
  refine ⟨inside, good, le_of_not_ge (fun h => cap ⟨_, h, F.position_label (z, a)⟩), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := cov z inside ok
    have h (j : ℤ) : F.label (z, a) ≠ edge W j :=
      fun eq => off ⟨j, by simpa only [eq] using F.position_label (z, a)⟩
    exact ⟨i, lt_of_le_of_ne hi.1 (h _).symm, lt_of_le_of_ne hi.2 (h _)⟩
  intro j
  apply term
  have bound (v) (hv : v ∈ Icc s r) :=
    abs_le.mp ((budget.shift hp hs cv hv (F.label (z, a))).trans cost)
  have left := bound a ar
  rw [F.position_label (z, a)] at left
  have right := bound _ (sub ((out j).sub ha right_mem_uIcc))
  unfold move
  constructor <;> linarith [middle.1, middle.2, left.1, left.2, right.1, right.2]

end SquarePacking.SquareCovering.Sharp
