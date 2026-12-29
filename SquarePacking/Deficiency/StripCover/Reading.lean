module

public import SquarePacking.Deficiency.StripCover.Columns
public import SquarePacking.WastedSpace.SharpWaste.WindowResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading a column on the physical row

Use the same phase as the straight primitive. The real lift agrees with
the intrinsic coordinate on every tile interior, including tilted tiles.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open WastedSpace.SharpWaste

variable {n k a h : ℕ} {P : Packing (Fin n) k k} {c : ℕ → Ordered.Arc}
  {col : Fin n → ℕ} {τ e r : ℕ → ℝ} {m : ℝ}

def rowLift (P : Packing (Fin n) k k) (y x : ℝ) :=
  y - ∑' i, tileForward (P.pinwheelCompletion i).canonical (x, y)

theorem rowLift_measurable (P : Packing (Fin n) k k) (y : ℝ) : Measurable (rowLift P y) :=
  measurable_const.sub (Measurable.tsum fun i =>
    (measurable_tileForward (P.pinwheelCompletion i).canonical).comp
      (measurable_id'.prodMk measurable_const))

theorem rowLift_phase (P : Packing (Fin n) k k) (y x : ℝ) :
    gridPhase (rowLift P y x) = phaseSection P.pinwheelCompletion .vertical y x := rfl

theorem rowLift_interior {i : Fin n} {x y : ℝ} (hi : (x, y) ∈ (P.tile i).openTile) :
    rowLift P y x = (P.tile i).canonical.verticalLift (x, y) := by
  have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold rowLift tileForward
  rw [tsum_eq_single (Sum.inl i) (fun j hj => indicator_of_notMem (by
    rw [UnitSquare.openTile_canonical]
    exact fun h => disjoint_left.mp (hd hj) h hi) _),
    indicator_of_mem (by rw [UnitSquare.openTile_canonical]; exact hi)]
  rfl

/-- Error allowances per column. The horizontal margin includes the
lateral overhang. The phase error r accounts for the vertical pitch. -/
structure Alignment (P : Packing (Fin n) k k) (c : ℕ → Ordered.Arc) (a h : ℕ)
    (col : Fin n → ℕ) (τ e r : ℕ → ℝ) (m : ℝ) extends Columns P c a h col τ e where
  margin : ∀ i ∈ stripTiles P a h,
    |(P.tile i).center.1 - (col i + 1 / 2 : ℝ)| + τ (col i) / 2 ≤ m
  estimate : ∀ i ∈ stripTiles P a h,
    |(c (col i + 1)).tilt| ≤ (P.tile i).inclination + e (col i)
  phase : ∀ i ∈ stripTiles P a h, ∃ z : ℤ,
    |(P.tile i).center.2 - 1 / 2 - ((c (col i + 1)).start + z)| ≤ r (col i)

theorem tile_overhang {q : UnitSquare} {p : Point} (hp : p ∈ q.openTile) :
    |p.1 - q.center.1| ≤ 1 / 2 + q.inclination / 2 := by
  let u := (q.canonical.coord p).1
  let v := (q.canonical.coord p).2
  have eq := congrArg Prod.fst (q.canonical.verticalLine_coord p)
  change q.center.1 + u * Real.cos q.signedAngle - v * Real.sin q.signedAngle = p.1 at eq
  have hq : p ∈ q.canonical.openTile := q.openTile_canonical.symm ▸ hp
  have hu : |u| ≤ 1 / 2 := (abs_lt.mpr hq.1).le
  have hv : |v| ≤ 1 / 2 := (abs_lt.mpr hq.2).le
  have hs := Real.abs_sin_le_abs.trans_eq q.abs_signedAngle
  rw [show p.1 - q.center.1 = u * Real.cos q.signedAngle - v * Real.sin q.signedAngle by linarith]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul hu (Real.abs_cos_le_one q.signedAngle) (abs_nonneg _) (by norm_num),
    mul_le_mul hv hs (abs_nonneg _) (by norm_num)]

def core (j : ℕ) (m : ℝ) := Ioo ((j : ℝ) + m) (j + 1 - m)

theorem Alignment.identify (A : Alignment P c a h col τ e r m) {j : ℕ} {x y : ℝ}
    (hx : x ∈ core j m) (hy : y ∈ rows a h) {i : Fin n} (hi : (x, y) ∈ (P.tile i).openTile) :
    i ∈ stripTiles P a h ∧ col i = j := by
  have sel : i ∈ stripTiles P a h := by
    obtain ⟨l, u⟩ := hy
    have b : |y - (P.tile i).center.2| < 1 := (center_bounds hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      obtain ⟨v, w⟩ := abs_lt.mp b
      exact ⟨by linarith, by linarith⟩⟩
  have err : |x - (col i + 1 / 2 : ℝ)| ≤ 1 / 2 + m :=
    (abs_sub_le x (P.tile i).center.1 _).trans (by
      have h : |x - (P.tile i).center.1| ≤ 1 / 2 + (P.tile i).inclination / 2 := tile_overhang hi
      linarith only [h, A.cap i sel, A.margin i sel])
  refine ⟨sel, ?_⟩
  obtain ⟨l, u⟩ := hx
  obtain ⟨v, w⟩ := abs_le.mp err
  rcases lt_trichotomy (col i) j with less | eq | more
  · have z : (col i : ℝ) + 1 ≤ j := by exact_mod_cast less
    linarith
  · exact eq
  have z : (j : ℝ) + 1 ≤ col i := by exact_mod_cast more
  linarith

theorem Alignment.read_phase (A : Alignment P c a h col τ e r m) {x y : ℝ} {i : Fin n}
    (sel : i ∈ stripTiles P a h) (hi : (x, y) ∈ (P.tile i).openTile) :
    ∃ z : ℤ, |rowLift P y x - ((c (col i + 1)).start + z)| ≤ τ (col i) + r (col i) := by
  obtain ⟨z, p⟩ := A.phase i sel
  refine ⟨z, ?_⟩
  rw [rowLift_interior hi]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (((P.tile i).abs_verticalLift_sub_center ((P.tile i).openTile_subset_closedTile hi)).trans
      (A.cap i sel)) p)

end SquarePacking.Deficiency.StripCover
