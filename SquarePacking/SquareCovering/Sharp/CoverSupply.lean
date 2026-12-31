module

public import SquarePacking.SquareCovering.Sharp.RowPayment
public import SquarePacking.WastedSpace.SharpWaste.Charging.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying one kept covering slab with its own contact slots -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {α : Type*} {n : ℕ} {tiles : Fin n → UnitSquare} {d : TransportDirection}
    {a b t A B ρ D M L R η δ τ κ c s l r t₀ H σ : ℝ}
    {w φ U : ℝ → ℝ} {Z : Windows α} {z : α} {v : Point → ℝ} {u o : BoardIndex n}

theorem cover_supply (F : TransverseFlow v t₀)
    (cover : Covers tiles (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (price : BoardPrice tiles L d (F.position t a + 2) (F.position t a + D - 2) t ρ A U)
    (paid : rowError A ρ ≤ 2 * B)
    (quiet : ∀ x ∈ Icc (F.position t a) (F.position t a + D), Quiet tiles L d (x, t) η)
    (speed : ∀ p, ‖v p‖ ≤ 1) (region : Z.region d z = workingRegion F a b l r)
    (chosen : t ∈ Z.centers d z) (time : t ∈ Icc (l + 1) (r - 1))
    (C : Accuracy τ ρ η κ) (W : Padded w D M R)
    (hp : 0 ≤ δ) (hs : δ ≤ Real.pi / 8) (cap : 2 * B ≤ δ) (tiny : 2 * B ≤ η / 64)
    (wide : 12 ≤ D) (room : F.position t a + D ≤ F.position t b)
    (nc : 0 ≤ c) (contract : ∀ x y, |φ x - φ y| ≤ |x - y|)
    (cost : affordable B R H D s δ ρ κ c)
    (seed : Seed (transverse (complete tiles L) d 1) (level (complete tiles L) d) u o
      (F.position t a + 2) (F.position t b - 2) t ρ σ)
    (runs : Persistence (transverse (complete tiles L) d 1) (level (complete tiles L) d)
      (fun k => (complete tiles L k).inclination)
      u o (F.position t a + 2) (F.position t b - 2) t ρ σ B)
    (slow : (F.position (t + 1 / 2) b - F.position (t + 1 / 2) a) * |s| ≤ 1 / 8)
    {q : ℂ} (unit : ‖q‖ = 1)
    (fit : (∫ x in Icc (F.position (t + 1 / 2) a) (F.position (t + 1 / 2) b),
      sectionError (tracePhase tiles L d (t + 1 / 2)) q (-d.sign * s) x) ≤ H) :
    let profile := fun y => |wallMean F a w D M (component tiles L δ d) y - s|
    ∃ (Q : Piece ℤ η ρ κ) (K : ℤ × Bool → Contact (BoardIndex n)), Q.t = t ∧
      Q.variation = slabCost profile φ M c t ∧ Assigned Z (complete tiles L) d z Q K := by
  intro profile
  obtain ⟨A,h,p,G⟩ := runs.grids seed (fun _ => UnitSquare.inclination_nonneg _)
  have sm : 2 * B ≤ 1 / 64 := by linarith [C.bounds.1,C.small,C.narrow]
  obtain ⟨i,j,f,g,P⟩ := G.pair C.split (by linarith) (by linarith [C.bounds.1,C.trim]) wide room
  have lip (x) : |F.position (t + 1 / 2) x - F.position t x| ≤ 1 := by
    have h := (F.lipschitz_trajectory (L := 1) (by simpa using speed) x).dist_le_mul (t + 1 / 2) t
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at h
    exact h.trans (abs_le.mpr (by constructor <;> linarith))
  have tiny' : 2 * B ≤ 1 / 640 := by linarith [C.bounds.1,C.small,C.narrow]
  have pair := CoverPair.ordered P tiny' cover hl quiet
  have sign : |-d.sign * s| = |s| := by
    cases d <;> simp [TransportDirection.sign]
  have err := CoverPair.loss (s := -d.sign * s) P price paid cover hl opt C tiny pair W
    (by linarith [abs_le.mp (lip a)])
    (by linarith [abs_le.mp (lip b)]) (by rw [sign]; exact slow) unit fit
  rw [rowLoss, sign, ← rowLoss] at err
  let Q : Piece ℤ η ρ κ :=
    { p := p, q := 1 - p, left := P.spacing.1, right := by linarith [P.spacing.2]
      one := by ring
      rows := CoverPair.data P C tiny pair W
      t := t, m := M, floor := c, slope := M * (-d.sign * s), profile := profile, transform := φ
      error := endpointError B R δ
      mass := W.pos, nonneg := nc, contract := contract
      lower := (CoverPair.lower P price paid tiny').endpoint (y := t - 1 / 8) (r := s)
        F speed cover hl W sm hp hs cap
        (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
      upper := (CoverPair.upper P price paid tiny').endpoint (y := t + 1 / 8) (r := s)
        F speed cover hl W sm hp hs cap
        (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
      accuracy := by unfold affordable at cost; linarith only [cost,err] }
  refine ⟨Q, PairRows.key d f g, rfl, rfl, CoverPair.assigned P C tiny pair W
    rfl rfl rfl rfl ?_⟩
  intro x hx
  have m : x.1 ∈ Finset.Icc i j := (Finset.mem_product.mp hx).1
  apply slab_use F speed region chosen time
  · change |(d.sectionTile (complete tiles L (f x.1))).center.2 - (t - 1 / 2)| ≤ _
    rw [level_center]
    exact (P.low _ m).2.trans (by linarith)
  change (d.sectionTile (complete tiles L (f x.1))).center.1 ∈ _
  rw [transverse_center]
  have y := P.band.bounds m
  constructor <;> linarith [y.1, y.2, abs_le.mp (P.low _ m).1]

end SquarePacking.SquareCovering.Sharp
