module

public import SquarePacking.WastedSpace.SharpWaste.Charging.RowKeys
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Supplying the slab data from the packing

A seed, its two continuations, and the transported phase estimate
give a complete piece with its actual ordered contact keys.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open scoped NNReal

def slabCost (P φ : ℝ → ℝ) (M c t : ℝ) :=
  ENNReal.ofReal M * eVariationOn
    (fun x => φ (cut (c / M) (interpolate P (t - 1 / 8) (t + 1 / 8) x))) (slab t)

variable {ι α : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {a b t B ρ D M L η δ τ κ c s l r t₀ H σ : ℝ}
    {w φ : ℝ → ℝ} {Z : Windows α} {z : α} {v : Point → ℝ} {u o : ι}

theorem supply (F : TransverseFlow v t₀)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (speed : ∀ p, ‖v p‖ ≤ 1) (region : Z.region d z = workingRegion F a b l r)
    (chosen : t ∈ Z.centers d z) (time : t ∈ Icc (l + 1) (r - 1))
    (C : Accuracy τ ρ η κ) (W : Padded w D M L)
    (hp : 0 ≤ δ) (hs : δ ≤ Real.pi / 8) (cap : 2 * B ≤ δ) (tiny : 2 * B ≤ η / 64)
    (wide : 12 ≤ D) (room : F.position t a + D ≤ F.position t b)
    (nc : 0 ≤ c) (contract : ∀ x y, |φ x - φ y| ≤ |x - y|)
    (cost : affordable B L H D s δ ρ κ c)
    (seed : Seed (transverse tile d 1) (level tile d) u o
      (F.position t a + 2) (F.position t b - 2) t ρ σ)
    (runs : Persistence (transverse tile d 1) (level tile d) (fun k => (tile k).inclination)
      u o (F.position t a + 2) (F.position t b - 2) t ρ σ B)
    (slow : (F.position (t + 1 / 2) b - F.position (t + 1 / 2) a) * |s| ≤ 1 / 8)
    {q : ℂ} (unit : ‖q‖ = 1)
    (fit : (∫ x in Icc (F.position (t + 1 / 2) a) (F.position (t + 1 / 2) b),
      sectionError (phaseSection tile d (t + 1 / 2)) q s x) ≤ H) :
    let profile := fun y => |wallMean F a w D M (sectionAngle tile δ d) y - s|
    ∃ (Q : Piece ℤ η ρ κ) (K : ℤ × Bool → Contact ι), Q.t = t ∧
      Q.variation = slabCost profile φ M c t ∧ Assigned Z tile d z Q K := by
  intro profile
  obtain ⟨A,h,p,G⟩ := runs.grids seed (fun _ => UnitSquare.inclination_nonneg _)
  have sm : 2 * B ≤ 1 / 64 := by linarith [C.bounds.1,C.small,C.narrow]
  obtain ⟨i,j,f,g,P⟩ := G.pair C.split (by linarith) (by linarith [C.bounds.1,C.trim]) wide room
  have lip (x) : |F.position (t + 1 / 2) x - F.position t x| ≤ 1 := by
    have h := (F.lipschitz_trajectory (L := 1) (by simpa using speed) x).dist_le_mul (t + 1 / 2) t
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at h
    exact h.trans (abs_le.mpr (by constructor <;> linarith))
  have err := P.loss C tiny hd W (by linarith [abs_le.mp (lip a)])
    (by linarith [abs_le.mp (lip b)]) slow unit fit
  let Q : Piece ℤ η ρ κ :=
    { p := p, q := 1 - p, left := P.spacing.1, right := by linarith [P.spacing.2]
      one := by ring
      rows := P.data C tiny hd W
      t := t, m := M, floor := c, slope := M * s, profile := profile, transform := φ
      error := endpointError B L δ
      mass := W.pos, nonneg := nc, contract := contract
      lower := P.lower.endpoint (y := t - 1 / 8) (r := s) F speed hd W sm hp hs cap
        (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
      upper := P.upper.endpoint (y := t + 1 / 8) (r := s) F speed hd W sm hp hs cap
        (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
      accuracy := by unfold affordable at cost; linarith only [cost,err] }
  refine ⟨Q, PairRows.key d f g, rfl, rfl, P.assigned C tiny hd W rfl rfl rfl rfl ?_⟩
  intro x hx
  have m : x.1 ∈ Finset.Icc i j := (Finset.mem_product.mp hx).1
  apply slab_use F speed region chosen time
  · change |(d.sectionTile (tile (f x.1))).center.2 - (t - 1 / 2)| ≤ _
    rw [level_center]
    exact (P.low _ m).2.trans (by linarith)
  change (d.sectionTile (tile (f x.1))).center.1 ∈ _
  rw [transverse_center]
  have y := P.band.bounds m
  constructor <;> linarith [y.1, y.2, abs_le.mp (P.low _ m).1]

end SquarePacking.WastedSpace.SharpWaste.Charging
