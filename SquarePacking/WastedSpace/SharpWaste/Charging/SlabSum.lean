module

public import SquarePacking.WastedSpace.SharpWaste.Charging.InterfaceVariation
public import SquarePacking.WastedSpace.SharpWaste.Charging.Slabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the variations of complete slabs

The mass, floor, reference slope, contraction, and raw
profile can differ from one slab to the next. Only the
contact thresholds and allowable relative loss are common.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

structure Piece (α : Type*) (η ρ κ : ℝ) where
  p : ℝ
  q : ℝ
  left : ρ ≤ p
  right : ρ ≤ q
  one : p + q = 1
  rows : Interface α η p q
  t : ℝ
  m : ℝ
  floor : ℝ
  slope : ℝ
  profile : ℝ → ℝ
  transform : ℝ → ℝ
  error : ℝ
  mass : 0 < m
  nonneg : 0 ≤ floor
  contract : ∀ x y, |transform x - transform y| ≤ |x - y|
  lower : |m * profile (t - 1 / 8) - abs (rows.lower - slope)| ≤ error
  upper : |m * profile (t + 1 / 8) - abs (rows.upper - slope)| ≤ error
  accuracy : 4 * rows.loss slope + 2 * error ≤ κ * (ρ * floor / 4)

variable {α β : Type*} {η ρ κ : ℝ}

def Piece.variation (D : Piece α η ρ κ) :=
  let g := interpolate D.profile (D.t - 1 / 8) (D.t + 1 / 8)
  ENNReal.ofReal D.m * eVariationOn
    (fun x => D.transform (cut (D.floor / D.m) (g x))) (slab D.t)

def factor (η ρ κ : ℝ) := (2 + κ) * (1 + 24 * η / ρ)

theorem slab_sum (S : Finset β) (D : β → Piece α η ρ κ)
    (ne : 0 ≤ η) (pr : 0 < ρ) (small : 8 * η ≤ ρ) (nk : 0 ≤ κ) (sk : κ ≤ 2) :
    (∑ i ∈ S, (D i).variation) ≤
      ENNReal.ofReal (factor η ρ κ * ∑ i ∈ S, (D i).rows.area) := by
  have nn (i : β) : 0 ≤ (D i).rows.area := ((D i).rows.adjusted_mass ne pr small
    (D i).left (D i).right (D i).one).1
  have nf : 0 ≤ factor η ρ κ := by unfold factor; positivity
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg nf (nn i))]
  apply Finset.sum_le_sum
  intro i _
  exact interface_variation (D i).rows ne pr small (D i).left (D i).right (D i).one
    (by linarith : (D i).t - 1 / 8 < (D i).t + 1 / 8) (D i).mass (D i).nonneg
    (D i).lower (D i).upper nk sk (D i).accuracy (D i).transform (D i).contract

/-- The two slots of each lower tile, with true denoting the left contact. -/
def slots (S : Finset β) (D : β → Piece α η ρ κ) :=
  S.sigma (fun i => (D i).rows.indices ×ˢ (Finset.univ : Finset Bool))

def Piece.neighbor (D : Piece α η ρ κ) (x : α × Bool) :=
  if x.2 then (D.rows.tiles x.1).left else (D.rows.tiles x.1).right
def Piece.mid (D : Piece α η ρ κ) (x : α × Bool) :=
  if x.2 then (D.rows.tiles x.1).xL D.q else (D.rows.tiles x.1).xR D.p
def Piece.width (D : Piece α η ρ κ) (x : α × Bool) := (if x.2 then D.p else D.q) - 4 * η

theorem slot_sum (S : Finset β) (D : β → Piece α η ρ κ) :
    (∑ i ∈ S, (D i).rows.area) = ∑ x ∈ slots S D,
      (D x.1).width x.2 * ((D x.1).rows.sign * thickness ((D x.1).rows.tiles x.2.1).base
        ((D x.1).neighbor x.2) ((D x.1).mid x.2)) := by
  rw [slots, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  rfl

end SquarePacking.WastedSpace.SharpWaste.Charging
