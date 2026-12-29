module

public import SquarePacking.Deficiency.WallReturn.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A quarter of the transverse budget on the physical mask

The integral is based at the high endpoint for either sign. The
factor of two inside the quarter is the one in W13. Enlarging
the height interval by n + 1 steps costs the total potential
divided by 2n, plus side and distortion errors. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallReturn

open WastedSpace.SharpWaste

open Spans PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ l : ℝ} {F : Flows tile δ l}
    {d : TransportDirection} {h y t a c A cap : ℝ} {f : Point → ℝ}

open Charging

theorem quarter {x q m v : ℝ≥0∞} {n : ℕ} (pn : 0 < n)
    (bound : (n : ℝ≥0∞) * (2 * x) ≤ n * (q + 3 * v) + m) :
    x ≤ ENNReal.ofReal (1 / 4) * (2 * q) + ENNReal.ofReal (3 / 2) * v +
      m / (2 * n) := by
  have nz : (2 : ℝ≥0∞) * n ≠ 0 := by positivity
  have fin : (2 : ℝ≥0∞) * n ≠ ∞ := by finiteness
  have a : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) * 2 = 1 := by
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have b : (2 : ℝ≥0∞) * ENNReal.ofReal (3 / 2) = 3 := by
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  apply (ENNReal.mul_le_mul_iff_right nz fin).mp
  rw [mul_add,ENNReal.mul_div_cancel nz fin,mul_comm (2:ℝ≥0∞),mul_assoc,mul_assoc,
    mul_add,← mul_assoc (2:ℝ≥0∞),← mul_assoc (2:ℝ≥0∞),← mul_assoc _ 2 q,a,one_mul,b]
  exact bound

/-- The signed cancellation uses the entire span before any
restriction to low-to-high pairs. Use linked for the joint grid. -/
theorem physical {α : Type} [Countable α] {T : α → Tube tile δ}
    {r U : ℝ} {w : ℝ → ℝ} {B ξ b M : ℝ}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (link : ∀ i, (T i).d = d → (T i).F.position = (F d).position)
    (n : ℕ) (pn : 0 < n) (h y t a c : ℝ)
    (span : ∀ z ∈ heights a c |h| n, z ∈ Icc l r ∧ z + |h| ∈ Icc l r) :
    let p := endpoint tile δ (fun x => w (x / U)) U (U - 12) (∫ x, w x) ξ b M cap d
    let f := masked T l r U d p
    let J := heights a c |h| n
    let q := response T (shortFamily F w U |h| B ξ b) l r U M cap d
    Measurable p → (∀ z, p z ∈ Icc 0 cap) →
      (∫⁻ z, ENNReal.ofReal (p z)) ≠ ∞ →
      (∫⁻ z in Icc y t ×ˢ Icc a c, up (f ∘ advance F d (-h)) f z) ≤
        ENNReal.ofReal (1 / 4) * (2 * ∫⁻ z in Icc y t ×ˢ J, q z) +
          ENNReal.ofReal (3 / 2) * fee F d |h| (2 * δ) cap J +
          (∫⁻ z, ENNReal.ofReal (p z)) / (2 * n) := by
  intro p f J q mp range fin
  have mf : Measurable f := mp.indicator (free_measurable T l r U d)
  have bounds (z) : f z ∈ Icc 0 (p z) := by
    by_cases m : free T l r U d z
    · rw [show f z = p z from indicator_of_mem m _]
      exact ⟨(range z).1,le_rfl⟩
    rw [show f z = 0 from indicator_of_notMem m _]
    exact ⟨le_rfl,(range z).1⟩
  have cost := lintegral_mono (μ := volume)
    (fun z => ENNReal.ofReal_le_ofReal (bounds z).2)
  obtain ⟨_,_,flow⟩ := packing_flow
  have k := high_end (F := F) (flow _ hd hp hs d).1 (by positivity) (flow_speed hd hp hs d)
    mf (fun z => ⟨(bounds z).1,(bounds z).2.trans (range z).2⟩)
    (ne_top_of_le_ne_top fin cost) h n y t a c
  have eq : (∫⁻ z in Icc y t ×ˢ J, change f (f ∘ advance F d |h|) z) =
      ∫⁻ z in Icc y t ×ˢ J, q z := by
    apply setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    intro z hz
    exact response_eq link w B ξ b M cap (span z.2 hz.2).1 (span z.2 hz.2).2
  apply quarter pn
  rw [← eq]
  exact k.trans (add_le_add le_rfl cost)

end SquarePacking.Deficiency.WallReturn
