module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Parallel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharing the integrated smooth density

At a given point at most one window in each direction participates.
The total integral has one copy of the jumps and two local error terms.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {α : Type*} {ι : Type} {tile : ι → UnitSquare}
    {δ ρ η κ τ loss : ℝ} {Q : α → Tube tile δ} {R : α → Work}

variable [Fintype α]

section
variable {v : Point → ℝ} {reading : TransportDirection → Point → ℝ}
    {Q : α → Tube tile δ v reading}

def Tube.share (T : Tube tile δ v reading) (f : TransportDirection → Point → ℝ) :=
  T.region.indicator (f T.d)

theorem Parallel.shares (dis : Parallel Q) {f : TransportDirection → Point → ℝ}
    (nn : ∀ d p, 0 ≤ f d p) (ig : ∀ d, Integrable (f d)) :
    (∑ i, ∫ p, (Q i).share f p) ≤ (∫ p, f .vertical p) + ∫ p, f .horizontal p := by
  classical
  have ii (i) (_ : i ∈ Finset.univ) : Integrable ((Q i).share f) :=
    (ig (Q i).d).indicator (Q i).measurable
  rw [← integral_finsetSum _ ii,
    ← integral_add (ig _) (ig _)]
  apply integral_mono (integrable_finsetSum _ ii)
    ((ig _).add (ig _))
  intro p
  let b (d : TransportDirection) (i : α) := if (Q i).d = d then (Q i).share f p else 0
  have each (d : TransportDirection) : (∑ i, b d i) ≤ f d p := by
    by_cases h : ∃ i, (Q i).d = d ∧ p ∈ (Q i).region
    · obtain ⟨i,e,m⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [b,Tube.share,e,indicator_of_mem m]
      intro j _ ne
      by_cases k : (Q j).d = d
      · have out : p ∉ (Q j).region := fun t => ne (dis j i (k.trans e.symm) _ t m)
        simp [b,Tube.share,indicator_of_notMem out]
      simp [b,k]
    rw [Finset.sum_eq_zero]
    · exact nn _ _
    intro i _
    unfold b
    split
    · next e => exact indicator_of_notMem (show p ∉ (Q i).region from fun m => h ⟨i,e,m⟩) _
    rfl
  apply le_trans _ (add_le_add (each .vertical) (each .horizontal))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by cases e : (Q i).d <;> simp [b,e]

end

variable {G : Family tile η}

theorem Family.integral_price (G : Family tile η)
    (fin : volume (⋃ i, (tile i).closedTile)ᶜ ≠ ⊤) (δ loss : ℝ) (d : TransportDirection) :
    Integrable (G.price δ loss d) ∧ (∫ p, G.price δ loss d p) =
      (∫ p, G.density δ d p) + loss * ∫ p, wasteAt tile p := by
  have i := (G.mass δ d).1
  have j : Integrable (fun p => loss * wasteAt tile (d.physical p)) :=
    ((physical_volume d).integrable_comp_of_integrable (integral_wasteAt tile fin).1).const_mul loss
  refine ⟨i.add j, ?_⟩
  unfold price
  rw [integral_add i j,integral_const_mul,integral_physical]

theorem smooth_charges {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {Q : α → Tube P.pinwheelCompletion δ} (dis : Parallel Q)
    (G : Family P.pinwheelCompletion η) (hloss : 0 ≤ loss) :
    (∑ i, ENNReal.ofReal (∫ p, (Q i).share (G.price δ loss) p)) ≤
      ENNReal.ofReal (G.jumps δ + 2 * loss * (diskArea 10).toReal * P.waste) := by
  have vol := P.volume_pinwheelCompletion_uncovered hl
  have fin := vol.trans_ne ENNReal.ofReal_ne_top
  have price := G.integral_price fin δ loss
  have pos (i) (p) : 0 ≤ (Q i).share (G.price δ loss) p :=
    indicator_nonneg (fun _ _ => G.price_nn _ hloss _ _) _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (pos i))]
  apply ENNReal.ofReal_le_ofReal
  apply (dis.shares (G.price_nn δ hloss) (fun d => (price d).1)).trans_eq
  rw [(price _).2,(price _).2, (integral_wasteAt _ fin).2,vol,
    ENNReal.toReal_ofReal (P.waste_nonneg hl hl),← G.two_directions]
  ring

end SquarePacking.WastedSpace.SharpWaste.Charging
