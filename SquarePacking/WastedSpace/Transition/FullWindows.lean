module

public import SquarePacking.WastedSpace.Transition.FullCost
public import SquarePacking.WastedSpace.Transition.FullLines
public import SquarePacking.WastedSpace.Transition.Joint
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import Mathlib.Tactic.Linarith

/-! # Exclusion of the parallel mask along moving full windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans
open Joint

/-- Choose the exceptions once for both directions, before choosing
any windows. The estimate holds throughout the indicated enlargement
of each full tube, even far from its entry section. -/
theorem full_windows :
    ∃ C D η : ℝ, 0 < C ∧ 0 < D ∧ 0 < η ∧ ∀ {k n : ℕ} {r t : ℝ},
    0 ≤ r → r ≤ 1 / 4 → 0 < t → t ≤ η →
    ∀ P : Packing (Fin n) (k + r) (k + r),
    ∃ X : TransportDirection → Set ℝ,
      (∀ d, volume (X d) ≤ ENNReal.ofReal (C * (P.waste / t + t * P.waste ^ 2))) ∧
      ∀ {s u δ W M e α β U N b K J A ρ ξ H h γ Z w R : ℝ},
      0 < δ → δ ≤ Real.pi / 8 → 0 < w → W + D * P.waste + R ≤ w →
      ∀ f : ∀ j, Spans.Family P (Joint.axis j) s u δ W M e α β U N b K J A ρ ξ H h γ Z,
      ∀ j (i : ↥(f j).grid), full f X ⟨j,.inl i⟩ = true →
      ∀ a y : ℝ, y ∈ closedStrip ((f j).large i) a → ∀ z, |z - y| ≤ R →
        mask (profile P (Joint.axis j) t 0) w z = 0 := by
  obtain ⟨C,η,pc,pe,entries⟩ := full_lines
  obtain ⟨D,pd,travel⟩ := uniform_travel
  refine ⟨C,D,η,pc,pd,pe,?_⟩
  intro k n r t hr hu ht hs P
  choose X _ vol away using entries hr hu ht hs P
  refine ⟨X,vol,?_⟩
  intro s u δ W M e α β U N b K J A ρ ξ H h γ Z w R hp cap pw room f j i hi a y inside z near
  obtain ⟨x,label,board,wrapped,good⟩ := (full_entry f X j i).mp hi
  have energy : 1 ≤ lineEnergy (Joint.axis j) (actualTilt P) x :=
    le_of_not_gt fun low => wrapped ⟨board,low⟩
  apply away (Joint.axis j) x board energy good w pw z
  have walls := (f j).retained.tube i
  rw [closedStrip,walls.left,walls.right,walls.pos] at inside
  have move := travel P (by positivity) hp cap (f j).flow a
  have left := (abs_le.mp (move (edge W i))).1
  have right := (abs_le.mp (move (edge W (i.val + 1)))).2
  have width := cell_width W i
  obtain ⟨l,r⟩ := label
  obtain ⟨l',r'⟩ := inside
  obtain ⟨l₁,r₁⟩ := abs_le.mp near
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For a full window the first alternative comes from the enlarged
strip above. On the other pieces it suffices to exhibit a nearby tilted
tile. Only transverse crossings can then meet the slit reserve. -/
theorem transverse_of_locations {k n : ℕ} {r η : ℝ}
    (P : Packing (Fin n) (k + r) (k + r))
    (F : Charging.Family P.pinwheelCompletion η)
    (locations : ∀ K ∈ F.keys, ∀ p ∈ K.gap P.pinwheelCompletion (F.mid K) (F.width K),
      let x := (k : ℝ) ^ (1 / 15 : ℝ)
      mask (profile P K.normal (1 / x ^ 5) 0) (x ^ 10) (K.normal.physical.symm p).1 = 0 ∨
      ¬ clear P (1 / (k : ℝ) ^ (29 / 120 : ℝ)) (100 * (k : ℝ) ^ (3 / 40 : ℝ)) p) :
    Transverse r (slitReserve P) F := by
  intro K hk p hp gap
  rcases locations K hk p gap with zero | high
  · have active := hp.1.1.2.1
    cases h : K.normal
    · rw [h] at zero
      exact active.resolve_right (fun q => (ne_of_gt q.1) zero) |>.2
    · rw [h] at zero
      exact active.resolve_left (fun q => (ne_of_gt q.1) zero) |>.2
  exact (high (reserve_clear hp).2).elim

end SquarePacking.WastedSpace.Transition
