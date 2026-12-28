module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Restarted
public import SquarePacking.WastedSpace.SharpWaste.Spans.DirectionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separation of eligible restart pieces and the retained grid

The exceptional set is fixed before the grid or the anchors are
chosen. Disjointness at the anchor persists on the entire piece.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

theorem grid_separation {M α : ℝ} (hm : 10 ≤ M) (pa : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {d : TransportDirection} {n : ℕ} {L : ℝ}
    (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {δ e U : ℝ}, 0 < e → e ≤ 1 → 0 < δ → δ ≤ Real.pi / 8 → 0 < U → 3 * U ≤ 1 / e →
    let tile := P.pinwheelCompletion
    ∃ S : Set Point, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (C * P.waste / (3 * U * e ^ 3)) ∧
      ∀ z ∈ Icc 0 L ×ˢ Icc 0 L, z ∉ S → transverseFlat P d M e α z →
      ∀ {k : ℝ}, (k + α) * e ≤ δ / 2 → (k + α) ^ 2 * e ≤ α →
        ‖capField tile δ (d.physical z)‖ ∈ Icc (3 * α * e) (k * e) →
        TraceFit P d δ (3 * U) α e z ∧
        ∀ {s r W β N K J A ρ ξ D h γ : ℝ} {I : Finset ℤ}
          {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s}
          {Y : System} {Q : ↥I → Tube tile δ},
          LongGrid F r W M e α β K J A ρ ξ D h γ I Q →
          Compatible F Y U N e → 3 * U + W + β ≤ M / e →
          Icc (z.2 - 10 * M / e) (z.2 + 10 * M / e) ⊆ Icc s r →
          ∀ {p : Restart.Piece} {b : ℝ}, live Y b p → z.2 ∈ Icc p.born b →
          z.1 ∈ Icc (F.position z.2 p.left) (F.position z.2 p.right) →
          ∀ {T : Tube tile δ}, ShortTube F p.left p.right p.born b z.2 (reading tile δ d z)
            K J A ρ ξ D h γ (e * U) k e T →
            -3 * U ≤ T.a ∧ T.b ≤ L + 3 * U ∧ ∀ i, Disjoint T.region (Q i).region := by
  obtain ⟨C,hc,select⟩ := direction_rows hm pa sa
  refine ⟨C,hc,?_⟩
  intro d n L P hl δ e U pe se hp hs pu su tile
  obtain ⟨S,m,bnd,good⟩ := select P hl pe se hp hs (by positivity) su d
  refine ⟨S,m,bnd,?_⟩
  intro z hz out flat k cut small band
  obtain ⟨fit,away⟩ := good z hz out flat cut small band
  refine ⟨fit,?_⟩
  intro s r W β N K J A ρ ξ D h γ I F Y Q grid schedule scale pad p b live ht inside T short
  have width := (schedule.width live ht).2
  refine ⟨by rw [short.left]; linarith [inside.2,hz.1.1],
    by rw [short.right]; linarith [inside.1,hz.1.2],?_⟩
  intro i
  have margin : 3 * U + (edge W (i.val + 1) - edge W i) + β ≤ M / e := by
    rwa [cell_width]
  have pm : 0 < M := by linarith
  have pos : 0 < 10 * M / e := by positivity
  have time : z.2 ∈ Icc s r := pad ⟨by linarith,by linarith⟩
  have gap := direction_gap (grid.retained i) time pad away inside width margin
  apply disjoint_left.mpr
  intro y a g
  have x : y.1 ∈ Icc (T.F.position y.2 T.a) (T.F.position y.2 T.b) :=
    ⟨a.2.2.1.le,a.2.2.2.le⟩
  have v : y.1 ∈ closedStrip (Q i) y.2 := ⟨g.2.2.1.le,g.2.2.2.le⟩
  rw [(short.walls _).1,(short.walls _).2] at x
  rw [closedStrip,(grid.tube i).pos,(grid.tube i).left,(grid.tube i).right] at v
  exact disjoint_left.mp (gap y.2) x v

end SquarePacking.WastedSpace.SharpWaste.Spans
