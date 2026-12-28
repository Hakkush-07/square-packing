module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High occupancy on rectangles at the ends of observed blocks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

open TraceGrid

/-- The margin and arrival test is needed only on occupied cells.
It can vary from one observation to the next. All the interiors use
the same physical exception for history and the same thin collars. -/
theorem high_ends {β D' shift radius err W pad width ε Z' : ℝ}
    {U : Set ℝ} {k' : ℕ} {J' : Finset (ℕ × ℕ)}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (px : 0 < x) (pg : 0 < g)
    (near : g * |stride * v| ≤ radius * x ^ 12)
    (pos : 0 < D') (small : 196 * |β| ≤ 1)
    (dir : (Monotone Msh.labelsAt ∧ shift = -D') ∨ (Antitone Msh.labelsAt ∧ shift = D'))
    (eq : |β| = p)
    (slow : ∀ z, |TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ 4 * |β|)
    (tol : 0 < ε) (nz : 0 ≤ Z') (size : (J'.card : ℝ) * (16 * D') ≤ Z')
    (thin : 13 * TraceGrid.rise D' β ≤ ε ^ 3 * D' / 28)
    {E₀ : Set Point} (me : MeasurableSet E₀)
    (bad : volume E₀ + (Msh.history + ENNReal.ofReal (2 * (|stride * v| + 2 * x ^ 11)) *
      (∫⁻ t, lineFlux (returnVelocity P δ) t)) ≤ ENNReal.ofReal (ε ^ 3 * (D' * Z') / 28))
    (prior : ∀ k ∈ J', ∃ i ∈ Msh.nodes.wholeStarts, i + g = k.1 ∧
      ∃ j, i ≤ j ∧ j < k.1 ∧ 16 * D' < (↑(k.1 - j) : ℝ) * |stride * v| / 4 ∧
      ∃ m : ℝ, Msh.incoming j k.1 < ENNReal.ofReal (m - 32 * D') ∧
        ∃ u ∈ cell D' k.2, Icc (u - m) (u + 64 * D' + m) ⊆ (Msh.intervals k.1).run side)
    (box : ∀ k ∈ J', tube D' shift β k.2 (Msh.traceHeight D' k) ⊆ rect L L) :
    ∃ E' : Set Point, MeasurableSet E' ∧ E₀ ⊆ E' ∧
      volume E' ≤ ENNReal.ofReal (ε ^ 3 * (D' * Z') / 14) ∧
      ∀ k ∈ J', ∀ z ∈ tube D' shift β k.2 (Msh.traceHeight D' k), z ∉ E' →
        high P .vertical |β| z = 1 := by
  have tick : |stride * v| ≤ radius * x ^ 12 :=
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast pg : (1 : ℝ) ≤ g)).trans near
  obtain ⟨Q,mq,area,valid⟩ := Msh.backward_area pair hy board tick test
  obtain ⟨E',me',sub,strip,cost⟩ := add_collars pos nz tol.le size thin (Msh.traceHeight D')
    (me.union mq) ((measure_union_le ..).trans ((add_le_add le_rfl area).trans bad))
  refine ⟨E',me',subset_union_left.trans sub,cost,?_⟩
  intro k hk z mem out
  have dir' : |shift| = D' := by
    rcases dir with h|h <;> simp [h.2,abs_of_pos pos]
  have loc := one_side (f false).flow slow pos small dir' (Msh.labelsAt k.1) mem
    (fun h => out (strip k hk h))
  obtain ⟨i,hi,last,j,lo,early,narrow,m,charge,u,hit,whole⟩ := prior k hk
  have timed : Finset.Ico j k.1 ⊆ Msh.timed := by
    intro l hl
    obtain ⟨low,up⟩ := Finset.mem_Ico.mp hl
    simpa only [BandMesh.timed,Nat.add_sub_of_le (lo.trans low)] using
      ((Msh.nodes.whole_block hi).2 (l-i) (by omega)).1
  have distance : (↑(k.1 - j) : ℝ) * |stride * v| ≤ |Msh.heights k.1 - Msh.heights j| := by
    unfold heights NodeChain.heights
    rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul (_ - _) (stride * v)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [← last,Msh.nodes.whole_ticks hi g le_rfl,← Nat.add_sub_of_le lo,
      Msh.nodes.whole_ticks hi (j-i) (by omega)]
    apply le_trans _ (le_abs_self _)
    rw [← Nat.cast_sub (by omega)]
    exact_mod_cast (show i + g - (i + (j - i)) ≤ Msh.nodes.node i + g -
      (Msh.nodes.node i + (j - i)) by omega)
  have time := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show k.1 - j ≤ g by omega)) (abs_nonneg (stride * v))).trans near
  have bz := box k hk mem
  have far := narrow.trans_le (Msh.tick_spacing ready pair board test step px
    (Nat.sub_pos_of_lt early) time distance bz.1)
  rw [eq]
  exact valid j k.1 early.le timed _ charge z bz (fun h => out (sub (Or.inr h)))
    (toward dir pos.le early.le far loc)
    (projected_margin pair dir' loc (tube_extent dir'.le small mem).1 hit whole)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
