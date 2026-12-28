module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceAllowance
public import SquarePacking.WastedSpace.SharpWaste.Gap.SampledTraces
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceTrim
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Returning windows on the sampled grid -/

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

/-- Return readings at reset or gap starts with an observed predecessor.
A gap can include the following block. On the selected patches, high occupancy
and the waste estimate follow from the same history and label test.
Gains, noise and flux pay for the extra margins. The first observation
requires no predecessor. -/
theorem sampled_returns {β radius err W pad width D' m σ : ℝ}
    {k' j : ℕ} {I : Finset ℕ} {U : Set ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (eq : |β| = p)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (hx : 8 ≤ x) (pa : 0 < a) (ps : 0 < S) (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1 / 4) (step : |stride * v| = x ^ 12 / (d * a))
    (small : 4 * p ≤ 1 / x ^ 2) (tilt : p * x ^ 6 ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)))
    (reach : b ≤ radius * a) (se : η ∈ Icc 0 b) (st : τ ∈ Icc 0 b)
    (margin : 17 * b * x ^ 12 / a ≤ m)
    (fine : 1 / (d : ℝ) ≤ b ^ 3) (meshSmall : (256 * S + 1) * b ^ 2 ≤ 1)
    (window : 64 * D' ≤ 2 * b ^ 2 * x ^ 12 / a)
    (flux : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24))
    (kind : (I ⊆ Msh.nodes.wholeStarts \ Msh.gaps.image (· + 1) ∧ j = g) ∨
      (I ⊆ Msh.gaps ∧ j ≤ 1 + g))
    (fineStep : 1 ≤ d * a) (history : Msh.history ≤ ENNReal.ofReal (err * x ^ 36))
    (nw : 0 ≤ width) (mu : MeasurableSet U)
    (tests : ReturnTests f R p q S σ y β D' b err width U) :
    (∑ i ∈ I, Msh.traceValue β (b ^ 2) m (64 * D') i (i + j)) ≤
      ENNReal.ofReal (8 * b ^ 3 * x ^ 24) := by
  let T := fun i => Msh.returnCore (m + Msh.trim i) (64 * D') i (i + j)
  have large : 40 ≤ D' := by
    obtain ⟨_,_,_,_,_,_,bound,_⟩ := tests
    exact bound
  have px : 0 < x := by linarith
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have pos : 0 < D' := by linarith
  have pw : 0 < 64 * D' := by positivity
  have pp : 0 < p := by rw [← eq]; exact shape.1.trans_le shape.2.1
  have cap : p ≤ π := by
    rw [← eq]
    unfold slopeCutoffAngle at hs
    linarith [shape.2.2.1,pi_pos]
  have pair := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have sm : 4 * |β| ≤ 1 / x ^ 2 := by rwa [eq]
  have ti : |β| * x ^ 6 ≤ 2 * √(2 * a) := by rw [eq]; exact tilt.2
  obtain ⟨_,_,_,narrow⟩ := trace_size hx pa pd pb sb len step sm ti window reach
  have time : g * |stride * v| = b * x ^ 12 / a := by rw [step,len]; field_simp
  rw [show 17 * b * x ^ 12 / a = 17 * (b * x ^ 12 / a) by ring] at margin
  have roomier : 16 * b * x ^ 12 / a + 32 * D' < m := by
    rw [show 16 * b * x ^ 12 / a = 16 * (b * x ^ 12 / a) by ring]
    linarith only [narrow,time,margin,pos]
  have base : 64 * D' ≤ m := by linarith only [narrow,time,margin,pos]
  have nm := pw.le.trans base
  have ne (i) (_ : i ∈ I.erase 0) : 0 ≤ Msh.trim i := ENNReal.toReal_nonneg
  have deep (i) (hi : i ∈ I.erase 0) : 0 ≤ m + Msh.trim i := add_nonneg nm (ne i hi)
  have low : b ^ 3 ≤ b := pow_le_of_le_one pb.le (by linarith) (by decide)
  have fg : (1 : ℝ≥0∞) ≤ g := by exact_mod_cast pg
  have paid := Msh.total_excess pair px pa ps pb pk pd (by linarith) fine
    (by linarith) pp cap tilt.1 ((le_mul_of_one_le_left zero_le fg).trans flux)
  have prior (i) (hi : i ∈ I.erase 0) : ∃ u ∈ Msh.nodes.wholeStarts, u + g = i := by
    obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hi
    apply Msh.nodes.preceded nz
    · rcases kind with h|h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (h.1 mem)).1
      exact Finset.mem_union_right _ (h.1 mem)
    intro u gap eq
    rcases kind with h|h
    · exact (Finset.mem_sdiff.mp (h.1 mem)).2 (Finset.mem_image.mpr ⟨u,gap,eq⟩)
    have whole := Msh.nodes.after_gap gap
    rw [eq] at whole
    exact (Finset.mem_sdiff.mp (h.1 mem)).2 (Finset.mem_filter.mp whole).1
  obtain ⟨total,earlier⟩ := Msh.trace_allowance px pa pb len ps meshSmall paid roomier prior
  have fam : (I.erase 0 ⊆ Msh.nodes.wholeStarts ∧ j = g) ∨ (I.erase 0 ⊆ Msh.gaps ∧ j ≤ 1 + g) :=
    kind.imp (fun h => ⟨(Finset.erase_subset ..).trans (h.1.trans Finset.sdiff_subset),h.2⟩)
      (fun h => ⟨(Finset.erase_subset ..).trans h.1,h.2⟩)
  have rows : I.erase 0 ⊆ Msh.nodes.wholeStarts ∪ Msh.gaps :=
    fam.elim (fun h => h.1.trans Finset.subset_union_left)
      (fun h => h.1.trans Finset.subset_union_right)
  have cells := Msh.return_cells pair hy px pa ps pp cap tilt.1 pg pk pd len
    (by linarith) deep pos window (flux.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (by positivity) (by linarith)))) fam
  have cost := Msh.sampled_traces (T := T) ready shape eq hl hs hy board test hx pa ps pd pg
    len sb step small tilt reach window fineStep history nw mu tests rows cells (by
      intro i hi
      obtain ⟨u,hu,last,gains⟩ := earlier i hi
      refine ⟨u,hu,last,u,le_rfl,by omega,?_,m + Msh.trim i,
        base.trans (le_add_of_nonneg_right (ne i hi)),gains,fun _ hz => hz.1⟩
      rwa [← last,Nat.add_sub_cancel_left])
  have interior : (∑ i ∈ I.erase 0,
      Msh.traceValue β (b ^ 2) (m + Msh.trim i) (64 * D') i (i + j)) ≤
      ENNReal.ofReal (3 * b ^ 3 * x ^ 24) :=
    (Finset.sum_le_sum fun i _ => lintegral_mono fun z =>
      ENNReal.ofReal_le_ofReal (min_le_right ..)).trans cost
  have restored := Msh.restore_margins hy px pb nm pw.le ne total interior
  apply ((Msh.omit_first (by linarith) pb se.1 st.1 se.2 st.2 nm pw.le I j β).trans
    (add_le_add restored le_rfl)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
