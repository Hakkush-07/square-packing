module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceScale
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceFlat
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceHigh
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceTests
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pair means at the ends of observed portions of blocks -/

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

/-- A family of averaging windows may use a whole block or just a final
portion of it to certify high occupancy. The bound is on the full pair
means in the physical coordinates of the final observation. -/
theorem sampled_traces {β radius err W pad width D' σ : ℝ}
    {k' : ℕ} {I : Finset ℕ} {T : ℕ → Set ℝ} {U : Set ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (eq : |β| = p)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (hx : 8 ≤ x) (pa : 0 < a) (ps : 0 < S) (pd : 0 < d) (pg : 0 < g)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1 / 4) (step : |stride * v| = x ^ 12 / (d * a))
    (small : 4 * p ≤ 1 / x ^ 2) (tilt : p * x ^ 6 ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)))
    (reach : b ≤ radius * a)
    (window : 64 * D' ≤ 2 * b ^ 2 * x ^ 12 / a)
    (fineStep : 1 ≤ d * a) (history : Msh.history ≤ ENNReal.ofReal (err * x ^ 36))
    (nw : 0 ≤ width) (mu : MeasurableSet U)
    (tests : ReturnTests f R p q S σ y β D' b err width U)
    (rows : I ⊆ Msh.nodes.wholeStarts ∪ Msh.gaps)
    (cells : (∑ k ∈ selected L D' I T, volume (cell D' k.2)) ≤
      ENNReal.ofReal ((144 * S + 1) * x ^ 24))
    (prior : ∀ i ∈ I, ∃ u ∈ Msh.nodes.wholeStarts, u + g = i ∧
      ∃ j, u ≤ j ∧ j < i ∧ 16 * D' < (↑(i - j) : ℝ) * |stride * v| / 4 ∧
      ∃ m ≥ 64 * D', Msh.incoming j i < ENNReal.ofReal (m - 32 * D') ∧
        ∀ z ∈ T i, Icc (z - m) (z + 64 * D' + m) ⊆ (Msh.intervals i).run side) :
    (∑ i ∈ I, ∫⁻ z in T i, ENNReal.ofReal
      (pairMean (Msh.character β i) (offsetPairs (64 * D')) z)) ≤
      ENNReal.ofReal (3 * b ^ 3 * x ^ 24) := by
  let C := 144 * S + 1
  let J := selected L D' I T
  obtain ⟨M₀,e₀,ε,α₀,ν,B₀,large,pm,pe,tol,tiny,acc,period,fit,paths,pv,tight,nb,
    control,bill,thin,enough,budget,slopeCost⟩ := tests
  have tick : |stride * v| ≤ x ^ 12 := by rw [step]; exact div_le_self (by positivity) fineStep
  have bad := bill _ tick _ history
  obtain ⟨shift,order⟩ : ∃ shift, (Monotone Msh.labelsAt ∧ shift = -D') ∨
      (Antitone Msh.labelsAt ∧ shift = D') := by
    rcases Msh.ordered with h|h
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    exact ⟨_,.inr ⟨h,rfl⟩⟩
  obtain ⟨X,mx,cx,good⟩ := paths
  have px : 0 < x := by linarith
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have pos : 0 < D' := by linarith
  have pw : 0 < 64 * D' := by positivity
  have dir : |shift| = D' := by
    rcases order with h|h <;> simp [h.2,abs_of_pos pos]
  have nc : 0 ≤ C := by unfold C; positivity
  have nz : 0 ≤ C * x ^ 24 := by positivity
  have pair := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have sm : 4 * |β| ≤ 1 / x ^ 2 := by rwa [eq]
  have ti : |β| * x ^ 6 ≤ 2 * √(2 * a) := by rw [eq]; exact tilt.2
  obtain ⟨angle,rate,near,narrow⟩ := trace_size hx pa pd pb sb len step sm ti window reach
  have initial : 0 ∉ I := by
    intro h
    obtain ⟨u,_,eq,_⟩ := prior 0 h
    omega
  have room (i) (hi : i ∈ I) (z) (hz : z ∈ T i) :
      Icc (z - 64 * D') (z + 128 * D') ⊆ Icc 0 L := by
    obtain ⟨_,_,_,_,_,_,_,m,base,_,inside⟩ := prior i hi
    have keep := (Icc_subset_Icc (by linarith only [base] : z - m ≤ z - 64 * D')
      (by linarith only [base] : z + 128 * D' ≤ z + 64 * D' + m)).trans (inside z hz)
    apply keep.trans
    cases side
    · exact (Msh.intervals i).below.trans (Icc_subset_Icc le_rfl hy.2)
    exact (Msh.intervals i).above.trans (Icc_subset_Icc hy.1 le_rfl)
  obtain ⟨sep,box⟩ := Msh.trace_geometry ready shape hl hs board test step px pg near pos
    angle narrow dir.le rows initial room
  have slow (z) : |TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ 4 * |β| := shape.slow hl hs δ (.inl rfl) z.swap
  have size := width_real nz cells
  obtain ⟨E₀,me,area,flat⟩ := Msh.trace_flat ready pair hy board test step px pg near
    pos angle narrow dir.le slow nw mu good size (fun _ hk =>
      ⟨rows (TraceGrid.row hk),fun h => initial (h ▸ TraceGrid.row hk)⟩) box
  obtain ⟨E',me',inc,cost,live⟩ := Msh.high_ends ready pair hy board test step px pg near
    pos angle order eq slow pv nz size thin me ((add_le_add area le_rfl).trans bad) (by
      intro k hk
      obtain ⟨u,hu,last,j,le,lt,far,m,_,gains,inside⟩ := prior _ (TraceGrid.row hk)
      obtain ⟨z,hz,mem⟩ := witness hk
      exact ⟨u,hu,last,j,le,lt,far,m,gains,z,mem,inside _ hz⟩) box
  obtain ⟨V,mv,waste,sub⟩ := control.patches (Y := Msh.traceHeight D') hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs dir.le angle size me' cost mx cx
    (fun k hk z hz out clean => (flat k hk z hz (mt (@inc z) out)).2 clean
      (by rw [← eq]; exact live k hk z hz out))
  have bad' : volume E' ≤ ENNReal.ofReal (ε ^ 3 * (D' * (C * x ^ 24)) / 14) :=
    cost.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  obtain ⟨w,unit,pay⟩ := affine_traces (f false).flow Msh.labelsAt shape hl hs large dir.le
    angle rate pm pe tol tiny acc period fit nz size (fun _ _ => rfl) sep mv me' box sub
    (fun k hk z hz out => (flat k hk z (patch_sub dir.le hz) (mt (@inc z) out)).1)
    live bad' nb waste enough
  have onBoard (k) (hk : k ∈ J) (t) (ht : t ∈ TraceGrid.mask D' k.2) :=
    box k hk (mask_end (f false).flow slow dir.le (Msh.labelsAt k.1) ht)
  have domain (i) (hi : i ∈ I) : T i ⊆ Icc 0 L := fun z hz =>
    room i hi z hz ⟨by linarith only [pos],by linarith only [pos]⟩
  exact Msh.trace_budget (J := J) (step := Prod.fst)
    (A := fun k => cell D' k.2) (X := fun k => TraceGrid.mask D' k.2) shape hl hs px pa pb pw nc
    ti sm window slopeCost I T
    (fun _ hk => TraceGrid.row hk) (TraceGrid.cover pos domain)
    (fun _ _ => measurableSet_Ico) (fun _ _ => measurableSet_Icc)
    (fun _ _ _ hz _ ht => TraceGrid.padded hz ht) onBoard unit cells (pay.trans budget)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
