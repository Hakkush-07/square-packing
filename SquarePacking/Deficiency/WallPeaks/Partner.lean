module

public import SquarePacking.Deficiency.WallProfiles
public import SquarePacking.WastedSpace.SharpWaste.Spans.PathIntegral
public import SquarePacking.WastedSpace.SharpWaste.Spans.PartnerError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The second trajectory in the retained grid

Pull back label integrals through the translated starting set. The
W17 error is paid on moving paths, restricted to the chosen span. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPeaks

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows

variable {n : ℕ} {L l r δ W U Y e α β K J A ρ ξ D b γ η : ℝ}
    {P : Packing (Fin n) L L} {dir : TransportDirection}
    {F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {I : Finset ℤ} {Q : ↥I → Tube P.pinwheelCompletion δ} {R : ↥I → Work}
    {cost : ℝ → ℝ} {y t h p u μ : ℝ} {S B : Set ℝ}

def partner {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s) (y h z : ℝ) :=
  F.label (z+h,y)

theorem partner_measurable {v : Point → ℝ} {s : ℝ} {F : TransverseFlow v s}
    (hv : ContDiff ℝ 1 v) (y h : ℝ) : Measurable (partner F y h) := by
  have cl : Continuous F.label := continuous_iff_continuousAt.mpr
    fun z => (F.hasFDerivAt_label hv z).continuousAt
  exact cl.measurable.comp ((measurable_id'.add_const _).prodMk measurable_const)

theorem partner_bound {ι : Type} {tile : ι → UnitSquare}
    {v : Point → ℝ} {F : TransverseFlow v l}
    (budget : EntryBudget tile δ dir F r cost)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc l r) (ms : MeasurableSet S)
    (safe : ∀ z ∈ S, Safe F cost y p u (p * u) (z + h)) (q : ℝ → ℝ≥0∞) :
    (∫⁻ z in S, q (partner F y h z)) ≤ ENNReal.ofReal (1 + u) * ∫⁻ a, q a := by
  let T := (fun a : ℝ => a - h) ⁻¹' S
  have mt : MeasurableSet T := (measurable_id'.sub_const _) ms
  have ok (a) (ha : a ∈ T) : Safe F cost y p u (p * u) a := by
    simpa using safe (a-h) ha
  have k := safe_label budget hv hy mt ok q
  rw [← lintegral_indicator mt,← lintegral_add_right_eq_self
    (T.indicator (fun a => q (F.label (a,y)))) h] at k
  rw [← lintegral_indicator ms]
  apply le_trans _ k
  apply lintegral_mono
  intro z
  dsimp only
  have iff : z+h ∈ T ↔ z ∈ S := by simp [T]
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, indicator_of_mem (iff.mpr hz)]
    exact le_rfl
  rw [indicator_of_notMem hz]
  exact zero_le

theorem partner_cell (grid : Grid F r W U Y e α β K J A ρ ξ D b γ I Q)
    {z : ℝ} (follow : ∃ i, ∀ x, move F y x (z + h) ∈ strip (Q i) x) :
    ∃ i : ↥I, partner F y h z ∈ labels W i := by
  obtain ⟨i,mem⟩ := follow
  have k := mem y
  rw [strip,(grid.tube i).pos,(grid.tube i).left,(grid.tube i).right,move,mem_Ioo,
    (F.strictMono_position y).lt_iff_lt,(F.strictMono_position y).lt_iff_lt] at k
  exact ⟨i,k⟩

def traceAt {ι : Type} {tile : ι → UnitSquare} {v : Point → ℝ}
    (Q : ↥I → Tube tile δ) (R : ↥I → Work) (F : TransverseFlow v l) (W y h : ℝ)
    (a : Point) := cellValue W (fun i _ => uncut (Q i) (R i) a.1) (partner F y h a.2)

theorem moving_bound (grid : Grid F r W U Y e α β K J A ρ ξ D b γ I Q)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (data : profiles Q R l r K ρ η) (pw : 0 < W)
    (budget : EntryBudget P.pinwheelCompletion δ dir F r cost)
    (hy : y ∈ Icc l r) (ms : MeasurableSet S)
    (safe : ∀ z ∈ S, Safe F cost y p u (p * u) (z + h))
    (follow : ∀ z ∈ S, ∃ i, ∀ x, move F y x (z + h) ∈ strip (Q i) x)
    (span : ∀ i, Icc y t ⊆ Icc (R i).first (R i).last) :
    let g := magnitude P.pinwheelCompletion δ dir
    let V := magnitude P.pinwheelCompletion δ (across dir) ∘ flight F y (fun z => z + h)
    iterated (Icc y t) S (fun a => ENNReal.ofReal |V a - traceAt Q R F W y h a|) ≤
      ENNReal.ofReal (1 + u) * movingError W Q R g F.position := by
  intro g V
  let T := fun (i : ↥I) (z : ℝ) => pathLoss g (Q i) (R i) (fun x => F.position x z)
  obtain ⟨_,_,flow⟩ := packing_flow
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hv := (flow _ hd hp hs dir).1
  have cg : Continuous g := ((field_regular hd hp hs).1.comp dir.physical.continuous).norm
  have mt (i) : Measurable (T i) := by
    have sel := (data i).2.2
    have cf := sectionAngle_smooth hd hp (Q i).d
    have cm : Continuous (Q i).mean :=
      continuous_wallMean _ _ sel.weight.toSectionWeight cf.continuous
    have cp : Continuous (Q i).discrepancy := (cm.sub continuous_const).abs
    exact total_path_measurable cg (continuous_patched sel.slabs.separated cp)
  have bound := partner_bound budget hv hy ms safe (cellValue W T)
  rw [cell_integral mt] at bound
  apply le_trans _ bound
  apply setLIntegral_mono' ms
  intro z hz
  obtain ⟨i,hi⟩ := partner_cell grid (follow z hz)
  rw [cell_eval pw _ hi]
  have eq (x : ℝ) : traceAt Q R F W y h (x,z) = uncut (Q i) (R i) x := cell_eval pw _ hi
  have read (x : ℝ) : V (x,z) = g (F.position x (partner F y h z),x) :=
    cross_magnitude _ _ _ _
  simp_rw [eq,read]
  exact lintegral_mono_set (span i)

end SquarePacking.Deficiency.WallPeaks
