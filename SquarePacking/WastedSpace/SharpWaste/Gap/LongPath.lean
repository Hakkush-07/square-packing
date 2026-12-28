module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FourEdges
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The long finite difference on a wide path
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q y l u B H τ w z : ℝ}

private theorem interval_room {v : Point → ℝ} {F : TransverseFlow v s}
    {d : TransportDirection} {right : Bool} {W I : Set ℝ}
    (mw : MeasurableSet W) (cw : volume W ≤ ENNReal.ofReal τ)
    (st : τ ≤ w) (pw : 0 < w) (wide : 2 * w ≤ spanWidth P d F p y right z)
    (lo : BddBelow I) (up : BddAbove I) (ni : I.Nonempty)
    (cover : ∀ t ∈ spanInterval L y right, t ∉ W → high P d p (move F y t z, t) = 1 → t ∈ I) :
    w ≤ sSup I - sInf I := by
  have h := width_le_cover (P := P) (d := d) (F := F) (p := p) (y := y) (u := z)
    (right := right) (mw.union (measurableSet_Icc (a := sInf I) (b := sSup I)))
    (fun t ht e => or_iff_not_imp_left.mpr fun o =>
      subset_Icc_csInf_csSup lo up (cover t ht o e))
  have ge := sub_nonneg.mpr (csInf_le_csSup ni lo up)
  have bound := (ENNReal.ofReal_le_ofReal wide).trans (h.trans
    ((measure_union_le ..).trans (add_le_add (cw.trans (ENNReal.ofReal_le_ofReal st)) le_rfl)))
  rw [volume_Icc,← ENNReal.ofReal_add pw.le ge,ENNReal.ofReal_le_ofReal_iff (by positivity)]
    at bound
  linarith

theorem long_outside {b μ : ℝ} (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (prep : Prepared f R) (nb : 0 ≤ b) (sep : 2 * b < p) (nm : 0 ≤ μ)
    {a t : ℝ} (out : t ≤ -2 ∨ L + 2 ≤ t) :
    longField f R j p b μ ((axis j).physical (a,t)) = 0 := by
  classical
  obtain ⟨⟨e,c,ready⟩,_⟩ := prep
  have zero : longReading f R j μ (a,t) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split
    · obtain ⟨b',h',good⟩ := ready ⟨j,.inl i⟩
      change ((f j).large i).Ready (gridWork f R j i) ρ e c b' h' at good
      rw [Tube.clipped,Tube.patched_zero hl hp hs out,((f j).retained.tube i).slope,
        sub_zero,abs_zero,cut,cut,
        max_eq_right (sub_nonpos.mpr (div_nonneg good.floor good.weight.pos.le)),
        max_eq_right (sub_nonpos.mpr nm)]
    rfl
  rw [longField,LinearIsometryEquiv.symm_apply_apply,zero,truncate,
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr nb) (sub_nonneg.mpr sep.le)),
    min_eq_right zero_le_one,mul_zero]

/-- The translated long field has four changes at the chosen step
on every wide, retained path. Extending through the walls costs four
units of time before charging the two endpoints. -/
theorem long_path (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (prep : Prepared f R) (nb : 0 ≤ q * (1 / x ^ 6)) (sep : 2 * (q * (1 / x ^ 6)) < p)
    (nm : 0 ≤ 1 / x ^ 7) (hy : y ∈ Icc 0 L) (pw : 0 < w) (buf : w ≤ B)
    (nt : 0 ≤ τ) (st : τ ≤ w) (inside : ∀ t ∈ Icc 0 L, move (f j).flow y t z ∈ Icc 0 L)
    (wide : ∀ right, 2 * w ≤ spanWidth P (axis j) (f j).flow p y right z)
    {T W : Set ℝ} (mw : MeasurableSet W) (cw : volume W ≤ ENNReal.ofReal τ)
    (ok : Follows f R j p (q * (1 / x ^ 6)) (1 / x ^ 7) y z T W (cutStrip P (axis j) p y B))
    (two : TwoIntervals L y B W (fun t => high P (axis j) p (move (f j).flow y t z, t))) :
    let b := q * (1 / x ^ 6)
    let G := longField f R j p b (1 / x ^ 7)
    ENNReal.ofReal (p - 2 * b) * ENNReal.ofReal (4 * w - 2 * (τ + 4)) ≤
      ∫⁻ t, flightError (axis j) (f j).flow w G (t,(f j).flow.label (z,y)) := by
  intro b G
  obtain ⟨I,U,ci,cu,ni,nu,si,su,agree⟩ := two
  dsimp only at agree
  have pp : 0 < p := by linarith
  have hit (t) (o : t ∉ W) (e : high P (axis j) p (move (f j).flow y t z, t) = 1) :
      t ∈ I ∪ U := by
    by_contra no
    have a := agree t (high_mem pp e).1.2 o
    rw [indicator_of_notMem no,e] at a
    exact one_ne_zero a
  have wi := interval_room mw cw st pw (wide false) (bddBelow_Icc.mono si)
    (bddAbove_Icc.mono si) ni (by
      intro t ht o e
      rw [spanInterval,uIcc_of_ge (remote_order hy).1] at ht
      exact (hit t o e).resolve_right fun m => by linarith [ht.2,(su m).1])
  have wu := interval_room mw cw st pw (wide true) (bddBelow_Icc.mono su)
    (bddAbove_Icc.mono su) nu (by
      intro t ht o e
      rw [spanInterval,uIcc_of_le (remote_order hy).2] at ht
      exact (hit t o e).resolve_left fun m => by linarith [ht.1,(si m).2])
  obtain ⟨E,sz,flip⟩ := four_edges pw buf ci cu ni nu si su wi wu
  let V := W ∪ (Icc (-2) 0 ∪ Icc L (L + 2))
  have cv : volume V ≤ ENNReal.ofReal (τ + 4) := by
    apply (measure_union_le ..).trans
    apply (add_le_add cw (measure_union_le ..)).trans
    rw [volume_Icc,volume_Icc,← ENNReal.ofReal_add (by norm_num) (by linarith),
      ← ENNReal.ofReal_add nt (by linarith)]
    ring_nf
    exact le_rfl
  let g := fun t => G ((axis j).physical (move (f j).flow y t z, t))
  have mg : Measurable g := (long_measurable hl hp prep).comp
    ((axis j).physical.continuous.comp
      (((f j).flow.continuous_trajectory ((f j).flow.label (z,y))).prodMk
        continuous_id')).measurable
  have exact' : ∀ t ∉ V, g t = (I ∪ U).indicator (fun _ => p - 2 * b) t := by
    intro t o
    by_cases ht : t ∈ Icc 0 L
    · have no : t ∉ W := fun m => o (.inl m)
      unfold g G
      have read : truncate p b (longReading f R j (1 / x ^ 7) (move (f j).flow y t z, t)) =
          high P (axis j) p (move (f j).flow y t z, t) := (ok t ht no ⟨inside t ht,ht⟩).1.1.1
      rw [longField,LinearIsometryEquiv.symm_apply_apply,read,agree t ht no]
      by_cases m : t ∈ I ∪ U <;> simp [m]
    have no : t ∉ I ∪ U := by
      rintro (m|m)
      · exact ht ⟨(si m).1,by linarith [(si m).2,hy.2]⟩
      exact ht ⟨by linarith [(su m).1,hy.1],(su m).2⟩
    rw [indicator_of_notMem no]
    apply long_outside hl hp hs prep nb sep nm
    by_contra! near
    apply o
    right
    simp only [mem_Icc,not_and_or,not_le] at ht
    exact ht.imp (fun a => ⟨near.1.le,a.le⟩) (fun a => ⟨a.le,near.2.le⟩)
  have test := edge_difference g mg (sub_nonneg.mpr sep.le) (by positivity : 0 ≤ τ + 4)
    cv exact' sz flip
  simp only [flightError,endpoint,arrival,add_zero]
  exact test

end SquarePacking.WastedSpace.SharpWaste.Gap
