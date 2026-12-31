module

public import SquarePacking.SquareCovering.Sharp.AnchorPayment
public import SquarePacking.SquareCovering.Sharp.AxisProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting profiles on the retained grid and the scheduled short windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K s r W T e N γ J H : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    {G : Finset ℤ} {S I : Finset Life} {Y : Batch e N} {σ : ↥I → ℝ}
    {P : ↥I → WindowProfile} {Q : ↥G → WindowProfile} {ν : ↥I → Measure ℝ}
variable {C A x B α f g : ℝ}

def ShortFit (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (i : Life) (σ R Z I : ℝ) :=
  |σ| ≤ R ∧ ∃ v ∈ Icc i.piece.born i.stop,
    let a := F.position v i.piece.left
    let b := F.position v i.piece.right
    sectionTilt t L δ d a b v ≤ Z ∧ ∃ k : ℂ, ‖k‖ = 1 ∧
      (∫ x in Icc a b, sectionError (tracePhase t L d v) k (-d.sign * σ) x) ≤ I

/-- All profiles are chosen before the sample and the variation measures.
The two sets of scalar tests concern the long and short windows respectively. -/
theorem launch_axis (pay : AnchorPayment t L δ K C A γ ρ η κ)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -4) (stop : L + 5 ≤ r)
    (entry : ∀ᵐ y, fullPhase d (complete t L) (y, s) = entering L d y)
    (grid : RetainedGrid F r x B G) (hx : 0 < x)
    (schedule : CoverSchedule F r (x ^ 8) Y S) (mem : ∀ i : ↥I, i.val ∈ S)
    (duration : ∀ i : ↥I, i.val.piece.born + 5 ≤ i.val.stop)
    (apart : ∀ (i : ↥I) (j : ↥G) (u : ℝ),
      Disjoint (Icc (F.position u i.val.piece.left) (F.position u i.val.piece.right))
        (Icc (F.position u (edge (x ^ 8) j)) (F.position u (edge (x ^ 8) (j.val + 1)))))
    (pg : 0 < γ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ f) (ng : 0 ≤ g)
    {R Z D : ℝ} (anchors : ∀ i : ↥I, ShortFit F i.val (σ i) R Z D)
    (long : ∀ E ∈ Icc (0 : ℝ) (1 / x ^ 11), paymentTests K C A δ γ ρ η κ E 0 (x ^ 8) 0 0 (f * E))
    (short : ∀ E ∈ Icc (0 : ℝ) (N * (e * x ^ 8)), ∀ z ∈ Icc 0 Z,
      ∀ h ∈ Icc (x ^ 8 / 2) (3 * x ^ 8), ∀ q : ℝ, |q| ≤ R →
        paymentTests K C A δ γ ρ η κ E z h q D g) :
    ∃ (Q : ↥G → WindowProfile) (P : ↥I → WindowProfile),
      (AxisProfiles.mk s r F G I σ Q P).Ready (x ^ 8) T e N γ ρ η κ ∧
      (∀ i, (Q i).floor = f *
        swept F (density t L 200 ∘ d.physical) (edge (x ^ 8) i) (edge (x ^ 8) (i.val + 1)) s r) ∧
      (∀ i, (P i).floor = g) := by
  have time : s + 5 ≤ r := by linarith
  have big (i : ↥G) : ∃ U : WindowProfile, (1 - 5 * γ) * x ^ 8 ≤ U.M ∧
      U.floor = f * swept F (density t L 200 ∘ d.physical)
        (edge (x ^ 8) i) (edge (x ^ 8) (i.val + 1)) s r ∧
      Funded (U.tube F (edge (x ^ 8) i) (edge (x ^ 8) (i.val + 1)) s r 0 id)
        U.work ρ η κ := by
    let a := edge (x ^ 8) i
    let b := edge (x ^ 8) (i.val + 1)
    have keep : LongWindow t L δ x B d F r a b := grid _ i.property
    have ab : a ≤ b := sub_nonneg.mp (keep.length.symm ▸ (pow_pos hx 8).le :
      0 ≤ b - a)
    have zero : sectionTilt t L δ d a b s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y _ => by
        rw [(entry_zero t L hp hs d (by linarith : s ≤ -1) y).1, norm_zero]
    have init : (∫ y in Icc a b, sectionError (tracePhase t L d s) (entering L d a)
        (-d.sign * 0) y) ≤ 0 := by
      apply le_of_eq
      apply setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards [entry] with y hy hit
      simp [sectionError,tracePhase,sectionPhase,hy,keep.entry y hit,gridPhase_zero]
    have unit : ‖entering L d a‖ = 1 := by
      cases d <;> simp only [entering] <;> split <;> simp
    have ne : 0 ≤ swept F (density t L 200 ∘ d.physical) a b s r :=
      swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b (by linarith)
    have test := pay (F := F) (φ := fun _ => id) (σ := 0) (I := 0)
      ab time (left_mem_Icc.mpr (by linarith)) (mul_nonneg nf ne) (fun _ _ _ => le_rfl)
    simp only [F.initial,zero,keep.length] at test
    obtain ⟨U,m,h,p,_⟩ := test ⟨_,unit,init⟩ (long _
      ⟨swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b (by linarith),keep.mass⟩)
    exact ⟨U,m,h,p⟩
  have little (i : ↥I) :
      ∃ U : WindowProfile, U.floor = g ∧
        Funded (U.tube F i.val.piece.left i.val.piece.right i.val.piece.born i.val.stop
          (σ i) (compareAt (2 * T * e) (σ i) (U.floor / U.M))) U.work ρ η κ ∧
        ∃ h, x ^ 8 / 2 ≤ h ∧ (1 - 5 * γ) * h ≤ U.M ∧
          ∀ u ∈ Icc i.val.piece.born i.val.stop,
            F.position u i.val.piece.right - F.position u i.val.piece.left ≤ (1 + γ) * h := by
    have alive := schedule.data.active _ (mem i)
    obtain ⟨bd,v,hv,hz,k,nk,err⟩ := anchors i
    have width := schedule.fit.width alive hv
    have bill := short _ ⟨swept_nonneg F (fun _ => ENNReal.toReal_nonneg) _ _
      (hv.1.trans hv.2),schedule.fit.swept alive⟩ _ ⟨sectionTilt_nonneg ..,hz⟩ _ width _ bd
    obtain ⟨U,m,h,p,wide⟩ := pay (F := F) (φ := fun M => compareAt (2 * T * e) (σ i) (g / M))
      alive.1.le (duration i) hv ng (fun _ => compareAt_contract _ _ _) ⟨k,nk,err⟩ bill
    exact ⟨U,h,by rw [h]; exact p,_,width.1,m,wide⟩
  choose Q mass fq q using big
  choose P fp p wt using little
  exact ⟨Q,P,⟨by positivity,pg,sg,start,stop,⟨Y,S,schedule,mem⟩,apart,
    fun i => ⟨mass i,q i⟩,fun i => ⟨p i,wt i⟩⟩,fq,fp⟩

end SquarePacking.SquareCovering.Sharp
