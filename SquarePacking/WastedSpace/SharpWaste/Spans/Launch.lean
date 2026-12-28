module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Application
public import SquarePacking.WastedSpace.SharpWaste.LongScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Turn a retained label interval into a scaled long tube

The budget is the actual swept cost of this particular interval.
The uniform threshold controls distortion and admissibility only.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L δ K J A ρ ξ D h γ β W M e α s r : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}

structure Launch (K J A ρ ξ D h γ β W δ : ℝ) : Prop where
  taper : 0 < γ
  narrow : γ ≤ 1 / 10
  size : 0 < W
  width : 10 ≤ γ * W
  slow : 3 ≤ h * (γ * W)
  distortion : β ≤ γ * W
  price : 2 ≤ D
  weight : 3 / γ ≤ D
  seed : K ≤ D
  localBound : J ≤ D
  phase : A ≤ D
  run : rowError K ρ ≤ D
  tolerance : 0 < h
  cap : δ ≤ h
  relative : β ≤ h * δ
  floor : 0 ≤ ξ

structure LongTube (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (a b r K J A ρ ξ D h γ : ℝ) (Q : Tube P.pinwheelCompletion δ) : Prop where
  axis : Q.d = d
  start : Q.l = s
  stop : Q.r = r
  left : Q.a = a
  right : Q.b = b
  pos : Q.F.position = F.position
  slope : Q.slope = 0
  transform : Q.transform = id
  mass : (1 - 5 * γ) * (b - a) ≤ Q.M
  scaled : Q.Scaled 1 K J A ρ ξ D h Q.budget

theorem retained_tube (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -1) (time : s + 2 ≤ r) (data : Launch K J A ρ ξ D h γ β W δ)
    {a b : ℝ} (len : b - a = W)
    (keep : Retained P.pinwheelCompletion d F r M e α β a b) :
    ∃ Q, LongTube F a b r K J A ρ ξ D h γ Q := by
  have ab : a ≤ b := sub_nonneg.mp (len.symm ▸ data.size.le : 0 ≤ b - a)
  let w := fun t => F.position t b - F.position t a
  have dist (t) (ht : t ∈ Icc s r) : |w t - W| ≤ γ * W := by
    have c := keep.2.2.1 t ht
    rw [len] at c
    exact c.trans data.distortion
  obtain ⟨f,X,Y,Z,pad,wide,big,step,norm,mass,box,room⟩ := launch_weight
    data.size data.taper data.narrow data.tolerance data.width data.slow dist
  let B := Restart.swept F (windowDensity P.pinwheelCompletion ∘ d.physical) a b s r
  let Q : Tube P.pinwheelCompletion δ := ⟨d,s,F,a,b,s,r,f,X,Y,Z,0,ξ * B,id⟩
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b (by linarith)
  have nd := (show 0 ≤ D by linarith [data.price])
  have basic : Q.Basic := by
    refine ⟨ab,time,⟨le_rfl,by change s ≤ r; linarith⟩,pad,wide,fun t ht => (room t ht).1,
      ?_,mul_nonneg data.floor nb,fun _ _ => le_rfl⟩
    intro t _
    simp [Q]
  have zero : anchorTilt P.pinwheelCompletion δ d a b s = 0 := by
    exact setIntegral_eq_zero_of_forall_eq_zero fun x _ => by
      rw [(empty_entry P hl hp hs d start x).1,norm_zero]
  have tilt (C : ℝ) : Q.tilt C = C * B := by
    change 2 * anchorTilt P.pinwheelCompletion δ d a b s + C * B = _
    rw [zero,mul_zero,zero_add]
  have charge (C : ℝ) (c : C ≤ D) : Q.tilt C ≤ D * Q.budget := by
    rw [tilt]
    exact mul_le_mul_of_nonneg_right c nb
  refine ⟨Q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by rw [len]; exact mass,
    basic,norm_one,rfl,nb,data.cap,keep.2.1.trans data.relative,big,step,
    norm.trans data.weight,?_,?_,?_,charge K data.seed,charge J data.localBound,
    charge A data.phase,?_,?_⟩
  · change b - a ≤ D * X
    rw [len]
    exact box.trans (mul_le_mul_of_nonneg_right data.price (by linarith))
  · change X * |(0 : ℝ)| ≤ D * B
    rw [abs_zero,mul_zero]
    positivity
  · exact le_mul_of_one_le_left nb (by linarith [data.price])
  · rw [tilt,show rowError (K * B) ρ = rowError K ρ * B by unfold rowError; ring]
    exact mul_le_mul_of_nonneg_right data.run nb
  have phase : Q.phaseCost Q.anchor 1 = 0 := by
    change (∫ x in Icc (F.position s a) (F.position s b),
      sectionError (phaseSection P.pinwheelCompletion d s) 1 0 x) = 0
    rw [F.initial,F.initial]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      simp [sectionError,sectionPhase,keep.1 x hx,gridPhase_zero]
  rw [phase]
  exact mul_nonneg (mul_nonneg data.tolerance.le (by change 0 ≤ X; linarith)) nb

end SquarePacking.WastedSpace.SharpWaste.Spans
