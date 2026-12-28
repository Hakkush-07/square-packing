module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Section
public import SquarePacking.WastedSpace.SharpWaste.SelectedSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Launch a restarted tube at an eligible anchor

Normalize the section weight by the actual width at the anchor.
Rebasing the flow changes neither the two trajectories nor the
swept charge of the original piece.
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
variable {N H l t a b σ : ℝ}

structure ShortPrice (K J A ρ D H N : ℝ) : Prop where
  cost : N ≤ D
  tilt : ∀ c ∈ ({K,J,A} : Set ℝ), 0 ≤ c ∧ 2 * H + c * N ≤ D
  run : rowError (2 * H + K * N) ρ ≤ D

structure ShortTube (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (a b l r t σ K J A ρ ξ D h γ β k e : ℝ) (Q : Tube P.pinwheelCompletion δ) : Prop where
  axis : Q.d = d
  start : Q.l = l
  stop : Q.r = r
  anchor : Q.anchor = t
  left : Q.a = F.position t a
  right : Q.b = F.position t b
  walls : ∀ u, Q.F.position u Q.a = F.position u a ∧ Q.F.position u Q.b = F.position u b
  slope : Q.slope = σ
  transform : Q.transform = compareAt (2 * k * e) σ (Q.floor / Q.M)
  mass : (1 - 5 * γ) * (Q.b - Q.a) ≤ Q.M
  widths : ∀ u ∈ Icc l r, Q.width u ≤ (1 + γ) * (Q.b - Q.a)
  scaled : ∃ q, Q.Scaled q K J A ρ ξ D h β

theorem short_tube
    (data : Launch K J A ρ ξ D h γ β W δ) (price : ShortPrice K J A ρ D H N)
    (nb : 0 ≤ β) (time : l + 2 ≤ r) (ht : t ∈ Icc l r)
    (ab : a ≤ b) (len : F.position t b - F.position t a = W)
    (dist : ∀ u ∈ Icc l r, |F.position u b - F.position u a - W| ≤ γ * W)
    (budget : Restart.swept F (windowDensity P.pinwheelCompletion ∘ d.physical) a b l r ≤ N * β)
    (tilt : anchorTilt P.pinwheelCompletion δ d (F.position t a) (F.position t b) t ≤ H * β)
    (speed : (1 + γ) * W * |σ| ≤ 1 / 8) (slope : W * |σ| ≤ D * β)
    {q : ℂ} (unit : ‖q‖ = 1)
    (fit : (∫ x in Icc (F.position t a) (F.position t b),
      sectionError (phaseSection P.pinwheelCompletion d t) q σ x) ≤ h * W * β / 2)
    (k e : ℝ) : ∃ Q, ShortTube F a b l r t σ K J A ρ ξ D h γ β k e Q := by
  obtain ⟨f,X,Y,Z,pad,wide,big,step,norm,mass,box,room⟩ := launch_weight
    data.size data.taper data.narrow data.tolerance data.width data.slow dist
  let Q : Tube P.pinwheelCompletion δ := ⟨d,t,rebase F t,F.position t a,F.position t b,
    l,r,f,X,Y,Z,σ,ξ * β,compareAt (2 * k * e) σ (ξ * β / Y)⟩
  have walls (u) : Q.F.position u Q.a = F.position u a ∧ Q.F.position u Q.b = F.position u b :=
    ⟨rebase_position F t u a,rebase_position F t u b⟩
  have w (u) : Q.width u = F.position u b - F.position u a := by
    rw [Tube.width,(walls u).1,(walls u).2]
  have widths (u) (hu : u ∈ Icc l r) : Q.width u ≤ (1 + γ) * W :=
    (w u).trans_le (room u hu).2
  have basic : Q.Basic := by
    refine ⟨(F.strictMono_position t).monotone ab,time,ht,pad,wide,?_,?_,
      mul_nonneg data.floor nb,compareAt_contract _ _ _⟩
    · exact fun u hu => (room u hu).1.trans_eq (w u).symm
    exact fun u hu =>
      (mul_le_mul_of_nonneg_right (widths u hu) (abs_nonneg σ)).trans speed
  have cost : Q.budget ≤ N * β := by
    unfold Tube.budget
    dsimp only [Q]
    rwa [rebase_swept]
  have c (C : ℝ) (mem : C ∈ ({K,J,A} : Set ℝ)) :
      Q.tilt C ≤ (2 * H + C * N) * β := by
    obtain ⟨pos,_⟩ := price.tilt C mem
    change 2 * anchorTilt P.pinwheelCompletion δ d (F.position t a) (F.position t b) t +
      C * Q.budget ≤ _
    linarith only [tilt,mul_le_mul_of_nonneg_left cost pos]
  have charge (C : ℝ) (mem : C ∈ ({K,J,A} : Set ℝ)) : Q.tilt C ≤ D * β :=
    (c C mem).trans (mul_le_mul_of_nonneg_right (price.tilt C mem).2 nb)
  have width : Q.b - Q.a = W := len
  refine ⟨Q,rfl,rfl,rfl,rfl,rfl,rfl,walls,rfl,rfl,by rw [width]; exact mass,
    by rw [width]; exact widths,q,basic,unit,rfl,nb,data.cap,data.relative,big,
    step,norm.trans data.weight,?_,?_,cost.trans (mul_le_mul_of_nonneg_right price.cost nb),
    charge K (by simp),charge J (by simp),charge A (by simp),?_,?_⟩
  · rw [width]
    exact box.trans (mul_le_mul_of_nonneg_right data.price (by change 0 ≤ X; linarith))
  · have le := (room t ht).1.trans_eq len
    exact (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans slope
  · have u := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (c K (by simp))
      (by norm_num : (0 : ℝ) ≤ 52)) (sq_nonneg ρ)
    apply u.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right price.run nb)
    exact le_of_eq (by unfold rowError; ring)
  have bound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left box data.tolerance.le) nb
  change (∫ x in Icc (Q.F.position t Q.a) (Q.F.position t Q.b),
    sectionError (phaseSection P.pinwheelCompletion d t) q σ x) ≤ h * X * β
  rw [(walls t).1,(walls t).2]
  linarith only [fit,bound]

end SquarePacking.WastedSpace.SharpWaste.Spans
