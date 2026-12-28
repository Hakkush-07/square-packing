module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Allocation
public import SquarePacking.WastedSpace.SharpWaste.PackingRestart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Schedule the whole board using the flow of the long grid

The two outer walls are fixed beyond the board. Take enough nominal
intervals to leave the three widths needed by the restart rule.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {n : ℕ} {L δ s r U N e : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}

structure BoardSchedule
    (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (r U : ℝ) (Y : Batch e N) (S : Finset Life) : Prop where
  fit : Compatible F Y.D U N e
  start : Y.s = s
  stop : Y.D.finish = r
  data : Ledger Y S
  reserve : Reserved Y
  cost : Y.cost ≤ (diskArea 200).toReal * P.waste
  cover : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc s r, ∃ z ∈ S,
    x ∈ Icc (F.position t z.piece.left) (F.position t z.piece.right) ∧
    t ∈ Icc z.piece.born z.stop

theorem board_schedule :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ U e N s r : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → 0 < U → 0 < e → 0 < N →
      C * N * e ≤ 1 / 4 → s ≤ r →
      ∀ {d : TransportDirection} (F : TransverseFlow
        (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
        ∃ (Y : Batch e N) (S : Finset Life), BoardSchedule F r U Y S := by
  obtain ⟨C,hc,flow⟩ := packing_flow
  refine ⟨C,hc,?_⟩
  intro n L P hl δ U e N s r hp hs hu he hn small st d F
  let tile := P.pinwheelCompletion
  let v := d.sectionVelocity (capVelocity tile δ)
  let w := windowDensity tile ∘ d.physical
  obtain ⟨cv,grad,_⟩ := flow tile (P.pinwheelCompletion_disjoint hl hl) hp hs d
  obtain ⟨iw,total⟩ := direction_density_mass P hl d
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have nw (x) : 0 ≤ w x := ENNReal.toReal_nonneg
  have gv (x) : |transverseDerivative v x| ≤ C * w x :=
    (grad x).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hc.le)
  have scale : C * (N * (e * U)) ≤ U / 4 := by
    linarith only [mul_le_mul_of_nonneg_right small hu.le]
  obtain ⟨m,hm⟩ := exists_nat_gt ((L + 2 + 3 * U) / U)
  have big := (div_lt_iff₀ hu).mp hm
  let b : ℝ := m * U - 1
  have pad : L + 1 ≤ b := by unfold b; linarith
  have ab : -1 < b := by linarith
  have left := fixed_wall hl hp hs F (.inl (le_refl (-1)))
  have right := fixed_wall hl hp hs F (.inr pad)
  have wide (t : ℝ) (_ : t ∈ Icc s r) : 3 * U ≤ F.position t b - F.position t (-1) := by
    rw [left,right]; unfold b; linarith
  let D := flowSystem F cv cw nw hc.le gv hu (mul_pos hn (mul_pos he hu)) scale r
  obtain ⟨ps,es,first,_,run,_⟩ := flow_partition v w F cv cw iw nw hc.le gv hu he hn scale st m
    (by unfold b; ring) wide
  have fit : Compatible F D U N e := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨time,active,keep⟩ := reserve_widths (e := e) (N := N)
    fit.wall_continuous first st run rfl
  let Y : Batch e N := ⟨D,s,-1,b,ps,es,first,st,run,rfl,time,active⟩
  obtain ⟨S,data⟩ := enumerate_lives ab first.1 first.2.1 run
  refine ⟨Y,S,fit,rfl,rfl,data,keep,(swept_total F cw iw nw ab.le st).trans_eq total,?_⟩
  intro x hx t ht
  have hit : x ∈ Icc (F.position t (-1)) (F.position t b) := by
    rw [left,right]; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨y,hy,eq⟩ := (F.sectionEquiv t).image_Icc (-1) b ▸
    (show x ∈ Icc (F.sectionEquiv t (-1)) (F.sectionEquiv t b) from hit)
  obtain ⟨z,hz,labels,tm⟩ := data.cover y hy t ht
  rw [← eq]
  exact ⟨z,hz,⟨(F.sectionEquiv t).monotone labels.1,(F.sectionEquiv t).monotone labels.2⟩,tm⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
