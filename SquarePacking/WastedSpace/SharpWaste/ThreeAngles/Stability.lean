module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stability of the six charges and the largest inclination

Both the test errors and the possible excess over the optimum
are controlled by a single parameter. Compactness avoids choosing
subsequential limits for the individual measures.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans FourAngles Filter Topology Real

def Close (r η d Bv Bh Th Tv Nv Nh : ℝ) :=
  let a := optimizer r
  |d - √(2 * a)| < η ∧ |Bv - 2 * a| < η ∧ |Bh - 2 * a| < η ∧
    |Th - 2 * a / 3| < η ∧ |Tv - 2 * a / 3| < η ∧
    |Nv - 2 * a / 3| < η ∧ |Nh - 2 * a / 3| < η

private abbrev Data := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private def admissible (r : ℝ) : Set (ℝ × Data) :=
  {z | let (ε,d,Bv,Bh,Th,Tv,Nv,Nh) := z
       Direction r ε d Bv Th Nv ∧ Direction r ε d Bh Tv Nh ∧
       Bv + Bh + Th + Tv + Nv + Nh ≤ 2 * coefficientAt r + 3 * ε}

private def target (r η : ℝ) : Set Data :=
  {z | let (d,Bv,Bh,Th,Tv,Nv,Nh) := z
       Close r η d Bv Bh Th Tv Nv Nh}

private theorem closed_admissible (r : ℝ) : IsClosed (admissible r) := by
  simp only [admissible,Direction,tolerance,price,distance,ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop

private theorem open_target (r η : ℝ) : IsOpen (target r η) := by
  simp only [target,Close,ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop

theorem stable {r l η : ℝ} (hr : r < 1) (pl : 0 < l) (pe : 0 < η) (h C : ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ d ∈ Icc l h, ∀ Bv ∈ Icc 0 C, ∀ Bh ∈ Icc 0 C,
      ∀ Th ∈ Icc 0 C, ∀ Tv ∈ Icc 0 C, ∀ Nv ∈ Icc 0 C, ∀ Nh ∈ Icc 0 C,
      Direction r ε d Bv Th Nv → Direction r ε d Bh Tv Nh →
      Bv + Bh + Th + Tv + Nv + Nh ≤ 2 * coefficientAt r + 3 * ε →
      Close r η d Bv Bh Th Tv Nv Nh := by
  have b : IsCompact (Icc l h ×ˢ Icc 0 C ×ˢ Icc 0 C ×ˢ Icc 0 C ×ˢ Icc 0 C ×ˢ
      Icc 0 C ×ˢ Icc 0 C) := by
    repeat' first | exact isCompact_Icc | apply IsCompact.prod
  have steps := b.eventually_forall_of_forall_eventually (x₀ := 0)
    (P := fun ε z => (ε,z) ∈ admissible r → z ∈ target r η) (by
      rintro ⟨d,Bv,Bh,Th,Tv,Nv,Nh⟩ ⟨hd,bv,bh,th,tv,nv,nh⟩
      by_cases good : ((0:ℝ),d,Bv,Bh,Th,Tv,Nv,Nh) ∈ admissible r
      · simp only [admissible,mem_ofPred_eq,Direction,tolerance,zero_mul,mul_zero,add_zero] at good
        obtain ⟨⟨u,v⟩,⟨w,y⟩,z⟩ := good
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := coefficients hr (pl.trans_le hd.1)
          bv.1 bh.1 th.1 tv.1 nv.1 nh.1 u w v y z
        let a := optimizer r
        have p := (open_target r η).mem_nhds (show
          (√(2*a),2*a,2*a,2*a/3,2*a/3,2*a/3,2*a/3) ∈ target r η by simp [a,target,Close,pe])
        filter_upwards [continuous_snd.continuousAt p] with q hq using fun _ => hq
      have a := (closed_admissible r).isOpen_compl.mem_nhds good
      filter_upwards [a] with q hq using fun h => False.elim (hq h))
  filter_upwards [steps] with ε step
  intro d hd Bv bv Bh bh Th th Tv tv Nv nv Nh nh col row cost
  exact step (d,Bv,Bh,Th,Tv,Nv,Nh) ⟨hd,bv,bh,th,tv,nv,nh⟩ ⟨col,row,cost⟩

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
