module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PrincipalRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral error on each physical span
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q y l u B H τ : ℝ} {j : Bool}

private theorem bit_distance {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

private theorem bound_truncate (p b t : ℝ) : truncate p b t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

/-- Total error of the actual high bit, long field and restarted field
against the same indicator on one physical span. -/
def runError (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q y z : ℝ) (right : Bool) (I : Set ℝ) :=
  let b := q * (1 / x ^ 6)
  ∫⁻ t in (if right then Icc y L else Icc 0 y),
    let a := move (f j).flow y t z
    let g := I.indicator (fun _ => (1 : ℝ)) t
    ENNReal.ofReal (|high P (axis j) p (a,t) - g| +
      |truncate p b (longReading f R j (1 / x ^ 7) (a,t)) - g| +
      |truncate p b (rowSignal f R (!j) a t) - g|)

/-- Integral form of (5), including the long field in the same estimate. -/
theorem RunBand.error (band : RunBand f R j p q y l u B H τ)
    (hy : y ∈ Icc 0 L) (pb : 0 < B) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (18 * H) ∧
      ∀ z ∈ Icc l u, z ∉ V → ∀ right : Bool, ∃ I : Set ℝ, OrdConnected I ∧ I.Nonempty ∧
        I ⊆ (if right then Icc (y + B) L else Icc 0 (y - B)) ∧
        runError f R j p q y z right I ≤ ENNReal.ofReal (3 * τ) := by
  obtain ⟨T,_,V,mv,cv,get⟩ := band
  refine ⟨V,mv,cv,?_⟩
  intro z hz out right
  obtain ⟨inside,_,_,W,mw,cw,ok,I,J,ci,cj,ni,nj,si,sj,agree⟩ := get z hz out
  let A := if right then J else I
  let U := if right then Icc y L else Icc 0 y
  refine ⟨A,by cases right <;> assumption,by cases right <;> assumption,
    by cases right <;> assumption,?_⟩
  have m : MeasurableSet U := by unfold U; split <;> exact measurableSet_Icc
  have h : (∫⁻ t, W.indicator (fun _ => ENNReal.ofReal 3) t) ≤ ENNReal.ofReal (3 * τ) := by
    rw [lintegral_indicator mw,setLIntegral_const,ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right cw _
  apply le_trans _ (le_trans (setLIntegral_le_lintegral U _) h)
  apply setLIntegral_mono' m
  intro t ht
  let a := move (f j).flow y t z
  let b := q * (1 / x ^ 6)
  let g := A.indicator (fun _ => (1 : ℝ)) t
  by_cases bad : t ∈ W
  · rw [indicator_of_mem bad]
    have hg : g ∈ Icc (0 : ℝ) 1 := by
      unfold g
      by_cases mem : t ∈ A <;> simp [mem]
    have hi : high P (axis j) p (a,t) ∈ Icc (0 : ℝ) 1 := by
      unfold high highBit; split <;> simp
    apply ENNReal.ofReal_le_ofReal
    exact (add_le_add (add_le_add (bit_distance hi hg)
      (bit_distance (bound_truncate ..) hg)) (bit_distance (bound_truncate ..) hg)).trans
      (by norm_num)
  have ht' : t ∈ Icc 0 L := by
    cases right
    · exact ⟨ht.1,ht.2.trans hy.2⟩
    exact ⟨hy.1.trans ht.1,ht.2⟩
  have eq : high P (axis j) p (a,t) = g := by
    apply (agree t ht' bad).trans
    cases right
    · have no : t ∉ J := fun h => by linarith [ht.2,(sj h).1]
      change _ = I.indicator (fun _ => (1 : ℝ)) t
      by_cases m : t ∈ I
      · rw [indicator_of_mem (mem_union_left J m),indicator_of_mem m]
      rw [indicator_of_notMem (show t ∉ I ∪ J from not_or.mpr ⟨m,no⟩),indicator_of_notMem m]
    have no : t ∉ I := fun h => by linarith [ht.1,(si h).2]
    change _ = J.indicator (fun _ => (1 : ℝ)) t
    by_cases m : t ∈ J
    · rw [indicator_of_mem (mem_union_right I m),indicator_of_mem m]
    rw [indicator_of_notMem (show t ∉ I ∪ J from not_or.mpr ⟨no,m⟩),indicator_of_notMem m]
  have on := (ok t ht' bad ⟨inside t ht',ht'⟩).1.1
  have long : truncate p b (longReading f R j (1 / x ^ 7) (a,t)) = g := on.1.trans eq
  have rest : truncate p b (rowSignal f R (!j) a t) = g := on.2.1.trans eq
  change ENNReal.ofReal (|high P (axis j) p (a,t) - g| +
    |truncate p b (longReading f R j (1 / x ^ 7) (a,t)) - g| +
    |truncate p b (rowSignal f R (!j) a t) - g|) ≤ _
  rw [eq,long,rest]
  simp

end SquarePacking.WastedSpace.SharpWaste.Gap
