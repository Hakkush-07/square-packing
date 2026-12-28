module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Excursions
public import SquarePacking.WastedSpace.SharpWaste.Gap.Occupied
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two intervals after discarding a small set of times
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {L y B c τ : ℝ} {W : Set ℝ} {f g : ℝ → ℝ}

/-- Up to the times in W, the actual bit is the indicator of two
separated intervals, both nonempty. -/
def TwoIntervals (L y B : ℝ) (W : Set ℝ) (g : ℝ → ℝ) :=
  ∃ I J : Set ℝ, OrdConnected I ∧ OrdConnected J ∧ I.Nonempty ∧ J.Nonempty ∧
    I ⊆ Icc 0 (y - B) ∧ J ⊆ Icc (y + B) L ∧
    ∀ t ∈ Icc 0 L, t ∉ W → g t = (I ∪ J).indicator (fun _ => (1 : ℝ)) t

/-- A low time anywhere in the empty central buffer is enough to split
the cost. No interpolation value is needed at the precise cut. -/
theorem observed_intervals (nc : 0 ≤ c) (room : Icc (y - B) (y + B) ⊆ Icc 0 L)
    (cw : volume W ≤ ENNReal.ofReal τ)
    (nt : 0 ≤ τ) (st : τ < 2 * B) (fa : f (-5) = 0) (fb : f (L + 5) = 0)
    (fixed : ∀ t ∈ Icc 0 L, t ∉ W → (g t = 0 ∨ g t = 1) ∧ f t = c * g t ∧
      (g t = 1 → B < |t - y|))
    (visits : ∀ right, ∃ t ∈ spanInterval L y right, t ∈ Icc 0 L ∧ t ∉ W ∧ g t = 1) :
    ENNReal.ofReal (4 * c) ≤ eVariationOn f univ ∧
      (eVariationOn f univ < ENNReal.ofReal (6 * c) → TwoIntervals L y B W g) := by
  classical
  have pb : 0 < B := by linarith
  have gap : ∃ t ∈ Icc (y - B) (y + B), t ∉ W := by
    by_contra! all
    have le := (measure_mono (μ := volume) (show Icc (y - B) (y + B) ⊆ W from all)).trans cw
    rw [volume_Icc,ENNReal.ofReal_le_ofReal_iff nt] at le
    linarith
  obtain ⟨m,hm,out⟩ := gap
  obtain ⟨bit,read,empty⟩ := fixed m (room hm) out
  have zero : g m = 0 := bit.resolve_right fun h => not_lt.mpr
    (show |m - y| ≤ B by rw [abs_le]; constructor <;> linarith [hm.1,hm.2]) (empty h)
  rw [zero,mul_zero] at read
  let S := {t ∈ Icc 0 L | t ∉ W ∧ g t = 1}
  let A := S ∩ Iic y
  let C := S ∩ Ici y
  have hy := room (show y ∈ Icc (y - B) (y + B) from ⟨by linarith,by linarith⟩)
  have al : A ⊆ Icc 0 (y - B) := by
    rintro t ⟨⟨ht,ok,hi⟩,le⟩
    have h := (fixed t ht ok).2.2 hi
    rw [abs_of_nonpos (sub_nonpos.mpr le)] at h
    exact ⟨ht.1,by linarith⟩
  have cr : C ⊆ Icc (y + B) L := by
    rintro t ⟨⟨ht,ok,hi⟩,le⟩
    have h := (fixed t ht ok).2.2 hi
    rw [abs_of_nonneg (sub_nonneg.mpr le)] at h
    exact ⟨by linarith,ht.2⟩
  obtain ⟨a,ha,low⟩ := visits false
  obtain ⟨b,hb,high⟩ := visits true
  rw [spanInterval,uIcc_of_ge (remote_order hy).1] at ha
  rw [spanInterval,uIcc_of_le (remote_order hy).2] at hb
  have na : A.Nonempty := ⟨a,low,ha.2⟩
  have nb : C.Nonempty := ⟨b,high,hb.1⟩
  have full : ∀ t ∈ S, f t = c := by
    rintro t ⟨ht,o,h⟩
    rw [(fixed t ht o).2.1,h,mul_one]
  obtain ⟨price,solid⟩ := two_excursions nc fa read fb
    (al.trans (Icc_subset_Icc (by norm_num) hm.1))
    (cr.trans (Icc_subset_Icc hm.2 (by linarith))) na nb
    (fun t h => full t h.1) (fun t h => full t h.1)
  refine ⟨price,fun cheap => ⟨fill A,fill C,fill_connected _,fill_connected _,
    ⟨a,fill_mem (S := A) ⟨low,ha.2⟩⟩,⟨b,fill_mem (S := C) ⟨high,hb.1⟩⟩,
    fill_inside al,fill_inside cr,?_⟩⟩
  intro t ht o
  obtain ⟨alt,eq,_⟩ := fixed t ht o
  rcases alt with h|h
  · have miss : t ∉ fill A ∪ fill C := fun hit => solid cheap t hit (by rw [eq,h,mul_zero])
    rw [indicator_of_notMem miss,h]
  have mem : t ∈ fill A ∪ fill C := (le_total t y).imp
    (fun r => fill_mem ⟨⟨ht,o,h⟩,r⟩) (fun r => fill_mem ⟨⟨ht,o,h⟩,r⟩)
  rw [indicator_of_mem mem,h]

end SquarePacking.WastedSpace.SharpWaste.Gap
