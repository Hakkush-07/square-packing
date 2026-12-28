module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section mass of the restarted pieces

At every interior height the active short strips avoid the
closed long strips by parallel disjointness. At the ends the
comparison vanishes. The remaining width is at most the uncovered
length plus the two transverse margins.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {α τ : Type} {n : ℕ} {L s r δ K k e W m ε B Z : ℝ}
    {P : Packing (Fin n) L L} {Q : τ → Tube P.pinwheelCompletion δ}
    {T : α → Tube P.pinwheelCompletion δ} {U : α → Work} {long : α → Bool}
    {S : Finset α} {d : TransportDirection}

theorem missed_width (nz : 0 ≤ Z) (nb : 0 ≤ B)
    (cover : Covers Q s r L Z) {t : ℝ} (ht : t ∈ Icc s r) :
    ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (Z + 2 * B) ∧
      ∀ x ∈ Icc (-B) (L + B), (∀ i, x ∉ closedStrip (Q i) t) → x ∈ Y := by
  obtain ⟨Y,bd,good⟩ := cover t ht
  refine ⟨Y ∪ (Icc (-B) 0 ∪ Icc L (L + B)),?_,?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add bd (measure_union_le ..)).trans
    rw [Real.volume_Icc,Real.volume_Icc,zero_sub,neg_neg,add_sub_cancel_left,
      ← ENNReal.ofReal_add nb nb,← ENNReal.ofReal_add nz (by positivity),two_mul]
  intro x hx no
  by_cases inside : x ∈ Icc 0 L
  · left
    by_contra out
    obtain ⟨i,hi⟩ := good x inside out
    exact no i hi
  right
  rcases le_total x 0 with h | h
  · exact .inl ⟨hx.1,h⟩
  exact .inr ⟨le_of_not_ge fun u => inside ⟨h,u⟩,hx.2⟩

theorem Pieces.avoids (p : Pieces S T U d K)
    {i j : α} (hi : i ∈ S) (ne : i ≠ j) (axis : (T j).d = d)
    (wide : (T j).a < (T j).b) {t : ℝ} (live : trace (T i) (U i) t ≠ 0)
    (ht : t ∈ Ioo (T j).l (T j).r) : Disjoint (strip (T i) t) (closedStrip (T j) t) := by
  have ti := (p.data i hi).time (show t ∈ Icc (U i).first (U i).last from by
    by_contra no
    exact live (indicator_of_notMem no _))
  have dis : Disjoint (strip (T i) t) (strip (T j) t) := by
    apply disjoint_left.mpr
    intro x a b
    exact ne (p.parallel i j ((p.axis i hi).trans axis.symm) (x,t)
      ⟨ti.1,ti.2,a.1,a.2⟩ ⟨ht.1,ht.2,b.1,b.2⟩)
  have bound := dis.closure_right isOpen_Ioo
  rw [strip,strip,closure_Ioo ((T j).F.strictMono_position t wide).ne] at bound
  exact bound

theorem covered_section [Fintype α]
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (nk : 0 ≤ k) (pe : 0 < e) (pad : 1 ≤ B) (nz : 0 ≤ Z)
    (sel : Selection T U long L m ε W k e)
    (p : Pieces (shortSet T long d) T U d (2 * k * e))
    (outer : ∀ i ∈ shortSet T long d, -B ≤ (T i).a ∧ (T i).b ≤ L + B)
    (start : s ≤ -2) (stop : L + 2 ≤ r)
    (cover : Covers Q s r L Z)
    (placed : ∀ j, ∃ i, long i = true ∧ T i = Q j)
    (grid : ∀ j, (Q j).d = d ∧ (Q j).a < (Q j).b ∧ (Q j).l = s ∧ (Q j).r = r) :
    SectionBound (shortSet T long d) T U ((Z + 2 * B) * (2 * k * e)) := by
  have nb : 0 ≤ B := by linarith
  apply p.section_bound (by positivity) (by positivity)
  intro t
  by_cases out : t ≤ -2 ∨ L + 2 ≤ t
  · refine ⟨∅,by simp,?_⟩
    intro i hi live
    exfalso
    apply live
    have eq := Tube.exterior_comparison (Q := T i) (R := U i) hl hp hs
      (by positivity) (sel.short i (mem_short.mp hi).2) out
    by_cases a : t ∈ Icc (U i).first (U i).last
    · exact (indicator_of_mem a _).trans eq
    exact indicator_of_notMem a _
  push Not at out
  have a := start.trans_lt out.1
  have b := out.2.trans_le stop
  obtain ⟨Y,bd,miss⟩ := missed_width nz nb cover ⟨a.le,b.le⟩
  refine ⟨Y,bd,?_⟩
  intro i hi live x hx
  apply miss x (strip_padded hl hp hs pad (outer i hi).1 (outer i hi).2 t hx)
  intro j
  obtain ⟨l,ll,eq⟩ := placed j
  have h := grid j
  rw [← eq] at h ⊢
  have ne : i ≠ l := by
    intro same
    rw [← same,(mem_short.mp hi).2] at ll
    contradiction
  have dis := p.avoids hi ne h.1 h.2.1 live (by rw [h.2.2.1,h.2.2.2]; exact ⟨a,b⟩)
  exact disjoint_left.mp dis hx

theorem covered_section_scale {x C : ℝ} (px : 1 ≤ x) (nk : 0 ≤ k)
    (pad : B ≤ 5 * x ^ 2) :
    ((C * x ^ 23 + 2 * B) * (2 * k * (1 / x ^ 6))) / x ^ 18 ≤
      2 * k * (C + 10) / x := by
  have pos : 0 < x := zero_lt_one.trans_le px
  have up := pad.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ px (by decide : 2 ≤ 23)) (by norm_num : (0 : ℝ) ≤ 5))
  calc
    _ ≤ ((C * x ^ 23 + 2 * (5 * x ^ 23)) * (2 * k * (1 / x ^ 6))) / x ^ 18 := by gcongr
    _ = _ := by field_simp; ring
end SquarePacking.WastedSpace.SharpWaste.Spans
