module

public import SquarePacking.WastedSpace.Slicing.Sites

/-! # Assembling the pair estimates for a finite packing -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.Slicing

open MeasureTheory Set Real
open scoped ENNReal

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

def key : Idx n ≃ Fin (Fintype.card (Idx n)) := Fintype.equivFin _

abbrev Edge := {e : Idx n × Idx n // key e.1 < key e.2 ∧
    interaction L (body P e.1) (body P e.2)}

noncomputable instance : Fintype (Edge P) := by
  classical
  unfold Edge
  infer_instance

variable {P}

def weight (e : Edge P) := jump (body P e.val.1) (body P e.val.2)

private theorem unordered (e f : Edge P) (ne : e ≠ f) :
    ¬ ((e.val.1 = f.val.1 ∧ e.val.2 = f.val.2) ∨
      (e.val.1 = f.val.2 ∧ e.val.2 = f.val.1)) := by
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact ne (Subtype.ext (Prod.ext a b))
  · have h := e.property.1
    rw [a,b] at h
    exact (not_lt_of_ge f.property.1.le) h

/-- Two intervals with endpoints from the same ordered samples can
overlap internally only if one of them contains a third sample. -/
private theorem neighbors {α : Type*} (x : α → ℝ) {i j k l : α} (ij : i ≠ j) (kl : k ≠ l)
    (diff : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)))
    (left : ∀ t, t = k ∨ t = l →
      x t ∈ Icc (min (x i) (x j)) (max (x i) (x j)) → t = i ∨ t = j)
    (right : ∀ t, t = i ∨ t = j →
      x t ∈ Icc (min (x k) (x l)) (max (x k) (x l)) → t = k ∨ t = l) :
    max (x i) (x j) ≤ min (x k) (x l) ∨ max (x k) (x l) ≤ min (x i) (x j) := by
  have a := left k (.inl rfl)
  have b := left l (.inr rfl)
  have c := right i (.inl rfl)
  have d := right j (.inr rfl)
  simp only [mem_Icc] at a b c d
  rcases le_total (x i) (x j) with u|u <;>
    rcases le_total (x k) (x l) with w|w <;>
      simp only [min_eq_left u,max_eq_right u,min_eq_right u,max_eq_left u,
        min_eq_left w,max_eq_right w,min_eq_right w,max_eq_left w] at a b c d ⊢ <;> grind

variable (h : Checks) (hl : 0 ≤ L) (T : Dir → Edge P → Witness)
  (ht : ∀ e, LocalBounds L (body P e.val.1) (body P e.val.2) (fun a => T a e))

private def trace (a : Dir) (e : Edge P) : Trace :=
  (T a e).trace L (body P e.val.1) (body P e.val.2) a

private theorem distinct_ends (e : Edge P) : e.val.1 ≠ e.val.2 :=
  fun he => e.property.1.ne (congrArg key he)

include h hl ht in
private theorem separate_intervals (a : Dir) (y : ℝ) (e f : Edge P) (ne : e ≠ f)
    (he : y ∈ (trace T a e).band) (hf : y ∈ (trace T a f).band) :
    (trace T a e).high ≤ (trace T a f).low ∨ (trace T a f).high ≤ (trace T a e).low := by
  let x i := stamp L a (body P i)
  have adj (e f : Edge P) (he : y ∈ (trace T a e).band) (hf : y ∈ (trace T a f).band)
      (t) (mem : t = f.val.1 ∨ t = f.val.2)
      (bet : x t ∈ Icc (min (x e.val.1) (x e.val.2)) (max (x e.val.1) (x e.val.2))) :
      t = e.val.1 ∨ t = e.val.2 := by
    by_contra! nt
    obtain ⟨u,w,_⟩ := (ht e).probe a y he.1 he.2
    have keep : kept a y (body P t) := by
      obtain ⟨v,z,_⟩ := (ht f).probe a y hf.1 hf.2
      rcases mem with rfl|rfl <;> assumption
    exact h.third hl (valid_body P _) (valid_body P _) (valid_body P _)
      (distinct P (distinct_ends e)) (distinct P nt.1.symm) (distinct P nt.2.symm)
      e.property.2 a y u w keep bet
  exact neighbors x (distinct_ends e) (distinct_ends f) (unordered e f ne)
    (adj e f he hf) (adj f e hf he)

include ht in
private theorem ordered {i j : Idx n} (lt : key i < key j) {a : Dir} {x w y : ℝ}
    (p : x ∈ slice (zones P) a y i) (q : w ∈ slice (zones P) a y j)
    (small : 16 * |x - w| < |signs P i - signs P j|) :
    ∃ e, min x w < (trace T a e).cut y ∧ (trace T a e).cut y ≤ max x w ∧
      |signs P i - signs P j| ≤
        peak (weight e) (trace T a e).z (trace T a e).r y + 16 * |x - w| := by
  let e : Edge P := ⟨(i,j),lt,a,x,w,y,p,q,small⟩
  exact ⟨e,(ht e).crossing a x w y p q small⟩

include ht h hl in
private theorem check_line (a : Dir) (y : ℝ) :
    LineChecks (slice (zones P) a y) (signs P) (trace T a) weight y where
  jump := by
    intro i j x w p q le
    by_cases d : |signs P i - signs P j| ≤ 16 * (w - x)
    · exact .inl d
    right
    rcases lt_trichotomy (key i) (key j) with lt|eq|gt
    · have abs := abs_of_nonpos (sub_nonpos.mpr le)
      have z := ordered T ht lt p q (by rw [abs,neg_sub]; exact not_le.mp d)
      simpa only [min_eq_left le,max_eq_right le,abs,neg_sub] using z
    · have := key.injective eq
      subst j
      simp only [sub_self,abs_zero] at d
      linarith
    · have abs := abs_of_nonneg (sub_nonneg.mpr le)
      have z := ordered T ht gt q p (by rw [abs,abs_sub_comm]; exact not_le.mp d)
      simpa only [min_eq_right le,max_eq_left le,abs,abs_sub_comm (signs P j)] using z
  read := by
    intro e he
    obtain ⟨_,_,p,q⟩ := (ht e).probe a y he.1 he.2
    simp only [trace, Witness.trace]
    refine ⟨le_trans (min_le_left ..) (le_max_left ..),?_⟩
    rcases le_total (stamp L a (body P e.val.1)) (stamp L a (body P e.val.2)) with le|le
    · rw [min_eq_left le,max_eq_right le]
      exact ⟨e.val.1,e.val.2,p,q,rfl⟩
    rw [min_eq_right le,max_eq_left le]
    exact ⟨e.val.2,e.val.1,q,p,abs_sub_comm ..⟩
  apart := separate_intervals h hl T ht a y
  outside := exterior P a y

include h hl in
theorem assemble (P : Packing (Fin n) L L) :
    ∃ T : Dir → Edge P → Trace, Sweep (zones P) (signs P) T weight := by
  choose U hu using fun e : Edge P =>
    h.pair hl (valid_body P _) (valid_body P _) (distinct P (distinct_ends e)) e.property.2
  refine ⟨trace (fun a e => U e a), zones_measurable P, ⟨L, ?_⟩, fun _ => abs_nonneg _,
    check_line h hl _ hu, ?_, fun e => (hu e).area⟩
  · rw [gaps]
    exact sdiff_subset
  · intro e
    simpa only [trace, Witness.trace, volume_real_Icc] using (hu e).width

end SquarePacking.WastedSpace.Slicing
