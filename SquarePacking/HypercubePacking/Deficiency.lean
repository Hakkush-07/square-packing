module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.Data.Nat.Find

/-! # Optimal counts, minimum wasted volume, and strict compression -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SquarePacking.HypercubePacking

/-- The possible side lengths for packing `n` unit hypercubes. -/
def feasibleSides (d n : ℕ) : Set ℝ := {x | 0 ≤ x ∧ Nonempty (Packing d (Fin n) x)}

def minimumSide (d n : ℕ) : ℝ := sInf (feasibleSides d n)

/-- Maximum number of tiles that fit at the *specified* side. -/
def packingNumber (d : ℕ) (x : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => Nonempty (Packing d (Fin n) x)) ⌊x ^ d⌋₊

def minimumWaste (d : ℕ) (x : ℝ) : ℝ := x ^ d - packingNumber d x

/-- Maximum number of tiles that fit at some side strictly below `k`. -/
def strictPackingNumber (d k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => minimumSide d n < k) (k ^ d)

/-- Number of deletions needed before strict compression becomes possible. -/
def packingDeficiency (d k : ℕ) : ℕ := k ^ d - strictPackingNumber d k

/-- Last number of deletions for which the minimum side still equals `k`. -/
def cStar (d k : ℕ) : ℕ := packingDeficiency d k - 1

theorem packingNumber_attained (d : ℕ) (x : ℝ) :
    Nonempty (Packing d (Fin (packingNumber d x)) x) := by
  classical
  apply Nat.findGreatest_spec (P := fun n => Nonempty (Packing d (Fin n) x)) (Nat.zero_le _)
  exact ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩

theorem Packing.card_le_packingNumber {d : ℕ} {ι : Type*} [Fintype ι] {x : ℝ}
    (P : Packing d ι x) (hx : 0 ≤ x) : Fintype.card ι ≤ packingNumber d x := by
  classical
  exact Nat.le_findGreatest (Nat.le_floor (P.card_le_volume hx))
    ⟨P.ofEmbedding (Fintype.equivFin ι).symm.toEmbedding⟩

theorem minimumWaste_nonneg {d : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ minimumWaste d x := by
  obtain ⟨P⟩ := packingNumber_attained d x
  simpa [minimumWaste, sub_nonneg] using P.card_le_volume hx

theorem integer_mem_feasibleSides {d n k : ℕ} (h : n ≤ k ^ d) : (k : ℝ) ∈ feasibleSides d n := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ (Fin d → Fin k)) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using h)
  exact ⟨Nat.cast_nonneg _, ⟨(integerGrid d k).ofEmbedding e⟩⟩

theorem strictPackingNumber_le_pow (d k : ℕ) : strictPackingNumber d k ≤ k ^ d :=
  Nat.findGreatest_le _

variable {d : ℕ} [NeZero d]

private theorem feasibleSides_nonempty (d : ℕ) [NeZero d] (n : ℕ) : (feasibleSides d n).Nonempty :=
  ⟨n, integer_mem_feasibleSides (Nat.le_pow (NeZero.pos d))⟩

private theorem feasibleSides_bddBelow (d n : ℕ) : BddBelow (feasibleSides d n) :=
  ⟨0, fun _ hx => hx.1⟩

theorem minimumSide_lt_iff {n : ℕ} {x : ℝ} :
    minimumSide d n < x ↔ ∃ y ∈ feasibleSides d n, y < x :=
  csInf_lt_iff (feasibleSides_bddBelow d n) (feasibleSides_nonempty d n)

theorem minimumSide_mono : Monotone (minimumSide d) := by
  intro n m h
  apply le_csInf (feasibleSides_nonempty d m)
  rintro x ⟨hx, ⟨P⟩⟩
  exact csInf_le (feasibleSides_bddBelow d n) ⟨hx, ⟨P.ofEmbedding (Fin.castLEEmb h)⟩⟩

@[simp] theorem minimumSide_pow (k : ℕ) : minimumSide d (k ^ d) = k := by
  refine le_antisymm (csInf_le (feasibleSides_bddBelow ..) (integer_mem_feasibleSides le_rfl)) ?_
  apply le_csInf (feasibleSides_nonempty ..)
  rintro x ⟨hx, ⟨P⟩⟩
  by_contra! h
  have hv := P.card_le_volume hx
  simp only [Fintype.card_fin, Nat.cast_pow] at hv
  exact (pow_lt_pow_left₀ h hx (NeZero.ne d)).not_ge hv

@[simp] theorem minimumSide_zero : minimumSide d 0 = 0 := by
  simpa [zero_pow (NeZero.ne d)] using (minimumSide_pow (d := d) 0)

theorem minimumSide_strictPackingNumber {k : ℕ} (hk : 0 < k) :
    minimumSide d (strictPackingNumber d k) < k :=
  Nat.findGreatest_spec (P := fun n => minimumSide d n < k) (Nat.zero_le _) (by simpa using hk)

theorem minimumSide_eq_integer_iff {n k : ℕ} (hk : 0 < k) (hn : n ≤ k ^ d) :
    minimumSide d n = k ↔ strictPackingNumber d k < n := by
  have hle := (minimumSide_mono hn).trans_eq (minimumSide_pow k)
  constructor
  · intro he
    by_contra! h
    exact ((minimumSide_mono h).trans_lt (minimumSide_strictPackingNumber hk)).ne he
  · intro h
    apply le_antisymm hle
    by_contra! hlt
    exact h.not_ge (Nat.le_findGreatest (P := fun n => minimumSide d n < k) hn hlt)

theorem packingDeficiency_eq_cStar_add_one {k : ℕ} (hk : 0 < k) :
    packingDeficiency d k = cStar d k + 1 := by
  have h := (minimumSide_eq_integer_iff hk le_rfl).mp (minimumSide_pow (d := d) k)
  unfold cStar packingDeficiency
  omega

theorem le_cStar_iff {k c : ℕ} (hk : 0 < k) (hc : c ≤ k ^ d) :
    c ≤ cStar d k ↔ minimumSide d (k ^ d - c) = k := by
  rw [minimumSide_eq_integer_iff hk (Nat.sub_le ..)]
  have h := packingDeficiency_eq_cStar_add_one (d := d) hk
  unfold packingDeficiency at h
  omega

theorem packingNumber_le_strict {k : ℕ} {x : ℝ} (hx : 0 ≤ x) (hk : x < k) :
    packingNumber d x ≤ strictPackingNumber d k := by
  obtain ⟨P⟩ := packingNumber_attained d x
  have hv := (P.card_le_volume hx).trans (pow_le_pow_left₀ hx hk.le d)
  simp only [Fintype.card_fin] at hv
  apply Nat.le_findGreatest (P := fun n => minimumSide d n < k) (by exact_mod_cast hv)
  exact minimumSide_lt_iff.mpr ⟨x, ⟨hx, ⟨P⟩⟩, hk⟩

theorem packingNumber_left_plateau {k : ℕ} (hk : 0 < k) :
    ∀ᶠ x : ℝ in 𝓝[<] (k : ℝ), packingNumber d x = strictPackingNumber d k := by
  obtain ⟨s, ⟨hs, ⟨P⟩⟩, hsk⟩ := minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (d := d) hk)
  filter_upwards [Ioo_mem_nhdsLT hsk] with x hx
  have hfit : Packing d (Fin (strictPackingNumber d k)) x :=
    { P with contained := fun i => (P.contained i).trans (Icc_subset_Icc le_rfl fun _ => hx.1.le) }
  have hx₀ := hs.trans hx.1.le
  apply le_antisymm (packingNumber_le_strict hx₀ hx.2)
  simpa using hfit.card_le_packingNumber hx₀

/-- At an integer the left limit of the optimal waste is the first deletion count
that permits compression. -/
theorem tendsto_minimumWaste_left_cStar {k : ℕ} (hk : 0 < k) :
    Tendsto (minimumWaste d) (𝓝[<] (k : ℝ)) (𝓝 ((cStar d k : ℝ) + 1)) := by
  have he : (k : ℝ) ^ d - strictPackingNumber d k = (cStar d k : ℝ) + 1 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (packingDeficiency_eq_cStar_add_one (d := d) hk)
    simpa only [packingDeficiency, Nat.cast_sub (strictPackingNumber_le_pow d k), Nat.cast_pow,
      Nat.cast_add, Nat.cast_one] using h
  rw [← he]
  have hc : Continuous (fun x : ℝ => x ^ d - (strictPackingNumber d k : ℝ)) := by fun_prop
  apply (hc.continuousWithinAt (s := Iio (k : ℝ)) (x := (k : ℝ))).tendsto.congr'
  filter_upwards [packingNumber_left_plateau (d := d) hk] with x hx
  simp [minimumWaste, hx]

end SquarePacking.HypercubePacking
