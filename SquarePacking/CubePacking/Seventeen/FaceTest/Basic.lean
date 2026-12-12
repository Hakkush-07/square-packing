module

public import SquarePacking.CubePacking.Seventeen.Transverse.Chord

/-! # A column test for two parallel lines -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

variable {R : Mat} {u v t : ℝ} {i j k : Axis}

/-- An expression independent of the order of the other two columns. -/
def slack (R : Mat) (i : Axis) :=
  let s := width R 2 - |R 2 i|
  (s - s ^ 2 + 1 - R 2 i ^ 2) / 2

theorem slack_eq (hr : IsFrame R) (hjk : j ≠ k) (hki : k ≠ i) (hij : i ≠ j) :
    slack R i = (|R 2 j| + |R 2 k|) / 2 - |R 2 j| * |R 2 k| := by
  have h := hr.row_sq 2
  rw [sum_three hjk hki hij] at h
  unfold slack width
  rw [sum_three hjk hki hij, add_sub_cancel_right]
  linarith only [sq_abs (R 2 j), sq_abs (R 2 k), h]

def Safe (R : Mat) (u v : ℝ) (i : Axis) : Prop :=
  |R 1 i * u - R 0 i * v| ≤ slack R i

theorem chord (hr : IsFrame R) (hc : Inside R u v 0) (hb : ∀ i, Safe R u v i)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : Inside R u v t ∨ Inside R u v (t - 1) := by
  by_contra! hn
  obtain ⟨j, hj⟩ : ∃ j, 1 / 2 < |slab R u v t j| := by simpa [Inside, slab] using hn.1
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 < |slab R u v (t - 1) k| := by simpa [Inside, slab] using hn.2
  have ne : j ≠ k := by
    rintro rfl
    apply distinct_of_between hj hk (slab_gap hr j (by ring_nf; norm_num)) (hc j)
      (sub_nonneg.mpr ht') ht (by linarith)
    unfold slab
    ring
  obtain ⟨l, hkl, hlj⟩ : ∃ l : Axis, k ≠ l ∧ l ≠ j := by
    revert ne
    fin_cases j <;> fin_cases k <;> decide
  have a := hb l
  rw [Safe, slack_eq hr ne hkl hlj] at a
  exact (two_misses_signed hr ne hkl hlj ht ht' hc hj hk).not_ge (by simpa using a)

structure Good (R : Mat) (i : Axis) : Prop where
  narrow : ∀ {u v : ℝ}, |u| ≤ 2 / 5 → |u| ≤ margin R 0 - 1 / 10 →
    |v| ≤ 1 / 10 → Safe R u v i
  both : ∀ {u v : ℝ}, |u| ≤ 2 / 5 → (|u| ≤ margin R 0 - 1 / 10 ∨ |u| ≤ 1 / 5) →
    v ∈ Set.Icc (0 : ℝ) (207 / 500) → ¬Safe R u (v - 207 / 500) i →
    ∀ j, Safe R u v j

theorem Good.change {T : Mat} (p : Axis → Axis) (sur : Function.Surjective p)
    (hm : margin T 0 = margin R 0)
    (he : ∀ u v j, Safe T u v j ↔ Safe R u v (p j)) (h : Good T i) : Good R (p i) := by
  constructor
  · intro u v hu hw hv
    exact (he u v i).mp (h.narrow hu (by rwa [hm]) hv)
  · intro u v hu hw hv hf j
    obtain ⟨l,rfl⟩ := sur j
    exact (he u v l).mp (h.both hu (by rwa [hm]) hv (fun t => hf ((he _ _ _).mp t)) _)

theorem Good.flip (h : Good (Transverse.flip R) i) : Good R i := by
  apply Good.change id Function.surjective_id _ _ h
  · simp [margin,width,Transverse.flip]
  · intro u v j
    simp [Safe, slack, width, Transverse.flip, neg_add_eq_sub, abs_sub_comm]

theorem Good.signed {a b c : ℝ} (hjk : j ≠ k) (hki : k ≠ i) (hij : i ≠ j)
    (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1)
    (h : Good (Patch.signed R j k i a b c) 2) : Good R i := by
  let p : Axis → Axis := ![j,k,i]
  have sur : Function.Surjective p := by
    intro t
    have all : ∀ i j k t : Axis, j ≠ k → k ≠ i → i ≠ j → t = j ∨ t = k ∨ t = i := by decide
    rcases all i j k t hjk hki hij with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  refine Good.change p sur ?_ ?_ h
  · rw [margin, signed_width _ hjk hki hij ha hb hc]
    rfl
  intro u v l
  simp only [Safe, slack, signed_width _ hjk hki hij ha hb hc]
  have eq {a : ℝ} (ha : |a| = 1) (t : ℝ) : (a*t)^2 = t^2 := by
    rw [mul_pow, ← sq_abs a, ha, one_pow, one_mul]
  fin_cases l <;> simp [Patch.signed,p,eq ha,eq hb,eq hc,mul_assoc,← mul_sub,
    abs_mul,ha,hb,hc]

/-- It suffices to work with an ordered, signed frame in which column two
is the one whose chord test failed. -/
theorem of_normal (h : ∀ {T : Mat}, IsFrame T → ∀ (r : Rotation) (e : Bool),
    0 < r.s → Rows T r e → Good T 2) (hr : IsFrame R) (l : Axis) : Good R l := by
  have ordered {T : Mat} (ht : IsFrame T) (ha : 0 ≤ T 2 0) (hb : 0 ≤ T 2 1)
      (hc : 0 ≤ T 2 2) (hx : 0 ≤ T 0 2) (hp : 0 < T 2 0 ^ 2 + T 2 1 ^ 2) :
      Good T 2 := by
    rcases le_total (T 2 1 * T 0 0) (T 2 0 * T 0 1) with he | he
    · obtain ⟨r,e,hs,a⟩ := normal ht ha hb hp hc hx (sub_nonneg.mpr he)
      exact h ht r e hs a
    have one : |(1 : ℝ)| = 1 := abs_one
    have fr := signed_frame ht (j := 1) (k := 0) (l := 2)
      (by decide) (by decide) (by decide) one one one
    obtain ⟨r,e,hs,a⟩ := normal fr (by simpa [signed]) (by simpa [signed])
      (by simpa [signed,add_comm] using hp) (by simpa [signed]) (by simpa [signed])
      (by simpa [signed] using sub_nonneg.mpr he)
    exact Good.signed (by decide) (by decide) (by decide) one one one (h fr r e hs a)
  have simple {T : Mat} (ht : IsFrame T) (ha : 0 ≤ T 2 0) (hb : 0 ≤ T 2 1)
      (hc : 0 ≤ T 2 2) : Good T 2 := by
    by_cases hp : 0 < T 2 0 ^ 2 + T 2 1 ^ 2
    · rcases le_total 0 (T 0 2) with he | he
      · exact ordered ht ha hb hc he hp
      have fr : IsFrame (Transverse.flip T) := by
        apply frame_of_rows
        intro i k
        have t := ht.rows i k
        by_cases hi : i = 2 <;> by_cases hk : k = 2
        · simpa [Transverse.flip, hi, hk] using t
        · simpa [Transverse.flip, hi, hk, Ne.symm hk, Finset.sum_neg_distrib] using t
        · simpa [Transverse.flip, hi, hk, Finset.sum_neg_distrib] using t
        · simpa [Transverse.flip, hi, hk] using t
      exact Good.flip (ordered fr ha hb hc (neg_nonneg.mpr he) hp)
    have a := ht.row_sq 2
    have b := ht.col_sq 2
    rw [Fin.sum_univ_three] at a b
    have safe (u v : ℝ) : Safe T u v 2 := by
      rw [Safe, slack_eq ht (j := 0) (k := 1) (by decide) (by decide) (by decide)]
      have x : T 0 2 = 0 := by nlinarith [sq_nonneg (T 1 2)]
      have y : T 1 2 = 0 := by nlinarith [sq_nonneg (T 0 2)]
      have z : T 2 0 = 0 := by nlinarith [sq_nonneg (T 2 1)]
      simpa [x,y,z] using (show (0:ℝ) ≤ |T 2 1| / 2 by positivity)
    exact ⟨fun _ _ _ => safe _ _, fun _ _ _ hn => (hn (safe _ _)).elim⟩
  obtain ⟨j,k,a,b,c⟩ : ∃ j k : Axis, j ≠ k ∧ k ≠ l ∧ l ≠ j := by fin_cases l <;> decide
  have signs (t : ℝ) : ∃ d : ℝ, |d| = 1 ∧ 0 ≤ d * t := by
    rcases le_total 0 t with he | he
    · exact ⟨1, abs_one, by simpa⟩
    · exact ⟨-1, by norm_num, by simpa⟩
  obtain ⟨u,hu,eu⟩ := signs (R 2 j)
  obtain ⟨v,hv,ev⟩ := signs (R 2 k)
  obtain ⟨w,hw,ew⟩ := signs (R 2 l)
  exact Good.signed a b c hu hv hw (simple (signed_frame hr a b c hu hv hw) eu ev ew)

theorem rotation_gap (r : Rotation) : 207 / 1000 ≤ r.gap := by
  have h₁ := r.uw.unit
  have h₂ := mul_nonneg r.uw.left r.uw.right
  have h₃ : 1 ≤ r.U + r.W := by nlinarith [r.uw.left,r.uw.right]
  have h₄ : r.U + r.W ≤ 1415 / 1000 := by nlinarith [sq_nonneg (r.U-r.W)]
  have h₅ := mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)
  rw [Rotation.gap]
  nlinarith only [h₁,h₅,h₄,h₃,mul_le_mul_of_nonneg_right r.cs.right_le h₂,
    sq_nonneg (r.U-r.W)]

end

end SquarePacking.CubePacking.Seventeen.FaceTest
