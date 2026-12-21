module

public import SquarePacking.Finite.Goebel.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chords of the diagonal row in a perturbed Göbel packing -/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real Set

/-- A nominal diagonal of length `b` that has moved by at most 0.065 at each end. -/
structure Diagonal (p q p₀ q₀ : Point) (b : ℕ) : Prop where
  enough : 1 ≤ b
  dx : q₀.1 - p₀.1 = b * (√2 / 2)
  dy : q₀.2 - p₀.2 = b * (√2 / 2)
  left : Near p p₀ 0.065
  right : Near q q₀ 0.065

/-- A central square originally within the required margin of the nominal segment. -/
structure Central (s : UnitSquare) (p₀ q₀ : Point) : Prop where
  angle : |s.angle - π / 4| ≤ π / 90
  close : ∃ c₀ : Point, Near s.center c₀ 0.04 ∧
    ∃ t ∈ Icc (0 : ℝ) 1, Near c₀ (along p₀ q₀ t) 0.293

private theorem linear_bound {x y r L : ℝ} (h : x ^ 2 + y ^ 2 ≤ r ^ 2)
    (ok : (1 + 0.18 ^ 2) * r ^ 2 ≤ L ^ 2) (hl : 0 ≤ L) :
    |y| + 0.18 * |x| ≤ L := by
  apply (abs_le_of_sq_le_sq' _ hl).2
  linarith only [h, ok, sq_abs x, sq_abs y, sq_nonneg (|x| - 0.18 * |y|)]

variable {p q p₀ q₀ : Point} {b : ℕ} {s : UnitSquare}

theorem Diagonal.horizontal (D : Diagonal p q p₀ q₀ b) :
    0.7 ≤ (b : ℝ) * (√2 / 2) := by
  have h : (1 : ℝ) ≤ b := by exact_mod_cast D.enough
  have hr : (1.4 : ℝ) ≤ √2 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  nlinarith

private theorem Diagonal.slope (D : Diagonal p q p₀ q₀ b) (C : Central s p₀ q₀) :
    0 < (s.coord q).1 - (s.coord p).1 ∧
    |(s.coord q).2 - (s.coord p).2| ≤ 0.18 * ((s.coord q).1 - (s.coord p).1) := by
  have h₁ : Near (q - p) (q₀ - p) 0.065 := by
    simpa only [Near, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right] using D.right
  have h₂ : Near (q₀ - p) (q₀ - p₀) 0.065 := by
    simpa only [Near, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_left] using D.left.symm
  have h := h₁.trans h₂ (by norm_num) (by norm_num)
  unfold Near at h
  rw [← axes_sq s] at h
  have err :
      ((s.coord q).1 - (s.coord p).1 - b * cos (s.angle - π / 4)) ^ 2 +
      ((s.coord q).2 - (s.coord p).2 + b * sin (s.angle - π / 4)) ^ 2 ≤ 0.13 ^ 2 := by
    simp only [UnitSquare.coord, Prod.fst_sub, Prod.snd_sub, D.dx,
      D.dy, cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four] at *
    linarith only [h]
  have bound := linear_bound (L := 0.14) err (by norm_num) (by norm_num)
  have lim := tilt_bounds C.angle
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast D.enough
  have hb₀ := Nat.cast_nonneg (α := ℝ) b
  have hc := mul_le_mul_of_nonneg_left lim.2.1 hb₀
  have hs : |b * sin (s.angle - π / 4)| ≤ b * (0.035 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hb₀]
    exact mul_le_mul_of_nonneg_left lim.1 hb₀
  generalize (s.coord q).1 - (s.coord p).1 = d at *
  generalize (s.coord q).2 - (s.coord p).2 = e at *
  have aux := abs_sub_le e (-((b : ℝ) * sin (s.angle - π / 4))) 0
  rw [sub_zero, sub_zero, abs_neg, sub_neg_eq_add] at aux
  have hd := (abs_le.mp (le_refl |d - b * cos (s.angle - π / 4)|)).1
  constructor <;> linarith [abs_nonneg (e + b * sin (s.angle - π / 4))]

private theorem through {A B d e z : ℝ} (hd : 0 < d) (he : |e| ≤ 0.18 * d)
    (hc : (A + z * d) ^ 2 + (B + z * e) ^ 2 ≤ 0.398 ^ 2)
    (t : ℝ) (ht : |A + t * d| < 1 / 2) : |B + t * e| < 1 / 2 := by
  have bound := linear_bound (L := 0.409) hc (by norm_num) (by norm_num)
  have shift : |(t - z) * e| ≤ 0.18 * (|A + t * d| + |A + z * d|) := by
    calc
      _ = |t - z| * |e| := abs_mul _ _
      _ ≤ |t - z| * (0.18 * d) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = 0.18 * |(A + t * d) - (A + z * d)| := by
        rw [show (A + t * d) - (A + z * d) = (t - z) * d by ring,
          abs_mul, abs_of_pos hd]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
  rw [show B + t * e = B + z * e + (t - z) * e by ring]
  linarith only [abs_add_le (B + z * e) ((t - z) * e), bound, shift, ht]

private theorem along_coord (p q : Point) (s : UnitSquare) (t : ℝ) :
    s.coord (along p q t) =
    ((s.coord p).1 + t * ((s.coord q).1 - (s.coord p).1),
     (s.coord p).2 + t * ((s.coord q).2 - (s.coord p).2)) := by
  ext <;> simp only [UnitSquare.coord, along] <;> ring

private theorem Central.near_line (C : Central s p₀ q₀) (D : Diagonal p q p₀ q₀ b) :
    ∃ t ∈ Icc (0 : ℝ) 1,
    ((s.coord (along p q t)).1) ^ 2 + ((s.coord (along p q t)).2) ^ 2 ≤ 0.398 ^ 2 := by
  obtain ⟨m, hm, t, ht, h⟩ := C.close
  refine ⟨t, ht, ?_⟩
  have u := (D.left.along D.right ht).trans
    (h.symm.trans hm.symm (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  unfold Near at u
  rw [← axes_sq s] at u
  have hcent : s.coord s.center = (0, 0) := by simp [UnitSquare.coord]
  rw [hcent] at u
  norm_num at u ⊢
  exact u

/-- The opposite-side chord is wholly inside the segment. Its parameter length is
at least the reciprocal of the Euclidean length of the segment. -/
theorem Central.crossing (C : Central s p₀ q₀) (D : Diagonal p q p₀ q₀ b)
    (hp : p ∉ s.openTile) (hq : q ∉ s.openTile) :
    ∃ l r : ℝ, 1 / √((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ≤ r - l ∧
      Ioo l r ⊆ Icc 0 1 ∧ (∀ t ∈ Ioo l r, along p q t ∈ s.openTile) ∧
      (∀ t, along p q t ∈ s.openTile → t ∈ Ioo l r) ∧
      (r - l) * ((s.coord q).1 - (s.coord p).1) = 1 ∧
      (s.coord p).1 + l * ((s.coord q).1 - (s.coord p).1) = -1 / 2 := by
  obtain ⟨hd, he⟩ := D.slope C
  obtain ⟨z, hz, hc⟩ := C.near_line D
  rw [along_coord] at hc
  let A := (s.coord p).1
  let d := (s.coord q).1 - A
  let B := (s.coord p).2
  let e := (s.coord q).2 - B
  change (A + z * d) ^ 2 + (B + z * e) ^ 2 ≤ 0.398 ^ 2 at hc
  let l := (-1 / 2 - A) / d
  let r := (1 / 2 - A) / d
  have iff' (t : ℝ) : t ∈ Ioo l r ↔ |A + t * d| < 1 / 2 := by
    unfold l r
    rw [mem_Ioo, div_lt_iff₀ hd, lt_div_iff₀ hd, abs_lt]
    constructor
    · rintro ⟨h₁, h₂⟩
      constructor <;> linarith only [h₁, h₂]
    · rintro ⟨h₁, h₂⟩
      constructor <;> linarith only [h₁, h₂]
  have inside (t : ℝ) (ht : t ∈ Ioo l r) : along p q t ∈ s.openTile := by
    have hx := (iff' t).mp ht
    have hy := through hd he hc t hx
    unfold UnitSquare.openTile
    rw [mem_preimage, along_coord]
    exact ⟨abs_lt.mp hx, abs_lt.mp hy⟩
  have hz' := (iff' z).mpr (by
    have : |A + z * d| ≤ 0.398 := abs_le_of_sq_le_sq (by
      linarith only [hc, sq_nonneg (B + z * e)]) (by norm_num)
    linarith only [this])
  have hl : 0 ≤ l := by
    by_contra! h
    exact hp (by simpa [along] using inside 0 ⟨h, hz.1.trans_lt hz'.2⟩)
  have hr : r ≤ 1 := by
    by_contra! h
    exact hq (by simpa [along] using inside 1 ⟨hz'.1.trans_le hz.2, h⟩)
  have back (t : ℝ) (ht : along p q t ∈ s.openTile) : t ∈ Ioo l r := by
    rw [UnitSquare.openTile, mem_preimage, along_coord] at ht
    exact (iff' t).mpr (abs_lt.mpr ht.1)
  have hw : r - l = 1 / d := by unfold l r; rw [← sub_div]; ring
  refine ⟨l, r, ?_, fun _ ht => ⟨hl.trans ht.1.le, ht.2.le.trans hr⟩, inside,
    back, by rw [hw]; exact div_mul_cancel₀ _ hd.ne', by
    change A + ((-1 / 2 - A) / d) * d = _
    rw [div_mul_cancel₀ _ hd.ne']
    ring⟩
  have hlen : d ≤ √((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
    rw [← axes_sq s]
    exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  rw [hw]
  exact one_div_le_one_div_of_le hd hlen

theorem Central.chord (C : Central s p₀ q₀) (D : Diagonal p q p₀ q₀ b)
    (hp : p ∉ s.openTile) (hq : q ∉ s.openTile) :
    ∃ l r : ℝ, 1 / √((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ≤ r - l ∧
      Ioo l r ⊆ Icc 0 1 ∧ ∀ t ∈ Ioo l r, along p q t ∈ s.openTile := by
  obtain ⟨l,r,w,sub,mem,_⟩ := C.crossing D hp hq
  exact ⟨l,r,w,sub,mem⟩

/-- A disjoint row of `b` nearly diagonal squares forces a connecting segment
to have length at least `b`. No order of the squares along the segment is assumed. -/
theorem Diagonal.length_sq (D : Diagonal p q p₀ q₀ b) (t : Fin b → UnitSquare)
    (row : ∀ i, Central (t i) p₀ q₀)
    (apart : Pairwise fun i j => Disjoint (t i).openTile (t j).openTile)
    (hp : ∀ i, p ∉ (t i).openTile) (hq : ∀ i, q ∉ (t i).openTile) :
    (b : ℝ) ^ 2 ≤ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
  choose l r width sub inside using fun i => (row i).chord D (hp i) (hq i)
  have dis : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (apart h) (inside i _ hi) (inside j _ hj)
  have count := count_chords zero_le_one width sub dis
  have x : 0 < q.1 - p.1 := by
    linarith only [D.horizontal, D.dx,
      (abs_le.mp (D.left.coords (by norm_num)).1).2,
      (abs_le.mp (D.right.coords (by norm_num)).1).1]
  have pos : 0 < (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos x) (sq_nonneg _)
  rw [sub_zero, ← mul_div_assoc, mul_one, div_le_iff₀ (sqrt_pos.mpr pos), one_mul] at count
  simpa [sq_sqrt pos.le] using pow_le_pow_left₀ (Nat.cast_nonneg b) count 2

end SquarePacking.Goebel
