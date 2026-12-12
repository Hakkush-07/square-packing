module

public import SquarePacking.CubePacking.Seventeen.Patch.Oblique.Cut

/-! # A checker for two polynomial lower bounds on the unit cube

Each leaf exhibits a nonzero nonnegative linear combination of the two
coefficient tables whose entries are all nonnegative.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

abbrev Table := Fin 5 → Fin 9 → Fin 3 → ℤ

noncomputable def eval (p : Table) (x y z : ℝ) :=
  ∑ i, ∑ j, ∑ k, (p i j k : ℝ) * basis 5 i x * basis 9 j y * basis 3 k z

inductive Axis where
  | x | y | z

def cut (a : Axis) (r : Bool) (p : Table) : Table :=
  match a with
  | .x => fun i j k => cut4 r (fun l => p l j k) i
  | .y => fun i j k => cut8 r (fun l => p i l k) j
  | .z => fun i j k => cut2 r (fun l => p i j l) k

theorem cut_x (r : Bool) (p : Table) (x y z : ℝ) :
    eval (cut .x r p) x y z = 16 * eval p (half r x) y z := by
  unfold eval
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ∑ k,
    (p i j k : ℝ) * basis 5 i (half r x) * basis 9 j y * basis 3 k z)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k =>
    (p i j k : ℝ) * basis 5 i (half r x) * basis 9 j y * basis 3 k z), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [cut, univariate, Finset.sum_mul, Finset.mul_sum, mul_assoc] using
    congrArg (fun a => a * basis 9 j y * basis 3 k z) (cut4_eq r (fun l => p l j k) x)

theorem cut_y (r : Bool) (p : Table) (x y z : ℝ) :
    eval (cut .y r p) x y z = 256 * eval p x (half r y) z := by
  unfold eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j k =>
    (p i j k : ℝ) * basis 5 i x * basis 9 j (half r y) * basis 3 k z), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [cut, mul_right_comm _ (basis 5 i x) (basis 9 _ _), ← Finset.sum_mul]
  change univariate (cut8 r (fun l => p i l k)) y * _ * _ =
    _ * (univariate (fun l => p i l k) (half r y) * _ * _)
  rw [cut8_eq]
  ring

theorem cut_z (r : Bool) (p : Table) (x y z : ℝ) :
    eval (cut .z r p) x y z = 4 * eval p x y (half r z) := by
  unfold eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [cut, mul_right_comm _ (basis 9 j y) (basis 3 _ _),
    mul_right_comm _ (basis 5 i x) (basis 3 _ _), ← Finset.sum_mul]
  change univariate (cut2 r (p i j)) z * _ * _ =
    _ * (univariate (p i j) (half r z) * _ * _)
  rw [cut2_eq]
  ring

inductive Tree where
  | leaf (a b : ℕ)
  | split (axis : Axis) (l r : Tree)

def valid (p q : Table) (a b : ℕ) : Bool :=
  decide (0 < a + b ∧ ∀ i j k, 0 ≤ (a : ℤ) * p i j k + (b : ℤ) * q i j k)

def Tree.check : Tree → Table → Table → Bool
  | .leaf a b, p, q => valid p q a b
  | .split i l r, p, q => l.check (cut i false p) (cut i false q) &&
      r.check (cut i true p) (cut i true q)

def Safe (p q : Table) := ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
  ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ eval p x y z ∨ 0 ≤ eval q x y z

theorem valid_safe {p q : Table} {a b : ℕ} (h : valid p q a b) : Safe p q := by
  obtain ⟨hp, h⟩ := of_decide_eq_true h
  intro x hx y hy z hz
  have pos {n : ℕ} (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ basis n i t :=
    mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have s : 0 ≤ (a : ℝ) * eval p x y z + (b : ℝ) * eval q x y z := by
    simp only [eval, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
    have c : 0 ≤ (a : ℝ) * (p i j k : ℝ) + (b : ℝ) * (q i j k : ℝ) := by exact_mod_cast h i j k
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg c (pos i hx)) (pos j hy)) (pos k hz)]
  by_contra! hn
  rcases Nat.eq_zero_or_pos a with ha | ha
  · have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    simp only [ha, Nat.cast_zero, zero_mul, zero_add] at s
    exact (mul_neg_of_pos_of_neg hb hn.2).not_ge s
  · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by exact_mod_cast ha) hn.1)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.2.le)).not_ge s

private theorem bisect {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r u, u ∈ Set.Icc (0 : ℝ) 1 ∧ half r u = x := by
  rcases le_total x (1 / 2) with h | h
  · exact ⟨false, 2 * x, ⟨by linarith [hx.1], by linarith⟩, by simp [half]⟩
  · exact ⟨true, 2 * x - 1, ⟨by linarith, by linarith [hx.2]⟩, by simp [half]⟩

theorem Tree.sound {p q : Table} (t : Tree) (h : t.check p q) : Safe p q := by
  induction t generalizing p q with
  | leaf a b => exact valid_safe h
  | split i l r hl hr =>
    simp only [Tree.check, Bool.and_eq_true] at h
    have both (b : Bool) : Safe (cut i b p) (cut i b q) := by
      cases b
      · exact hl h.1
      · exact hr h.2
    intro x hx y hy z hz
    cases i with
    | x =>
      obtain ⟨b, u, hu, rfl⟩ := bisect hx
      simpa only [cut_x, mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ)<16)]
        using both b u hu y hy z hz
    | y =>
      obtain ⟨b, u, hu, rfl⟩ := bisect hy
      simpa only [cut_y, mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ)<256)]
        using both b x hx u hu z hz
    | z =>
      obtain ⟨b, u, hu, rfl⟩ := bisect hz
      simpa only [cut_z, mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ)<4)]
        using both b x hx y hy u hu


end SquarePacking.CubePacking.Seventeen.Patch.Oblique
