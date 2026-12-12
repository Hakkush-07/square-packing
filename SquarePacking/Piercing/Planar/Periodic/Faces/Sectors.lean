module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Sites
import Mathlib.Data.Set.Card

/-! # Counting sectors around a vertex

Each neighbour starts a counterclockwise sector ending at its successor.
A ray belongs to the sector starting on it, and each ray belongs to
exactly one sector. Applying this to the two vertical rays counts the
triangles in which the central site is the middle vertex in lexicographic
order.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

/-- Scalar product of the two vectors based at `x`. -/
def rayDot (x y z : Point 2) : ℝ :=
  (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1)

private theorem reverse_turn (x y z : Point 2) : turn x y z = -turn x z y := by
  unfold turn
  ring

/-- Measure both vectors in the orthogonal directions determined by the ray. -/
private theorem ray_components (x y z p : Point 2) :
    turn x y z * distanceSq x p =
      turn x y p * rayDot x z p + rayDot x y p * turn x p z := by
  unfold turn rayDot distanceSq
  ring

/-- On an open half-plane bounded by the chosen line, successive
directions would have strictly increasing coordinate ratios. -/
private theorem no_increasing_ratio {α : Type*} [Finite α] (σ : α → α)
    (a b : α → ℝ) (step : ∀ i, b i * a (σ i) < a i * b (σ i))
    (inh : ∃ i, 0 < a i) (next : ∀ i, 0 < a i → 0 < a (σ i)) : False := by
  classical
  let _ := Fintype.ofFinite α
  let f := Finset.univ.filter (fun i => 0 < a i)
  have mem (i) : i ∈ f ↔ 0 < a i := by simp [f]
  obtain ⟨j, hj⟩ := inh
  obtain ⟨i, hi, best⟩ := f.exists_max_image (fun i => b i / a i) ⟨j, (mem j).mpr hj⟩
  have h := (mem i).mp hi
  have k := next i h
  apply (best (σ i) ((mem _).mpr k)).not_gt
  rw [div_lt_div_iff₀ h k, mul_comm (b (σ i))]
  exact step i

private theorem crosses_ray {α : Type*} [Finite α] [Nonempty α] (σ : α → α)
    (a b : α → ℝ) (step : ∀ i, b i * a (σ i) < a i * b (σ i)) :
    ∃ i, 0 ≤ a i ∧ a (σ i) < 0 := by
  by_contra! h
  by_cases pos : ∃ i, 0 < a i
  · refine no_increasing_ratio σ a b step pos (fun i hi => ?_)
    apply lt_of_le_of_ne (h i hi.le)
    intro eq
    have first := step i
    have second := step (σ i)
    rw [← eq, mul_zero] at first
    rw [← eq, zero_mul] at second
    have bpos := pos_of_mul_pos_right first hi.le
    exact second.not_ge (mul_nonneg bpos.le (h _ (h i hi.le)))
  push Not at pos
  have neg (i) : 0 < -a i := by
    rw [neg_pos]
    apply lt_of_le_of_ne (pos i)
    intro eq
    have eq' := (pos (σ i)).antisymm (h i eq.ge)
    simpa only [eq, eq', zero_mul, mul_zero, lt_self_iff_false] using step i
  obtain ⟨i⟩ := ‹Nonempty α›
  exact no_increasing_ratio σ (fun j => -a j) (fun j => -b j)
    (fun j => by simpa using step j) ⟨i, neg i⟩ (fun j _ => neg (σ j))

variable {x p : Point 2} {S : Set (Point 2)}

private theorem no_intervening {y z u : Point 2}
    (sector : 0 < turn x y u) (start : 0 ≤ turn x y p)
    (finish : 0 < turn x p u) (other : 0 ≤ turn x z p)
    (yz : 0 < turn x y z) : 0 < turn x z u := by
  apply pos_of_mul_pos_right _ start
  rw [show turn x y p * turn x z u =
    turn x z p * turn x y u + turn x y z * turn x p u by unfold turn; ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg other sector.le) (mul_pos yz finish)

/-- Opposite rays cannot both be starts of sectors containing the same ray. -/
private theorem not_opposite {y z u v : Point 2} (hp : p ≠ x)
    (yu : 0 < turn x y u) (zv : 0 < turn x z v)
    (hy : 0 ≤ turn x y p ∧ 0 < turn x p u)
    (hz : 0 ≤ turn x z p ∧ 0 < turn x p v)
    (col : turn x y z = 0) (opp : rayDot x y z < 0) : False := by
  have ds := distanceSq_pos hp.symm
  have aligned {a b r : Point 2} (ar : 0 < turn x a r)
      (ha : 0 ≤ turn x a p ∧ 0 < turn x p r) (hb : 0 ≤ turn x b p)
      (ba : turn x b a = 0) (neg : rayDot x b a < 0) :
      turn x a p = 0 ∧ 0 < rayDot x a p := by
    have id := ray_components x b p a
    rw [ba, zero_mul, zero_add] at id
    have az : turn x a p = 0 := by
      by_contra ne
      have less := mul_neg_of_neg_of_pos neg (lt_of_le_of_ne ha.1 (Ne.symm ne))
      have d : 0 ≤ distanceSq x a := by unfold distanceSq; positivity
      exact less.not_ge (id ▸ mul_nonneg hb d)
    have pos := mul_pos ar ds
    rw [ray_components, az, zero_mul, zero_add] at pos
    exact ⟨az, pos_of_mul_pos_left pos ha.2.le⟩
  obtain ⟨yl, yp⟩ := aligned yu hy hz.1 (by rw [reverse_turn, col, neg_zero])
    (by simpa only [rayDot, mul_comm] using opp)
  obtain ⟨_, zp⟩ := aligned zv hz hy.1 col opp
  have neg := mul_neg_of_neg_of_pos opp ds
  rw [show rayDot x y z * distanceSq x p =
    turn x y p * turn x z p + rayDot x y p * rayDot x z p by
      unfold rayDot turn distanceSq; ring, yl, zero_mul, zero_add] at neg
  exact neg.not_ge (mul_pos yp zp).le

variable [Finite S] [Nonempty S]

/-- The half-open sectors of the star cover each direction exactly once. -/
theorem star_unique (σ : Equiv.Perm S)
    (turns : ∀ y : S, 0 < turn x y (σ y))
    (empty : ∀ y z : S, 0 < turn x y z → 0 < turn x z (σ y) → False)
    (rays : ∀ y z : S, turn x y z = 0 → y = z ∨ rayDot x y z < 0)
    (hp : p ≠ x) : ∃! y : S, 0 ≤ turn x y p ∧ 0 < turn x p (σ y) := by
  have step (y : S) : rayDot x y p * turn x (σ y) p < turn x y p * rayDot x (σ y) p := by
    have h := mul_pos (turns y) (distanceSq_pos hp.symm)
    rw [ray_components, reverse_turn x p (σ y)] at h
    linarith only [h]
  obtain ⟨y, a, b⟩ := crosses_ray σ (fun z => turn x z p) (fun z => rayDot x z p) step
  have c : 0 < turn x p (σ y) := by rw [reverse_turn]; exact neg_pos.mpr b
  refine ⟨y, ⟨a, c⟩, ?_⟩
  rintro z ⟨d, e⟩
  rcases lt_trichotomy 0 (turn x y z) with h | h | h
  · exact (empty y z h (no_intervening (turns y) a c d h)).elim
  · rcases rays y z h.symm with rfl | opp
    · rfl
    exact (not_opposite hp (turns y) (turns z) ⟨a, c⟩ ⟨d, e⟩ h.symm opp).elim
  · have hz : 0 < turn x z y := by rw [reverse_turn]; exact neg_pos.mpr h
    exact (empty z y hz (no_intervening (turns z) d e a hz)).elim

/-- Positive orientation resolves equality in the first coordinate.
Only the first ray can tie, and it then points upwards. -/
private theorem lex_boundary {a b c d : ℝ} (h : 0 < a * d - b * c) :
    0 ≤ a ∧ c < 0 ↔
      (0 < a ∨ a = 0 ∧ 0 < b) ∧ (c < 0 ∨ c = 0 ∧ d < 0) := by
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨?_, Or.inl hc⟩
    rcases ha.eq_or_lt with he | hlt
    · refine Or.inr ⟨he.symm, ?_⟩
      by_contra! hb
      rw [← he, zero_mul, zero_sub, neg_pos] at h
      exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos hb hc.le)
    exact Or.inl hlt
  · rintro ⟨ha, hc⟩
    have a' := ha.elim le_of_lt (fun h => h.1.ge)
    refine ⟨a', hc.resolve_right ?_⟩
    rintro ⟨rfl, hd⟩
    rw [mul_zero, sub_zero] at h
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos a' hd.le)

private theorem up_iff {y z : Point 2} (h : 0 < turn x y z) :
    (0 ≤ turn x y ![x 0, x 1 + 1] ∧ 0 < turn x ![x 0, x 1 + 1] z) ↔
      siteKey x < siteKey y ∧ siteKey z < siteKey x := by
  have h' := lex_boundary (a := y 0 - x 0) (b := y 1 - x 1)
    (c := z 0 - x 0) (d := z 1 - x 1) h
  simp only [sub_eq_zero] at h'
  simpa [siteKey, Prod.Lex.toLex_lt_toLex, turn, sub_neg, sub_nonneg,
    sub_pos, eq_comm] using h'

private theorem down_iff {y z : Point 2} (h : 0 < turn x y z) :
    (0 ≤ turn x y ![x 0, x 1 - 1] ∧ 0 < turn x ![x 0, x 1 - 1] z) ↔
      siteKey y < siteKey x ∧ siteKey x < siteKey z := by
  have h' := lex_boundary (a := x 0 - y 0) (b := x 1 - y 1)
    (c := x 0 - z 0) (d := x 1 - z 1) (by unfold turn at h; linarith only [h])
  simp only [sub_eq_zero] at h'
  simpa [siteKey, Prod.Lex.toLex_lt_toLex, turn, sub_neg, sub_nonneg,
    sub_nonpos, sub_pos, eq_comm] using h'

variable (σ : Equiv.Perm S) (turns : ∀ y : S, 0 < turn x y (σ y))
  (empty : ∀ y z : S, 0 < turn x y z → 0 < turn x z (σ y) → False)
  (rays : ∀ y z : S, turn x y z = 0 → y = z ∨ rayDot x y z < 0)

include turns empty rays

/-- The upper vertical ray belongs to the unique sector from right to left. -/
theorem star_up : ∃! y : S, siteKey x < siteKey y ∧ siteKey (σ y) < siteKey x := by
  have hp : ![x 0, x 1 + 1] ≠ x := by
    intro h
    have eq : x 1 + 1 = x 1 := congrFun h 1
    linarith only [eq]
  simpa only [fun y => up_iff (turns y)] using star_unique σ turns empty rays hp

/-- The lower vertical ray belongs to the unique sector from left to right. -/
theorem star_down : ∃! y : S, siteKey y < siteKey x ∧ siteKey x < siteKey (σ y) := by
  have hp : ![x 0, x 1 - 1] ≠ x := by
    intro h
    have eq : x 1 - 1 = x 1 := congrFun h 1
    linarith only [eq]
  simpa only [fun y => down_iff (turns y)] using star_unique σ turns empty rays hp

/-- Exactly two incident triangles have the central site as their
lexicographically middle vertex. -/
theorem star_count :
    Nat.card {y : S // (siteKey y < siteKey x ∧ siteKey x < siteKey (σ y)) ∨
      (siteKey (σ y) < siteKey x ∧ siteKey x < siteKey y)} = 2 := by
  obtain ⟨a, ha, ua⟩ := star_down σ turns empty rays
  obtain ⟨b, hb, ub⟩ := star_up σ turns empty rays
  let T := {y : S | (siteKey y < siteKey x ∧ siteKey x < siteKey (σ y)) ∨
    (siteKey (σ y) < siteKey x ∧ siteKey x < siteKey y)}
  change T.ncard = 2
  refine Set.ncard_eq_two.mpr ⟨a, b, ?_, ?_⟩
  · rintro rfl
    exact ha.1.not_gt hb.1
  ext y
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (ua y h)
    · exact Or.inr (ub y h.symm)
  · rintro (rfl | rfl)
    · exact Or.inl ha
    · exact Or.inr hb.symm

end SquarePacking.Piercing.Planar
