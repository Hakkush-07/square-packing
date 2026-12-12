module

public import SquarePacking.CubePacking.Seventeen.Motion

/-! # The remaining centre range at a split corner

The assigned shift lies in the direction of a smallest absolute coordinate.
A small transverse coordinate forces the centre outside the central cube.
The absence of the other two shifts and the opposite patch then force a
height strictly smaller than a quarter.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo Nineteen

namespace Chart
variable {q : UnitCube} (C : Chart q) {s : View} {v : Vertex} {i : Direction}

private theorem transverse (rep : represents q s (.inr (v, i))) (j : Direction)
    (hne : j ≠ permute s i) :
    |q.center (permute s i) - 3 / 2| ≤ radial (cornerAt s v) q.center j ∧
    radial (cornerAt s v) q.center j = |q.center j - 3 / 2| := by
  obtain ⟨k, rfl⟩ := Finite.surjective_of_injective (permute_injective s) j
  have hh : |q.center (permute s i) - 3 / 2| ≤ radial (cornerAt s v) q.center (permute s k) :=
    rep.2.2.2 k (fun h => hne (h ▸ rfl))
  refine ⟨hh, ?_⟩
  rw [← abs_of_nonneg ((abs_nonneg _).trans hh)]
  unfold radial sign
  split <;> simp only [one_mul, neg_one_mul, abs_neg]

theorem height_eq (rep : represents q s (.inr (v, i))) :
    C.z = |q.center (permute s i) - 3 / 2| := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := Finite.surjective_of_injective C.p.injective (permute s i)
    rw [← hk, ← C.positive]
    exact C.sorted (by fin_cases k <;> decide : k ≤ 2)
  rw [z, C.positive]
  by_cases he : C.p 2 = permute s i
  · rw [he]
  exact (transverse rep _ he).1.trans_eq (transverse rep _ he).2

theorem height_lt (hq : q.closedTile ⊆ container 3) (hl : (light q).card ≤ 2)
    (C : Chart q) : C.z < 1 / 2 := by
  by_contra! hz
  have o := C.ordered hq
  have hy := hz.trans o.zy
  have hx := hy.trans o.yx
  have hu := offset_six o.frame hx o.wallX
  have hv := offset_six o.frame hy o.wallY
  have hw := offset_six o.frame hz o.wallZ
  have h (a : Direction) (t : ℝ) (lo : 1 / 2 ≤ t)
      (hi : t ≤ 1 / 2 + margin C.matrix a) : |t - 1 / 2| ≤ margin C.matrix a := by
    rw [abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith
  have hh : OtherShifts C.matrix C.x C.y C.z :=
    ⟨inside_inner o.frame (h _ _ hx o.wallX) hv hw, inside_inner o.frame hu (h _ _ hy o.wallY) hw⟩
  have hs : shifted C.v (C.p 2) ∈ q.closedTile := by
    apply C.mem
    simpa using inside_inner o.frame hu hv (h _ _ hz o.wallZ)
  exact absurd (C.three _ hs hh) (by omega)

private theorem small_y (rep : represents q s (.inr (v, i))) (hn : ¬Large s v i q) :
    C.y < 2 / 5 := by
  unfold Large at hn
  push Not at hn
  obtain ⟨j, hj, hj'⟩ := hn
  obtain ⟨ha, hb⟩ := transverse rep _ hj
  change radial _ _ _ < _ at hj'
  have small : ∃ k, k ≠ C.p 2 ∧ |q.center k - 3 / 2| < 2 / 5 := by
    by_cases he : j = C.p 2
    · exact ⟨_, he ▸ hj.symm, ha.trans_lt hj'⟩
    exact ⟨j, he, hb.symm.trans_lt hj'⟩
  obtain ⟨k, hk, ht⟩ := small
  obtain ⟨a, rfl⟩ := C.p.surjective k
  rw [← C.positive] at ht
  have ha : a ≠ 2 := fun e => hk (e ▸ rfl)
  exact lt_of_le_of_lt (C.sorted (by fin_cases a <;> simp_all : a ≤ 1)) ht

theorem outer (hq : q.closedTile ⊆ container 3) (hl : (light q).card ≤ 2)
    (rep : represents q s (.inr (v, i))) (hy : C.y ≤ 2 / 5) : 1 / 2 < C.x := by
  by_contra! hx
  have o := C.ordered hq
  obtain ⟨hb, he⟩ := o.inner_bounds hx (fun h => rep.2.2.1 _ (C.on_face h))
  have hz : 141 / 500 ≤ C.z := by
    by_contra! hn
    nlinarith only [he, hb, hy, mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hy),
      pow_le_pow_left₀ o.pos hn.le 2]
  have small (a : ℝ) (ha : 1 / 3 < a) (ha' : a ≤ 1 / 2) (d : ℝ)
      (hd : 1 / 2 ≤ d) (hd' : d ≤ 3 / 5) : (a - d) ^ 2 ≤ (4 / 15 : ℝ) ^ 2 :=
    sq_within (by linarith) (by linarith)
  have hit (a b c : ℝ) (aa : 1 / 2 ≤ a) (ab : a ≤ 3 / 5) (ba : 1 / 2 ≤ b)
      (bb : b ≤ 3 / 5) (ca : 1 / 2 ≤ c) (cb : c ≤ 3 / 5) :
      Inside C.matrix (C.x - a) (C.y - b) (C.z - c) := by
    apply inside_ball o.frame
    linarith only [small _ (hb.trans_le o.yx) hx _ aa ab, small _ hb (o.yx.trans hx) _ ba bb,
      sq_within (x := C.z - c) (r := 159 / 500) (by linarith) (by linarith [o.zy])]
  have hh : OtherShifts C.matrix C.x C.y C.z := by
    constructor <;> apply hit <;> norm_num
  have hs : shifted C.v (C.p 2) ∈ q.closedTile := by
    apply C.mem
    simpa using hit (3 / 5) (3 / 5) (1 / 2) (by norm_num) le_rfl
      (by norm_num) le_rfl le_rfl (by norm_num)
  exact absurd (C.three _ hs hh) (by omega)

theorem other_shift (hq : q.closedTile ⊆ container 3) (hx : 1 / 2 ≤ C.x)
    (hd : (C.y - 1 / 2) ^ 2 + (C.z - 3 / 5) ^ 2 ≤ (437 / 1000 : ℝ) ^ 2)
    (a : Direction) : ∃ k, k ≠ a ∧ shifted C.v k ∈ q.closedTile := by
  have o := C.ordered hq
  have hu : |C.x - 3 / 5| ≤ max (1 / 10) (margin C.matrix 0 - 1 / 10) := by
    rw [abs_le]
    constructor
    · linarith only [hx, le_max_left (1 / 10 : ℝ) (margin C.matrix 0 - 1 / 10)]
    · linarith only [o.wallX, le_max_right (1 / 10 : ℝ) (margin C.matrix 0 - 1 / 10)]
  by_cases he : C.p 1 = a
  · refine ⟨C.p 2, by rw [← he]; exact C.p.injective.ne (by decide), ?_⟩
    apply C.mem
    simpa using inside_disk_437 o.frame hu (v := C.y - 3 / 5) (w := C.z - 1 / 2)
      (by linarith only [hd, o.zy])
  refine ⟨C.p 1, he, ?_⟩
  apply C.mem
  simpa using inside_disk_437 o.frame hu hd

theorem vertex_of_transverse (rep : represents q s (.inr (v, i)))
    (hp : ∀ j, j ≠ permute s i → 0 < radial C.v q.center j) :
    C.v = cornerAt s v ∨ C.v = cornerAt s (other v i) := by
  rw [view_other]
  have bits : ∀ (u w : Vertex) (a : Direction),
      (∀ j : Direction, j ≠ a → u.val.testBit j.val = w.val.testBit j.val) →
      u = w ∨ u = other w a := by decide +kernel
  apply bits
  intro j hj
  have ha := hp j hj
  have hb := (transverse rep j hj).2
  have he := (C.positive j).trans hb.symm
  unfold radial sign at ha he
  cases h : C.v.val.testBit j.val <;> cases h' : (cornerAt s v).val.testBit j.val <;>
    simp only [h, h', Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at ha he ⊢ <;>
    linarith

private theorem miss_other (hq : q.closedTile ⊆ container 3) (hx : 1 / 2 ≤ C.x)
    (rep : represents q s (.inr (v, i)))
    (miss : ∀ j, i ≠ j → location s (.inr (v, j)) ∉ q.closedTile)
    (hd : Disjoint q.closedTile (patch (cornerAt s (other v i)))) :
    (437 / 1000 : ℝ) ^ 2 < (C.y - 1 / 2) ^ 2 + (C.z - 3 / 5) ^ 2 := by
  by_contra! he
  have hz : 0 < C.z := by nlinarith only [he, sq_nonneg (C.y - 1 / 2), sq_nonneg C.z]
  obtain ⟨k, hk, hm⟩ := C.other_shift hq hx he (permute s i)
  have pos (j : Direction) (_ : j ≠ permute s i) : 0 < radial C.v q.center j := by
    obtain ⟨k, rfl⟩ := C.p.surjective j
    exact hz.trans_le (C.sorted (by fin_cases k <;> decide : k ≤ 2))
  rcases C.vertex_of_transverse rep pos with he | he
  · obtain ⟨j, rfl⟩ := Finite.surjective_of_injective (permute_injective s) k
    rw [he] at hm
    exact miss j (fun eq => hk (eq ▸ rfl)) hm
  rw [he] at hm
  apply Set.disjoint_left.mp hd hm
  constructor
  · intro j
    change radial _ _ _ ∈ _
    rw [radial_shift]
    split <;> norm_num
  · exact ⟨k, by change radial _ _ _ = _; simp⟩

/-- Alternately apply the two disk exclusions. The resulting interval is
strictly smaller than the rectangle used in the original split test. -/
theorem disk_bounds {y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hy : y ≤ 2 / 5)
    (ha : (393 / 1000 : ℝ) ^ 2 < y ^ 2 + z ^ 2)
    (hb : (437 / 1000 : ℝ) ^ 2 < (y - 1 / 2) ^ 2 + (z - 3 / 5) ^ 2) :
    17 / 50 < y ∧ z < 97 / 500 := by
  have lower (a b : ℝ) (h : z ≤ a) (e : b ^ 2 + a ^ 2 ≤ (393 / 1000 : ℝ) ^ 2) : b < y := by
    by_contra! hn
    linarith only [ha, e, pow_le_pow_left₀ hz h 2, pow_le_pow_left₀ (hz.trans hzy) hn 2]
  have upper (a b : ℝ) (h : b ≤ y)
      (e : (1 / 2 - b) ^ 2 + (3 / 5 - a) ^ 2 ≤ (437 / 1000 : ℝ) ^ 2) : z < a := by
    by_contra! hn
    nlinarith only [hb, e, pow_le_pow_left₀ (show 0 ≤ 1 / 2 - y by linarith)
      (sub_le_sub_left h (1 / 2)) 2, pow_le_pow_left₀ (show 0 ≤ 3 / 5 - z by linarith)
      (sub_le_sub_left hn (3 / 5)) 2]
  have y₀ : 277 / 1000 < y := by
    by_contra! h
    nlinarith only [ha, pow_le_pow_left₀ hz hzy 2, pow_le_pow_left₀ (hz.trans hzy) h 2]
  have z₁ := upper (1 / 4) _ y₀.le (by norm_num)
  have y₁ := lower _ (303 / 1000) z₁.le (by norm_num)
  have z₂ := upper (21 / 100) _ y₁.le (by norm_num)
  have y₂ := lower _ (332 / 1000) z₂.le (by norm_num)
  have z₃ := upper (197 / 1000) _ y₂.le (by norm_num)
  have y₃ := lower _ (17 / 50) z₃.le (by norm_num)
  exact ⟨y₃, upper _ _ y₃.le (by norm_num)⟩

/-- The small transverse case lies in this explicit range after sorting. -/
structure SplitRange : Prop where
  outer : 1 / 2 < C.x
  lower : 17 / 50 < C.y
  upper : C.y < 2 / 5
  low : C.z < 97 / 500
  face : (393 / 1000 : ℝ) ^ 2 < C.y ^ 2 + C.z ^ 2
  shift : (437 / 1000 : ℝ) ^ 2 < (C.y - 1 / 2) ^ 2 + (C.z - 3 / 5) ^ 2

theorem split_range (hq : q.closedTile ⊆ container 3) (hl : (light q).card ≤ 2)
    (rep : represents q s (.inr (v, i)))
    (miss : ∀ j, i ≠ j → location s (.inr (v, j)) ∉ q.closedTile)
    (hd : Disjoint q.closedTile (patch (cornerAt s (other v i)))) (hn : ¬Large s v i q) :
    C.SplitRange := by
  have o := C.ordered hq
  have hy := C.small_y rep hn
  have hx := C.outer hq hl rep hy.le
  have ha := o.miss_disk hx.le (fun h => rep.2.2.1 _ (C.on_face h))
  have hb := C.miss_other hq hx.le rep miss hd
  obtain ⟨h, hz⟩ := disk_bounds o.pos o.zy hy.le ha hb
  exact ⟨hx, h, hy, hz, ha, hb⟩

end Chart

/-- The two probes in the small transverse case. For eighteen tiles the
weight equality permits only one edge midpoint and one light mark. -/
def SplitTest (n : ℕ) : Prop :=
  ∀ (s : View) (v : Vertex) (i : Direction) (q : UnitCube) (C : Chart q),
    q.closedTile ⊆ container 3 → (light q).card ≤ n → (mids q).card ≤ n →
    represents q s (.inr (v, i)) →
    (∀ j, i ≠ j → location s (.inr (v, j)) ∉ q.closedTile) →
    Disjoint q.closedTile (patch (cornerAt s (other v i))) →
    C.SplitRange → C.z = |q.center (permute s i) - 3 / 2| → Both s v i q

end SquarePacking.CubePacking.Seventeen
