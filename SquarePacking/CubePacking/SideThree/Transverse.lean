module

public import SquarePacking.CubePacking.SideThree.Split
public import SquarePacking.CubePacking.SideThree.Transverse.Chord

/-! # Both probes at a split corner with a small transverse coordinate

The chord calculation only needs a missed face centre and one missed
transverse shift. Neither the number of edge midpoints nor the number of
other shifts enters after the centre range has been established.
-/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo

namespace Chart
variable {q : UnitCube} (C : Chart q) {s : View} {v : Vertex} {i : Direction}

theorem split_axes (r : C.SplitRange) (rep : represents q s (.inr (v, i)))
    (h : C.z = |q.center (permute s i) - 3 / 2|) :
    C.p 2 = permute s i ∧ (C.v = cornerAt s v ∨ C.v = cornerAt s (other v i)) := by
  have he : C.p 2 = permute s i := by
    obtain ⟨k, hk⟩ := C.p.surjective (permute s i)
    rw [← hk, ← C.positive] at h
    rw [← hk]
    fin_cases k
    · change C.z = C.x at h
      linarith only [h, r.outer, r.low]
    · change C.z = C.y at h
      linarith only [h, r.lower, r.low]
    · rfl
  refine ⟨he, C.vertex_of_transverse rep ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ := C.p.surjective j
  fin_cases k
  · change 0 < C.x
    linarith only [r.outer]
  · change 0 < C.y
    linarith only [r.lower]
  · exact (hj he).elim

theorem transverse_lower (o : Ordered C.matrix C.x C.y C.z) (r : C.SplitRange)
    (hn : ¬Inside C.matrix (C.x - 1 / 2) C.y C.z) : 23 / 100 ≤ C.x - 1 / 2 := by
  by_contra! hu
  apply hn
  apply inside_ball o.frame
  have a := sq_within (x := C.x - 1 / 2) (r := 23 / 100) (by linarith only [r.outer]) hu.le
  have hy : 0 ≤ C.y := o.pos.trans o.zy
  rcases le_total C.y (397 / 1000) with h | h
  · linarith only [a, pow_le_pow_left₀ hy h 2, pow_le_pow_left₀ o.pos r.low.le 2]
  have hz : C.z ≤ 9 / 50 := by
    by_contra! e
    linarith only [r.shift, sq_within (x := C.y - 1 / 2) (r := 103 / 1000)
      (by linarith) (by linarith only [r.upper]),
      sq_within (x := C.z - 3 / 5) (r := 21 / 50) (by linarith) (by linarith only [r.low])]
  linarith only [a, pow_le_pow_left₀ hy r.upper.le 2, pow_le_pow_left₀ o.pos hz 2]

theorem evidence (hq : q.closedTile ⊆ container 3) (r : C.SplitRange)
    (rep : represents q s (.inr (v, i))) (hp : C.p 2 = permute s i)
    (hv : C.v = cornerAt s v ∨ C.v = cornerAt s (other v i))
    (miss : ∀ j, i ≠ j → location s (.inr (v, j)) ∉ q.closedTile)
    (hd : Disjoint q.closedTile (patch (cornerAt s (other v i)))) :
    Transverse.Evidence C.matrix (C.x - 1 / 2) C.y C.z := by
  have o := C.ordered hq
  have hf : ¬Inside C.matrix (C.x - 1 / 2) C.y C.z := fun h => rep.2.2.1 _ (C.on_face h)
  have hs : ¬Inside C.matrix (C.x - 3 / 5) (C.y - 1 / 2) (C.z - 3 / 5) := by
    intro h
    have he : shifted C.v (C.p 1) ∈ q.closedTile := C.mem _ (by simpa using h)
    rcases hv with h₁ | h₂
    · rw [h₁] at he
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective (permute_injective s) (C.p 1)
      have ne : i ≠ j := fun eq => C.p.injective.ne (by decide : (2 : Direction) ≠ 1)
        (hp.trans ((congrArg (permute s) eq).trans hj))
      apply miss j ne
      simpa only [location, hj] using he
    · rw [h₂] at he
      apply Set.disjoint_left.mp hd he
      refine ⟨?_, C.p 1, ?_⟩
      · intro j
        change radial _ _ _ ∈ _
        rw [radial_shift]
        split <;> norm_num
      · change radial _ _ _ = _
        simp
  have a := C.transverse_lower o r hf
  have b := Patch.margin_bounds o.frame 0
  refine ⟨o.frame, ⟨?_, ?_, ?_⟩, by linarith only [o.wallX], ?_, ?_⟩
  · constructor <;> linarith only [o.wallX, a, b.2]
  · constructor <;> linarith only [r.lower, r.upper]
  · constructor <;> linarith only [o.pos, r.low]
  · simpa only [abs_of_nonneg o.pos] using Transverse.miss_of_outside hf
  · rw [show C.x - 1 / 2 - 1 / 10 = C.x - 3 / 5 by ring, ← abs_of_nonneg
      (show 0 ≤ 3 / 5 - C.z by linarith only [r.low]), abs_sub_comm]
    exact Transverse.miss_of_outside hs

private theorem probe_mem {j : Direction} {t : ℝ}
    (hp : C.p 2 = permute s i) (hj : i ≠ j)
    (hv : C.v = cornerAt s v ∨ C.v = cornerAt s (other v i))
    (hd : Disjoint q.closedTile (patch (cornerAt s (other v i))))
    (ht : t ∈ Set.Icc (0 : ℝ) (2 / 25))
    (a : Inside C.matrix (C.x - 1 / 2 - if C.p 0 = permute s j then t else 0)
      (C.y - 1 / 2 - if C.p 1 = permute s j then t else 0) (C.z + 1 / 2) ∨
      Inside C.matrix (C.x - 1 / 2 - if C.p 0 = permute s j then t else 0)
      (C.y - 1 / 2 - if C.p 1 = permute s j then t else 0) (C.z - 1 / 2)) :
    probe s v j t ∈ q.closedTile := by
  have h₀ : C.p 0 ≠ permute s i := hp ▸ C.p.injective.ne (by decide : (0 : Direction) ≠ 2)
  have h₁ : C.p 1 ≠ permute s i := hp ▸ C.p.injective.ne (by decide : (1 : Direction) ≠ 2)
  have ne := (permute_injective s).ne hj
  have outside : probe s (other v i) j t ∉ q.closedTile := by
    intro hm
    apply Set.disjoint_left.mp hd hm
    refine ⟨?_, permute s i, ?_⟩
    · intro k
      change radial _ _ _ ∈ _
      rw [radial_probe]
      split <;> constructor <;> linarith [ht.1, ht.2]
    · change radial _ _ _ = _
      simp only [radial_probe, ne, ↓reduceIte]
  have eq (x : ℝ) (k : Direction) :
      x - (if k = permute s j then 1 / 2 + t else 1 / 2) =
      x - 1 / 2 - (if k = permute s j then t else 0) := by split <;> ring
  have he : C.v = cornerAt s v → Inside C.matrix
      (C.x - 1 / 2 - if C.p 0 = permute s j then t else 0)
      (C.y - 1 / 2 - if C.p 1 = permute s j then t else 0) (C.z + 1 / 2) → False := by
    intro hv' h
    apply outside
    apply C.mem
    have invol : ∀ u k, other (other u k) k = u := by decide +kernel
    have e : C.v = cornerAt s (other (other v i) i) := by rw [invol]; exact hv'
    simpa only [e,radial_opposite_probe _ _ _ _ _ hj,h₀,h₁,hp,↓reduceIte,sub_neg_eq_add,eq] using h
  rcases hv with hv | hv
  · have hm := a.resolve_left (he hv)
    apply C.mem
    simpa only [hv, radial_probe, hp, ne, ↓reduceIte, eq] using hm
  · rcases a with a | a
    · apply C.mem
      simpa only [hv, radial_opposite_probe _ _ _ _ _ hj, h₀, h₁, hp, ↓reduceIte,
        sub_neg_eq_add, eq] using a
    · exfalso
      apply outside
      apply C.mem
      simpa only [hv, radial_probe, hp, ne, ↓reduceIte, eq] using a

theorem split_probe [Transverse.Cover] (hq : q.closedTile ⊆ container 3) (r : C.SplitRange)
    (rep : represents q s (.inr (v, i)))
    (miss : ∀ j, i ≠ j → location s (.inr (v, j)) ∉ q.closedTile)
    (hd : Disjoint q.closedTile (patch (cornerAt s (other v i))))
    (j : Direction) (hj : i ≠ j) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (2 / 25)) :
    probe s v j t ∈ q.closedTile := by
  obtain ⟨hp, hv⟩ := C.split_axes r rep (C.height_eq rep)
  have h := C.evidence hq r rep hp hv miss hd
  have o := C.ordered hq
  have hs (k : Direction) :
      (if k = permute s j then t else 0) ∈ Set.Icc (0 : ℝ) (2 / 25) := by
    split
    · exact ht
    · exact ⟨le_rfl, by norm_num⟩
  apply C.probe_mem hp hj hv hd ht
  have a := h.hits (hs (C.p 0)) (hs (C.p 1)) (t := C.z + 1 / 2)
    (by linarith only [o.pos]) (by linarith only [r.low])
  rwa [show C.z + 1 / 2 - 1 = C.z - 1 / 2 by ring] at a

end Chart

theorem splitTest [Transverse.Cover] (n : ℕ) : SplitTest n := by
  intro s v i q C hq _ _ rep miss hd r _ j hj
  exact C.split_probe hq r rep miss hd j hj _ ⟨by norm_num, le_rfl⟩

theorem probes_or_motion [Transverse.Cover] (motion : MotionTest)
    {q : UnitCube} {s : View} {v : Vertex} {i : Direction} (hq : q.closedTile ⊆ container 3)
    (hl : (light q).card ≤ 2) (rep : represents q s (.inr (v, i)))
    (miss : ∀ j, i ≠ j → location s (.inr (v, j)) ∉ q.closedTile)
    (hd : Disjoint q.closedTile (patch (cornerAt s (other v i)))) :
    Both s v i q ∨ Moves s v i q := by
  obtain ⟨C⟩ := Chart.exists_chart q
  by_cases h : Large s v i q
  · have ht := C.height_lt hq hl
    rw [C.height_eq rep] at ht
    exact .inr (motion _ _ _ _ hq ht.le h rep.1 hd)
  have r := C.split_range hq hl rep miss hd h
  exact .inl (fun j hj => C.split_probe hq r rep miss hd j hj _ ⟨by norm_num, le_rfl⟩)

end SquarePacking.CubePacking.Seventeen
