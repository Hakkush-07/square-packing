module

public import SquarePacking.CubePacking.Seventeen.Slots

/-! # Edge owners, spare marks, and cardinality constraints -/

@[expose] public section
noncomputable section

-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open Finset Atom

section Rules

variable {w : Atom → Prop} {α : Type}

theorem valid_append {l k : List Rule} (h : Valid w l) (g : Valid w k) : Valid w (l ++ k) :=
  fun _ hr => (List.mem_append.mp hr).elim (h _) (g _)

theorem valid_flat {l : List α} {f : α → List Rule} (h : ∀ a ∈ l, Valid w (f a)) :
    Valid w (l.flatMap f) := by
  intro r hr
  obtain ⟨a, ha, rfl'⟩ := List.mem_flatMap.mp hr
  exact h a ha r rfl'

theorem valid_map {l : List α} {f : α → Rule} (h : ∀ a ∈ l, (f a).Valid w) :
    Valid w (l.map f) := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact h a ha

theorem valid_cons {r : Rule} {l : List Rule} (hr : r.Valid w) (h : Valid w l) :
    Valid w (r :: l) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact hr
  · exact h _ hs

theorem mem_pairs {a b : α} {l : List α} (h : (a, b) ∈ pairs l) (hd : l.Nodup) :
    a ∈ l ∧ b ∈ l ∧ a ≠ b := by
  induction l with
  | nil => simp [pairs] at h
  | cons c l ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp hd
    rw [pairs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨d, hd, he⟩ := List.mem_map.mp h
      cases he
      exact ⟨by simp, by simp [hd], fun e => hne (e.symm ▸ hd)⟩
    · obtain ⟨ha, hb, hab⟩ := ih h hn
      exact ⟨by simp [ha], by simp [hb], hab⟩

theorem valid_unique {l : List Atom} (hn : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, w a → w b → a = b) : Valid w (unique l) := by
  apply valid_map
  rintro ⟨a, b⟩ hab hw
  obtain ⟨ha, hb, hne⟩ := mem_pairs hab hn
  exact (hne (h a ha b hb (hw a (by simp)) (hw b (by simp)))).elim

theorem valid_corners
    (split : ∀ v, (∀ i, w (arrow v i)) → ∃ i, w (available (other v i)))
    (free : ∀ v i, w (arrow v i) → w (available v))
    (dir : ∀ v i, w (arrow v i) → w (directed (edge v i))) : Valid w corners := by
  apply valid_flat
  intro v _
  apply valid_cons
  · intro h
    obtain ⟨i, hi⟩ := split v fun i => h _ (List.mem_map.mpr ⟨i, by simp [axes], rfl⟩)
    exact ⟨_, List.mem_map.mpr ⟨i, by simp [axes], rfl⟩, hi⟩
  · apply valid_flat
    intro i _
    apply valid_cons
    · exact fun h => ⟨_, List.mem_singleton_self _, free v i (h _ (by simp))⟩
    · apply valid_cons
      · exact fun h => ⟨_, List.mem_singleton_self _, dir v i (h _ (by simp))⟩
      · simp [Valid]

end Rules

namespace Room

variable (P : Room)

theorem excess_active {t : Tile} (ht : t ∈ P.active) :
    P.excess t = (light (P.tile t)).card - 1 := by
  rw [excess, ite_eq_right (mem_compl.mp ht)]

theorem sum_two (f : Tile → ℕ) {t u : Tile} (h : t ≠ u) :
    f t + f u ≤ ∑ i, f i := by
  have he := sum_le_sum_of_subset (f := f) (subset_univ ({t, u} : Finset Tile))
  simpa [h] using he

theorem six_extra [Orientation.Cover] (hc : P.off.card = 6) : ∑ t, P.excess t ≤ 1 := by
  have := P.accounts.1
  omega

theorem five_extra [Orientation.Cover] (hc : P.off.card = 5) : ∑ t, P.excess t ≤ 3 := by
  have := P.accounts.1
  omega

theorem owner_unique [Orientation.Cover] (hc : P.off.card = 5) (t : Tile) {e d : Edge}
    (he : e ∈ mids (P.tile t)) (hd : d ∈ mids (P.tile t)) : e = d := by
  have h₁ := single_le_sum (f := P.extraMid) (fun _ _ => Nat.zero_le _) (mem_univ t)
  obtain ⟨_, h₂, h₃⟩ := P.accounts
  unfold extraMid at h₁ h₂
  exact card_le_one.mp (by omega : (mids (P.tile t)).card ≤ 1) _ he _ hd

/-- With five off-edge tiles there are twelve distinct edge owners.
This is a consequence of disjointness and the count alone. -/
theorem twelve_owners [Orientation.Cover] (hc : P.off.card = 5) :
    ∃ f : Edge → Tile, Function.Injective f ∧ ∀ e, e ∈ mids (P.tile (f e)) := by
  have hq : (univ.biUnion fun t => mids (P.tile t)) = (univ : Finset Edge) := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have dis : (↑(univ : Finset Tile) : Set Tile).PairwiseDisjoint (fun t => mids (P.tile t)) := by
      intro i _ j _ hij
      exact disjoint_left.mpr fun _ hx hy => hij (P.same (mem_mids.mp hx) (mem_mids.mp hy))
    rw [card_biUnion dis, card_univ, Fintype.card_fin]
    have ha : P.active.card = 12 := by have := P.accounts.2.2; omega
    calc
      12 = ∑ _t ∈ P.active, 1 := by simp [ha]
      _ ≤ ∑ t ∈ P.active, (mids (P.tile t)).card :=
        sum_le_sum fun _ ht => card_pos.mpr (P.mem_active.mp ht)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have he (e : Edge) : ∃ t, e ∈ mids (P.tile t) := by
    have he' := mem_biUnion.mp (hq.symm ▸ mem_univ e :
      e ∈ univ.biUnion (fun t => mids (P.tile t)))
    exact he'.imp fun _ ht => ht.2
  choose f hf using he
  exact ⟨f, fun i j hij => P.owner_unique hc (f j) (hij ▸ hf i) (hf j), hf⟩

end Room

end SquarePacking.CubePacking.Seventeen
