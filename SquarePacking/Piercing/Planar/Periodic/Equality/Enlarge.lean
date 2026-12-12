module

public import SquarePacking.Piercing.Planar.Periodic.Equality.Discrete
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Enlarging a period cell

A discrete additive subgroup of the plane is finitely generated, so its
multiples have finite index. Pass to a sufficiently large multiple and
combine the old cells and marks using the same coset representatives.
The new cell has volume multiplied by the index. Coincidences of marks
can only decrease the cost.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory
open scoped Pointwise ENNReal

private theorem wide_subgroup (P : PeriodicCover 2) :
    ∃ H : AddSubgroup (Point 2), H ≤ P.periods ∧ H.IsFiniteRelIndex P.periods ∧
      ∀ v ∈ H, ‖v‖ ≤ 4 → v = 0 := by
  let : DiscreteTopology P.periods.toIntSubmodule := periods_discrete P
  have fg : P.periods.FG := by
    apply (AddGroup.fg_iff_addSubgroup_fg _).mp
    exact Module.Finite.iff_addGroup_fg.mp
      (inferInstance : Module.Finite ℤ P.periods.toIntSubmodule)
  obtain ⟨δ, hδ, gap⟩ := exists_period_gap P
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ)
  have pos : 0 < (m : ℝ) := (by positivity : 0 < 4 / δ).trans hm
  have mn : m ≠ 0 := by exact_mod_cast pos.ne'
  refine ⟨P.periods.map (nsmulAddMonoidHom m), ?_,
    AddSubgroup.isFiniteRelIndex_map_nsmulAddMonoidHom_of_fg fg mn, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact P.periods.nsmul_mem hu m
  · rintro _ ⟨u, hu, rfl⟩ h
    rw [nsmulAddMonoidHom_apply, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h
    have hs : ‖u‖ < δ := lt_of_mul_lt_mul_left
      (h.trans_lt ((div_lt_iff₀ hδ).mp hm)) pos.le
    have hz : u = 0 := congrArg Subtype.val (gap ⟨u,hu⟩ hs)
    rw [hz, map_zero]

variable {G H : AddSubgroup (Point 2)}

/-- Representatives for the finitely many cosets of H in G. -/
private theorem representatives (hi : H.IsFiniteRelIndex G) :
    ∃ (n : ℕ) (r : Fin n → G), 0 < n ∧
      (∀ g : G, ∃ i, ∃ h : H, g.val = (r i).val + h.val) ∧
      (∀ i j, (r i).val - (r j).val ∈ H → i = j) := by
  let K := H.addSubgroupOf G
  let : K.FiniteIndex := AddSubgroup.isFiniteRelIndex_iff_finiteIndex.mp hi
  let A := ↥G ⧸ K
  let : Fintype A := Fintype.ofFinite A
  let e := (Fintype.equivFin A).symm
  let r (i : Fin (Fintype.card A)) : G := (e i).out
  have hr (i) : (QuotientAddGroup.mk (r i) : A) = e i := Quotient.out_eq _
  refine ⟨_, r, Fintype.card_pos, ?_, ?_⟩
  · intro g
    let i := e.symm (QuotientAddGroup.mk g)
    have eq : (QuotientAddGroup.mk g : A) = QuotientAddGroup.mk (r i) := by
      rw [hr]
      exact (e.apply_symm_apply _).symm
    have mem : g.val - (r i).val ∈ H :=
      AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq_iff_sub_mem.mp eq)
    exact ⟨i, ⟨_, mem⟩, (add_sub_cancel ..).symm⟩
  · intro i j h
    apply e.injective
    rw [← hr, ← hr]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (AddSubgroup.mem_addSubgroupOf.mpr h)

variable {n : ℕ}

/-- The translates of the old fundamental domain form a fundamental
domain of the subgroup. Distinct subgroup shifts and cosets give distinct
old periods, so the original almost-everywhere disjointness suffices. -/
private theorem larger_cell {D : Set (Point 2)} (fund : IsAddFundamentalDomain G D volume)
    (le : H ≤ G) (r : Fin n → G)
    (cover : ∀ g : G, ∃ i, ∃ h : H, g.val = (r i).val + h.val)
    (unique : ∀ i j, (r i).val - (r j).val ∈ H → i = j) :
    IsAddFundamentalDomain H (⋃ i, r i +ᵥ D) volume ∧
      volume (⋃ i, r i +ᵥ D) = n * volume D := by
  have meas (i) := fund.nullMeasurableSet_vadd (r i)
  refine ⟨⟨NullMeasurableSet.iUnion meas, ?_, ?_⟩, ?_⟩
  · filter_upwards [fund.ae_covers] with x hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨i, u, he⟩ := cover (-g)
    rw [AddSubgroup.coe_neg] at he
    refine ⟨-u, Set.mem_iUnion.mpr ⟨i, Set.mem_vadd_set.mpr ⟨_, hg, ?_⟩⟩⟩
    change (r i).val + (g.val + x) = -u.val + x
    calc
      _ = ((r i).val + u.val) + g.val + (-u.val + x) := by abel
      _ = _ := by rw [← he, neg_add_cancel, zero_add]
  · intro u v huv
    change AEDisjoint volume (u +ᵥ ⋃ i, r i +ᵥ D) (v +ᵥ ⋃ i, r i +ᵥ D)
    rw [Set.vadd_set_iUnion, Set.vadd_set_iUnion, AEDisjoint.iUnion_left_iff]
    intro i
    rw [AEDisjoint.iUnion_right_iff]
    intro j
    change AEDisjoint volume (AddSubgroup.inclusion le u +ᵥ r i +ᵥ D)
      (AddSubgroup.inclusion le v +ᵥ r j +ᵥ D)
    rw [vadd_vadd, vadd_vadd]
    apply fund.aedisjoint
    intro he
    have eq : (r i).val - (r j).val = v.val - u.val := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (r i).val]
      exact congrArg Subtype.val he
    have hij := unique i j (eq.symm ▸ H.sub_mem v.property u.property)
    subst j
    exact huv (AddSubgroup.inclusion_injective le (add_right_cancel he))
  · have hd : Pairwise (fun i j => AEDisjoint volume (r i +ᵥ D) (r j +ᵥ D)) := by
      intro i j ne
      apply fund.aedisjoint
      intro h
      exact ne (unique i j (by rw [h, sub_self]; exact H.zero_mem))
    rw [measure_iUnion₀ hd meas, tsum_fintype]
    simp [measure_vadd, nsmul_eq_mul]

private theorem regroup (P : PeriodicCover 2) (le : H ≤ P.periods)
    (hi : H.IsFiniteRelIndex P.periods) (wide : ∀ v ∈ H, ‖v‖ ≤ 4 → v = 0) :
    ∃ Q : PeriodicCover 2, Wide Q ∧ marked Q = marked P ∧ Q.cost ≤ P.cost := by
  classical
  let := P.countable
  obtain ⟨n, r, hn, cover, unique⟩ := representatives hi
  obtain ⟨fund, vol⟩ := larger_cell P.fundamental le r cover unique
  let D := ⋃ i, r i +ᵥ P.cell
  have pos : 0 < volume D := vol.symm ▸ pos_iff_ne_zero.mpr
    (mul_ne_zero (by exact_mod_cast hn.ne') P.positive.ne')
  have fin : volume D < ⊤ := vol.symm ▸ ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top n)) P.finite
  let S := (Finset.univ ×ˢ P.marks).image (fun a : Fin n × Point 2 => a.2 + (r a.1).val)
  have same (p : Point 2) : (∃ x ∈ S, ∃ u : H, p = x + u.val) ↔ p ∈ marked P := by
    constructor
    · rintro ⟨x, hx, u, rfl⟩
      obtain ⟨⟨i, y⟩, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, (Finset.mem_product.mp hy).2, r i + AddSubgroup.inclusion le u,
        add_assoc ..⟩
    · rintro ⟨x, hx, v, rfl⟩
      obtain ⟨i, u, eq⟩ := cover v
      refine ⟨_, Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩,
        rfl⟩, u, ?_⟩
      rw [eq, add_assoc]
  have hit (q : UnitCube 2) : ∃ x ∈ S, ∃ u : H, x + u.val ∈ q.closedTile := by
    obtain ⟨p, hp, h⟩ := marked_hit P q
    obtain ⟨x, hx, u, rfl⟩ := (same p).mpr hp
    exact ⟨x, hx, u, h⟩
  let Q : PeriodicCover 2 :=
    ⟨H, (AddSubgroup.inclusion_injective le).countable, D, fund, pos, fin, S, hit⟩
  refine ⟨Q, ?_, Set.ext same, ?_⟩
  · intro u v h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply wide _ (H.sub_mem u.property v.property)
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr h
  · have hcard : S.card ≤ n * P.marks.card := by
      apply Finset.card_image_le.trans
      simp
    change (S.card : ℝ) / (volume D).toReal ≤ P.marks.card / (volume P.cell).toReal
    rw [show volume D = n * volume P.cell from vol, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    refine (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
      (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)).trans_eq ?_
    rw [Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]

/-- Every periodic cover can be presented with widely separated periods,
without changing its marked set or increasing its cost. -/
theorem wide_cover (P : PeriodicCover 2) :
    ∃ Q : PeriodicCover 2, Wide Q ∧ marked Q = marked P ∧ Q.cost ≤ P.cost := by
  obtain ⟨H, le, hi, wide⟩ := wide_subgroup P
  exact regroup P le hi wide

end SquarePacking.Piercing.Planar
