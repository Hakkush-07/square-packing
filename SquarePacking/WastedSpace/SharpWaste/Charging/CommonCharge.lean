module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Shares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common waste estimate for the constant test

Both normals and both kinds of windows use one packing. This is
the finite form of (B1), or equivalently (3.2) with unit weight.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {α : Type*} {ι : Type} {tile : ι → UnitSquare}
    {δ ρ η κ τ loss : ℝ} {Q : α → Tube tile δ} {R : α → Work}

theorem Tube.Ready.bound {T : Tube tile δ} {U : Work} {B H : ℝ}
    (r : T.Ready U ρ η κ B H) (C : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {Z : Windows α} {z : α} (reg : Z.region T.d z = T.region) (cent : Z.centers T.d z = U.centers)
    (f : TransportDirection → Point → ℝ)
    (ig : Integrable (f T.d)) (nn : ∀ p, 0 ≤ f T.d p)
    (cost : ∀ {p}, Active Z tile T.d p ρ η → ∀ v : ℝ, |v| ≤ 2 * δ →
      |fderiv ℝ (sectionAngle tile δ T.d) p (v, 1)| ≤ f T.d p) :
    T.total U ≤ slabTotal T U + ENNReal.ofReal (∫ p, T.share f p) := by
  obtain ⟨_,_,flow⟩ := packing_flow
  have int : Integrable (T.share f) := ig.indicator T.measurable
  have pos (p) : 0 ≤ T.share f p := indicator_nonneg (fun x _ => nn x) p
  apply interval_charge T.F (flow tile hd hp hs T.d).1.continuous T.a T.slope T.floor
    (sectionAngle_smooth hd hp T.d) r.weight.toSectionWeight int pos r.timeOrder
    r.slabs.separated r.left r.right r.contract
  intro t ht out x _ nz
  have act := r.active hd hp hs C reg cent ht out nz
  have m : x ∈ Icc 10 (T.D - 10) := Classical.byContradiction fun h => nz (r.weight.zero x h)
  have a := r.start.trans ht.1
  have b := ht.2.trans r.stop
  have room := r.room t ⟨by linarith,by linarith⟩
  unfold width at room
  have inside : (T.F.position t T.a + x, t) ∈ T.region :=
    ⟨by dsimp; linarith,by dsimp; linarith,
      by dsimp; linarith [m.1],by dsimp; linarith [m.2]⟩
  rw [Tube.share,indicator_of_mem inside]
  exact cost act _ (by rw [← Real.norm_eq_abs]; exact T.speed hd hp hs _)

def excess (A M J ρ η δ : ℝ) :=
  2 * localLoss A M J ρ η δ * (diskArea 10).toReal

theorem common_charge :
    ∃ A M J : ℝ, 0 < A ∧ 0 < M ∧ 0 < J ∧
    ∀ {α : Type*} [Fintype α] {n : ℕ} {L δ ρ η κ τ : ℝ}
      (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work}, Parallel Q →
      (∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) →
      0 < δ → δ ≤ Real.pi / 8 → Accuracy τ ρ η κ →
      (∑ i, (Q i).total (R i)) ≤
        ENNReal.ofReal ((2 + τ + excess A M J ρ η δ) * P.waste) := by
  obtain ⟨A,M,J,ha,hm,hj,price⟩ := smooth_price
  refine ⟨A,M,J,ha,hm,hj,?_⟩
  intro α _ n L δ ρ η κ τ P hl Q R dis ready hp hs C
  have hd := P.pinwheelCompletion_disjoint hl hl
  have fin := (P.volume_pinwheelCompletion_uncovered hl).trans_ne ENNReal.ofReal_ne_top
  obtain ⟨_,bd⟩ := dis.bound (R := R)
  obtain ⟨G,full⟩ := visible_family hd (dis.windows R) bd ρ η
  let c := localLoss A M J ρ η δ
  have nc : 0 ≤ c := localLoss_nn ha.le hm.le hj.le C.split C.trim hp
  have est (i : α) : (Q i).total (R i) ≤ slabTotal (Q i) (R i) +
      ENNReal.ofReal (∫ p, (Q i).share (G.price δ c) p) := by
    obtain ⟨B,H,r⟩ := ready i
    exact r.bound C hd hp hs (dis.region i) rfl _ (G.integral_price fin _ _ _).1
      (G.price_nn _ nc _) (price C hd hp hs full)
  apply (Finset.sum_le_sum fun i _ => est i).trans
  rw [Finset.sum_add_distrib]
  apply (add_le_add le_rfl (smooth_charges P hl dis G nc)).trans
  have nj : 0 ≤ G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nw := P.waste_nonneg hl hl
  have ep : 0 ≤ excess A M J ρ η δ * P.waste :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) nc) ENNReal.toReal_nonneg) nw
  unfold excess at ep ⊢
  unfold c at *
  rw [ENNReal.ofReal_add nj ep,← add_assoc,add_mul (2 + τ),
    ENNReal.ofReal_add (mul_nonneg (by linarith [C.pos]) nw) ep]
  exact add_le_add (slab_charges P hl dis ready hp hs C full) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Charging
