module

public import SquarePacking.SquareCovering.Sharp.SlabPayment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One overlap budget across both axes and all window types -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {α : Type*} [Fintype α] {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ : ℝ}
    {Q : α → CoverTube t L δ} {R : α → Work}

def PaidWindows (Q : α → CoverTube t L δ) (R : α → Work) (ρ η κ : ℝ) :=
  ∀ i, ∃ B J H, Prepared (Q i) (R i) ρ η κ B J H

theorem slab_overlap (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (dis : Parallel Q) (ready : PaidWindows Q R ρ η κ)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (C : Accuracy τ ρ η κ)
    {G : Family (complete t L) η} (full : LongContacts (dis.windows R) G ρ) :
    (∑ i, slabTotal (Q i) (R i)) + ENNReal.ofReal (G.jumps δ) ≤
      ENNReal.ofReal ((2 + τ) * (n - L ^ 2 : ℝ)) := by
  classical
  let β := Σ i, ↥(R i).kept
  have ex (b : β) : ∃ (D : Piece ℤ η ρ κ), ∃ K, D.t = b.2.val ∧
      D.variation = (Q b.1).slabValue b.2.val ∧
        Assigned (dis.windows R) (complete t L) (Q b.1).d b.1 D K := by
    obtain ⟨_,_,_,T⟩ := ready b.1
    exact T.piece c hl opt hp hs C (dis.region _) rfl b.2.property
  choose D K time value fit using ex
  have once (i : β) (_ : i ∈ Finset.univ) (j : β) (_ : j ∈ Finset.univ)
      (_ : (Q i.1).d = (Q j.1).d) (e : i.1 = j.1) (t : (D i).t = (D j).t) : i = j := by
    rw [time,time] at t
    rcases i with ⟨i,x⟩
    rcases j with ⟨j,y⟩
    dsimp only at e t
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext t)
  have separated : Separated (dis.windows R) := by
    intro d i
    obtain ⟨_,_,_,T⟩ := ready i
    exact T.slabs.separated
  obtain ⟨F,m,sl⟩ := assigned_family Finset.univ D K (fun i => (Q i.1).d) Sigma.fst
    separated once (fun i _ => fit i)
  have clean : PrivateStrips F := by
    intro k hk
    obtain ⟨i,u,use⟩ := sl k hk
    obtain ⟨_,_,_,T⟩ := ready i
    let p := ((k.low (complete t L)).center.1, (k.low (complete t L)).center.2 + 1 / 2)
    have near : k.nearFace (complete t L) (k.normal.physical p) := by
      norm_num [Contact.nearFace, p]
    have mem := use.inside _ near
    rw [LinearIsometryEquiv.symm_apply_apply] at mem
    simp only [Parallel.windows] at mem
    split at mem
    next h =>
      have quiet := T.in_region mem
      rw [h] at quiet
      exact Quiet.isolated hl quiet near (F.valid _ hk)
    contradiction
  have bound := finite_overlap c hl (dis.windows R) clean full.clean sl full.smooth _ D m C δ
    full.long
  have eq : (∑ b, (D b).variation) = ∑ i, slabTotal (Q i) (R i) := by
    simp_rw [value]
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort _ (Q i).slabValue
  rwa [eq] at bound

/-- One common budget, before choosing the split threshold. The visible
long jumps are paid from the excess left after removing the private
intersections, before convolution in either direction. -/
theorem common_overlap :
    ∃ B > (0 : ℝ), ∀ {α : Type*} [Fintype α] {n : ℕ} {t : Fin n → UnitSquare}
      {L δ ρ η κ τ : ℝ}, Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      ∀ {Q : α → CoverTube t L δ} {R : α → Work}, Parallel Q →
      PaidWindows Q R ρ η κ → 0 < δ → δ ≤ ρ → Accuracy τ ρ η κ →
      (∑ i, (Q i).total (R i)) ≤
        ENNReal.ofReal ((2 + τ + B * ρ) * (n - L ^ 2 : ℝ)) := by
  obtain ⟨B,hb,price⟩ := smooth_overlap
  let M := (diskArea 200).toReal
  have nm : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨2 * B * M + 1,by positivity,?_⟩
  intro α _ n t L δ ρ η κ τ c hl opt Q R dis ready hp small C
  have hs : δ ≤ Real.pi / 8 := by linarith [C.small,C.narrow,Real.two_le_pi]
  obtain ⟨_,bd⟩ := dis.bound (R := R)
  obtain ⟨G,full⟩ := long_contacts c hl opt (dis.windows R) bd ρ η
  have nb := (mul_pos hb C.split).le
  have est (i : α) : (Q i).total (R i) ≤ slabTotal (Q i) (R i) +
      ENNReal.ofReal (∫ p, (Q i).share (smoothBill G δ (B * ρ)) p) := by
    obtain ⟨_,_,_,T⟩ := ready i
    exact T.bound c hl hp hs C (dis.region i) rfl _ (bill_integral c hl G δ _ _).1
      (bill_nonneg G δ nb _) (price c hl opt C hp small full)
  apply (Finset.sum_le_sum fun i _ => est i).trans
  rw [Finset.sum_add_distrib]
  apply (add_le_add le_rfl (summed_bill c hl dis G nb)).trans
  have nj : 0 ≤ G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nw : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have ep := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) nb) nm) nw
  rw [ENNReal.ofReal_add nj ep,← add_assoc]
  apply (add_le_add (slab_overlap c hl opt dis ready hp hs C full) le_rfl).trans
  rw [← ENNReal.ofReal_add (mul_nonneg (by linarith [C.pos]) nw) ep]
  apply ENNReal.ofReal_le_ofReal
  change (2 + τ) * _ + 2 * (B * ρ) * M * _ ≤ _
  linarith only [mul_nonneg C.split.le nw]

end SquarePacking.SquareCovering.Sharp
