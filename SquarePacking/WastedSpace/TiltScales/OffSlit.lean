module

public import SquarePacking.WastedSpace.TiltScales.Diagonal
public import SquarePacking.WastedSpace.TiltScales.Axial
public import SquarePacking.WastedSpace.TiltScales.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uncovered area outside the slits

Choose K first to absorb the cell comparison. The other errors tend to
zero for fixed K as r, k r³ and r^(3/2) Y tend to zero. In the cubic
remainder the discarded energy is at most a constant times Y², so the
lower bound on r² S makes this error small as well.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TiltScales

private theorem absorb {C D F K R s : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hF : 0 < F) (hK : 0 < K) (hR : 0 < R)
    (hs : 0 < s) (large : 625 * D * 3236 ≤ K) :
    ∃ η > (0 : ℝ), ∀ {r E Y X S A : ℝ},
      0 < r → r ≤ η → 0 ≤ E → 0 ≤ Y → 0 ≤ X →
      r^2*E ≤ η → s ≤ r^2*S → Y ≤ 3236*r*S →
      X ≤ 80*E+42*S → A-X ≤ F*Y^2 →
      S ≤ 625*(1+2*E+D/(2*K*r)*Y + 162*(R*r)*A +
        C*(R*r+(R*r)^2*(E+Y/Real.sqrt r))*(X+(E+Y/r))) →
      η ≤ r ^ (3 / 2 : ℝ) * Y := by
  let B := 625*(3 + 162*R*(122+F) + C*(R+2*R^2)*3400)
  have hb : 0 < B := by unfold B; positivity
  let δ := min 1 (1/(4*B))
  have hd : 0 < δ := by unfold δ; positivity
  have one : δ ≤ 1 := min_le_left ..
  have db : δ*(4*B) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨min δ (min s (δ*s)),by positivity,?_⟩
  intro r E Y X S A hr small he hy hx area mass yx xe tail diag
  by_contra! low
  have rd := small.trans (min_le_left ..)
  have sp := pos_of_mul_pos_right (hs.trans_le mass) (sq_nonneg _)
  have e : E ≤ δ*S := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith only [area.trans ((min_le_right ..).trans (min_le_right ..) :
      min δ (min s (δ*s)) ≤ δ*s),mul_le_mul_of_nonneg_left mass hd.le]
  have u : 1 ≤ δ*S := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    have rs : r ≤ s := small.trans ((min_le_right ..).trans (min_le_left ..))
    linarith only [mul_le_mul rd rs hr.le hd.le,mul_le_mul_of_nonneg_left mass hd.le]
  have ld : r ^ (3 / 2 : ℝ)*Y ≤ δ := low.le.trans (min_le_left ..)
  have ls : r ^ (3 / 2 : ℝ)*Y ≤ s :=
    low.le.trans ((min_le_right ..).trans (min_le_left ..))
  have high : r*Y^2 ≤ δ*S := by
    have z := mul_le_mul ld ls (by positivity) hd.le
    rw [← sq, mul_pow,← Real.rpow_mul_natCast hr.le,
      show (3 / 2 : ℝ) * ↑(2 : ℕ) = ↑(3 : ℕ) by norm_num,Real.rpow_natCast] at z
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith only [z,mul_le_mul_of_nonneg_left mass hd.le]
  have frac : r^2*(Y/Real.sqrt r) = r ^ (3 / 2 : ℝ)*Y := by
    rw [← mul_div_assoc,mul_div_right_comm, Real.sqrt_eq_rpow,← Real.rpow_natCast,
      ← Real.rpow_sub hr]
    norm_num
  have t : r^2*(E+Y/Real.sqrt r) ≤ 2*δ := by
    rw [mul_add,frac]
    linarith only [ld,area.trans (min_le_left ..)]
  have x : X ≤ 122*S := by
    linarith only [xe,e.trans (mul_le_of_le_one_left sp.le one)]
  have all : r*A ≤ (122+F)*(δ*S) := by
    linarith only [mul_le_mul_of_nonneg_left tail hr.le,mul_le_mul rd x hx hd.le,
      mul_le_mul_of_nonneg_left high hF.le]
  have m : X+(E+Y/r) ≤ 3400*S := by
    have y : Y/r ≤ 3236*S := (div_le_iff₀ hr).mpr (by linarith only [yx])
    linarith only [x,y,e.trans (mul_le_of_le_one_left sp.le one),sp]
  have b : R*r+(R*r)^2*(E+Y/Real.sqrt r) ≤ (R+2*R^2)*δ := by
    linarith only [mul_le_mul_of_nonneg_left rd hR.le,mul_le_mul_of_nonneg_left t (sq_nonneg R)]
  have cell : 625*(D/(2*K*r)*Y) ≤ S/2 := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left yx hD.le,
      mul_le_mul_of_nonneg_right large (mul_nonneg hr.le sp.le)]
  have total : S ≤ S/2 + B*(δ*S) := by
    apply diag.trans
    unfold B
    linarith only [cell,u,e,mul_le_mul_of_nonneg_left all hR.le,
      mul_le_mul_of_nonneg_left (mul_le_mul b m (by positivity) (by positivity)) hC.le]
  linarith only [total,mul_le_mul_of_nonneg_right db sp.le,sp]

/-- Beating the grid forces uncovered area of order at least r^(-3/2)
outside the periodic slits when k r³ is small. This holds for the original
packing, whatever its number of extra tiles. -/
theorem off_slit_obstruction :
    ∃ η > (0 : ℝ), ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < r → r ≤ η → (k : ℝ) * r ^ 3 ≤ η →
      ∀ P : Packing (Fin n) (k + r) (k + r),
        η ≤ r ^ (3 / 2 : ℝ) * AboveInt.nonSlitWaste P r := by
  obtain ⟨K₀,_,lower⟩ := exceptional_energy_lower
  obtain ⟨K₁,_,control⟩ := retained_comparison
  obtain ⟨D,hD,C,hC,η₀,h₀,diag⟩ := localized_diagonal
  obtain ⟨η₁,F,h₁,hF,tail⟩ := exists_cutoffEnergy_tail_bound.{0}
  let K := max (max K₀ K₁) (max AboveInt.slitThresholdConst (625*D*3236))
  have k₀ : K₀ ≤ K := (le_max_left ..).trans (le_max_left ..)
  have k₁ : K₁ ≤ K := (le_max_right ..).trans (le_max_left ..)
  have ks : AboveInt.slitThresholdConst ≤ K := (le_max_left ..).trans (le_max_right ..)
  have large : 625*D*3236 ≤ K := (le_max_right ..).trans (le_max_right ..)
  have kp : 0 < K := lt_of_lt_of_le (by positivity) large
  let R := 4*K + AboveInt.slitThresholdConst
  have rp : 0 < R := by unfold R AboveInt.slitThresholdConst; positivity
  obtain ⟨η₂,h₂,s,hs,mass⟩ := lower K k₀
  obtain ⟨η₃,h₃,ax⟩ := control K k₁
  obtain ⟨δ,hd,pay⟩ := absorb hC hD hF kp rp hs large
  let η := min (min (min η₀ η₁) (min η₂ η₃)) (min (δ/2) (min 1 ((1/16)/R)))
  have hp : 0 < η := by unfold η; positivity
  refine ⟨η,hp,?_⟩
  intro k n r hk hn hr tiny reg P
  have z : η ≤ min (min η₀ η₁) (min η₂ η₃) := min_le_left ..
  have a := tiny.trans (z.trans (min_le_left ..))
  have b := z.trans (min_le_right ..)
  have d : η ≤ δ/2 := (min_le_right ..).trans (min_le_left ..)
  have t : r ≤ min 1 ((1/16)/R) :=
    tiny.trans ((min_le_right ..).trans (min_le_right ..))
  have cap : R*r ≤ 1/16 := by
    rw [mul_comm]
    exact (le_div_iff₀ rp).mp (t.trans (min_le_right ..))
  have hl : 0 ≤ (k:ℝ)+r := by positivity
  have area : r^2*P.waste ≤ δ := by
    have card : (k:ℝ)^2+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    have waste : P.waste ≤ 2*k*r := by
      rw [Packing.waste,Fintype.card_fin]
      linarith only [card,pow_le_one₀ hr.le (t.trans (min_le_left ..)) (n := 2)]
    linarith only [mul_le_mul_of_nonneg_left waste (sq_nonneg r),reg,d]
  let w := fun i => gridCutoff K r (P.tile i)
  have nn (i) : 0 ≤ w i := (gridCutoff_mem ..).1
  have hX : 0 ≤ cutoffEnergy P w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (nn i) (sq_nonneg _)
  obtain ⟨off,ext⟩ := ax hn hr (tiny.trans (b.trans (min_le_right ..))) P
  have le := b.trans (min_le_left ..)
  have low := mass hn hr (tiny.trans le) (reg.trans le) P
  have discarded := (tail (Fin n) P hl hl hr.le (a.trans (min_le_right ..))
    w nn (fun _ => (gridCutoff_mem ..).2) (fun _ => gridCutoff_one ks hr _)).2
  have de : η ≤ δ := by linarith only [d,hd]
  exact de.trans (pay hr (tiny.trans de) (P.waste_nonneg hl hl) ENNReal.toReal_nonneg
    hX area low off ext discarded (diag hk ks hr (a.trans (min_le_left ..)) cap P))

end SquarePacking.WastedSpace.TiltScales
