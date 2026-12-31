module

public import SquarePacking.SquareCovering.Sharp.Junctions
public import SquarePacking.SquareCovering.Sharp.ContactLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local hypotheses for staggered rows from an actual completed cover -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ e M x y : ℝ}
    {d : TransportDirection} {p : Point} {i j : BoardIndex n} {α : Type*}
    {W : Windows α} {G : Family (complete t L) η}

theorem inner_disk (d : TransportDirection) {u z : Point}
    (x : |z.1 - u.1| ≤ 21 / 10) (y : |z.2 - u.2| ≤ 3) :
    d.physical z ∈ disk (d.physical u) 4 := by
  let b := Complex.equivRealProdCLM.symm
  change dist (b _) (b _) < 4
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4),
    Complex.sq_norm, Complex.normSq_apply]
  change ((d.physical z).1 - (d.physical u).1) * ((d.physical z).1 - (d.physical u).1) +
    ((d.physical z).2 - (d.physical u).2) * ((d.physical z).2 - (d.physical u).2) < _
  have a := sq_le_sq.mpr (x.trans (le_abs_self _))
  have r := sq_le_sq.mpr (y.trans (le_abs_self _))
  cases d
  · change (z.1 - u.1) * _ + (z.2 - u.2) * _ < _
    exact (show (z.1 - u.1) * (z.1 - u.1) + (z.2 - u.2) * (z.2 - u.2) < 4 ^ 2 by
      linarith only [a,r])
  exact (show (z.2 - u.2) * (z.2 - u.2) + (z.1 - u.1) * (z.1 - u.1) < 4 ^ 2 by
    linarith only [a,r])

theorem cover_patch_at (c : Covers t (rect L L)) (hl : 0 ≤ L) {h : ℝ}
    (pr : 0 < ρ) (sr : ρ ≤ 1 / 10) (nn : 0 ≤ h) (sm : 256 * h ≤ ρ)
    (tiny : (localMass t L 12 (d.physical p)).toReal ≤ ρ / 256 * h)
    (tilt : ∀ i, (disk (d.physical p) 4 ∩ (complete t L i).closedTile).Nonempty →
      (complete t L i).inclination ≤ h / 4)
    (xi : |transverse (complete t L) d 1 i - p.1| ≤ 1 / 10)
    (yi : |level (complete t L) d i - p.2| ≤ 1) :
    let X := transverse (complete t L) d 1
    let Y := level (complete t L) d
    ∃ G, CoverPatch (fun k => X k - X i) (fun k => Y k - Y i) G h ρ ∧
      G i ∧ ∀ j, |X j - X i| ≤ 2 → |Y j - Y i| ≤ 2 → G j := by
  intro X Y
  let tile := complete t L
  let G := fun j => (d.sectionTile (tile j)).center ∈ box p 4 ∧ (tile j).inclination ≤ h / 4
  have close (a b : ℝ) (u : |a| ≤ 2) (v : |b| ≤ 2) :
      d.physical (X i + a, Y i + b) ∈ disk (d.physical p) 4 := by
    apply inner_disk
    · change |X i + a - p.1| ≤ _
      unfold X; apply abs_le.mpr; constructor <;> linarith [abs_le.mp xi,abs_le.mp u]
    change |Y i + b - p.2| ≤ _
    unfold Y; apply abs_le.mpr; constructor <;> linarith [abs_le.mp yi,abs_le.mp v]
  have good (j) (u : |X j - X i| ≤ 2) (v : |Y j - Y i| ≤ 2) : G j := by
    have m := close _ _ u v
    rw [add_sub_cancel,add_sub_cancel] at m
    refine ⟨?_, tilt j ⟨_, m, ?_⟩⟩
    · rw [mem_box_iff,transverse_center,level_center]
      change |X j - p.1| ≤ _ ∧ |Y j - p.2| ≤ _
      exact ⟨(abs_sub_le _ (X i) _).trans (by unfold X at *; linarith),
        (abs_sub_le _ (Y i) _).trans (by unfold Y at *; linarith)⟩
    have eq : d.physical (X j, Y j) = (tile j).center := by
      rw [← d.physical.apply_symm_apply (tile j).center]
      simp only [X,Y,transverse,level,one_mul,Prod.mk.eta,tile,
        LinearIsometryEquiv.apply_symm_apply]
    rw [eq]
    exact (tile j).openTile_subset_closedTile (tile j).center_mem_openTile
  refine ⟨G,⟨nn,pr,sr,sm,?_,?_,?_⟩,good i (by simp) (by simp),good⟩
  · intro j k hj hk ne off
    rw [sub_sub_sub_cancel_right] at off ⊢
    by_contra! bad
    obtain ⟨v,lo,hi⟩ := exists_between (by linarith : 2 * h < 1 - |Y k - Y j|)
    have fee : (localMass t L 12 (d.physical p)).toReal < ρ / 128 / 2 * (v / 2) :=
      tiny.trans_lt (by linarith only [mul_lt_mul_of_pos_left lo pr])
    have sep := cover_separation hl ne (by positivity : 0 < ρ / 128) (by linarith : 0 < v)
      (by linarith : h / 4 ≤ ρ / 128 / 4) (by linarith)
      ((section_inclination d _).trans hj.2) ((section_inclination d _).trans hk.2) hj.1 fee
    simp only [transverse_center,level_center] at sep
    unfold X at off
    unfold Y at hi
    rcases sep with r | r <;> linarith
  · intro j k hj hk ne off
    rw [sub_sub_sub_cancel_right] at off ⊢
    by_contra! bad
    obtain ⟨v,lo,hi⟩ := exists_between (by linarith : 2 * h < 1 - |X k - X j|)
    have fee : (localMass t L 12 (d.physical p)).toReal < v / 2 * (ρ / 128 / 2) :=
      tiny.trans_lt (by linarith only [mul_lt_mul_of_pos_left lo pr])
    have sep := cover_separation hl ne (by linarith : 0 < v) (by positivity : 0 < ρ / 128)
      (by linarith : h / 4 ≤ v / 4) (by linarith)
      ((section_inclination d _).trans hj.2) ((section_inclination d _).trans hk.2) hj.1 fee
    simp only [transverse_center,level_center] at sep
    unfold Y at off
    unfold X at hi
    rcases sep with r | r <;> linarith
  intro a b ha hb
  obtain ⟨j,hj⟩ := completed_cover c hl (d.physical (X i + a, Y i + b))
  have bound := tilt j ⟨_,close a b ha hb,hj⟩
  obtain ⟨u,v⟩ := cover_extent bound hj
  rw [transverse_center] at u
  rw [level_center] at v
  change |X i + a - X j| ≤ _ at u
  change |Y i + b - Y j| ≤ _ at v
  change |X i - p.1| ≤ _ at xi
  change |Y i - p.2| ≤ _ at yi
  refine ⟨j,⟨?_,bound⟩,?_,?_⟩
  · rw [mem_box_iff,transverse_center,level_center]
    change |X j - p.1| ≤ _ ∧ |Y j - p.2| ≤ _
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith only [sm,sr,abs_le.mp u,abs_le.mp v,abs_le.mp ha,abs_le.mp hb,
        abs_le.mp xi,abs_le.mp yi]
  all_goals apply abs_le.mpr; constructor <;> linarith only [abs_le.mp u,abs_le.mp v,nn]

end SquarePacking.SquareCovering.Sharp
