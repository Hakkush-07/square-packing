module

public import SquarePacking.CubePacking.SixFaceCounting
public import SquarePacking.CubePacking.Deficiency
public import SquarePacking.CubePacking.Normalization
public import SquarePacking.CubePacking.Reflection
public import SquarePacking.Deficiency
import SquarePacking.HypercubePacking.WallNeighborhood
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Transferring a single-wall estimate across all six faces

A wall estimate charges cap volume to section area and to extracted unit
squares. Summing over the six walls compares the two strict packing numbers.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking

/-- An extractable unit square contributes one to the count at this plane. -/
def UnitCube.squareIndicator (q : UnitCube) (r : ℝ) : ℝ := by
  classical exact if q.containsSquareAt r then 1 else 0

/-- A cap of depth `s` is charged to the area at `r` and to an extracted square.
The two coefficients sum to `s`, the cap volume of an aligned tile on the wall. -/
def WallEstimate (s r b : ℝ) : Prop :=
  ∀ q : UnitCube, (∀ p ∈ q.closedTile, 0 ≤ p 2) →
    volume.real (q.lowerCap s) ≤ (s - b) * volume.real (q.sectionAt r) + b * q.squareIndicator r

namespace SixFace

private def axisMap (i : Fin 3) (v : Point3) : Point3 :=
  HypercubePacking.wallChart i 0 (HypercubePacking.wallChart (2 : Fin 3) 0 v)

private theorem measurePreserving_axisMap (i : Fin 3) : MeasurePreserving (axisMap i) :=
  (HypercubePacking.measurePreserving_wallChart i 0).comp
    (HypercubePacking.measurePreserving_wallChart (2 : Fin 3) 0)

private theorem axisMap_height (i : Fin 3) (p : Point3) : axisMap i p i = p 2 := by
  simp [axisMap, HypercubePacking.wallChart]

private def inDirection (q : UnitCube) (i : Fin 3) : UnitCube :=
  (HypercubePacking.UnitCube.inWallChart q i 0).inWallChart (2 : Fin 3) 0

private theorem closed_inDirection (q : UnitCube) (i : Fin 3) :
    (inDirection q i).closedTile = axisMap i ⁻¹' q.closedTile := by
  change HypercubePacking.UnitCube.closedTile (inDirection q i) = _
  simp only [inDirection, HypercubePacking.UnitCube.closedTile_inWallChart]
  rfl

private theorem open_inDirection (q : UnitCube) (i : Fin 3) :
    (inDirection q i).openTile = axisMap i ⁻¹' q.openTile := by
  change HypercubePacking.UnitCube.openTile (inDirection q i) = _
  simp only [inDirection, HypercubePacking.UnitCube.openTile_inWallChart]
  rfl

private def packingInDirection {ι : Type*} {x : ℝ} (P : Packing ι x) (i : Fin 3) : Packing ι x where
  tile a := inDirection (P.tile a) i
  contained a := by
    intro p hp
    have hin : axisMap i p ∈ (P.tile a).closedTile := by rwa [← mem_preimage, ← closed_inDirection]
    have h := P.contained a hin
    have hc (j : Fin 3) : p j ∈ Icc 0 x := by
      let l := Equiv.swap 0 i (Equiv.swap (0 : Fin 3) 2 j)
      have hr : axisMap i p l ∈ Icc 0 x := ⟨h.1 l, h.2 l⟩
      simpa [axisMap, HypercubePacking.wallChart, l] using hr
    exact ⟨fun j => (hc j).1, fun j => (hc j).2⟩
  disjoint a b hab := by
    change Disjoint (UnitCube.openTile _) (UnitCube.openTile _)
    rw [open_inDirection, open_inDirection]
    exact (P.disjoint hab).preimage _

private theorem band_volume_eq_caps (q : UnitCube) {k s : ℝ} (hk : 2 * s ≤ k)
    (hq : q.closedTile ⊆ container k) (i : Fin 3) :
    volume.real (q.closedTile ∩ band k s i) =
      volume.real ((inDirection q i).lowerCap s) +
        volume.real ((inDirection q i).upperCap (k - s)) := by
  let Q := inDirection q i
  have he : axisMap i ⁻¹' (q.closedTile ∩ band k s i) = Q.lowerCap s ∪ Q.upperCap (k - s) := by
    ext p
    change (axisMap i p ∈ q.closedTile ∧ axisMap i p ∈ band k s i) ↔
      (p ∈ Q.closedTile ∧ p 2 < s) ∨ (p ∈ Q.closedTile ∧ k - s < p 2)
    rw [show Q.closedTile = _ from closed_inDirection q i, mem_preimage]
    by_cases hp : axisMap i p ∈ q.closedTile
    · simp only [hp, true_and, mem_band_iff (hq hp), axisMap_height]
    · simp [hp]
  have hd : Disjoint (Q.lowerCap s) (Q.upperCap (k - s)) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    linarith [show p 2 < s from hp.2, show k - s < p 2 from hp'.2]
  have hm := (measurePreserving_axisMap i).measure_preimage
    ((q.isClosed_closedTile.measurableSet.inter (measurableSet_band k s i)).nullMeasurableSet)
  have hf : volume Q.closedTile ≠ ∞ := by simp
  rw [← measureReal_union hd (Q.isClosed_closedTile.measurableSet.inter
    (measurableSet_lt measurable_const (measurable_pi_apply 2)))
    (measure_ne_top_of_subset inter_subset_left hf) (measure_ne_top_of_subset inter_subset_left hf),
    ← he, measureReal_def, measureReal_def, hm]

private theorem indicator_sum_le {ι : Type*} [Fintype ι] {x : ℝ} {k : ℕ} (P : Packing ι x)
    (hx : 0 ≤ x) (hxk : x < k)
    (hd : Pairwise fun a b => Disjoint (P.tile a).closedTile (P.tile b).closedTile) (r : ℝ) :
    (∑ a, (P.tile a).squareIndicator r) ≤ SquarePacking.strictPackingNumber k := by
  classical
  let G := Finset.univ.filter fun a => (P.tile a).containsSquareAt r
  let Q := P.ofEmbedding (Function.Embedding.subtype (· ∈ G))
  have count := Q.card_le_planar_strictPackingNumber hx hxk
    (fun _ _ hab => hd (Subtype.val_injective.ne hab)) r (fun a => (Finset.mem_filter.mp a.prop).2)
  have h : G.card ≤ SquarePacking.strictPackingNumber k := by simpa using count
  simpa only [UnitCube.squareIndicator, Finset.sum_boole] using (Nat.cast_le (α := ℝ)).mpr h

private theorem upper_estimate {s r b k : ℝ} (wall : WallEstimate s r b) (hb : 0 ≤ b)
    (q : UnitCube) (hK : q.closedTile ⊆ container k) :
    volume.real (q.upperCap (k - s)) ≤
      (s - b) * volume.real (q.sectionAt (k - r)) + b * q.squareIndicator (k - r) := by
  have invol : (q.reflect k).reflect k = q := by
    cases q
    simp [UnitCube.reflect]
  have cap := (q.reflect k).upperCap_reflect k (k - s)
  rw [invol, sub_sub_cancel] at cap
  have h := wall (q.reflect k) (fun p hp => (q.reflect_contained hK hp).1 2)
  rw [← cap, q.section_area_reflect] at h
  refine h.trans (add_le_add_right ?_ _)
  apply mul_le_mul_of_nonneg_left _ hb
  classical
  by_cases good : (q.reflect k).containsSquareAt r
  · simp [UnitCube.squareIndicator, good, q.containsSquareAt_of_reflect good]
  · simp only [UnitCube.squareIndicator, ite_eq_right good]
    split <;> norm_num

/-- Sum of cap volumes in the two layers perpendicular to one axis. -/
private theorem occupied_band_lt {ι : Type*} [Fintype ι] {x s r b : ℝ} {k : ℕ} (P : Packing ι x)
    (hx : 0 ≤ x) (hxk : x < k) (hk : 2 * s ≤ k) (hb : 0 ≤ b) (hbs : b < s)
    (hd : Pairwise fun a b => Disjoint (P.tile a).closedTile (P.tile b).closedTile)
    (wall : WallEstimate s r b) (i : Fin 3) :
    (∑ a, volume.real ((P.tile a).closedTile ∩ band k s i)) <
      2 * ((s - b) * (k : ℝ) ^ 2 + b * SquarePacking.strictPackingNumber k) := by
  let Q := packingInDirection P i
  have lift {q : UnitCube} (h : q.closedTile ⊆ container x) : q.closedTile ⊆ container k :=
    fun p hp => ⟨(h hp).1, fun j => ((h hp).2 j).trans hxk.le⟩
  have sep : Pairwise fun a b => Disjoint (Q.tile a).closedTile (Q.tile b).closedTile := by
    intro a b hab
    change Disjoint (UnitCube.closedTile (inDirection (P.tile a) i))
      (UnitCube.closedTile (inDirection (P.tile b) i))
    rw [closed_inDirection, closed_inDirection]
    exact (hd hab).preimage _
  have bound (z : ℝ) : (∑ a, ((s - b) * volume.real ((Q.tile a).sectionAt z) +
      b * (Q.tile a).squareIndicator z)) <
        (s - b) * (k : ℝ) ^ 2 + b * SquarePacking.strictPackingNumber k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left
      ((Q.sum_sectionArea_le hx sep z).trans_lt (pow_lt_pow_left₀ hxk hx (by decide : 2 ≠ 0)))
      (sub_pos.mpr hbs)) (mul_le_mul_of_nonneg_left (indicator_sum_le Q hx hxk sep z) hb)
  have lo (a : ι) := wall (Q.tile a) (fun _ hp => (Q.contained a hp).1 2)
  have hi (a : ι) := upper_estimate wall hb (Q.tile a) (lift (Q.contained a))
  simp_rw [band_volume_eq_caps _ hk (lift (P.contained _)) i, Finset.sum_add_distrib]
  apply (add_le_add (Finset.sum_le_sum (fun a _ => lo a))
    (Finset.sum_le_sum (fun a _ => hi a))).trans_lt
  exact (add_lt_add (bound r) (bound (k - r))).trans_eq (two_mul _).symm

/-- A local wall estimate yields a strict transfer of the two packing deficiencies.
Positive area weight retains strictness because the actual packing side is below `k`. -/
theorem deficiency_transfer_of_wall {s r b : ℝ} (wall : WallEstimate s r b)
    (hb : 0 ≤ b) (hbs : b < s) {k : ℕ} (hk : 0 < k) (hwidth : 2 * s ≤ k) :
    3 * b * ((SquarePacking.cStar k : ℝ) + 1) - 4 * s ^ 3 < (cStar k : ℝ) + 1 := by
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hxk⟩ := minimumSide_lt_iff.mp (minimumSide_strictPackingNumber hk)
  obtain ⟨y, hy, hyk, Q, hd⟩ := P.exists_closed_disjoint hx hxk
  have inc (a) : (Q.tile a).closedTile ⊆ container k := fun p hp =>
    ⟨(Q.contained a hp).1, fun j => ((Q.contained a hp).2 j).trans hyk.le⟩
  have lower := occupied_band_lower (hb.trans hbs.le) hwidth Q.tile inc hd
  simp only [Fintype.card_fin, Fin.sum_univ_three] at lower
  have upper := occupied_band_lt Q hy hyk hwidth hb hbs hd wall
  have d₂ : (k : ℝ) ^ 2 - SquarePacking.strictPackingNumber k =
      (SquarePacking.cStar k : ℝ) + 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_sub (SquarePacking.strictPackingNumber_le_sq k)]
    exact_mod_cast SquarePacking.packingDeficiency_eq_cStar_add_one hk
  have d₃ : (k : ℝ) ^ 3 - strictPackingNumber k = (cStar k : ℝ) + 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_sub (strictPackingNumber_le_cube k)]
    exact_mod_cast packingDeficiency_eq_cStar_add_one hk
  rw [← d₂, ← d₃]
  linarith only [lower, upper 0, upper 1, upper 2]

/-- Exact finite bound corresponding to the half-strip wall inequality. -/
theorem halfStrip_transfer_of_wall (wall : WallEstimate (1 / 2) (17 / 20) (25 / 62)) {k : ℕ}
    (hk : 2 ≤ k) : (75 * SquarePacking.cStar k + 44) / 62 ≤ cStar k := by
  have h := deficiency_transfer_of_wall wall (by norm_num) (by norm_num)
    (show 0 < k by omega) (by norm_num; exact_mod_cast (show 1 ≤ k by omega))
  have h' : 75 * SquarePacking.cStar k + 44 < 62 * (cStar k + 1) := by
    exact_mod_cast (show 75 * (SquarePacking.cStar k : ℝ) + 44 < 62 * ((cStar k : ℝ) + 1) by
      linarith only [h])
  omega

/-- Exact integer form of the one-plane transfer with leading coefficient `39/28`. -/
theorem onePlane_transfer_of_wall (wall : WallEstimate (17 / 20) (17 / 20) (13 / 28)) {k : ℕ}
    (hk : 2 ≤ k) :
    19500 * (SquarePacking.cStar k + 1) < 14000 * (cStar k + 1) + 34391 := by
  have h := deficiency_transfer_of_wall wall (by norm_num) (by norm_num)
    (show 0 < k by omega) (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
  exact_mod_cast (show 19500 * ((SquarePacking.cStar k : ℝ) + 1) <
    14000 * ((cStar k : ℝ) + 1) + 34391 by linarith only [h])

/-- From two planar deletions onward the half-strip estimate transfers at
least one more deletion to the cube. -/
theorem strict_of_halfStrip (wall : WallEstimate (1 / 2) (17 / 20) (25 / 62))
    {k : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ SquarePacking.cStar k) :
    SquarePacking.cStar k + 1 ≤ cStar k := by
  have h := halfStrip_transfer_of_wall wall hk
  omega

/-- A planar packing still requiring side `k` after `j ≥ 2` deletions gives
the same conclusion for one additional deletion in dimension three. -/
theorem minimumSide_of_halfStrip (wall : WallEstimate (1 / 2) (17 / 20) (25 / 62))
    {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k ^ 2)
    (hp : SquarePacking.minimumSide (k ^ 2 - j) = k) :
    minimumSide (k ^ 3 - (j + 1)) = k := by
  have h₂ : j ≤ SquarePacking.cStar k := Nat.le_findGreatest hjk hp
  have h₃ := strict_of_halfStrip wall hk (hj.trans h₂)
  have hlt : k ^ 2 < k ^ 3 := by
    rw [pow_succ k 2]
    exact lt_mul_of_one_lt_right (pow_pos (show 0 < k by omega) 2) (show 1 < k by omega)
  exact (le_cStar_iff (k := k) (c := j + 1) (by omega) (by omega)).mp (by omega)

open Filter in
/-- The one-plane estimate transfers the asymptotic coefficient. The planar
three-eighths theorem ensures the denominator tends to infinity. -/
theorem ratio_of_onePlane (wall : WallEstimate (17 / 20) (17 / 20) (13 / 28))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 39 / 28 - ε ≤ (cStar k : ℝ) / (SquarePacking.cStar k : ℝ) := by
  obtain ⟨c, hc, hp⟩ := SquarePacking.Deficiency.cStar_three_eighths
  have hg : Tendsto (fun k : ℕ => c * (k : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, hg.eventually_ge_atTop (3 / ε), hp] with k hk hgk hpk
  have hlarge := hgk.trans hpk
  have hpos : 0 < (SquarePacking.cStar k : ℝ) := (div_pos (by norm_num) hε).trans_le hlarge
  have hfinite : 19500 * ((SquarePacking.cStar k : ℝ) + 1) <
      14000 * ((cStar k : ℝ) + 1) + 34391 := by exact_mod_cast onePlane_transfer_of_wall wall hk
  apply (le_div_iff₀ hpos).mpr
  linarith only [hfinite, (div_le_iff₀ hε).mp hlarge]

end SixFace

end SquarePacking.CubePacking
