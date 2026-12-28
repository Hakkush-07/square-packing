module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Landing
public import SquarePacking.WastedSpace.SharpWaste.Gap.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Planar error for both signs of a transverse shift
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L δ s p b t A D h : ℝ} {P : Packing (Fin n) L L}

theorem single_velocity (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (pp : 0 < p) (single : SingleHigh P.pinwheelCompletion δ t p)
    (d : TransportDirection) (z : Point) :
    |d.sectionVelocity (capVelocity P.pinwheelCompletion δ) z| ≤ 4 * p := by
  let V := fun Q => max (-(4 * p)) (min (4 * p) (slopeWeight δ Q))
  have bound (Q) : |V Q| ≤ 4 * p := by
    exact abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have eq : V ∘ P.pinwheelCompletion = slopeWeight δ ∘ P.pinwheelCompletion := by
    funext i
    have small : (P.pinwheelCompletion i).inclination ≤ p :=
      (single.2.2 i).elim (fun a => a.trans single.2.1) Eq.le
    have le := abs_le.mp ((slopeWeight_le_cap hp hs (P.pinwheelCompletion i)).trans
      (mul_le_mul_of_nonneg_left ((min_le_left ..).trans small) (by norm_num)))
    simp only [Function.comp_apply,V,min_eq_right le.2,max_eq_right le.1]
  have vel := (smoothComponent_regular (P.pinwheelCompletion_disjoint hl hl)
    (by positivity) bound).2
  unfold smoothComponent at vel
  rw [eq] at vel
  cases d
  · simpa only [capVelocity,smoothComponent,TransportDirection.sectionVelocity,abs_neg] using vel z
  · simpa only [capVelocity,smoothComponent,TransportDirection.sectionVelocity] using vel z.swap

private theorem low_raw (nt : 0 ≤ t) (single : SingleHigh P.pinwheelCompletion δ t p)
    {z : Point} (ne : raw P.tile z ≠ p) : raw P.tile z ≤ t := by
  unfold raw at *
  by_cases hit : ∃ i, z ∈ (P.tile i).openTile
  · obtain ⟨i,hi⟩ := hit
    rw [tileField_of_mem P.tile P.disjoint _ hi] at ne ⊢
    exact (single.2.2 (.inl i)).resolve_right ne
  rw [tileField_of_outside _ _ (not_exists.mp hit)]
  exact nt

/-- The reading in the coordinates of the transverse flow. -/
def reading (V : ℝ → ℝ → ℝ) (p b : ℝ) (z : Point) :=
  (p - 2 * b) * truncate p b (V z.2 z.1)

/-- A single fee covers both signs. At a low neighbor the transverse
reading after the step is paid in full. At a high neighbor it suffices
to use the trivial upper bound. -/
def NeighborCost {v : Point → ℝ} (G : TransverseFlow v s)
    (g : Point → ℝ) (P : Packing (Fin n) L L) (j : Bool) (p D h : ℝ)
    (F : Point → ℝ≥0∞) :=
  ∀ a u z k : ℝ, |k| = h → |u - (a + k)| ≤ D →
    high P (axis j) p (u,z) ≠ 1 →
    ENNReal.ofReal (g (land G k (z,a))) ≤ F (a,z) + F (u,z)

theorem neighbor_cost :
    ∃ K J R : ℝ, 0 < K ∧ 0 < J ∧ 0 < R ∧
    ∀ {n : ℕ} {L δ s t p b A D h B : ℝ} {P : Packing (Fin n) L L} {j : Bool}
    {V : ℝ → ℝ → ℝ} {E : Point → ℝ≥0∞}
    (G : TransverseFlow ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
    ContDiff ℝ 1 ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) →
    0 ≤ L → 0 < δ → δ ≤ π / 8 → 0 ≤ t → t ≤ b → 2 * b < p →
    SingleHigh P.pinwheelCompletion δ t p → 4 * p ≤ A → 0 ≤ D → 0 ≤ h → 0 ≤ B →
    Measurable E → (∫⁻ z, E z) ≤ ENNReal.ofReal B →
    (∀ z : Point, above V (magnitude P.pinwheelCompletion δ (axis (!j))) z.2 z.1 ≤ E z) →
    ∃ F : Point → ℝ≥0∞, Measurable F ∧
      (∫⁻ z, F z) ≤ ENNReal.ofReal (J * P.waste + 2 * ((2 * (A * h) + 2 * D) *
        (K * P.waste) + (B + (p - 2 * b) * (h * (R * P.waste))))) ∧
      NeighborCost G (reading V p b) P j p D h F := by
  obtain ⟨K,pk,lines⟩ := packing_lines
  obtain ⟨J,pj,errors⟩ := raw_total
  obtain ⟨R,pr,flux⟩ := total_flux
  refine ⟨K,J,R,pk,pj,pr,?_⟩
  intro n L δ s t p b A D h B P j V E G hv hl hp hs nt tb sep single speed nd nh nb me ce err
  have pp : 0 < p := by linarith
  have na : 0 ≤ A := by linarith
  have vel := fun z => (single_velocity hl hp hs pp single (axis (!j)) z).trans speed
  obtain ⟨w,mw,tw,hor,vert⟩ := lines P hl hp hs (axis (!j))
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have st : Typical.Separated tile δ 1 0 0 0 :=
    fun i => ⟨(single.2.2 i).elim (fun a => a.trans (single.2.1.trans single.1))
      (fun a => a.trans_le single.1),.inr (by simpa using (tile i).inclination_nonneg)⟩
  let e := fun z => ENNReal.ofReal |(|signedField tile δ z| - raw P.tile z)|
  have m : Measurable e := ((contDiff_signedField tile hd hp).continuous.abs.measurable.sub
    (measurable_tileField _ P.disjoint _)).norm.ennreal_ofReal
  let U := e ∘ (axis j).physical
  have mu : Measurable U := m.comp (axis j).physical.continuous.measurable
  let W := landingFee G w E (p - 2*b) A D
  have mw' := landing_measurable G hv mw me (p - 2*b) A D
  have nw := P.waste_nonneg hl hl
  have nc := (sub_pos.mpr sep).le
  let T := (2 * (A * h) + 2 * D) * (K * P.waste) + (B + (p - 2*b) * (h * (R * P.waste)))
  have cost (k : ℝ) (hk : |k| = h) : (∫⁻ z, W k z) ≤ ENNReal.ofReal T := by
    apply (landing_total G hv mw me na nd _ _).trans
    rw [hk]
    refine (add_le_add (mul_le_mul_right tw _) (add_le_add ce
      (mul_le_mul_right (mul_le_mul_right (flux P hl hp hs (axis (!j))) _) _))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul nh,← ENNReal.ofReal_mul nc,
      ← ENNReal.ofReal_add nb (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ⟨fun z => U z + (W h z + W (-h) z),mu.add ((mw' _).add (mw' _)),?_,?_⟩
  · have cu : (∫⁻ z, U z) ≤ ENNReal.ofReal (J * P.waste) := by
      unfold U Function.comp
      rw [(axis j).lintegral_physical]
      exact errors P hl hp hs st
    rw [lintegral_add_left mu,lintegral_add_left (mw' h)]
    refine (add_le_add cu (add_le_add (cost h (abs_of_nonneg nh))
      (cost (-h) (by rw [abs_neg,abs_of_nonneg nh])))).trans ?_
    have nt' : 0 ≤ T := by unfold T; positivity
    rw [← ENNReal.ofReal_add nt' nt',← ENNReal.ofReal_add (by positivity) (by positivity),two_mul T]
  intro a u z k hk near low
  have ne : raw P.tile ((axis j).physical (u,z)) ≠ p := by
    intro eq
    exact low (by simp [high,highBit,eq])
  have swap : (axis (!j)).physical (z,u) = (axis j).physical (u,z) := by cases j <;> rfl
  have key := landing_low (G := G) (t := z) sep ((low_raw nt single ne).trans tb) hor vert na vel
    near err
  unfold tile at st
  simp only [magnitude,swap,st.norm hs] at key
  apply key.trans
  refine add_le_add (le_add_left ?_) (le_add_right le_rfl)
  rcases (abs_eq nh).mp hk with rfl | eq
  · exact le_add_right le_rfl
  rw [eq]
  exact le_add_left le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
