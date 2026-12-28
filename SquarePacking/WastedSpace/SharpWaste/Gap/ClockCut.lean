module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockTrace
public import SquarePacking.WastedSpace.SharpWaste.Gap.CutChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common signed clock on either side of the principal cut
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {a η q ε l u : ℝ} {positive : Bool}

/-- The same excluded heights work in both spans. The flow may be
based at any earlier time, in particular at the anchor of the windows. -/
def Clock (P : Packing (Fin n) L L) (δ γ x a y l u h ε : ℝ)
    (d : TransportDirection) (positive : Bool) :=
  ∀ {s : ℝ} (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
    s ≤ -5 → ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (ε * x ^ 24) ∧
    ∀ z ∈ Icc l u, z ∉ U → Ticks P d F γ y z h (a / x ^ 12) ε positive

private theorem trace_range {v : ℝ} (px : 0 < x) (pa : 0 < a) (sm : 4 * η ≤ a)
    (fit : |v - directed positive (a / x ^ 12)| ≤ 2 * η / x ^ 12) :
    |v| ∈ Icc (min (a / 2) 1 / x ^ 12) (2 * a / x ^ 12) := by
  have eq : |directed positive (a / x ^ 12)| = a / x ^ 12 := by
    cases positive <;> simp [directed,abs_of_pos (by positivity : 0 < a / x ^ 12)]
  have h := (abs_abs_sub_abs_le v _).trans fit
  rw [eq,abs_le] at h
  have b := div_le_div_of_nonneg_right sm (by positivity : 0 ≤ x ^ 12)
  refine ⟨(div_le_div_of_nonneg_right (min_le_left ..) (by positivity)).trans ?_,?_⟩ <;>
    simp only [div_eq_mul_inv] at b h ⊢ <;>
    linarith [show 0 ≤ a * (x ^ 12)⁻¹ by positivity]

private theorem trim (x L : ℝ) (px : 0 < x) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (4 * x ^ 21) ∧
      ∀ z ∈ Icc 0 L, z ∉ X → z ∈ Icc (2 * x ^ 21) (L - 2 * x ^ 21) := by
  refine ⟨Icc 0 (2 * x ^ 21) ∪ Icc (L - 2 * x ^ 21) L,
    measurableSet_Icc.union measurableSet_Icc,(measure_union_le ..).trans ?_,?_⟩
  · rw [volume_Icc,volume_Icc,sub_zero,sub_sub_cancel,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact fun _ hz out => ⟨le_of_not_ge fun m => out (.inl ⟨hz.1,m⟩),
    le_of_not_ge fun m => out (.inr ⟨m,hz.2⟩)⟩

theorem clock_cut {M : ℝ} (hm : 1 ≤ M) (pa : 0 < a) (pe : 0 < ε) (pη : 0 < η)
    (sa : 4 * η ≤ a) (se : 4 * η ≤ ε) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {L δ γ t h : ℝ} {P : Packing (Fin n) L L},
    L = x ^ 30 → P.waste ≤ M * x ^ 18 → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
    0 < γ → 0 ≤ t → 2 * t ≤ γ → (t + γ ^ 2) * x ^ 12 ≤ 10 * a →
    SingleHigh P.pinwheelCompletion δ t γ → h ∈ Icc 0 (x ^ 12) →
    ∀ d : TransportDirection, ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (L / 64) ∧
    ∀ y ∈ Icc 0 L, y ∉ Y → ∀ {positive : Bool}, PrincipalSign P x a η positive →
    ∀ {l u r σ : ℝ}, σ ≤ ε / 2 * (a / 2) ^ 2 → Section P δ x a r σ (across d) y l u →
      Clock P δ γ x a y l u h ε d positive := by
  let b := (1 : ℝ) / 128
  have pb : 0 < b := by norm_num [b]
  have pm := zero_lt_one.trans_le hm
  have p := phase_sections pb hm (show 0 < 2 * a by positivity)
    (lt_min (half_pos pa) zero_lt_one) (min_le_right ..)
  filter_upwards [p, trace_sections (M := M) pa pη pb,clock_paths pm (show 0 < 10*a by positivity),
    eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (18 / ε)]
      with x phases lines paths hx big
  intro n L δ γ t h P side waste lo cap pg nt sep size single step d
  subst L
  have px := zero_lt_one.trans_le hx
  have hl : 0 ≤ x ^ 30 := by positivity
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have st : Typical.Separated P.pinwheelCompletion δ 1 0 0 0 :=
    fun i => ⟨(single.2.2 i).elim (fun h => h.trans (single.2.1.trans single.1))
      (fun h => h.trans_le single.1),
      .inr (by simpa using (P.pinwheelCompletion i).inclination_nonneg)⟩
  obtain ⟨Y,cy,first⟩ := phases P waste lo cap
    (show |h| ≤ x ^ 12 by rw [abs_of_nonneg step.1]; exact step.2) (across d)
  obtain ⟨X,cx,second⟩ := lines hl waste lo hs (across d)
  refine ⟨Y ∪ X,(measure_union_le ..).trans ((add_le_add cy cx).trans ?_),?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold b; linarith)
  intro y hy out pos angles l u r σ small sample s F start
  obtain ⟨V,mv,cv,cross⟩ := first y hy fun m => out (.inl m)
  obtain ⟨Z,mz,cz,signed⟩ := second y fun m => out (.inr m)
  obtain ⟨_,nl,_,su,_,_,fit,_⟩ := sample
  have rawM : Measurable (fun z : ℝ => raw P.tile ((across d).physical (y,z))) :=
    (measurable_tileField P.tile P.disjoint (fun i => (P.tile i).inclination)).comp
      ((across d).physical.continuous.measurable.comp (measurable_const.prodMk measurable_id'))
  obtain ⟨J,mj,cj,tiles⟩ := principal_tiles rawM pa px (half_pos pe) small fit
  obtain ⟨U,mu,cu,good⟩ := paths hl waste lo cap pg nt sep size single F start le_rfl y hy h step
  obtain ⟨T,mt,ct,inside⟩ := trim x (x ^ 30) px
  refine ⟨V ∪ Z ∪ J ∪ U ∪ T,(((mv.union mz).union mj).union mu).union mt,?_,?_⟩
  · have cc := (measure_union_le ..).trans (add_le_add cv cz)
    have c' := (measure_union_le ..).trans (add_le_add cc cj)
    have c'' := (measure_union_le ..).trans (add_le_add c' cu)
    apply (measure_union_le ..).trans ((add_le_add c'' ct).trans ?_)
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have k := (div_le_iff₀ pe).mp (big.trans (le_self_pow₀ hx (by decide : 3 ≠ 0)))
    linarith only [mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ x ^ 21)]
  intro z hz keep
  simp only [mem_union,not_or] at keep
  obtain ⟨⟨⟨⟨v,z'⟩,j⟩,w⟩,t'⟩ := keep
  have on := Icc_subset_Icc nl su hz
  have target := signed _ z' angles (tiles _ hz j)
  have span := trace_range px pa sa target
  have hit := cross z on v (by simpa only [magnitude,st.norm hs,traceLine] using span)
  have rate : 2 / x ^ 2 + h * (2 * η / x ^ 12) ≤ ε := by
    have h₁ : 2 / x ^ 2 ≤ ε / 2 := by
      have q := (div_le_iff₀ pe).mp (big.trans (le_self_pow₀ hx (by decide : 2 ≠ 0)))
      field_simp
      linarith
    have h₂ := mul_le_mul_of_nonneg_right step.2 (by positivity : 0 ≤ 2 * η / x ^ 12)
    rw [mul_div_cancel₀ _ (by positivity)] at h₂
    linarith
  intro right
  obtain ⟨k,bound⟩ := good z (inside _ on t') w target hit right
  exact ⟨k,bound.trans rate⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
