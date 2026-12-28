module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous signed clocks on the two principal bands
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}

theorem cap_from_bundle {b ε r ζ d : ℝ} {test}
    (h : Bundle (priced b) P δ ε r ζ d test) :
    1 / (rootScale L) ^ 2 ≤ δ ∧ δ ≤ slopeCutoffAngle := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,more,_⟩ := h
  obtain ⟨u,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu,side,_,_,_,_,_,_,lo,cap,_⟩ := more.1
  have eq : rootScale L = u := by
    rw [side,rootScale,← Real.rpow_natCast_mul (zero_le_one.trans hu)]
    norm_num
  rwa [eq,and_iff_left cap]

/-- The clearance, near-equality interval and narrow buffer are retained
on the sample perpendicular to the flow. -/
def ClockSection (P : Packing (Fin n) L L) (δ γ x a r σ B h ε : ℝ) (positive : Bool)
    (d : TransportDirection) (y l u : ℝ) :=
  y ∈ Icc (L / 8) (7 * L / 8) ∧ SmallBuffer P x a σ B (across d) y ∧
    Section P δ x a r σ (across d) y l u ∧ Clock P δ γ x a y l u h ε d positive

def ClockBoard (P : Packing (Fin n) L L) (δ γ x a r b B σ ε : ℝ) (positive : Bool) :=
  let d := γ * x ^ 6
  d ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)) ∧ HighAt P (2 * a) d ∧
  (∃ ζ ∈ Ioc 0 σ, ∃ e ∈ Ioc 0 σ, ∃ u v τ : ℝ, u ≤ a ∧
    P.waste ≤ (coefficientAt r + e) * L ^ (3 / 5 : ℝ) ∧
    Bundle (priced b) P δ e r ζ d (fun j _ _ _ bill =>
    Lines P.pinwheelCompletion δ j x a r u v τ (σ / 5) bill)) ∧
  ∀ h ∈ Icc 0 (x ^ 12), ∃ y l u z i j,
    ClockSection P δ γ x a r σ B h ε positive .vertical y l u ∧
    ClockSection P δ γ x a r σ B h ε positive .horizontal z i j ∧
    (z + L / 8 ≤ l ∨ u + L / 8 ≤ z)

/-- The signed width law (1). Choose any step up to x^12 before
choosing the cuts. One global sign works in both directions, and
the two spans on each cut have opposite time orientations. -/
theorem signed_width_law {r b B ε : ℝ} (hr : 0 < r) (hu : r < 1)
    (pb : 0 < b) (sb : 4 * b ≤ √(2 * optimizer r) / 2)
    (pB : 0 < B) (pe : 0 < ε) :
    ∃ σ > (0 : ℝ), σ ≤ ε ∧ ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ γ σ' : ℝ, ∃ positive : Bool, 0 < δ ∧ δ ≤ slopeCutoffAngle ∧
          0 < γ ∧ σ' ∈ Ioc 0 ε ∧ ClockBoard P δ γ x a r b B σ' ε positive := by
  let a := optimizer r
  have pa : 0 < a := optimizer_pos hu
  let η := min a ε / 4
  have pη : 0 < η := by unfold η; positivity
  have sa : 4 * η ≤ a := by unfold η; linarith [min_le_left a ε]
  have se : 4 * η ≤ ε := by unfold η; linarith [min_le_right a ε]
  have hm : 1 ≤ coefficientAt r + 1 := le_add_of_nonneg_left (mul_nonneg (by norm_num) pa.le)
  have cuts := clock_cut hm pa pe pη sa se
  let q := min (min ε (1 / 64)) (ε / 2 * (a / 2) ^ 2)
  have pq : 0 < q := by unfold q; positivity
  have sq : q ≤ 1 / 64 := (min_le_left ..).trans (min_le_right ..)
  have qe : q ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have fine : q ≤ ε / 2 * (a / 2) ^ 2 := min_le_right ..
  obtain ⟨σ,ps,le,setup⟩ := buffered_sections hr hu pb sb pB pq sq
  obtain ⟨σ',ps',sign⟩ := principal_sign hr hu pη
  refine ⟨min σ σ',lt_min ps ps',(min_le_left ..).trans (le.trans qe),?_⟩
  have grow := root_grows hr
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  filter_upwards [setup,sign,grow.eventually cuts,size.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 1),grow.eventually (eventually_ge_atTop (2 * √(2 * a))),
    grow.eventually (eventually_ge_atTop (4 * a / (√(2 * a) / 2)))]
    with k board fixed use large hx big wide
  intro L x a' n P three low
  have hl : 0 < L := zero_lt_one.trans_le large
  have px : 0 < x := zero_lt_one.trans_le hx
  have w {e} (h : min σ σ' ≤ e) :
      P.waste ≤ (coefficientAt r + e) * L ^ (3 / 5 : ℝ) :=
    low.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl h) (Real.rpow_nonneg hl.le _))
  obtain ⟨pos,angles⟩ := fixed P three (w (min_le_right ..))
  obtain ⟨δ,hp,_,choose,z,hd,high,info⟩ := board P three (w (min_le_left ..))
  obtain ⟨side,energy,_,_⟩ := root_laws large
  have wx : L ^ (1 / 5 : ℝ) = x ^ 6 := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  let γ := (P.tile z).inclination
  change γ * L ^ (1 / 5 : ℝ) ∈ _ at hd
  rw [wx] at hd
  rw [wx] at high info
  obtain ⟨ζ,hζ,u,v,τ,su,bundle⟩ := info
  obtain ⟨lo,cap⟩ := cap_from_bundle bundle
  obtain ⟨pg,nt,sep,sk,single⟩ := clock_angles pa hx big wide wx lo hd high
  have cost : P.waste ≤ (coefficientAt r + 1) * x ^ 18 := by
    rw [← show L ^ (3 / 5 : ℝ) = x ^ 18 from energy]
    exact w ((min_le_left ..).trans (le.trans (by linarith)))
  refine ⟨δ,γ,q,pos,hp,cap,pg,⟨pq,qe⟩,hd,high,
    ⟨ζ,hζ,σ,⟨ps,le⟩,u,v,τ,su,w (min_le_left ..),bundle⟩,?_⟩
  intro h step
  have clock := use side cost lo cap pg nt sep sk single step
  obtain ⟨Y,cy,row⟩ := clock .vertical
  obtain ⟨X,cx,col⟩ := clock .horizontal
  obtain ⟨y,hy,oy,by',l,s,sample,pick⟩ := choose Y cy
  obtain ⟨z',hz,oz,bz,far,i,j,sample'⟩ := pick X cx
  have inside : Icc (L / 8) (7 * L / 8) ⊆ Icc 0 L :=
    Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨y,l,s,z',i,j,⟨hy,by',sample,row y (inside hy) oy angles fine sample⟩,
    ⟨hz,bz,sample',col z' (inside hz) oz angles fine sample'⟩,far⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
