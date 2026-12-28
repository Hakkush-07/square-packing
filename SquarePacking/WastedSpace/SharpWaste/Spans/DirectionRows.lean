module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SectionBoard
public import SquarePacking.WastedSpace.SharpWaste.EligibleRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous fit and separation outside a single exceptional set

Take the inverse image in section coordinates before choosing the flow,
retained labels or short pieces.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

theorem direction_rows {M α : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e δ R : ℝ}, 0 < e → e ≤ 1 → 0 < δ → δ ≤ Real.pi / 8 → 0 < R → R ≤ 1 / e →
      ∀ d : TransportDirection, ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (C * P.waste / (R * e ^ 3)) ∧
        ∀ z ∈ rect L L, z ∉ S → transverseFlat P d M e α z →
        ∀ {T : ℝ}, (T + α) * e ≤ δ / 2 → (T + α) ^ 2 * e ≤ α →
          ‖capField P.pinwheelCompletion δ (d.physical z)‖ ∈ Icc (3 * α * e) (T * e) →
          TraceFit P d δ R α e z ∧
          ∀ p ∈ box z (M / e), ¬phaseFlat P.pinwheelCompletion d M e α (d.physical p) := by
  obtain ⟨A,pa,fit⟩ := short_traces hm ha sa
  obtain ⟨B,pb,sep⟩ := no_crossing hm ha sa
  refine ⟨A + B,by positivity,?_⟩
  intro n L P hl e δ R pe se hp hs pr sr d
  let Q := sectionBoard P d
  obtain ⟨U,mu,cu,good⟩ := fit Q hl pe se hp hs pr sr
  obtain ⟨V,mv,cv,away⟩ := sep Q hl pe se
  have pres := coords_volume L d
  refine ⟨coords L d ⁻¹' (U ∪ V),pres.measurable (mu.union mv),?_,?_⟩
  · have nw := Q.waste_nonneg hl hl
    rw [pres.measure_preimage (mu.union mv).nullMeasurableSet]
    apply (measure_union_le ..).trans
    apply (add_le_add cu cv).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul,add_div]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add le_rfl
    change B * Q.waste / e ^ 2 ≤ B * Q.waste / (R * e ^ 3)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right sr (by positivity : 0 ≤ e ^ 3)).trans_eq (by field_simp)
  intro z hz out flat T cut small band
  have h := coords_board d hz
  have near : coords L d z ∈ box 0 L := by
    rw [mem_box_iff]
    simpa [abs_of_nonneg h.1.1,abs_of_nonneg h.2.1] using
      (show (coords L d z).1 ≤ L ∧ (coords L d z).2 ≤ L from ⟨h.1.2,h.2.2⟩)
  rw [← coords_cap P] at band
  refine ⟨good _ near (fun h => out (Or.inl h)) flat cut small band,?_⟩
  intro p loc phase
  exact away (coords L d z) (fun h => out (Or.inr h)) flat hp hs cut band (coords L d p)
    (by rw [← mem_preimage,coords_box]; exact loc) (coords_flat hl d phase)

theorem direction_gap {ι : Type} {tile : ι → UnitSquare} {v : Point → ℝ} {s : ℝ}
    {F : TransverseFlow v s} {r M e α β a b j k R : ℝ} {d : TransportDirection}
    (keep : Retained tile d F r M e α β a b) {z : Point}
    (time : z.2 ∈ Icc s r) (pad : Icc (z.2 - 10 * M / e) (z.2 + 10 * M / e) ⊆ Icc s r)
    (away : ∀ p ∈ box z (M / e), ¬phaseFlat tile d M e α (d.physical p))
    (mem : z.1 ∈ Icc (F.position z.2 j) (F.position z.2 k))
    (len : F.position z.2 k - F.position z.2 j ≤ R)
    (short : R + (b - a) + β ≤ M / e) :
    ∀ t, Disjoint (Icc (F.position t j) (F.position t k))
      (Icc (F.position t a) (F.position t b)) := by
  obtain ⟨_,_,width,x,hx,flat⟩ := keep
  intro t
  rw [← section_image,← section_image]
  apply Set.disjoint_left.mpr
  rintro p ⟨u,hu,rfl⟩ ⟨y,hy,eq⟩
  obtain rfl := (F.bijective t).injective eq
  have mono := (F.strictMono_position z.2).monotone
  have w := (abs_le.mp (width _ time)).2
  apply away (F.position z.2 x,z.2) _ (flat z.2 pad)
  have h : |F.position z.2 x - z.1| ≤ M / e := by
    rw [abs_le]
    constructor <;> linarith only [w,short,len,mem.1,mem.2,mono hu.1,mono hu.2,mono hx.1,
      mono hx.2,mono hy.1,mono hy.2]
  exact mem_box_iff.mpr ⟨h,by simpa using (abs_nonneg _).trans h⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
