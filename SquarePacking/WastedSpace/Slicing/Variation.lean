module

public import SquarePacking.Geometry.AngularEnergy

/-! # Variation along a line

A jump bound with a monotone surcharge can be refined by subtracting
every constant piece from the length being charged. The pieces need
not be disjoint. This lets the four exterior half-planes overlap.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.Slicing

open MeasureTheory Set Real
open scoped ENNReal

def length (G : Set ℝ) (x y : ℝ) := volume.real (Ioc x y ∩ G)

private theorem add_length {G : Set ℝ} (m : MeasurableSet G)
    {x y z : ℝ} (a : x ≤ y) (b : y ≤ z) :
    length G x y + length G y z = length G x z := by
  have dis : Disjoint (Ioc x y ∩ G) (Ioc y z ∩ G) :=
    disjoint_left.mpr fun _ h k => k.1.1.not_ge h.1.2
  unfold length
  rw [← measureReal_union dis (measurableSet_Ioc.inter m)
       (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)
       (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne),
    ← union_inter_distrib_right,Ioc_union_Ioc_eq_Ioc a b]

private theorem length_bound {G : Set ℝ} {x y : ℝ} (h : x ≤ y) :
    length G x y ≤ y - x :=
  (measureReal_mono inter_subset_left measure_Ioc_lt_top.ne).trans_eq (volume_real_Ioc_of_le h)

private theorem cut {G S : Set ℝ}
    {a b : ℝ} (h : ∀ x ∈ Ioo a b, x ∉ S) :
    length G a b ≤ length (G \ S) a b := by
  have sub : Ioc a b ∩ G ⊆ (Ioc a b ∩ (G \ S)) ∪ {b} := by
    rintro x ⟨hx,hg⟩
    rcases hx.2.eq_or_lt with rfl | lt
    · exact Or.inr rfl
    exact Or.inl ⟨hx,hg,h x ⟨hx.1,lt⟩⟩
  have f : volume (Ioc a b ∩ (G \ S)) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne
  refine (measureReal_mono sub (measure_union_ne_top f (by simp))).trans ?_
  simpa [length,measureReal_def] using measureReal_union_le (μ := volume) (Ioc a b ∩ (G \ S)) {b}

variable {ι : Type*} {S : ι → Set ℝ} {v : ι → ℝ} {P : ℝ → ℝ}

def Controls (S : ι → Set ℝ) (v : ι → ℝ) (P : ℝ → ℝ) (G : Set ℝ) :=
  ∀ ⦃i j : ι⦄ ⦃x y⦄, x ∈ S i → y ∈ S j → x ≤ y →
    |v i - v j| ≤ P y - P x + 16 * length G x y

private theorem remove_one {G : Set ℝ} (m : MeasurableSet G)
    (ms : ∀ i, MeasurableSet (S i)) (mono : Monotone P)
    (bound : Controls S v P G) (k : ι) : Controls S v P (G \ S k) := by
  intro i j x y xi yj le
  let A := Ioc x y ∩ S k
  by_cases ha : A.Nonempty
  swap
  · have l := cut (G := G) (S := S k) (a := x) (b := y)
      (fun z hz h => ha ⟨z,⟨hz.1,hz.2.le⟩,h⟩)
    linarith [bound xi yj le]
  let a := sInf A
  let b := sSup A
  have inf : IsGLB A a := isGLB_csInf ha ⟨x,fun _ h => h.1.1.le⟩
  have sup : IsLUB A b := isLUB_csSup ha ⟨y,fun _ h => h.1.2⟩
  have xa : x ≤ a := inf.2 (fun _ h => h.1.1.le)
  have by' : b ≤ y := sup.2 (fun _ h => h.1.2)
  have ab := (inf.1 ha.choose_spec).trans (sup.1 ha.choose_spec)
  have l := cut (G := G) (S := S k) (a := x) (b := a) (fun z hz h =>
    hz.2.not_ge (inf.1 (show z ∈ A from ⟨⟨hz.1,hz.2.le.trans (ab.trans by')⟩,h⟩)))
  have r := cut (G := G) (S := S k) (a := b) (b := y) (fun z hz h =>
    hz.1.not_ge (sup.1 (show z ∈ A from ⟨⟨lt_of_le_of_lt (xa.trans ab) hz.1,hz.2.le⟩,h⟩)))
  have mr := m.diff (ms k)
  have budget : length G x a + length G b y ≤ length (G \ S k) x y := by
    have pos : 0 ≤ length (G \ S k) a b := measureReal_nonneg
    linarith only [l,r,pos,add_length mr xa ab,add_length mr (xa.trans ab) by']
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨u,hu,au,ua⟩ := inf.exists_between (show a < a + ε / 32 by linarith)
  obtain ⟨w,hw,bw,_⟩ := sup.exists_between (show b - ε / 32 < b by linarith)
  let z := max u w
  have hz : z ∈ A := by unfold z; rcases max_choice u w with h|h <;> rw [h] <;> assumption
  have zb : z ≤ b := sup.1 hz
  have wz : w ≤ z := le_max_right _ _
  have tri := abs_sub_le (v i) (v k) (v j)
  have lo := bound xi hu.2 hu.1.1.le
  have hi := bound hz.2 yj hz.1.2
  linarith only [tri,lo,hi,mono (show u ≤ z from le_max_left _ _),budget,
    add_length m xa au,add_length m zb by',length_bound (G := G) au,
    length_bound (G := G) zb,wz,ua,bw]

theorem remove_all [Finite ι] (ms : ∀ i, MeasurableSet (S i)) (mono : Monotone P)
    (direct : ∀ ⦃i j x y⦄, x ∈ S i → y ∈ S j → x ≤ y →
      |v i - v j| ≤ P y - P x + 16 * (y - x)) :
    Controls S v P (⋃ i, S i)ᶜ := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Controls S v P (⋃ i ∈ s, S i)ᶜ by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro i j x y hx hy h
    simpa [length,volume_real_Ioc_of_le h] using direct hx hy h
  | @insert k s _ ih =>
    rw [Finset.set_biUnion_insert,compl_union,inter_comm,← sdiff_eq]
    exact remove_one (MeasurableSet.biUnion (Finset.countable_toSet _) (fun i _ => ms i)).compl
      ms mono ih k

/-- The cumulative budget increases by at least every visible jump. -/
theorem cumulative {G : Set ℝ} (mg : MeasurableSet G) (fin : volume G ≠ ⊤)
    (mono : Monotone P) (bound : Controls S v P G) {B : ℝ}
    (lo : ∀ x, 0 ≤ P x) (hi : ∀ x, P x ≤ B) :
    ∃ H : ℝ → ℝ, Monotone H ∧ (∀ x, 0 ≤ H x ∧ H x ≤ B + 16 * volume.real G) ∧
      ∀ ⦃i j x y⦄, x ∈ S i → y ∈ S j → x ≤ y → |v i - v j| ≤ H y - H x := by
  let M (x : ℝ) := volume.real (Iic x ∩ G)
  have f (x : ℝ) : volume (Iic x ∩ G) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right fin
  refine ⟨fun x => P x + 16 * M x,?_,?_,?_⟩
  · intro x y h
    exact add_le_add (mono h) (mul_le_mul_of_nonneg_left
      (measureReal_mono (inter_subset_inter_left _ (Iic_subset_Iic.mpr h)) (f y)) (by norm_num))
  · intro x
    exact ⟨add_nonneg (lo x) (mul_nonneg (by norm_num) measureReal_nonneg),
      add_le_add (hi x) (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right fin)
        (by norm_num))⟩
  intro i j x y hx hy h
  have eq : M y - M x = length G x y := by
    have e : (Iic y ∩ G) \ (Iic x ∩ G) = Ioc x y ∩ G := by
      ext t; simp only [mem_sdiff,mem_inter_iff,mem_Iic,mem_Ioc]; grind
    unfold M length
    rw [← measureReal_sdiff (inter_subset_inter_left _ (Iic_subset_Iic.mpr h))
      (measurableSet_Iic.inter mg) (f y),e]
  linarith only [eq,bound hx hy h]

end SquarePacking.WastedSpace.Slicing
