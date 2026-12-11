module

public import SquarePacking.HypercubePacking.WallGap
public import SquarePacking.HypercubePacking.LocalWaste
public import SquarePacking.HypercubePacking.WallFrame

/-! # Coordinates and interior points for the local wall argument -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking

variable {m d : ℕ}

/-- Physical coordinates of a point in a translated chart whose first axis
is the wall normal `i`. -/
def wallChart (i : Fin (m + 1)) (o v : Point (m + 1)) : Point (m + 1) :=
  fun k => o k + v (Equiv.swap 0 i k)

theorem measurePreserving_wallChart (i : Fin (m + 1)) (o : Point (m + 1)) :
    MeasurePreserving (wallChart i o) := by
  let e := Equiv.swap 0 i
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) e)
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) e :
      Point (m + 1) → Point (m + 1)) = fun v k => v (Equiv.swap 0 i k) := by
    funext v k
    obtain ⟨l,rfl⟩ := e.surjective k
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [e]
  rw [he] at h
  exact (measurePreserving_add_left volume o).comp h

namespace UnitCube

def inWallChart (q : UnitCube (m + 1)) (i : Fin (m + 1)) (o : Point (m + 1)) :
    UnitCube (m + 1) where
  center k := q.center (Equiv.swap 0 i k) - o (Equiv.swap 0 i k)
  orientation := q.orientation.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i))

theorem frame_inWallChart (q : UnitCube (m + 1)) (i : Fin (m + 1)) (o v : Point (m + 1)) :
    (q.inWallChart i o).frame v = q.frame (fun k => v (Equiv.swap 0 i k)) := by
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)
  have hE : E.symm (WithLp.toLp 2 v) = WithLp.toLp 2 (fun k => v (Equiv.swap 0 i k)) := by
    ext k
    simp [E,Equiv.piCongrLeft'_apply]
  change (q.orientation.symm (E.symm (WithLp.toLp 2 v))).ofLp = _
  rw [hE]; rfl

theorem coord_inWallChart (q : UnitCube (m + 1)) (i : Fin (m + 1)) (o v : Point (m + 1)) :
    (q.inWallChart i o).coord v = q.coord (wallChart i o v) := by
  rw [coord,q.frame_inWallChart,coord]
  apply congrArg q.frame
  funext k
  simp [inWallChart,wallChart]; ring

theorem closedTile_inWallChart (q : UnitCube (m + 1)) (i : Fin (m + 1)) (o : Point (m + 1)) :
    (q.inWallChart i o).closedTile = wallChart i o ⁻¹' q.closedTile := by
  ext p; simp [mem_closedTile, q.coord_inWallChart]

theorem openTile_inWallChart (q : UnitCube (m + 1)) (i : Fin (m + 1)) (o : Point (m + 1)) :
    (q.inWallChart i o).openTile = wallChart i o ⁻¹' q.openTile := by
  ext p; simp [mem_openTile, q.coord_inWallChart]

theorem heightRow_zero_inWallChart (q : UnitCube (m + 1)) (i : Fin (m + 1)) (o : Point (m + 1)) :
    (q.inWallChart i o).heightRow 0 = q.heightRow i := by
  have he : (fun k : Fin (m + 1) => (Pi.single 0 (1:ℝ) : Point (m + 1)) (Equiv.swap 0 i k)) =
      Pi.single i 1 := by
    funext k
    have hh : Equiv.swap 0 i k = 0 ↔ k = i := by
      exact ⟨fun h => (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm),
        fun h => h ▸ Equiv.swap_apply_right 0 i⟩
    simp [Pi.single_apply,hh]
  rw [heightRow, q.frame_inWallChart, he]
  rfl

theorem wallHeight_inWallChart (q : UnitCube (m + 1)) (i j : Fin (m + 1)) (o : Point (m + 1))
    (ho : o i = 0) : (q.inWallChart i o).wallHeight 0 j = q.wallHeight i j := by
  simp only [wallHeight, heightRow_zero_inWallChart]
  simp [inWallChart,ho]

theorem abs_displacement_le {q : UnitCube d} {p : Point d} (hp : p ∈ q.closedTile) (k : Fin d) :
    |p k-q.center k| ≤ (d:ℝ)/2 := by
  rw [q.height_from_coord]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, (1/2 : ℝ) := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (q.abs_heightRow_le_one k j)).trans
        (mem_closedTile.mp hp j)
    _ = _ := by simp; ring

end UnitCube

/-- Pull a point slightly towards the tile center to gain a uniform amount
of room on every facet. The physical point moves by at most one sixteenth. -/
theorem exists_interior_wall_point (q : UnitCube d) {p : Point d} (hp : p ∈ q.closedTile) :
    ∃ v : Point d, (∀ k, |v k-p k| ≤ 1/16) ∧
      ∀ j, |q.coord v j| ≤ 1/2 - 1/(32*((d:ℝ)+1)) := by
  let ratio : ℝ := 1/(16*((d:ℝ)+1))
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hratio : 0 < ratio := by dsimp [ratio]; positivity
  have hratio' : ratio ≤ 1 := by dsimp [ratio]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  let v := p + ratio • (q.center-p)
  refine ⟨v,fun k => ?_,fun j => ?_⟩
  · change |p k+ratio*(q.center k-p k)-p k| ≤ _
    rw [show p k+ratio*(q.center k-p k)-p k = ratio*(q.center k-p k) by ring,abs_mul,
      abs_of_pos hratio,abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left (UnitCube.abs_displacement_le hp k) hratio.le).trans
    dsimp [ratio]; field_simp; linarith
  · have hv : q.coord v = (1-ratio) • q.coord p := by
      rw [q.coord_add_smul, show q.center-p = -(p-q.center) by abel,map_neg,sub_smul,one_smul]
      simp [UnitCube.coord,sub_eq_add_neg]
    rw [hv,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hratio')]
    apply (mul_le_mul_of_nonneg_left (UnitCube.mem_closedTile.mp hp j)
      (sub_nonneg.mpr hratio')).trans
    dsimp [ratio]; field_simp; ring_nf; rfl

private def wallMargin (d : ℕ) : ℝ := 1 / (32 * ((d : ℝ) + 1))

private def wallRadius (d : ℕ) : ℝ := wallMargin d / ((d : ℝ) + 1)

/-- A tile that meets the middle half of the wall layer supplies a cylinder
inside the container, with a marked point uniformly inside the tile. -/
private theorem exists_wall_chart {x : ℝ} (hx : 1 ≤ x) (q : UnitCube (m + 1))
    (hq : q.closedTile ⊆ container (m + 1) x) (i : Fin (m + 1))
    {p : Point (m + 1)} (hp : p ∈ q.closedTile) (hi : p i ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ (o : Point (m + 1)) (z : ℝ), o i = 0 ∧ z ∈ Icc (0 : ℝ) 1 ∧
      (∀ j, |(q.inWallChart i o).coord (Fin.cons z (0 : Point m)) j| ≤
        1 / 2 - wallMargin (m + 1)) ∧
      (∀ k, |o k - q.center k| ≤ ((m + 1 : ℕ) : ℝ) / 2 + 1) ∧
      ∀ y ∈ wallCylinder (Metric.ball 0 (wallRadius (m + 1))),
        wallChart i o y ∈ container (m + 1) x ∧ ∀ k, |wallChart i o y k - o k| ≤ 1 := by
  let D : ℝ := (m + 1 : ℕ)
  let μ := wallMargin (m + 1)
  let ρ := wallRadius (m + 1)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hμ : 0 < μ := by dsimp [μ, wallMargin]; positivity
  have hρ : 0 < ρ := by dsimp [ρ, wallRadius]; positivity
  have hρμ : D * ρ ≤ μ := by
    change D * (μ / (D + 1)) ≤ μ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have hρ₁ : ρ ≤ 1 := by
    change (1 / (32 * (D + 1))) / (D + 1) ≤ 1
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg D]
  obtain ⟨v, hvp, hv⟩ := exists_interior_wall_point q hp
  let z := v i
  let e := Equiv.swap 0 i
  let base : Point (m + 1) := Fin.cons z 0
  let o : Point (m + 1) := fun k => v k - base (e k)
  have ho : o i = 0 := by simp [o, base, e, z]
  have hz : z ∈ Icc (0 : ℝ) 1 := by
    have h := abs_le.mp (hvp i)
    dsimp [z]; constructor <;> linarith [hi.1, hi.2]
  have hb : wallChart i o base = v := by ext k; simp [wallChart, o, e]
  have hvq : v ∈ q.closedTile := UnitCube.mem_closedTile.mpr fun j => (hv j).trans
    (sub_le_self _ hμ.le)
  refine ⟨o, z, ho, hz, ?_, ?_, ?_⟩
  · intro j; rw [q.coord_inWallChart]; change |q.coord (wallChart i o base) j| ≤ _
    rw [hb]; exact hv j
  · intro k
    have hb₁ (l : Fin (m + 1)) : |base l| ≤ 1 := by
      refine Fin.cases (by simpa [base, abs_of_nonneg hz.1] using hz.2) (fun j => ?_) l
      simp [base]
    have ht := abs_sub (v k - q.center k) (base (e k))
    change |v k - base (e k) - q.center k| ≤ _
    rw [sub_right_comm]
    linarith [UnitCube.abs_displacement_le hvq k, hb₁ (e k)]
  · intro y hy
    have ht : ∀ l : Fin m, |y l.succ| ≤ ρ := by
      have h : ‖Fin.tail y‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hy.2
      exact fun l => (norm_le_pi_norm (Fin.tail y) l).trans h.le
    have hnorm (k : Fin (m + 1)) : |y k| ≤ 1 := by
      refine Fin.cases (by rw [abs_of_pos hy.1.1]; exact hy.1.2.le) (fun l => (ht l).trans hρ₁) k
    let liftY : Point (m + 1) := Fin.cons z (Fin.tail y)
    let b := wallChart i o liftY
    have hdiff (k : Fin (m + 1)) : |(b - v) k| ≤ ρ := by
      change |v k - base (e k) + liftY (e k) - v k| ≤ ρ
      rw [show v k - base (e k) + liftY (e k) - v k = liftY (e k) - base (e k) by ring]
      exact Fin.cases (by simpa [liftY, base] using hρ.le)
        (fun l => by simpa [liftY, base, Fin.tail] using ht l) (e k)
    have hbq : b ∈ q.closedTile := by
      apply UnitCube.mem_closedTile.mpr
      have he : q.coord b = q.coord v + q.frame (b - v) := by
        simp only [UnitCube.coord, ← map_add]; congr 1; abel
      intro j
      rw [he, Pi.add_apply]
      have h₁ : |q.coord v j| ≤ 1 / 2 - μ := hv j
      have h₂ : |q.frame (b - v) j| ≤ D * ρ := q.abs_frame_le_of_coords hdiff j
      exact (abs_add_le ..).trans (by linarith only [h₁, h₂, hρμ])
    have hoff (k : Fin (m + 1)) (hk : k ≠ i) : wallChart i o y k = b k := by
      have hk' : e k ≠ 0 := fun h => hk (e.injective (h.trans (Equiv.swap_apply_right 0 i).symm))
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hk'
      change o k + y (e k) = o k + liftY (e k)
      rw [← hl]; rfl
    have hwall : wallChart i o y i = y 0 := by simp [wallChart, ho]
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k => ?_⟩
    · by_cases hk : k = i
      · subst k; change 0 ≤ wallChart i o y i; rw [hwall]; exact hy.1.1.le
      · change 0 ≤ wallChart i o y k; rw [hoff k hk]; exact (hq hbq).1 k
    · by_cases hk : k = i
      · subst k; change wallChart i o y i ≤ x; rw [hwall]; exact hy.1.2.le.trans hx
      · change wallChart i o y k ≤ x; rw [hoff k hk]; exact (hq hbq).2 k
    · simpa [wallChart] using hnorm (e k)

private theorem marked_enumeration {α : Type*} [DecidableEq α] (s : Finset α) {w : α}
    (hw : w ∈ s) : ∃ f : Fin ((s.erase w).card + 1) → α, f 0 = w ∧
      Function.Injective f ∧ ∀ a, (∃ l, f l = a) ↔ a ∈ s := by
  classical
  let e := (s.erase w).equivFin.symm
  let g : Fin (s.erase w).card → α := fun l => (e l).val
  refine ⟨Fin.cons w g, rfl,
    Fin.cons_injective_iff.mpr ⟨?_, Subtype.val_injective.comp e.injective⟩,
    fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨l, hl⟩
    exact (Finset.mem_erase.mp (e l).property).1 hl
  · rintro ⟨l, rfl⟩
    exact Fin.cases (by simpa using hw) (fun j => (Finset.mem_erase.mp (e j).property).2) l
  · intro ha
    by_cases h : a = w
    · exact ⟨0, h.symm⟩
    · let a' : s.erase w := ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩⟩
      exact ⟨(e.symm a').succ, by simp [g, a']⟩

/-- A tile that meets the middle half of a coordinate wall layer and has no
nearly seated facet forces a positive amount of unused volume nearby. The
lower bound is uniform in the side, the wall and the number of tiles. -/
theorem uniform_local_wall_gap (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {x : ℝ}, 1 ≤ x → ∀ {n : ℕ} (P : Packing (m + 1) (Fin n) x)
      (w : Fin n) (i : Fin (m + 1)) (p : Point (m + 1)), p ∈ (P.tile w).closedTile →
      p i ∈ Icc (1 / 4 : ℝ) (3 / 4) → (∀ j, ε ≤ (P.tile w).wallHeight i j) →
      η ≤ volume.real (centerBox (P.tile w).center (((m + 1 : ℕ) : ℝ) + 2) ∩ P.uncovered) := by
  classical
  let D : ℝ := (m + 1 : ℕ)
  let R := D + 2
  let U := Metric.ball (0 : Point m) (wallRadius (m + 1))
  let bound := ENNReal.ofReal (2 * (R + Real.sqrt (m + 1 : ℕ) / 2)) ^ (m + 1)
  let M := ⌊bound.toReal⌋₊
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hU : (0 : Point m) ∈ U := Metric.mem_ball_self (by
    dsimp [wallRadius, wallMargin]; positivity)
  have hμ : 0 < wallMargin (m + 1) := by unfold wallMargin; positivity
  choose η ηpos hg using fun l : Fin (M + 1) =>
    uniform_wall_gap l.val U Metric.isOpen_ball hU R hε hμ
  obtain ⟨l₀, _, hmin⟩ := Finset.exists_min_image Finset.univ η Finset.univ_nonempty
  refine ⟨η l₀, ηpos _, fun {x} hx {n} P w i p hp hi hbad => ?_⟩
  obtain ⟨o, z, ho, hz, hmark, hw, hcyl⟩ :=
    exists_wall_chart hx (P.tile w) (P.contained w) i hp hi
  let s := Finset.univ.filter fun a => o ∈ centerBox (P.tile a).center R
  have hsel (a : Fin n) : a ∈ s ↔ o ∈ centerBox (P.tile a).center R := by simp [s]
  have hws : w ∈ s := (hsel w).mpr (mem_centerBox.mpr fun k => (hw k).trans (by
    change D / 2 + 1 ≤ D + 2; linarith))
  have hcount : s.card ≤ M := by
    apply Nat.le_floor
    have hfin : bound ≠ ⊤ := by dsimp [bound]; finiteness
    simpa using ENNReal.toReal_mono hfin
      (P.centerBox_multiplicity_le o R s fun a ha => (hsel a).mp ha)
  let N := (s.erase w).card
  let l : Fin (M + 1) := ⟨N, by have h : N ≤ s.card := Finset.card_erase_le; omega⟩
  obtain ⟨f, hf, hinj, hrange⟩ := marked_enumeration s hws
  let Q (a : Fin (N + 1)) := (P.tile (f a)).inWallChart i o
  have hcb (a) : (Q a).center ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro k
    have h := mem_centerBox.mp ((hsel _).mp ((hrange _).mp ⟨a, rfl⟩)) (Equiv.swap 0 i k)
    simpa only [Q, UnitCube.inWallChart, Real.norm_eq_abs, abs_sub_comm] using h
  have hfloor (a) (y : Point (m + 1)) (hy : y ∈ (Q a).closedTile) : 0 ≤ y 0 := by
    simp only [Q, UnitCube.closedTile_inWallChart, Set.mem_preimage] at hy
    have h : 0 ≤ wallChart i o y i := (P.contained _ hy).1 i
    simpa [wallChart, ho] using h
  have hdis : Pairwise fun a b => Disjoint (Q a).openTile (Q b).openTile := by
    intro a b hab
    simp only [Q, UnitCube.openTile_inWallChart]
    exact (P.disjoint (hinj.ne hab)).preimage _
  have hgap := hg l Q z hz hcb hfloor hdis (by simpa only [Q, hf] using hmark)
    (fun j => by simpa only [Q, hf, UnitCube.wallHeight_inWallChart _ _ _ _ ho] using hbad j)
  let V := centerBox (P.tile w).center R ∩ P.uncovered
  have inc : wallCylinder U \ ⋃ a, (Q a).closedTile ⊆ wallChart i o ⁻¹' V := by
    rintro y ⟨hy, hmiss⟩
    obtain ⟨hcont, hclose⟩ := hcyl y hy
    refine ⟨mem_centerBox.mpr (fun k => ?_), hcont, ?_⟩
    · have h := abs_sub_le (wallChart i o y k) (o k) ((P.tile w).center k)
      have h₁ := hw k
      change |o k - (P.tile w).center k| ≤ D / 2 + 1 at h₁
      change _ ≤ D + 2
      linarith [hclose k]
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.mp h
      have ha' := (P.tile a).openTile_subset_closedTile ha
      have hs : a ∈ s := (hsel a).mpr (mem_centerBox.mpr fun k => by
        have ht := abs_sub_le (o k) (wallChart i o y k) ((P.tile a).center k)
        rw [abs_sub_comm (o k) (wallChart i o y k)] at ht
        have h₁ : |wallChart i o y k - (P.tile a).center k| ≤ D / 2 :=
          UnitCube.abs_displacement_le ha' k
        change _ ≤ D + 2
        linarith [hclose k])
      obtain ⟨b, rfl⟩ := (hrange a).mpr hs
      exact hmiss (mem_iUnion.mpr ⟨b, by
        simpa only [Q, UnitCube.closedTile_inWallChart, Set.mem_preimage] using ha'⟩)
  have hm : MeasurableSet V := measurableSet_Icc.inter P.measurableSet_uncovered
  have hvol := hgap.trans (measure_mono inc)
  rw [(measurePreserving_wallChart i o).measure_preimage hm.nullMeasurableSet] at hvol
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono (μ := volume) (s := V) inter_subset_left).trans_lt
      isCompact_Icc.measure_lt_top).ne
  change η l₀ ≤ (volume V).toReal
  exact (hmin l (Finset.mem_univ _)).trans (by
    simpa only [ENNReal.toReal_ofReal (ηpos l).le] using ENNReal.toReal_mono hfin hvol)

end SquarePacking.HypercubePacking
