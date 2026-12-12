module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Star
public import SquarePacking.Piercing.Planar.Periodic.Graph.Ray

/-! # Paths from an edge midpoint into its incident faces

A strict convex combination of a triangle's vertices lies on no edge.
Different empty circles have a separating line. On a single circle, an
edge either supports the polygon or starts or ends at the common apex.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {x y z p q w c : Point 2} {a b r : ℝ}

theorem turn_combination (p q x y z : Point 2) (hs : a + b + r = 1) :
    turn p q (a • x + b • y + r • z) =
      a * turn p q x + b * turn p q y + r * turn p q z := by
  simp only [turn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((q 0 - p 0) * p 1 - (q 1 - p 1) * p 0) * hs

private theorem apex_segment (hw : Wide P) (f : DTriangle P x y z)
    (hu : q ∈ linkSites P x) (hb : 0 < b) (hr : 0 < r) (hs : a + b + r = 1) :
    a • x + b • y + r • z ∉ segment ℝ x q := by
  rw [segment_eq_image]
  rintro ⟨t, ht, eq⟩
  have pos (e : Point 2) :
      t * turn x e q = a * turn x e x + b * turn x e y + r * turn x e z := by
    rw [← turn_combination _ _ _ _ _ hs, ← eq]
    simp only [turn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply f.empty_wedge hw hu
  · apply pos_of_mul_pos_right _ ht.1
    rw [pos, show turn x y x = 0 by simp [turn], show turn x y y = 0 by simp [turn, mul_comm]]
    simpa using mul_pos hr f.pos
  · rw [turn_reverse]
    apply pos_of_mul_pos_right _ ht.1
    rw [mul_neg, pos, show turn x z x = 0 by simp [turn],
      show turn x z z = 0 by simp [turn, mul_comm], turn_reverse x z y]
    simpa using mul_pos hb f.pos

private theorem common_apex (hw : Wide P) (f : Fan P c x y z)
    (h : Apex P c p) (hu : q ∈ linkSites P p)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : a + b + r = 1) :
    a • x + b • y + r • z ∉ segment ℝ p q := by
  rcases f.rule with g | g | g
  · rw [h.unique g.1]
    rw [h.unique g.1] at hu
    exact apex_segment hw ⟨c,f⟩ hu hb hr hs
  · rw [h.unique g.1, add_assoc, add_comm (a • x)]
    rw [h.unique g.1] at hu
    exact apex_segment hw ⟨c,f.cycle⟩ hu hr ha (by linarith)
  · rw [h.unique g.1, add_comm _ (r • z), ← add_assoc]
    rw [h.unique g.1] at hu
    exact apex_segment hw ⟨c,f.cycle.cycle⟩ hu ha hb (by linarith)

private theorem rim_segment (f : Fan P c x y z) (g : Fan P c p q w)
    (ap : Apex P c w) (rim : Rim P c p q)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : a + b + r = 1) :
    a • x + b • y + r • z ∉ segment ℝ p q := by
  rw [segment_eq_image]
  rintro ⟨t, _, eq⟩
  have zero : turn p q (a • x + b • y + r • z) = 0 := by
    rw [← eq]
    simp only [turn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [turn_combination _ _ _ _ _ hs] at zero
  have i := mul_nonneg ha.le (rim _ f.first)
  have j := mul_nonneg hb.le (rim _ f.second)
  have k := mul_nonneg hr.le (rim _ f.third)
  have pos := g.pos
  rcases f.rule with d | d | d
  · rw [ap.unique d.1] at pos
    linarith only [zero, mul_pos ha pos, j, k]
  · rw [ap.unique d.1] at pos
    linarith only [zero, i, mul_pos hb pos, k]
  · rw [ap.unique d.1] at pos
    linarith only [zero, i, j, mul_pos hr pos]

theorem DTriangle.interior_clear (hw : Wide P) (f : DTriangle P x y z) (g : DTriangle P p q w)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : a + b + r = 1) :
    a • x + b • y + r • z ∉ segment ℝ p q := by
  obtain ⟨c, f⟩ := f
  obtain ⟨d, g⟩ := g
  by_cases same : c = d
  · subst d
    have hu : q ∈ linkSites P p := ⟨w, c, g⟩
    rcases g.rule with i | j | k
    · exact common_apex hw f i.1 hu ha hb hr hs
    · rw [segment_symm]
      exact common_apex hw f j.1 (linkSites_symm hw hu) ha hb hr hs
    · exact rim_segment f g k.1 k.2 ha hb hr hs
  rw [segment_eq_image]
  rintro ⟨s, h, eq⟩
  exact triangle_ne_segment f.first f.second f.third g.first g.second f.pos.ne' same
    ha hb hr hs h.1 h.2 eq.symm

end SquarePacking.Piercing.Planar
