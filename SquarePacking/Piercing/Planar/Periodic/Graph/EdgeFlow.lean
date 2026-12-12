module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Euler's inequality from edge flows

In a graph with at least one vertex, the incidence map has rank at most
the number of vertices minus one. To bound the dimension of its kernel,
express every balanced flow as the jumps of a potential across the
edges. The choice of potential can depend arbitrarily on the flow.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar.EdgeFlow

open Finset Module

variable {K V E F : Type*} [Field K] [DecidableEq V] [Fintype E]

/-- At each vertex the total outgoing flow equals the total incoming flow. -/
def Balanced (s t : E → V) (f : E → K) : Prop :=
  ∀ v, (∑ e, if s e = v then f e else 0) = ∑ e, if t e = v then f e else 0

private def collect (s : E → V) : (E → K) →ₗ[K] (V → K) where
  toFun f v := ∑ e, if s e = v then f e else 0
  map_add' f g := by
    funext v
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split <;> simp
  map_smul' a f := by
    funext v
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply sum_congr rfl
    intro e _
    split <;> simp

private def boundary (s t : E → V) : (E → K) →ₗ[K] (V → K) :=
  collect s - collect t

private theorem mem_ker {s t : E → V} {f : E → K} :
    f ∈ LinearMap.ker (boundary s t) ↔ Balanced s t f := by
  rw [LinearMap.mem_ker, boundary, LinearMap.sub_apply, sub_eq_zero]
  exact funext_iff

variable [Fintype V]

private theorem total (s : E → V) (f : E → K) :
    ∑ v, collect s f v = ∑ e, f e := by
  change (∑ v, ∑ e, if s e = v then f e else 0) = _
  rw [sum_comm]
  simp

variable [Nonempty V] [Fintype F]

private theorem euler_of_rank (s t : E → V)
    (h : finrank K (LinearMap.ker (boundary (K := K) s t)) ≤ Fintype.card F) :
    1 + Fintype.card E ≤ Fintype.card V + Fintype.card F := by
  have proper : LinearMap.range (boundary (K := K) s t) ≠ ⊤ := by
    intro he
    obtain ⟨v⟩ := ‹Nonempty V›
    have hw : (fun w => if v = w then (1 : K) else 0) ∈
        LinearMap.range (boundary (K := K) s t) := by rw [he]; trivial
    obtain ⟨f, hf⟩ := hw
    have hz : ∑ w, boundary s t f w = 0 := by
      simp only [boundary, LinearMap.sub_apply, Pi.sub_apply, sum_sub_distrib, total, sub_self]
    rw [hf] at hz
    simp at hz
  have h₁ := Submodule.finrank_lt proper
  have h₂ := (boundary (K := K) s t).finrank_range_add_finrank_ker
  rw [finrank_pi] at h₁ h₂
  omega

/-- A missing face represents the exterior, with potential zero. -/
def value {A : Type*} [Zero A] (u : F → A) : Option F → A
  | none => 0
  | some i => u i

private def sample (a : E → Option F) : (F → K) →ₗ[K] (E → K) where
  toFun u e := value u (a e)
  map_add' u v := by
    funext e
    cases he : a e <;> simp [value, he]
  map_smul' c u := by
    funext e
    cases he : a e <;> simp [value, he]

/-- Give the faces to the left and right of each oriented edge. If every
balanced flow is the difference of face values across its edges, the
induced graph satisfies Euler's inequality. -/
theorem euler_of_jumps (s t : E → V) (l r : E → Option F)
    (h : ∀ f : E → K, Balanced s t f →
      ∃ u : F → K, ∀ e, f e = value u (l e) - value u (r e)) :
    1 + Fintype.card E ≤ Fintype.card V + Fintype.card F := by
  apply euler_of_rank (K := K) s t
  let J : (F → K) →ₗ[K] (E → K) := sample l - sample r
  have hj : LinearMap.ker (boundary s t) ≤ LinearMap.range J := by
    intro f hf
    obtain ⟨u, hu⟩ := h f (mem_ker.mp hf)
    exact ⟨u, (funext hu).symm⟩
  exact (Submodule.finrank_mono hj).trans (J.finrank_range_le.trans_eq (finrank_pi K))

omit [Nonempty V] in
private theorem sum_endpoints (s : E → V) (f : E → K) (u : V → K) :
    ∑ v, (∑ e, if s e = v then f e else 0) * u v = ∑ e, f e * u (s e) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype V] [Nonempty V] in
/-- A difference of vertex potentials contributes nothing against a balanced flow. -/
theorem Balanced.cancel [Finite V] {s t : E → V} {f : E → K} (h : Balanced s t f) (u : V → K) :
    ∑ e, f e * (u (s e) - u (t e)) = 0 := by
  let := Fintype.ofFinite V
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_endpoints s, ← sum_endpoints t]
  simp_rw [h _]
  exact sub_self _

/-- Two rays agree on all balanced flows if their coefficients differ by
a vertex potential. For disjoint segments this potential counts crossings
of the segment between the ray origins by rays from the vertices. -/
def RayEq (s t : E → V) (a b : E → K) : Prop :=
  ∃ u : V → K, ∀ e, a e - b e = u (s e) - u (t e)

omit [DecidableEq V] [Fintype E] [Fintype V] [Nonempty V] in
theorem RayEq.trans {s t : E → V} {a b c : E → K}
    (hab : RayEq s t a b) (hbc : RayEq s t b c) : RayEq s t a c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  refine ⟨u + v, fun e => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, ← hu, ← hv, sub_add_sub_cancel]

omit [Fintype V] [Nonempty V] in
theorem RayEq.sum_eq [Finite V] {s t : E → V} {a b f : E → K} (h : RayEq s t a b)
    (hf : Balanced s t f) : ∑ e, f e * a e = ∑ e, f e * b e := by
  obtain ⟨u, hu⟩ := h
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, hu]
  exact hf.cancel u

omit [DecidableEq V] in
/-- Assign one test ray to each face, with the exterior represented by zero.
At every edge take two rays just to either side, equivalent to their respective
face rays. If moving between them crosses only that edge, the count follows. -/
theorem euler_of_rays [DecidableEq E] (s t : E → V) (l r : E → Option F) (ray : F → E → K)
    (h : ∀ e : E, ∃ a b : E → K, RayEq s t a (value ray (l e)) ∧
      RayEq s t b (value ray (r e)) ∧ ∀ d, a d - b d = if d = e then 1 else 0) :
    1 + Fintype.card E ≤ Fintype.card V + Fintype.card F := by
  classical
  apply euler_of_jumps (K := K) s t l r
  intro f hf
  let u : F → K := fun i => ∑ d, f d * ray i d
  have eval (p : Option F) : value u p = ∑ d, f d * value ray p d := by
    cases p <;> simp [value, u]
  refine ⟨u, fun e => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := h e
  rw [eval, eval, ← ha.sum_eq hf, ← hb.sum_eq hf, ← sum_sub_distrib]
  simp [← mul_sub, hab, mul_ite]

end SquarePacking.Piercing.Planar.EdgeFlow
