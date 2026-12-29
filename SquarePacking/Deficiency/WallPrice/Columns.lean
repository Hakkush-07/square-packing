module

public import SquarePacking.Deficiency.Sampling.Spatial
public import SquarePacking.Deficiency.WallPrice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Successive jumps at one sampled height

Delete the zero columns at the height in question before taking
the next span. Each elementary time interval is paid only once. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Sampling

private theorem nonneg (x : ℝ) (p : List ℝ) :
    0 ≤ OpenList.steps Real.sqrt x p := by
  induction p generalizing x with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (Real.sqrt_nonneg _) (ih a)

private theorem chain {C : ℝ → ℝ → ℝ≥0∞} {A err : ℝ≥0∞} {ok : Point → Prop}
    (add : ∀ x y t, x ≤ y → y ≤ t → C x y + C y t = C x t)
    (pay : ∀ p q : Point, ok p → ok q → p.1 ≤ q.1 →
      A * ENNReal.ofReal (Real.sqrt |q.2 - p.2|) ≤ C p.1 q.1 + err)
    {t : ℝ} (last : ok (t,0)) (p : Point) (xs : List Point) (start : ok p)
    (endtime : p.1 ≤ t)
    (order : (p :: xs).Pairwise (fun v w => v.1 ≤ w.1))
    (keep : ∀ x ∈ xs, ok x ∧ x.1 ≤ t) :
    A * ENNReal.ofReal (OpenList.steps Real.sqrt p.2 (xs.map Prod.snd ++ [0])) ≤
      C p.1 t + (xs.length + 1 : ℝ≥0∞) * err := by
  induction xs generalizing p with
  | nil =>
    simpa only [List.map_nil,List.nil_append,OpenList.steps,add_zero,List.length_nil,
      Nat.cast_zero,zero_add,one_mul] using pay p (t,0) start last endtime
  | cons q xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    have pq := first q List.mem_cons_self
    obtain ⟨valid,stop⟩ := keep q List.mem_cons_self
    have rest := ih q valid stop tail (fun x hx => keep x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.cons_append,OpenList.steps,
      ENNReal.ofReal_add (Real.sqrt_nonneg _) (nonneg ..),mul_add]
    apply (add_le_add (pay p q start valid pq) rest).trans_eq
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      ← add _ _ _ pq stop]
    ring

private theorem readings {X : Type*} (x u : X → ℝ) (xs : List X) :
    ((xs.filter fun a => u a != 0).map fun a => (x a,u a)).map Prod.snd =
      (xs.map u).filter (fun v => v != 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_map,Function.comp_def] at ih ⊢
    by_cases e : u a = 0 <;> simp [e,ih]

/-- The budget may depend on the height interval. The error is
charged once per surviving edge, including the two exterior ends. -/
theorem sum_columns {X : Type*} [LinearOrder X] {m : ℕ} {l r : ℕ → Option X}
    {x u : X → ℝ} {y t : ℝ} {C : ℝ → ℝ → ℝ≥0∞} {A err : ℝ≥0∞}
    (ok : Point → Prop)
    (add : ∀ a b c, a ≤ b → b ≤ c → C a b + C b c = C a c)
    (pay : ∀ p q : Point, ok p → ok q → p.1 ≤ q.1 →
      A * ENNReal.ofReal (Real.sqrt |q.2 - p.2|) ≤ C p.1 q.1 + err)
    (first : ok (y,0)) (last : ok (t,0)) (yt : y ≤ t)
    (ordered : (columns m l ++ columns m r).Pairwise (fun i j => x i ≤ x j))
    (keep : ∀ i ∈ columns m l ++ columns m r, u i ≠ 0 →
      x i ∈ Icc y t ∧ ok (x i,u i)) :
    A * ENNReal.ofReal (jumps m l r u) ≤
      C y t + (((columns m l ++ columns m r).length : ℝ≥0∞) + 1) * err := by
  let all := columns m l ++ columns m r
  let good := all.filter fun i => u i != 0
  let xs := good.map fun i => (x i,u i)
  have mem (p) (hp : p ∈ xs) : p.1 ∈ Icc y t ∧ ok p := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain ⟨seen,ne⟩ := List.mem_filter.mp hi
    exact keep i seen (by simpa using ne)
  have order : ((y,0) :: xs).Pairwise (fun v w => v.1 ≤ w.1) := by
    refine List.pairwise_cons.mpr ⟨fun p hp => (mem p hp).1.1,?_⟩
    exact List.pairwise_map.mpr (ordered.filter _)
  have result := chain add pay last (y,0) xs first yt order
    (fun p hp => ⟨(mem p hp).2,(mem p hp).1.2⟩)
  have eq : xs.map Prod.snd = spatial m l u ++ spatial m r u := by
    apply (readings x u all).trans
    unfold all spatial
    rw [List.map_append,List.filter_append]
  rw [eq] at result
  have len : xs.length ≤ all.length := by
    unfold xs good
    rw [List.length_map]
    exact List.length_filter_le _ _
  apply result.trans
  exact add_le_add le_rfl (mul_le_mul_left (add_le_add (Nat.cast_le.mpr len) le_rfl) _)

theorem jumps_nonneg {X : Type*} [LinearOrder X] (m : ℕ) (l r : ℕ → Option X) (u : X → ℝ) :
    0 ≤ jumps m l r u := nonneg _ _

end SquarePacking.Deficiency.WallPrice
