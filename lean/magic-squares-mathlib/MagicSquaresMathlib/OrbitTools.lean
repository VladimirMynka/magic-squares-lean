module
public import MagicSquaresMathlib.ProjectiveReduction
public import Mathlib.Tactic.Positivity

public section
namespace MagicSquaresMathlib

@[expose] def grid (e x y : ℚ) : Fin 9 → ℚ :=
  ![e+x,e-x-y,e+y,e-x+y,e,e+x-y,e-y,e+x+y,e-x]

theorem grid_magic (e x y : ℚ) : Magic (grid e x y) (3*e) := by
  unfold Magic
  norm_num [grid]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

@[expose] def PositiveDistinct (x : Fin 9 → ℚ) :=
  (∀ i, 0 < x i) ∧ ∀ i j, x i = x j → i = j

@[expose] def OnGrid (S : Set (Fin 9)) (x : Fin 9 → ℚ) :=
  (∃ s, Magic x s) ∧ ∀ i ∈ S, IsSquare (x i)

theorem OnGrid.point {S : Set (Fin 9)} {x : Fin 9 → ℚ} (h : OnGrid S x)
    (hn : ∃ i, x i ≠ 0) : Point S x := ⟨h.1, hn, h.2⟩

@[expose] def Many (S : Set (Fin 9)) (f : ℚ → ℚ → Fin 9 → ℚ) :=
  ∃ t : ℕ → ℚ, ∃ h : ℚ, (∀ n, Point S (f (t n) h)) ∧
    ∀ n m, Equivalent (f (t n) h) (f (t m) h) → n = m

/-- Two marked roots along an affine parameter line. The three minors give a
strictly monotone quotient on the nonnegative ray. -/
theorem ray {S : Set (Fin 9)} {f : ℚ → ℚ → Fin 9 → ℚ}
    (valid : ∀ t h, OnGrid S (f t h)) (k h : ℚ) (i j : Fin 9)
    (a b c d e g : ℚ)
    (pos : 0 ≤ a ∧ 0 ≤ b ∧ 0 < c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 < g ∧
      0 ≤ a*e-b*d ∧ 0 ≤ a*g-c*d ∧ 0 < b*g-c*e)
    (hi : ∀ t, f (t+k) h i = (a*t^2+b*t+c)^2)
    (hj : ∀ t, f (t+k) h j = (d*t^2+e*t+g)^2) : Many S f := by
  obtain ⟨ha,hb,hc,hd,he,hg,hab,hac,hbc⟩ := pos
  refine ⟨fun n => n+k,h,fun n => (valid _ _).point ⟨i,?_⟩,?_⟩
  · rw [hi]; positivity
  · rintro n m ⟨l,_,hl⟩
    have u := hl i
    have v := hl j
    rw [hi,hi] at u
    rw [hj,hj] at v
    let x : ℚ := n
    let y : ℚ := m
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have eq : ((a*y^2+b*y+c)*(d*x^2+e*x+g))^2 = ((a*x^2+b*x+c)*(d*y^2+e*y+g))^2 := by
      unfold x y
      rw [mul_pow,mul_pow,u,v]; ring
    have eq' := (sq_eq_sq₀ (by positivity) (by positivity)).mp eq
    have nz : 0 < (a*e-b*d)*x*y+(a*g-c*d)*(x+y)+(b*g-c*e) := by positivity
    have p : (x-y)*((a*e-b*d)*x*y+(a*g-c*d)*(x+y)+(b*g-c*e)) = 0 := by
      linear_combination -eq'
    exact Nat.cast_injective (R := ℚ) (sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right nz.ne'))

end MagicSquaresMathlib
