import Std
namespace Hourglass
/-- A `3 × 3` integer square, indexed `(row, column)`. -/
abbrev Sq3 := Fin 3 → Fin 3 → Int

/-- `n` is the square of an integer. -/
def IsIntSquare (n : Int) : Prop := ∃ k : Int, n = k * k

/-- All three rows, all three columns and both diagonals sum to `S`. -/
def IsMagic3 (m : Sq3) (S : Int) : Prop :=
  m 0 0 + m 0 1 + m 0 2 = S ∧
  m 1 0 + m 1 1 + m 1 2 = S ∧
  m 2 0 + m 2 1 + m 2 2 = S ∧
  m 0 0 + m 1 0 + m 2 0 = S ∧
  m 0 1 + m 1 1 + m 2 1 = S ∧
  m 0 2 + m 1 2 + m 2 2 = S ∧
  m 0 0 + m 1 1 + m 2 2 = S ∧
  m 0 2 + m 1 1 + m 2 0 = S

/-- `m` is magic for some magic sum. -/
def Magic3 (m : Sq3) : Prop := ∃ S : Int, IsMagic3 m S

/-- The nine entries are pairwise distinct; this is `Function.Injective2 m` from Mathlib,
spelled out so the file needs no Mathlib import. -/
def PairwiseDistinct (m : Sq3) : Prop :=
  ∀ i j k l : Fin 3, m i j = m k l → i = k ∧ j = l

/-- Every entry is strictly positive. -/
def AllPositive (m : Sq3) : Prop := ∀ i j : Fin 3, 0 < m i j

/-- A cell mask; `true` marks a cell that must hold a square. -/
abbrev Mask := Fin 3 → Fin 3 → Bool

/-- Every masked cell holds an integer square. -/
def MaskSquares (mask : Mask) (m : Sq3) : Prop :=
  ∀ i j : Fin 3, mask i j = true → IsIntSquare (m i j)

/-- The FormalConjectures-style admissibility for a masked magic square of squares:
positive, pairwise distinct, magic, and every masked cell is a square. -/
def PosDistinctMagicWithMask (mask : Mask) (m : Sq3) : Prop :=
  AllPositive m ∧ PairwiseDistinct m ∧ Magic3 m ∧ MaskSquares mask m

/-- The mask named by a word over the letters `ABCDEFGHJ`. -/
def maskOfLetters (w : List Char) : Mask := fun r s =>
  let letters : List Char := ['A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'J']
  w.contains (letters.getD (3 * r.val + s.val) 'Z')

theorem sq_le_sq_of_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.mul_le_mul hab hab ha (Int.le_trans ha hab)

/-- If `k² < n < (k+1)²` with `k ≥ 0`, then `n` is not an integer square. -/
theorem not_isIntSquare_of_between (n k : Int) (hk : 0 ≤ k)
    (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) : ¬ IsIntSquare n := by
  intro ⟨y, hy⟩
  have habs : ((y.natAbs : Int)) * (y.natAbs : Int) = y * y := Int.natAbs_mul_self' y
  have hz : (0 : Int) ≤ (y.natAbs : Int) := Int.natCast_nonneg _
  rcases Int.le_total (y.natAbs : Int) k with h | h
  · have := sq_le_sq_of_le hz h
    omega
  · by_cases hkk : (y.natAbs : Int) = k
    · rw [hkk] at habs
      omega
    · have h' : k + 1 ≤ (y.natAbs : Int) := by omega
      have := sq_le_sq_of_le (by omega) h'
      omega

/-- Mask of the open orbit representative `ACDEFGJ`. -/
def maskACDEFGJ : Mask := maskOfLetters "ACDEFGJ".toList
/-- **Open problem.** Is there a `3 × 3` magic square of pairwise distinct positive integers
whose seven cells `A, C, D, E, F, G, J` are perfect squares? (`B` and `H` unrestricted.) -/
def OpenSevenOfNineOrbitExists : Prop :=
  ∃ m : Sq3, PosDistinctMagicWithMask maskACDEFGJ m

/-- Centre identity: every `3 × 3` magic square has magic sum `3 · centre`. -/
theorem center_identity (m : Sq3) (S : Int) (h : IsMagic3 m S) : S = 3 * m 1 1 := by
  unfold IsMagic3 at h
  omega
/-- An orbit witness gives the four quadrics and two coordinates on a common
cubic. The abscissae are J and C. All coordinates here are unnormalized. -/
theorem orbit_projection (h : OpenSevenOfNineOrbitExists) :
    ∃ a c d e f g j : Int,
    a*a+j*j = 2*(e*e) ∧ c*c+g*g = 2*(e*e) ∧ d*d+f*f = 2*(e*e) ∧
    a*a+d*d+g*g = 3*(e*e) ∧ 0 < e*e ∧
    j*j ≠ e*e ∧ j*j ≠ d*d ∧ c*c ≠ e*e ∧ c*c ≠ d*d ∧
    (j*a*c)^2 = (j*j)*(j*j-2*(e*e))*(j*j-(e*e+d*d)) ∧
    (c*g*j)^2 = (c*c)*(c*c-2*(e*e))*(c*c-(e*e+d*d)) := by
  obtain ⟨m, pos, dist, ⟨s, mag⟩, sq⟩ := h
  obtain ⟨a, ha⟩ := sq 0 0 (by decide)
  obtain ⟨c, hc⟩ := sq 0 2 (by decide)
  obtain ⟨d, hd⟩ := sq 1 0 (by decide)
  obtain ⟨e, he⟩ := sq 1 1 (by decide)
  obtain ⟨f, hf⟩ := sq 1 2 (by decide)
  obtain ⟨g, hg⟩ := sq 2 0 (by decide)
  obtain ⟨j, hj⟩ := sq 2 2 (by decide)
  have hs := center_identity m s mag
  unfold IsMagic3 at mag
  have h₁ : j*j-2*(e*e) = -(a*a) := by omega
  have h₂ : c*c-2*(e*e) = -(g*g) := by omega
  have h₃ : j*j-(e*e+d*d) = -(c*c) := by omega
  have h₄ : c*c-(e*e+d*d) = -(j*j) := by omega
  refine ⟨a,c,d,e,f,g,j, by omega, by omega, by omega, by omega,
    he ▸ pos 1 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hj, ← he]
    exact fun eq => absurd (dist 2 2 1 1 eq) (by decide)
  · rw [← hj, ← hd]
    exact fun eq => absurd (dist 2 2 1 0 eq) (by decide)
  · rw [← hc, ← he]
    exact fun eq => absurd (dist 0 2 1 1 eq) (by decide)
  · rw [← hc, ← hd]
    exact fun eq => absurd (dist 0 2 1 0 eq) (by decide)
  · rw [h₁, h₃]
    grind
  · rw [h₂, h₄]
    grind

section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

theorem aperture (u v : R) :
    (v^2+2*u*v-u^2)^2 = (v^2+u^2)^2 + 4*u*v*(v^2-u^2) ∧
    (v^2-2*u*v-u^2)^2 = (v^2+u^2)^2 - 4*u*v*(v^2-u^2) := by grind

/-- On the base conic r²=t−1, s²=3−t, both sections are defined. -/
theorem marked (t r s : R) (hr : r^2=t-1) (hs : s^2=3-t) :
    r^2 = 1*(1-2)*(1-t) ∧
    (r*s)^2 = (t-1)*(t-1-2)*(t-1-t) := by grind

/-- The descended model for the quadratic character d. -/
theorem twist (X Y t d k : R) (hk : k^2=d)
    (h : Y^2=X*(X-2)*(X-t)) :
    (d*k*Y)^2=(d*X)*(d*X-2*d)*(d*X-t*d) := by grind

theorem node (X s : R) (hs : s^2=X) :
    (s*(X-2))^2 = X*(X-2)*(X-2) ∧
    (X+2)^2-2*(2*s)^2 = (X-2)^2 := by grind

/-- The trace coefficient of the torus parameter, with the sign reversed. -/
theorem torus (s b : R) (hb : b^2=2) :
    (s+b)^2+(s-b)^2 = 2*(s^2+2) ∧ (s+b)*(s-b)=s^2-2 := by grind

/-- The derivative ratio in the sextic calculation is proportional to N/D.
This is the factorization of N' D − N D'. -/
theorem contact (q b c : R) :
    (5*q^4*(1-c*q)^3 - 3*c*q^5*(1-c*q)^2)*(q-b)^5 -
    q^5*(1-c*q)^3*(5*(q-b)^4) =
    -(q^4*(1-c*q)^2*(q-b)^4)*(5*b-8*b*c*q+3*c*q^2) := by grind

theorem double_contact (q b c : R)
    (h : 5*b-8*b*c*q+3*c*q^2=0) (h' : -8*b*c+6*c*q=0) :
    4*b*c*(16*b*c-15)=0 := by
  have he : 4*b*c*(16*b*c-15) = (-8*b*c+6*c*q)^2 - 12*c*(5*b-8*b*c*q+3*c*q^2) := by grind
  rw [he, h, h']
  grind

end Algebra

/-- At the node, an integral norm-one unit forces X/n ≥ 1. -/
theorem pell_bound (n X a b : Int) (h : a*a - 2*b*b=1)
    (hx : 0 < X) (hy : X < 2*n) (he : a*(2*n-X)=2*n+X) : n ≤ X := by
  have ha : 1 < a := (Int.mul_lt_mul_right (show 0 < 2*n-X by omega)).mp (by omega)
  have hh : a*a - 2*(b*b)=1 := by grind
  have ha3 : 3 ≤ a := by
    by_cases h2 : a=2
    · rw [h2] at hh
      omega
    omega
  have := Int.mul_le_mul_of_nonneg_right ha3 (show 0 ≤ 2*n-X by omega)
  omega

/-- Use both projections at the same place. X/n and (2n−X)/n are
the two abscissae. Denominators are cleared only in the abscissae. -/
theorem nodal_rigidity (n X a b c d : Int)
    (hx : 0 < X) (hy : X < 2*n)
    (hu : a*a - 2*b*b=1) (hv : c*c - 2*d*d=1)
    (he : a*(2*n-X)=2*n+X) (hf : c*X=4*n-X) : X=n := by
  have h₁ := pell_bound n X a b hu hx hy he
  have h₂ := pell_bound n (2*n-X) c d hv (by omega) (by omega) (by grind)
  omega

/-- The two exponent observations, after multiplying through by N. -/
theorem exponent_rigidity (m n N : Int)
    (hp : m+n=N ∨ m+n= -N) (hm : m-n=N ∨ m-n= -N) :
    (m=0 ∧ (n=N ∨ n= -N)) ∨ (n=0 ∧ (m=N ∨ m= -N)) := by omega

private theorem sq_mod_three (x : Int) :
    x*x%3 = 0 ∧ x%3=0 ∨ x*x%3=1 := by
  rw [Int.mul_emod]
  have h : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

/-- 15/16 is not the norm of a Gaussian rational. Infinite descent on
the denominator, without a coprimality assumption. -/
theorem norm_obstruction (x y n : Int) (hn : n ≠ 0)
    (h : 16*(x*x+y*y) = 15*(n*n)) : False := by
  have hx := sq_mod_three x
  have hy := sq_mod_three y
  have ex : x=3*(x/3) := by omega
  have ey : y=3*(y/3) := by omega
  rw [ex, ey] at h
  have h' : 48*((x/3)*(x/3)+(y/3)*(y/3))=5*(n*n) := by grind
  have hz := sq_mod_three n
  have en : n=3*(n/3) := by omega
  rw [en] at h'
  have he : 16*((x/3)*(x/3)+(y/3)*(y/3)) = 15*((n/3)*(n/3)) := by grind
  exact norm_obstruction (x/3) (y/3) (n/3) (by omega) he
termination_by n.natAbs
decreasing_by omega

section MoreAlgebra
variable {R : Type} [Lean.Grind.CommRing R]

/-- Passing from the two complementary abscissae to the fourth root. -/
theorem square_factors (X t a b c g : R) (ha : a^2=2-X) (hb : b^2=X)
    (hc : c^2=t-X) (hg : g^2=2-t+X) :
    (a*b*c)^2=X*(X-2)*(X-t) ∧
    (c*g*b)^2=(t-X)*(t-X-2)*(t-X-t) ∧
    (a*b*c*g)^2=(1-(1-X)^2)*(1-(1-t+X)^2) := by grind

/-- Two apertures expressed using a product and a quotient. -/
theorem mixed_identity (u v i j : R) (hu : u*i=1) (hv : v*j=1) :
    u^2-i^2 + (v^2-j^2) = (u*v-i*j)*(u*j+i*v) := by grind

/-- The order-four contact equation in the three equal-degree case. -/
theorem sextic_identity (p q r a b c A B C : R)
    (h : a*q^4*r^4+b*p^4*r^4+c*p^4*q^4=A*p^4+B*q^4+C*r^4) :
    a*q^4*r^4-B*q^4-C*r^4=p^4*(A-b*r^4-c*q^4) := by grind

/-- In a commutative additive group, the relations of the mixed case
force twice the centre of the first involution to be T. -/
theorem mixed_divisors {G : Type} [Lean.Grind.IntModule G]
    (p q p' q' T : G)
    (ht : T+T=0) (h₁ : p+q'=p'+q) (h₂ : p+q=p'+q'+T)
    (h₃ : p+q+(p+q)=0) :
    (p+q')+(p+q')=T ∧ (p-p')+(p-p')=T := by
  constructor
  · calc
      _ = T + ((p+q')-(p'+q)) - ((p+q)-(p'+q'+T)) + (p+q+(p+q)) - (T+T) := by grind
      _ = T := by rw [h₃,h₁,h₂,ht]; grind
  · calc
      _ = T + ((p+q')-(p'+q)) + ((p+q)-(p'+q'+T)) := by grind
      _ = T := by rw [h₁,h₂]; grind

end MoreAlgebra
end Hourglass
