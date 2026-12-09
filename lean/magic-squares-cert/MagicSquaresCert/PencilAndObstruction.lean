/-
Algebraic ingredients for smoothness, the Brauer quotient and the generic conic
obstruction of the `ABCDG` surface.

The pencil member at `[p:q]` (i.e. `t = p/q` in `Qyellow + t·Qbrown`) is the
diagonal quadric `q·Qyellow + p·Qbrown` with coefficients
`(2p, 2p+q, q-p, -q, -3p-q)` on `(a^2, b^2, c^2, d^2, g^2)`.
-/
import MagicSquaresCert.Arith
import MagicSquaresCert.Magic3
import MagicSquaresCert.ConicBundle

namespace MagicSquaresCert

/-! ## 1. The pencil and its determinant -/

/-- Diagonal pencil member `q·Qyellow + p·Qbrown`. -/
def Qpen (p q a b c d g : Int) : Int :=
  2 * p * a ^ 2 + (2 * p + q) * b ^ 2 + (q - p) * c ^ 2 + (-q) * d ^ 2 + (-3 * p - q) * g ^ 2

theorem Qpen_eq (p q a b c d g : Int) :
    Qpen p q a b c d g = q * Qyellow b c d g + p * Qbrown a b c d g := by
  simp only [Qpen, Qyellow, Qbrown]; grind

/-- Diagonal coefficients of the member at `[p:q]`. -/
def penCoeffs (p q : Int) : List Int := [2 * p, 2 * p + q, q - p, -q, -3 * p - q]

/-- Cleared pencil determinant `∏ coefficients`. -/
def pencilDet (p q : Int) : Int := (2 * p) * (2 * p + q) * (q - p) * (-q) * (-3 * p - q)

theorem pencilDet_factor (p q : Int) :
    pencilDet p q = -2 * p * q * (2 * p + q) * (p - q) * (3 * p + q) := by
  simp only [pencilDet]; grind

/-- Dehomogenized form (`q = 1`): `det = -2 t (2t+1)(t-1)(3t+1)
= -12 · t (t+1/2)(t-1)(t+1/3)`. -/
theorem pencilDet_affine (t : Int) :
    pencilDet t 1 = -2 * t * (2 * t + 1) * (t - 1) * (3 * t + 1) := by
  simp only [pencilDet]; grind

/-- The determinant vanishes exactly on five lines through the origin. -/
theorem pencilDet_eq_zero_iff (p q : Int) :
    pencilDet p q = 0 ↔ p = 0 ∨ q = 0 ∨ 2 * p + q = 0 ∨ p = q ∨ 3 * p + q = 0 := by
  rw [pencilDet_factor]
  simp only [Int.mul_eq_zero]
  omega

/-- The five singular members `[p:q]`. -/
def singularRoots : List (Int × Int) := [(0, 1), (-1, 2), (1, 1), (-1, 3), (1, 0)]

theorem singularRoots_are_roots : ∀ x ∈ singularRoots, pencilDet x.1 x.2 = 0 := by decide

/-- The five roots are pairwise projectively distinct. -/
theorem singularRoots_distinct :
    ∀ x ∈ singularRoots, ∀ y ∈ singularRoots, x ≠ y → x.1 * y.2 - x.2 * y.1 ≠ 0 := by
  decide

/-- Every projective root of the determinant is one of the five listed roots. -/
theorem singularRoots_complete (p q : Int) (h : pencilDet p q = 0) :
    ∃ x ∈ singularRoots, p * x.2 - q * x.1 = 0 := by
  rcases (pencilDet_eq_zero_iff p q).mp h with h | h | h | h | h
  · exact ⟨(0, 1), by simp [singularRoots], by simp; omega⟩
  · exact ⟨(1, 0), by simp [singularRoots], by simp; omega⟩
  · exact ⟨(-1, 2), by simp [singularRoots], by simp; omega⟩
  · exact ⟨(1, 1), by simp [singularRoots], by simp; omega⟩
  · exact ⟨(-1, 3), by simp [singularRoots], by simp; omega⟩

/-- Each singular member has rank exactly four (exactly one zero coefficient). -/
theorem singularRoots_rank_four :
    ∀ x ∈ singularRoots, ((penCoeffs x.1 x.2).filter (· ≠ 0)).length = 4 := by decide

/-- Product of the four nonzero diagonal coefficients. -/
def rank4Disc (p q : Int) : Int := ((penCoeffs p q).filter (· ≠ 0)).foldl (· * ·) 1

/-- Cleared rank-4 discriminant products at `[0:1], [-1:2], [1:1], [-1:3], [1:0]`. -/
theorem rank4Disc_values :
    rank4Disc 0 1 = 1 ∧ rank4Disc (-1) 2 = 12 ∧ rank4Disc 1 1 = 24 ∧
    rank4Disc (-1) 3 = 24 ∧ rank4Disc 1 0 = 12 := by decide

/-- Relation to the affine values `1, 3/4, 24, 8/27, 12` at
`t = 0, -1/2, 1, -1/3, ∞`: clearing `q^4` gives `12 = (3/4)·2^4` and
`24 = (8/27)·3^4`. -/
theorem rank4Disc_affine : 12 * 4 = 3 * (2 : Int) ^ 4 ∧ 24 * 27 = 8 * (3 : Int) ^ 4 := by
  decide

/-- Square classes: `1 = 1·1^2`, `12 = 3·2^2`, `24 = 6·2^2`. -/
theorem rank4Disc_square_classes :
    (1 : Int) = 1 * 1 ^ 2 ∧ (12 : Int) = 3 * 2 ^ 2 ∧ (24 : Int) = 6 * 2 ^ 2 := by decide

/-- Table indexed over `singularRoots`: root, square-free class, square factor. -/
def discClassTable : List ((Int × Int) × Int × Int) :=
  [((0, 1), 1, 1), ((-1, 2), 3, 2), ((1, 1), 6, 2), ((-1, 3), 6, 2), ((1, 0), 3, 2)]

/-- For every singular root, the computed rank-4 discriminant product equals
`class · k^2` with `k ≠ 0`, the classes being `(1, 3, 6, 6, 3)` in the order of
`singularRoots`. -/
theorem rank4Disc_classes_indexed :
    discClassTable.map Prod.fst = singularRoots ∧
    discClassTable.map (fun e => e.2.1) = [1, 3, 6, 6, 3] ∧
    ∀ e ∈ discClassTable, rank4Disc e.1.1 e.1.2 = e.2.1 * e.2.2 ^ 2 ∧ e.2.2 ≠ 0 := by
  decide

/-- The classes `3`, `6` and `3·6 ≡ 2` are all nontrivial in `ℚ*/ℚ*²`, so the five
classes `(1, 3, 6, 6, 3)` have exactly two nontrivial values, each occurring twice. -/
theorem square_classes_nontrivial :
    (∀ l m : Int, l * l * 3 = m * m → l = 0) ∧
    (∀ l m : Int, l * l * 6 = m * m → l = 0) ∧
    (∀ l m : Int, l * l * 2 = m * m → l = 0) :=
  ⟨three_not_rat_square, six_not_rat_square, two_not_rat_square⟩

/-! ## 2. The common smooth point `[1:1:1:1:1]` -/

theorem one_on_surface : Qyellow 1 1 1 1 = 0 ∧ Qbrown 1 1 1 1 1 = 0 := by decide

theorem one_on_pencil (p q : Int) : Qpen p q 1 1 1 1 1 = 0 := by
  rw [Qpen_eq, one_on_surface.1, one_on_surface.2]; simp

/-- Half-gradient of `Qyellow` at `(a,b,c,d,g)` (coordinates `a,b,c,d,g`). -/
def hgYellow (_a b c d g : Int) : List Int := [0, b, c, -d, -g]
/-- Half-gradient of `Qbrown` at `(a,b,c,d,g)`. -/
def hgBrown (a b c _d g : Int) : List Int := [2 * a, 2 * b, -c, 0, -3 * g]

/-- Dot product of a 5-entry coefficient list with `(x₁,…,x₅)`. -/
def dot5 (l : List Int) (x1 x2 x3 x4 x5 : Int) : Int :=
  l.getD 0 0 * x1 + l.getD 1 0 * x2 + l.getD 2 0 * x3 + l.getD 3 0 * x4 + l.getD 4 0 * x5

/-- Exact Taylor expansions of both surface quadrics at an arbitrary point
`(a,b,c,d,g)` in direction `(x₁,…,x₅)`: the linear terms are twice the dot
products with `hgYellow` and `hgBrown`, so these are the half-gradients. -/
theorem surface_taylor (a b c d g x1 x2 x3 x4 x5 : Int) :
    Qyellow (b + x2) (c + x3) (d + x4) (g + x5)
      = Qyellow b c d g + 2 * dot5 (hgYellow a b c d g) x1 x2 x3 x4 x5
        + Qyellow x2 x3 x4 x5 ∧
    Qbrown (a + x1) (b + x2) (c + x3) (d + x4) (g + x5)
      = Qbrown a b c d g + 2 * dot5 (hgBrown a b c d g) x1 x2 x3 x4 x5
        + Qbrown x1 x2 x3 x4 x5 := by
  simp only [Qyellow, Qbrown, dot5, hgYellow, hgBrown, List.getD_cons_zero,
    List.getD_cons_succ]
  constructor <;> grind

/-- `2×2` minor of the half-gradient rows in coordinates `i, j`. -/
def jacMinor (a b c d g : Int) (i j : Nat) : Int :=
  (hgYellow a b c d g).getD i 0 * (hgBrown a b c d g).getD j 0
    - (hgYellow a b c d g).getD j 0 * (hgBrown a b c d g).getD i 0

/-- At `[1:1:1:1:1]` the `(a,b)` minor of the actual half-gradient rows is
`-2 ≠ 0`, so the Jacobian has rank two: a smooth point of the surface. -/
theorem one_jacobian_rank_two : jacMinor 1 1 1 1 1 0 1 = -2 ∧ jacMinor 1 1 1 1 1 0 1 ≠ 0 := by
  decide

/-- Polar (tangent) linear form of the pencil member at `[1:1:1:1:1]`. -/
def penTangent (p q a b c d g : Int) : Int :=
  2 * p * a + (2 * p + q) * b + (q - p) * c + (-q) * d + (-3 * p - q) * g

/-- Taylor expansion at `[1:1:1:1:1]`: since the point lies on every member,
`Q(1+x) = 2·tangent(x) + Q(x)`. -/
theorem pencil_taylor (p q a b c d g : Int) :
    Qpen p q (1 + a) (1 + b) (1 + c) (1 + d) (1 + g)
      = 2 * penTangent p q a b c d g + Qpen p q a b c d g := by
  have h := one_on_pencil p q
  simp only [Qpen, penTangent] at h ⊢; grind

/-- Class-3 pair: tangents of the members at `t = -1/2` and `t = ∞`. -/
theorem tangent_class3 (a b c d g : Int) :
    penTangent (-1) 2 a b c d g = -2 * a + 3 * c - 2 * d + g ∧
    penTangent 1 0 a b c d g = 2 * a + 2 * b - c - 3 * g := by
  simp only [penTangent]; constructor <;> omega

/-- Class-6 pair: tangents of the members at `t = 1` and `t = -1/3`. -/
theorem tangent_class6 (a b c d g : Int) :
    penTangent 1 1 a b c d g = 2 * a + 3 * b - d - 4 * g ∧
    penTangent (-1) 3 a b c d g = -2 * a + b + 4 * c - 3 * d := by
  simp only [penTangent]; constructor <;> omega

/-- `[1:1:1:1:1]` is not the vertex of any rank-4 member: the tangent form there
is nonzero (some coefficient is nonzero) at each of the five roots. -/
theorem one_not_vertex : ∀ x ∈ singularRoots, penCoeffs x.1 x.2 ≠ [0, 0, 0, 0, 0] := by
  decide

/-! ## 3. Generic conic residue obstruction -/

/-- With base `[r:s] = [t:1]` the generic fiber is
`x^2 - (2 - t^2) y^2 - (2t^2 - 1) z^2`. -/
theorem generic_fiber_coeffs (t : Int) : alpha t 1 = 2 - t ^ 2 ∧ beta t 1 = 2 * t ^ 2 - 1 := by
  simp only [alpha, beta]; constructor <;> omega

/-- `2/3` is not a square in `ℚ(√2)`: there are no integers `x, y, d` with
`d ≠ 0` and `((x + y√2)/d)^2 = 2/3`, i.e. `3(x^2 + 2y^2) = 2d^2` and `2xy = 0`. -/
theorem two_thirds_not_square_in_Q_sqrt2 :
    ¬ ∃ x y d : Int, d ≠ 0 ∧ 3 * (x ^ 2 + 2 * y ^ 2) = 2 * d ^ 2 ∧ 2 * x * y = 0 := by
  rintro ⟨x, y, d, hd, h1, h2⟩
  have hxy : x * y = 0 := by grind
  rcases Int.mul_eq_zero.mp hxy with hx | hy
  · subst hx
    have hy0 : y = 0 := three_not_rat_square y d (by grind)
    subst hy0
    have : d * d = 0 := by grind
    exact hd (Int.mul_eq_zero.mp this |>.elim id id)
  · subst hy
    exact hd (six_not_rat_square d (3 * x) (by grind))

end MagicSquaresCert
