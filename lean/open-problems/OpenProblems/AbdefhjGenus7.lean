import OpenProblems.Common

/-!
# `ABDEFH → J`: a genus-7 curve on the `ABDEFH` surface

**Provenance.** `kb/foundation/colored-6-patterns.md` (section `ABDEFH_RED_RED_RED`) reduces
the `6/9` pattern `ABDEFH` to the red conditions

```
d² + f² = 2e²,   b² + h² = 2e²,   f² + h² = 2a²,
```

with `f/e = R(t)/C(t)`, `d/e = L(t)/C(t)` where `R = t²+2t-1`, `C = t²+1`, `L = t²-2t-1`.
For fixed `t`, the pair `(b, h)` with `a` lives on a genus-1 curve (intersection of two
quadrics) with 16 trivial points `(h,b,a) = (±f,±d,±f), (±d,±f,±1)` (normalising `e = 1`).
The plane through three of them meets the curve in a fourth point, giving a rational
section `h(t)` of the fibration. Along this section, requiring the seventh cell
`J = 2E - A` (so `j² = 2e² - a²`) to be a square gives

```
2e² - a² = L(t)² · H(t) / (C(t) · K(t))²,
```

so the section produces an `ABDEFHJ` `7/9` square exactly when `H(t)` is a rational square.
`H` is the degree-16 polynomial recorded in run `proof-20261122T114426Z-773628bc`
(squarefree, 16 simple branch points, so `y² = H(t)` has genus 7). Moreover
`H(t) = C(t)⁸ · Q(R(t)²/C(t)²)` with `Q(X) = 25X⁴ - 168X³ + 568X² - 32X + 16`, i.e. `H` is
the pull-back of a quartic in `X = (f/e)²` (`Q(0), Q(1), Q(2) = 16, 409, 1280`, as recorded).

Everything below is homogeneous in `(u : v)` with `t = u / v`.
-/

namespace OpenProblems.Genus7

open OpenProblems

/-- `H_hom(u, v) = v¹⁶ · H(u / v)`. -/
def Hhom (u v : Int) : Int :=
  409*u^16 + 2800*u^15*v + 6696*u^14*v^2 + 9648*u^13*v^3 + 24700*u^12*v^4
  + 29552*u^11*v^5 - 6120*u^10*v^6 + 22704*u^9*v^7 + 53334*u^8*v^8 - 22704*u^7*v^9
  - 6120*u^6*v^10 - 29552*u^5*v^11 + 24700*u^4*v^12 - 9648*u^3*v^13 + 6696*u^2*v^14
  - 2800*u*v^15 + 409*v^16

/-- The quartic `Q(X) = 25X⁴ - 168X³ + 568X² - 32X + 16`, homogenised as `Q(X/Z)·Z⁴`. -/
def Qhom (X Z : Int) : Int := 25*X^4 - 168*X^3*Z + 568*X^2*Z^2 - 32*X*Z^3 + 16*Z^4

/-! ### The `ABDEFH` parametrisation and the section -/

def Cq (u v : Int) : Int := u^2 + v^2
def Rq (u v : Int) : Int := u^2 + 2*u*v - v^2
def Lq (u v : Int) : Int := u^2 - 2*u*v - v^2

def K8 (u v : Int) : Int :=
  17*u^8 + 24*u^7*v - 44*u^6*v^2 + 24*u^5*v^3 + 326*u^4*v^4 - 24*u^3*v^5
  - 44*u^2*v^6 - 24*u*v^7 + 17*v^8
def M1 (u v : Int) : Int := u^4 - 12*u^3*v - 6*u^2*v^2 - 4*u*v^3 - 7*v^4
def M2 (u v : Int) : Int := 7*u^4 - 4*u^3*v + 6*u^2*v^2 - 12*u*v^3 - v^4
def Na (u v : Int) : Int :=
  13*u^8 - 8*u^7*v + 132*u^6*v^2 - 8*u^5*v^3 - 82*u^4*v^4 + 8*u^3*v^5
  + 132*u^2*v^6 + 8*u*v^7 + 13*v^8
def Nb (u v : Int) : Int :=
  23*u^8 + 104*u^7*v + 76*u^6*v^2 + 104*u^5*v^3 + 170*u^4*v^4 - 104*u^3*v^5
  + 76*u^2*v^6 - 104*u*v^7 + 23*v^8

/-- Square roots of the cells (common denominator `C·K` cleared). -/
def eR (u v : Int) : Int := Cq u v * K8 u v
def fR (u v : Int) : Int := Rq u v * K8 u v
def dR (u v : Int) : Int := Lq u v * K8 u v
def hR (u v : Int) : Int := -(Rq u v * M1 u v * M2 u v)
def aR (u v : Int) : Int := Rq u v * Na u v
def bR (u v : Int) : Int := Lq u v * Nb u v

/-! ### Sanity theorems: exact identities (symbolic, all `u v : Int`) -/

/-- Symmetry `t ↦ -1/t`: `H_hom(-v, u) = H_hom(u, v)`. -/
theorem Hhom_symm (u v : Int) : Hhom (-v) u = Hhom u v := by
  unfold Hhom; grind

/-- Even degree: `H_hom(-u, -v) = H_hom(u, v)`. -/
theorem Hhom_neg (u v : Int) : Hhom (-u) (-v) = Hhom u v := by
  unfold Hhom; grind

/-- `H` is the pull-back of the quartic `Q` along `X = (R/C)²`. -/
theorem Hhom_eq_pullback (u v : Int) :
    Hhom u v = Qhom (Rq u v ^ 2) (Cq u v ^ 2) := by
  unfold Hhom Qhom Rq Cq; grind

/-- Red triple `DEF`: `d² + f² = 2e²`. -/
theorem red_DEF (u v : Int) : dR u v ^ 2 + fR u v ^ 2 = 2 * eR u v ^ 2 := by
  unfold dR fR eR Lq Rq Cq K8; grind

/-- Red triple `BEH`: `b² + h² = 2e²`. -/
theorem red_BEH (u v : Int) : bR u v ^ 2 + hR u v ^ 2 = 2 * eR u v ^ 2 := by
  unfold bR hR eR Lq Rq Cq K8 M1 M2 Nb; grind

/-- Red triple `AFH`: `f² + h² = 2a²`. -/
theorem red_AFH (u v : Int) : fR u v ^ 2 + hR u v ^ 2 = 2 * aR u v ^ 2 := by
  unfold fR hR aR Rq K8 M1 M2 Na; grind

/-- The seventh cell: `J = 2e² - a² = L² · H_hom`. -/
theorem J_cell (u v : Int) : 2 * eR u v ^ 2 - aR u v ^ 2 = Lq u v ^ 2 * Hhom u v := by
  unfold eR aR Lq Cq K8 Rq Na Hhom; grind

/-! ### The section square -/

/-- The magic square carried by the section, in letters `A B C / D E F / G H J`. -/
def sectionSquare (u v : Int) : Sq3 :=
  let e2 := eR u v ^ 2
  let a2 := aR u v ^ 2
  let f2 := fR u v ^ 2
  ofCells a2 (bR u v ^ 2) (e2 + a2 - f2)
          (dR u v ^ 2) e2 f2
          (e2 + f2 - a2) (hR u v ^ 2) (2 * e2 - a2)

theorem magic_of_red (a2 b2 d2 e2 f2 h2 : Int)
    (hDF : d2 + f2 = 2 * e2) (hBH : b2 + h2 = 2 * e2) (hAFH : f2 + h2 = 2 * a2) :
    IsMagic3 (ofCells a2 b2 (e2 + a2 - f2) d2 e2 f2 (e2 + f2 - a2) h2 (2 * e2 - a2))
      (3 * e2) := by
  unfold IsMagic3 ofCells
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- For every `(u, v)` the section square is magic with sum `3e²`. -/
theorem sectionSquare_magic (u v : Int) : IsMagic3 (sectionSquare u v) (3 * eR u v ^ 2) :=
  magic_of_red _ _ _ _ _ _ (red_DEF u v) (red_BEH u v) (red_AFH u v)

/-- For every `(u, v)`, the six cells `A B D E F H` of the section square are squares. -/
theorem sectionSquare_ABDEFH (u v : Int) :
    IsIntSquare (sectionSquare u v 0 0) ∧ IsIntSquare (sectionSquare u v 0 1) ∧
    IsIntSquare (sectionSquare u v 1 0) ∧ IsIntSquare (sectionSquare u v 1 1) ∧
    IsIntSquare (sectionSquare u v 1 2) ∧ IsIntSquare (sectionSquare u v 2 1) :=
  ⟨⟨aR u v, by simp [sectionSquare, ofCells, Int.pow_succ]⟩,
   ⟨bR u v, by simp [sectionSquare, ofCells, Int.pow_succ]⟩,
   ⟨dR u v, by simp [sectionSquare, ofCells, Int.pow_succ]⟩,
   ⟨eR u v, by simp [sectionSquare, ofCells, Int.pow_succ]⟩,
   ⟨fR u v, by simp [sectionSquare, ofCells, Int.pow_succ]⟩,
   ⟨hR u v, by simp [sectionSquare, ofCells, Int.pow_succ]⟩⟩

/-- A point `w² = H_hom(u, v)` makes the seventh cell `J` a square as well: the curve
`w² = H_hom(u, v)` parametrises exactly the `ABDEFHJ` squares on this section. -/
theorem J_square_of_point (u v w : Int) (hw : w * w = Hhom u v) :
    IsIntSquare (sectionSquare u v 2 2) := by
  refine ⟨Lq u v * w, ?_⟩
  have hJ := J_cell u v
  show 2 * eR u v ^ 2 - aR u v ^ 2 = Lq u v * w * (Lq u v * w)
  rw [hJ, ← hw]
  grind

/-! ### Sanity theorems: the obvious points are not on the curve

`t ∈ {0, ∞, 1, -1}` are exactly the rational parameters where two cells of the section
square coincide (checked symbolically in SymPy; see proposal 01). At those points `J` is
`409` times a square, and `409` is not a square, so no degenerate parameter sneaks in. -/

theorem Hhom_one_zero : Hhom 1 0 = 409 := by decide
theorem Hhom_zero_one : Hhom 0 1 = 409 := by decide
theorem Hhom_one_one : Hhom 1 1 = 104704 := by decide
theorem Hhom_neg_one_one : Hhom (-1) 1 = 104704 := by decide
theorem factor_104704 : (104704 : Int) = 2^8 * 409 := by decide

theorem not_square_409 : ¬ IsIntSquare 409 :=
  not_isIntSquare_of_between 409 20 (by decide) (by decide) (by decide)
theorem not_square_104704 : ¬ IsIntSquare 104704 :=
  not_isIntSquare_of_between 104704 323 (by decide) (by decide) (by decide)

theorem trivial_points_not_on_curve :
    ¬ IsIntSquare (Hhom 1 0) ∧ ¬ IsIntSquare (Hhom 0 1) ∧
    ¬ IsIntSquare (Hhom 1 1) ∧ ¬ IsIntSquare (Hhom (-1) 1) := by
  rw [Hhom_one_zero, Hhom_zero_one, Hhom_one_one, Hhom_neg_one_one]
  exact ⟨not_square_409, not_square_409, not_square_104704, not_square_104704⟩

/-! ### The open problem -/

/-- The genus-7 curve `w² = H_hom(u, v)` has a rational point. Rational points of
`y² = H(t)` (including the two points over `t = ∞`, where `y² = 409`) correspond to
integer triples with `(u, v) ≠ (0, 0)`, by clearing denominators (`w = y·v⁸`). -/
def AbdefhjGenus7HasRationalPoint : Prop :=
  ∃ u v w : Int, (u ≠ 0 ∨ v ≠ 0) ∧ w * w = Hhom u v

/-- **Open problem (conjectured answer).** The genus-7 curve `y² = H(t)` has no rational
points. Equivalently, the `ABDEFH` section above never yields an `ABDEFHJ` `7/9` square.
To *refute* it, exhibit one point; to *prove* it, a genuine argument is needed (the curve
has points over `ℝ` and every `ℚ_p`, so no congruence argument alone can work). -/
def AbdefhjGenus7RationalPointsClassified : Prop :=
  ¬ AbdefhjGenus7HasRationalPoint

end OpenProblems.Genus7
