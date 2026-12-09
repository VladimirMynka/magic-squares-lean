# Proposal 01 — Rational points on the `ABDEFH → J` genus-7 curve

**Status:** draft for operator review. Nothing submitted anywhere.
**Project:** MagicSquares — https://magic-squares.mynka.tech
**Standalone Lean:** `OpenProblems/AbdefhjGenus7.lean` (Lean 4.36.0, core only, builds clean)

## Title
Does the genus-7 curve $y^2 = H(t)$ coming from the $ABDEFH$ magic-square section have a rational point?

## Background (accessible)
A $3\times3$ magic square has rows, columns and diagonals with equal sums. Whether one can
have all nine entries distinct perfect squares is a famous open question (Gardner, LaBar).
With the cells labelled
`A B C / D E F / G H J`, the project studies which subsets of cells can be squares.

The six-cell pattern $ABDEFH$ comes down to three "red" conditions, each an arithmetic
progression of three squares:
$d^2+f^2 = 2e^2$, $b^2+h^2 = 2e^2$ and $f^2+h^2 = 2a^2$. For fixed $t$ these define a
genus-1 curve. A plane through three of its 16 obvious points gives a rational section
$t \mapsto (a,b,d,e,f,h)(t)$. Requiring the seventh cell $J = 2E - A$ to be a square
along that section is exactly

$$ y^2 = H(t),\qquad H(t) = 409t^{16} + 2800t^{15} + 6696t^{14} + 9648t^{13} + 24700t^{12} + 29552t^{11} - 6120t^{10} + 22704t^{9} + 53334t^{8} - 22704t^{7} - 6120t^{6} - 29552t^{5} + 24700t^{4} - 9648t^{3} + 6696t^{2} - 2800t + 409 .$$

$H$ is squarefree of degree 16, so the curve has genus 7. It is the pull-back
$H(t) = C^8\,Q(R^2/C^2)$ of the quartic $Q(X) = 25X^4 - 168X^3 + 568X^2 - 32X + 16$, where
$R = t^2+2t-1$ and $C = t^2+1$.

## Exact statement
**Conjecture.** There are no $t, y \in \mathbb{Q}$ with $y^2 = H(t)$. Since the leading
coefficient 409 is not a square, there are no rational points at infinity either.

Homogeneous integer form, the one used in Lean: there are no $u, v, w \in \mathbb{Z}$ with
$(u,v) \neq (0,0)$ and $w^2 = H_{\hom}(u,v) = v^{16}H(u/v)$.

A disproof means exhibiting one point. By `J_square_of_point` it gives a magic square,
built from the section, in which $A,B,D,E,F,H,J$ are squares. See "Degeneracy" for why
such a square would also be pairwise distinct.

## Standalone Lean (this package)
```lean
def Hhom (u v : Int) : Int := 409*u^16 + 2800*u^15*v + … + 409*v^16
def AbdefhjGenus7HasRationalPoint : Prop :=
  ∃ u v w : Int, (u ≠ 0 ∨ v ≠ 0) ∧ w * w = Hhom u v
def AbdefhjGenus7RationalPointsClassified : Prop := ¬ AbdefhjGenus7HasRationalPoint
```
Zero-`sorry` sanity theorems, all for every `u v : Int` unless they name a specific point:
- `Hhom_symm` ($H_{\hom}(-v,u) = H_{\hom}(u,v)$, i.e. $t\mapsto -1/t$)
- `Hhom_neg`
- `Hhom_eq_pullback` ($H = C^8 Q(R^2/C^2)$)
- `red_DEF`, `red_BEH`, `red_AFH`: the three red identities of the section
- `J_cell`: $2e^2 - a^2 = L^2 \cdot H_{\hom}$
- `sectionSquare_magic`: the section square is magic with sum $3e^2$
- `sectionSquare_ABDEFH`: the six cells are squares
- `J_square_of_point`: a curve point makes $J$ a square
- `trivial_points_not_on_curve`: $H_{\hom}(1,0) = H_{\hom}(0,1) = 409$ and $H_{\hom}(\pm1,1) = 104704 = 2^8\cdot409$ are not squares

## Mathlib / FormalConjectures target
```lean
import Mathlib
namespace MagicSquaresABDEFHJ

/-- The degree-16 polynomial `H` (MagicSquares run proof-20261122T114426Z-773628bc). -/
def H (t : ℚ) : ℚ :=
  409*t^16 + 2800*t^15 + 6696*t^14 + 9648*t^13 + 24700*t^12 + 29552*t^11 - 6120*t^10
  + 22704*t^9 + 53334*t^8 - 22704*t^7 - 6120*t^6 - 29552*t^5 + 24700*t^4 - 9648*t^3
  + 6696*t^2 - 2800*t + 409

/-- FormalConjectures style: `@[category research open, AMS 11 14]`. -/
theorem abdefhj_genus7_no_rational_points : ¬ ∃ t y : ℚ, y ^ 2 = H t := by
  sorry
end MagicSquaresABDEFHJ
```
- **Prove2Me:** use the same text as the `formal_statement` of the goal item, with `H` as a
  separate `definition` item and empty `preamble` apart from `import Mathlib`. A solver
  disproves it by proving the negation, i.e. by giving a point.
- **FormalConjectures:** they use `answer(sorry) ↔ ∃ t y : ℚ, y ^ 2 = H t`, since the answer
  is not known.
- **Left to Solve:** no direct intake; this would arrive via upstream formal-conjectures
  (see `PLATFORM_GUIDE.md` §1.4).

## Verification that it is genuinely open
These are bounded checks run in the project SymPy env. They are **exploratory, not
proof artifacts**: they were not run through `magic_squares_logging`, because this task
has no write access to `reports/`.
- **Small points:** no coprime $(u,v)$ with $|u|,|v| \le 200$ makes $H_{\hom}(u,v)$ a square.
  This is a finite search and **not evidence** of the conjecture. It only rules out an
  embarrassing small counterexample.
- **No local obstruction:** $H$ has no real roots, and $H > 0$. $\operatorname{disc}(H) = 2^{400}\cdot5^6\cdot17^4$.
  For every bad prime and every prime $p < 200$, an explicit $(u,v)$ makes $H_{\hom}(u,v)$ a
  nonzero $p$-adic square. For good $p \ge 197$, Hasse–Weil ($p+1-14\sqrt p > 0$) plus
  Hensel gives a $\mathbb{Q}_p$-point. So no congruence argument can settle it, and
  Chabauty–Coleman or descent on the genus-7 Jacobian, or a covering argument, is needed.
- **Mod 37 resolution:** the run `proof-20261122T114426Z-773628bc` lists "mod 37: [...] -> []"
  because at $t \equiv 6, 31 \pmod{37}$ one has $C = t^2 + 1 \equiv 0 \pmod{37}$ — the affine
  chart $X = R^2/C^2$ loses precisely those two parameters at its poles! Directly on $H(t)$,
  $H(6) \equiv H(31) \equiv 21 \equiv 13^2 \pmod{37}$ (smooth local points), and an explicit
  finite certificate ($t \in \{0, 2, 4, 5, 6, 8\}$ for odd $p < 197$, $H(0)=409 \equiv 1 \pmod 8$
  at $p=2$, $H(0)>0$ over $\mathbb{R}$, and Hasse–Weil + Hensel for $p \ge 197$) proves
  everywhere-local solubility over every completion of $\mathbb{Q}$.
- **Degeneracy:** two cells of the section square coincide at rational $t$ only for
  $t \in \{0, \pm1, \infty\}$ (symbolic root check of all 36 differences). There $J$ is 409
  times a square, so not a square. Hence any rational point would give a 7/9 square with
  9 **pairwise distinct** cells. Positivity of the two free cells $C = E - y$ and
  $G = E + y$ would still need checking.
- **Scope:** this is one rational section of the $ABDEFH$ surface, not the whole
  $ABDEFHJ$ problem. Proving the conjecture would **not** rule out $ABDEFHJ$ squares off the
  section. Mask $ABDEFHJ$ is in the opposite-corners $D_4$-orbit of 7/9 masks.

## Difficulty estimate
Research level, genus 7. Riemann–Hurwitz, using $H(\pm i) = 102400 \neq 0$, gives two
quotients:
- by $\iota:(t,y)\mapsto(-1/t,\,y/t^8)$ (4 fixed points over $t=\pm i$): genus 3;
- by $\iota\circ$(hyperelliptic involution) (fixed-point free): genus 4.

A practical attack is Chabauty–Coleman or elliptic-Chabauty on one of these quotients, or
a map to a rank-0 elliptic curve. Finding a point would also be a real search result.
Prove2Me difficulty: hard.
