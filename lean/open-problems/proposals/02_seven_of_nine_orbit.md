# Proposal 02 — The open `7/9` orbit `ACDEFGJ` (opposite edge midpoints free)

**Status:** draft for operator review. Nothing submitted anywhere.
**Project:** MagicSquares — https://magic-squares.mynka.tech
**Standalone Lean:** `OpenProblems/SevenOfNineOpenOrbit.lean` (Lean 4.36.0, core only, builds clean)

## Title
Is there a $3\times3$ magic square of distinct positive integers whose four corners, centre, and middle-left and middle-right cells are all perfect squares?

## Background (accessible)
No magic square of nine distinct positive squares is known. Andrew Bremner found
squares with **seven** square entries, e.g.

```
373²    289²   565²
360721  425²    23²
205²    527²  222121
```

Up to the 8 symmetries of the square ($D_4$), a 7-of-9 pattern is fixed by its two
non-square cells. The 36 pairs fall into exactly **8 orbits**. Only one, the "knight's
move" orbit containing Bremner's square (project representative `BCDEGHJ`), is known to be
inhabited.

We propose the **opposite-edges** orbit, representative `ACDEFGJ`, where `B` and `H` are
free — a 90° rotation of the classical **magic hourglass** configuration. Its incidence
pattern has five full lines (`AEJ`, `CEG`, `DEF`, `ADG`, `CFJ`) consisting entirely of squares.

In the project's ABC model, with $A = E+x$, $J = E-x$, $C = E-y$, $G = E+y$, $D = E-x-y$
and $F = E+x+y$, the question is equivalent to the following (retaining strict positivity
and pairwise distinctness of **all nine** entries of the completed square, including the
two free cells $B = E+y-x$ and $H = E+x-y$): find a square $E = e^2$ and
offsets $x, y$ with $e^2 \pm x$, $e^2 \pm y$ and $e^2 \pm (x+y)$ all squares, all nine
entries positive and pairwise distinct. Equivalently, find three right triangles with the
same hypotenuse $e$ whose double-areas $2\,\mathrm{leg}_1\mathrm{leg}_2$
satisfy $x + y = z$, such that the completed 9-entry magic square is positive and distinct.

## Exact statement
**Question.** Does there exist $m : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3 \to \mathbb{N}$ with
- all entries positive and pairwise distinct (`Injective2`),
- all rows, columns and both diagonals summing to the same $t$,
- `IsSquare` for every cell except $(0,1)$ and $(2,1)$?

This matches `FormalConjectures.Wikipedia.MagicSquares.exists_magic_square_squares`
exactly (strict positivity, `Injective2`, the same magic conditions), with 9/9 relaxed to
this 7/9 mask.

## Standalone Lean (this package)
```lean
def maskACDEFGJ : Mask := maskOfLetters "ACDEFGJ".toList
def OpenSevenOfNineOrbitExists : Prop :=
  ∃ m : Sq3, PosDistinctMagicWithMask maskACDEFGJ m
-- PosDistinctMagicWithMask mask m := AllPositive m ∧ PairwiseDistinct m ∧ Magic3 m ∧ MaskSquares mask m
```
Zero-`sorry` sanity theorems:
- `bremner_magic`, `bremner_pos`, `bremner_distinct`.
- `bremner_exact_mask`: the squares of Bremner's square, rotated by 180°, are **exactly** `BCDEGHJ`.
  This includes $\neg$square for $222121$ (between $471^2$ and $472^2$) and for $360721$
  (between $600^2$ and $601^2$).
- `known_orbit_inhabited`: the same predicate is satisfiable for the known orbit, so the
  definitions are not vacuous.
- `nearMiss_six_of_seven`: centre $845^2$, $x = 205656$, $y = 507000$ gives a positive,
  distinct magic square with $A = 959^2$, $C = 455^2$, $D = 37^2$, $E = 845^2$, $G = 1105^2$
  and $J = 713^2$. Only $F = 1426681$ fails, so the open mask is one cell beyond a
  realised configuration.
- `center_identity`: $S = 3\cdot$centre.
- `apertureForm_imp`: the aperture form implies the open statement.

## Mathlib / FormalConjectures target
```lean
import Mathlib
open BigOperators
namespace MagicSquares

/-- 7/9 relaxation, opposite edge midpoints `(0,1)` and `(2,1)` unrestricted. -/
-- @[category research open, AMS 11]
theorem exists_magic_square_seven_squares_ACDEFGJ :
    ∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
       m.Injective2 ∧
       (∀ i j, 0 < m i j) ∧
       (∀ i j, (i, j) ≠ (0, 1) → (i, j) ≠ (2, 1) → IsSquare (m i j)) ∧
       (∀ i, ∑ j, m i j = t) ∧
       (∀ j, ∑ i, m i j = t) ∧
       m 0 0 + m 1 1 + m 2 2 = t ∧
       m 0 2 + m 1 1 + m 2 0 = t := by
  sorry
end MagicSquares
```
- In FormalConjectures this would be `answer(sorry) ↔ ∃ m …`, since the answer is unknown.
- For Prove2Me the goal is stated as the existence claim; a disproof proves its negation.
- The Left to Solve version must avoid double quotes. Our `"ACDEFGJ".toList` is local
  only; the Mathlib version above uses explicit cell inequalities.
- Our `Int` + positivity form and the `ℕ` form are equivalent, because every entry is
  positive.

## Verification that it is genuinely open
- **Orbit count:** enumerating all 36 complementary pairs under $D_4$ gives 8 orbits, and
  `ACDEFGJ` ≁ `BCDEGHJ`. The project KB names `BCDEGHJ` as the only known non-empty orbit.
- **Bounded search:** no positive, pairwise distinct `ACDEFGJ` square has centre
  root $e \le 2\cdot10^6$. The search grouped Pythagorean triples by hypotenuse and tested
  $x+y=z$ among the offsets.
  - Sanity check: the search reproduces Bremner's centre-425 apertures.
  - This is a finite search and not evidence for non-existence. It only rules out a
    small counterexample. It was exploratory, not a logged run.
- **Literature & local solubility audit (completed):**
  - `ACDEFGJ` is a quarter turn of the classical **magic hourglass** (Bremner, *On squares
    of squares II*, Acta Arith. 99 (2001), pp. 289–291, where Buell's search bound
    $E < 25\cdot 10^{24}$, i.e., centre root $e < 5\cdot 10^{12}$, is already reported —
    our $e \le 2\cdot 10^6$ check is only a local sanity check).
  - Everywhere-local solubility holds trivially even for all 9 squares: $e=1, x=h, y=3h$
    gives entries $1+kh$ ($-4 \le k \le 4$), which are distinct unit squares for $0<h<1/4$
    over $\mathbb{R}$, $h=p$ over odd $\mathbb{Q}_p$, and $h=8$ over $\mathbb{Q}_2$.
  - No general impossibility proof or positive witness is known in the literature (recent
    restricted-prime-support analyses explicitly leave the general hourglass open).
  - Note: a related hourglass hyperelliptic problem is already tracked on Left to Solve as
    `mo-409340` (https://lefttosolve.com/p/mo-409340); cite it cleanly for cross-reference.

## Difficulty estimate
Research level; it sits between the known 7/9 and the full 9/9 question. A natural attack:
for each $e$, the offsets form the set $\{2mk : m^2+k^2 = e^2\}$, and $x+y=z$ becomes a
point on a fibre product of congruent-number-type curves. Expect an elliptic surface with
a rank question, much like the project's F4+ work. Prove2Me difficulty: hard. The reduction
"open 7/9 + fourth aperture ⇒ 9/9" could serve as a milestone towards
`exists_magic_square_squares`.
