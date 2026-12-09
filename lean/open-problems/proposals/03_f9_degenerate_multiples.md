# Proposal 03 — Degenerate multiples in the `F9 → F4+` embedding

**Status:** draft for operator review. Nothing submitted anywhere.
**Project:** MagicSquares — https://magic-squares.mynka.tech
**Standalone Lean:** `OpenProblems/F9DegenerateMultiples.lean` (Lean 4.36.0, core only, builds clean)

## Title
For which multiples $nG$ of $G=(2,2)$ on $s^2=x^3-2x$ do the three sections of the $F4^+$ elliptic fibre become dependent?

## Background (accessible)
The project's surface $F4^+$ is a family of elliptic curves
$$E_\rho:\ Y^2 = X^3 - 3\rho^4 X + \rho^4(\rho^4+1)$$
with two visible points $P(\rho) = (\rho^2, \rho^2(\rho^2-1))$ and
$Q(\rho) = (\rho^4, \rho^2(\rho^4-1))$. The legacy family $F9$ embeds into it through the
source curve $E_{F9}: s^2 = x^3 - 2x$, with $\rho = 1/s$, which supplies a third point
$$R(x) = \Big(-\tfrac{1}{x^2-2},\ -\tfrac{x^2-1}{x^2(x^2-2)^2}\Big).$$
Over the function field $\mathbb{Q}(E_{F9})$, the points $P, Q, R$ are independent: the
project proves generic rank ≥ 3. Every admissible rational point of $E_{F9}$ (with
$s \notin \{0, \pm 1\}$ and $x \neq 0$, so that $\rho = 1/s \notin \{0, \pm 1\}$ avoids the
singular fibres $\Delta(E_\rho) = -432\rho^8(\rho^4-1)^2 = 0$) specialises the triple to
a smooth elliptic curve over $\mathbb{Q}$. Every nonzero multiple $nG$ of $G = (2,2)$ is
guaranteed admissible: $G$ has infinite order (since $2G=(9/4,-21/8)$ is non-integral,
by Nagell–Lutz), and the only rational singular-fibre source points $(-1,\pm 1)$ equal
$\pm G + T$ (with $T=(0,0)$ of order $2$), hence lie in the disjoint coset $T + \langle G\rangle$.
At the generator $G = (2,2)$, so $\rho = 1/2$, the sections
collapse: $5P + 2Q = 0$ and $R = -2P$. Numerical Sage height determinants for $2G,\dots,5G$
are reported in `reports/runs/f9-degenerate-frontier/report.md` (uncertified decimal
output; not formal proof certificates).

## Exact statement
**Conjecture.** For every integer $n$ with $|n| \ge 2$, write $nG = (x,s)$. Then there are
no integers $(a,b,c) \ne (0,0,0)$ with $aP + bQ + cR = 0$ in $E_{1/s}(\mathbb{Q})$.

- $n = \pm1$ *are* degenerate, and the conjecture excludes exactly them.
- $-nG = (x,-s)$ gives the same $\rho^2$, $\rho^4$ and $x$, so the same fibre and sections.
- $nG \neq O$ for $n \neq 0$, because $G$ has infinite order: $2G = (9/4, -21/8)$ is not
  integral, so Nagell–Lutz applies.

## Standalone Lean (this package)
```lean
inductive Pt | zero | affine (x y : Rat)            -- short Weierstrass points over core `Rat`
def add (A : Rat) : Pt → Pt → Pt := …                -- chord-and-tangent law on y² = x³ + A x + B
def zsmul (A : Rat) (n : Int) (P : Pt) : Pt := …
def DegenerateAt (x s : Rat) : Prop :=
  ∃ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    lin (1 / s) a b c (secP (1 / s)) (secQ (1 / s)) (secR x) = .zero
def F9DegenerateMultiplesConjecture : Prop :=
  ∀ n : Int, n ≠ 0 → n ≠ 1 → n ≠ -1 →
    ∀ x s : Rat, zsmul aF9 n G = .affine x s → ¬ DegenerateAt x s
```
Zero-`sorry` sanity theorems. The concrete ones use `decide +kernel` over `Rat`; the
symbolic ones use `grind`.
- `G_on_curve`: $2^2 = 2^3 - 2\cdot2$.
- `two_G`, `three_G`: the group law reproduces the recorded $2G = (9/4,-21/8)$ and
  $3G = (338, 6214)$.
- `one_G`, `neg_one_G`.
- `sections_at_half`: $P = (1/4,-3/16)$, $Q = (1/16,-15/64)$ and $R = (-1/2,-3/16)$, all
  on $E_{1/2}$.
- `collapse_5P_2Q` ($5P+2Q = 0$) and `collapse_2P_R` ($2P + R = 0$, i.e. $R = -2P$).
- `degenerate_at_G`, `degenerate_at_neg_G`: the excluded cases really are degenerate.
- `secP_on_fibre`, `secQ_on_fibre`: hold for all $\rho$.
- `secR_on_fibre`: holds for all $(x,s)$ on $E_{F9}$ with $x \ne 0$ and $x^2 \ne 2$. This is
  the embedding identity itself.

## Mathlib / FormalConjectures target
```lean
import Mathlib
open WeierstrassCurve
namespace MagicSquaresF9

def EF9 : WeierstrassCurve ℚ := ⟨0, 0, 0, -2, 0⟩
def Erho (ρ : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -3 * ρ ^ 4, ρ ^ 4 * (ρ ^ 4 + 1)⟩

-- At pinned Mathlib revision `0df444a3` (`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean`),
-- the constructor takes explicit coordinates: `Affine.Point.some x s h`.
-- `P`, `Q`, `R` must be defined on the admissible domain (`ρ ≠ 0`, `ρ ≠ 1`, `ρ ≠ -1`, plus
-- `x ≠ 0` and `s^2 = x^3 - 2*x` for `R`), since at `ρ = 1` the point `(1, 0)` is singular on
-- `Y^2 = (X - 1)^2 (X + 2)` and at `ρ = 0` the origin is singular.
-- Supply the helper proofs `hnG_admissible` (showing `s ≠ 0, ±1` and `x ≠ 0` for all `n ≠ 0`,
-- using `(-1, ±1) = ±G + (0,0) ∉ ⟨G⟩`) and pass them into `P`, `Q`, `R` so all three live
-- in `(Erho (1 / s)).toAffine.Point`.

theorem f9_degenerate_multiples (n : ℤ) (hn : 2 ≤ |n|) (x s : ℚ)
    (h : EF9.toAffine.Nonsingular x s) (hnG : n • G = Affine.Point.some x s h)
    (hadm : s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 ∧ x ≠ 0)
    (a b c : ℤ) (habc : (a, b, c) ≠ 0) :
    a • P (1 / s) hadm + b • Q (1 / s) hadm + c • R x s h hadm ≠ 0 := by
  sorry
end MagicSquaresF9
```
Note: `hadm` is provable from `hnG` and `hn` (since every nonzero multiple `nG` avoids `(0,0)` and `(-1,±1) = ±G + (0,0)`), so including `hadm` as a hypothesis keeps the goal statement concise without losing equivalence, or it can be discharged by a helper lemma in the mission preamble. Pin against the Prove2Me default environment (Mathlib `0df444a3…`, Lean `v4.33.1`) before drafting. In FormalConjectures the tag would be `@[category research open, AMS 11 14]`.

## Verification that it is genuinely open / non-vacuous
- **Faithfulness of the formulas:** they are copied from `scripts/embed_f9_into_f4_plus.py`
  (`f4_x`, `f4_y` reduced) and `kb/foundation/f4-plus.md` (`E_ρ`, `P`, `Q`). Lean then
  re-derives the recorded $\rho = 1/2$ coordinates, $2G$ and $3G$ exactly.
- **Admissibility of every quantified multiple:** $\Delta(E_\rho) = -432\rho^8(\rho^4-1)^2$
  vanishes only at $\rho \in \{0, \pm 1\}$; on $E_{F9}$, $s = \pm 1$ forces $x = -1$, and
  $(-1, \pm 1) = \pm G + T$ lies in the disjoint coset $T + \langle G\rangle$ (verified by
  independent audit). Every $|n| \ge 2$ reaches a smooth fibre.
- **Excluded cases are necessary:** `degenerate_at_G` and `degenerate_at_neg_G`.
- **Recorded numerical runs for $n = 2..5$:** Sage decimal height determinants 2.563, 40.46, 175.2 and
  757.5 (`reports/runs/f9-degenerate-frontier/report.md`). These are uncertified numerical
  exploratory outputs (no rigorous error bounds), **not formal certificates** and **not evidence** for the conjecture.
- **Not re-checked here:** Sage is not installed at the documented path
  `runtime/sage-env/bin/sage`, so $n \ge 6$ was not examined.
- **The task file itself says the conjecture is not proved:**
  `tasks/f9-degenerate-multiples-classification.md`, block `OPEN_PROBLEM`.
- **Possible route:** heights grow quadratically in $n$. A specialisation bound (Silverman)
  plus a finite bad-locus computation could settle it, so this may be the most tractable of
  the three problems.

## Difficulty estimate
Hard, but plausibly within reach of current methods:
- Silverman's specialisation theorem shows that only finitely many fibres degenerate.
- Making that effective needs explicit height bounds for this surface, then a finite check.
- The Lean side needs Mathlib's Weierstrass group law and canonical heights. Heights are
  not in Mathlib yet, so the infrastructure is itself a gap.

Prove2Me difficulty: hard, with useful milestones:
- the generic independence over $\mathbb{Q}(E_{F9})$;
- the $n=1$ collapse (trivial; already proved in this package);
- a "Silverman-type finiteness" milestone.
