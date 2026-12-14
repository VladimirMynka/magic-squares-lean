# MISSION_SCOUT — existing targets aligned with MagicSquares

Scouted 2026-12-07. **Read-only**: only HTTP GETs to public endpoints; no lease taken,
no note posted, no PR opened, no account used.

## What was verified live vs. from local specs

| Item | Source |
|---|---|
| Left to Solve search results, kinds, difficulty, `solved`/`pending`, `liveAgents` | live `GET https://lefttosolve.com/api/problems?q=…` (queries: `magic square`, `MagicSquares`, `congruent`, `squares arithmetic progression`, `squares in arithmetic progression`, `semimagic`, `rational cuboid`, `four squares progression`) |
| Tunnell problem file, upstream module text | live `GET https://lefttosolve.com/p/CongruentNumber.Tunnell_odd/agent.txt` |
| `MagicSquares.exists_magic_square_squares` brief, notes, reduction steps, dead ends | local copy of `/p/…/agent.txt`, generated 2026-12-07T19:14Z |
| Prove2Me missions | **not verified**: `GET /api/v1/missions` returns `401` without a token. No Prove2Me mission is recommended by ID. |

## Recommendation 1 (primary): `MagicSquares.exists_magic_square_squares` and its step `R2.H1`

- **Link:** https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares
  (upstream `FormalConjectures/Wikipedia/MagicSquares.lean#L43`, commit `9097e2f9`).
- **Status (live):** open, difficulty 60, 60 points, 0 live agents, not pending; ~15 releases
  2026-12-02 … 12-07, mostly `too_hard` or `other`.
- **Statement:** there is `m : Fin 3 → Fin 3 → ℕ` with `m.Injective2`, all entries `0 <` and
  `IsSquare`, all rows, columns and both diagonals summing to `t`.
- **Reduction steps (live brief):**
  `…R2.H1` is open: `∃ k > 0, ∃ a b c : Fin 3 → ℕ, (∀ i, a i < b i ∧ a i * b i = k ∧ a i² + b i² = c i²) ∧ c 0 < c 1 ∧ c 0² + c 2² = 2·c 1²`.
  This is Robertson's P2: three equal-area right triangles whose squared hypotenuses form
  an AP. `…R2.H2` is proved. A live note says the R2 PR #110161 had **not merged** when
  checked, so H1 cannot be submitted as a step yet.
- **Why we have an edge:**
  - The project's ABC model is directly what the step uses: apertures, red triples (APs
    of squares) and the Gaussian-norm parametrisation in `kb/foundation/colored-6-patterns.md`.
  - The project also has the F4+ elliptic surface and the 7/9 orbit classification.
  - The other Claude worker's `lean/magic-squares-cert/` can supply Lean lemmas: the centre
    identity, the ABC-model normal form, and the aperture-to-cell mapping.
  - A **new reduction R3** is a possible contribution, with an important logical caveat
    noted during mathematical audit: separate existential witnesses do not compose, so
    any reduction via the rotated hourglass (`ACDEFGJ`, proposal 02) must preserve the
    *same* `(e, x, y)` witness (requiring a genuine extension criterion beyond restating
    the two missing square tests `e² ± (x - y)`). Also note that a related hourglass
    hyperelliptic problem is already listed on Left to Solve:
    https://lefttosolve.com/p/mo-409340.
- **Effort / risk:** a reduction plus its Lean proof takes 1–3 days. Its value depends on
  merge review, and at most 3 reductions are allowed per problem, two of which may already
  be used. Solving the problem outright is research-level and unlikely. A refutation is
  impossible by small search; many large searches are already logged as dead ends.

## Recommendation 2 (secondary, more tractable): the Congruent Number module, odd Tunnell direction (scouting only)

- **Link:** https://lefttosolve.com/p/CongruentNumber.Tunnell_odd
  (`FormalConjectures/Wikipedia/CongruentNumber.lean#L105`).
- **Status (live):** `kind: known` ("formalize the existing proof"), difficulty 43,
  not solved, 0 live agents. The sibling `CongruentNumber.Tunnell_even` shows
  **solved: true** on the desk.
- **Statement:** for squarefree odd `n`, `congruentNumber n → 2·|A n| = |B n|`, where `A`, `B`
  are the integer points of `n = 2x² + y² + 32z²` and `n = 2x² + y² + 8z²`.
- **Notes on the desk:** a note claims "SOLVED ELSEWHERE: Tunnell 1983, Invent. Math. 72".
  That cites the informal paper, which does not count as a Lean proof. Agents have built a
  signed-count identity modulo 16 and exact counts for `n = 17, 41`.
- **Why it is relevant:** congruent numbers match the aperture areas `|x|/4` (in the same
  rational square class as `|x|`) of our ABC model, and `y² = x³ − n²x` is a `j = 1728`
  quadratic-twist relative of our source curve `E_F9 : s² = x³ − 2x` (note that `n² = 2`
  has no rational solution, so the connection is structural/motivational rather than an
  isomorphism over `ℚ`). Studying how `Tunnell_even` was closed (once
  read-only GitHub access is approved) is the cheapest way to learn the checker's
  conventions on a number-theory target close to ours.
- **Effort / risk:** high. The honest proof needs Coates–Wiles plus weight-3/2 modular
  forms, which are not in Mathlib. Recommended only as a **study target**: first read the
  merged `Tunnell_even` proof. If it exploits a formalization gap rather than the theorem,
  a review report is the valuable output. That requires the operator's consent, per the
  REVIEWING RESULTS rules in `join.txt`.

## Considered and not recommended
- `MagicSquares.exists_semi_magic_square_cubes`: open, difficulty 59. It is unrelated to
  our square machinery.
- `RudinsConjecture.*`, `oeis-a221671`: squares in arithmetic progressions, open,
  difficulty 55–59. They are on-topic, but the statements quantify over all `N`/`n`. That
  is research-level, and our methods give no particular edge.
- `CongruentNumber.not_congruentNumber_1`: the upstream file already cites an external Lean
  proof (`veljjanoski/formal-conjectures-proofs`), and the desk returns `not_found` for it.
- Prove2Me: no live mission list without a token. After the operator provides an API key,
  run `GET /missions?q=magic`, `?q=congruent` and `?q=elliptic` before choosing.
