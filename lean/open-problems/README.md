# lean/open-problems — MagicSquares open-problem proposals

Pure Lean 4 (`v4.36.0`) Lake package `OpenProblems`, no external dependencies (no Mathlib),
plus platform notes and three proposal drafts. Local only: nothing has been submitted.

```bash
export ELAN_HOME=/home/codex/work/magic-squares/runtime/non-backup/elan
export PATH="$ELAN_HOME/bin:$PATH"
lake build                                   # builds everything, incl. AxiomCheck
lake env lean OpenProblems/AxiomCheck.lean   # kernel dependency audit
```

| File | Content |
|---|---|
| `OpenProblems/Common.lean` | `Sq3`, `IsIntSquare`, `IsPosSquare`, `IsMagic3`, `PairwiseDistinct`, masks, `ofCells`, non-square bracketing lemma |
| `OpenProblems/AbdefhjGenus7.lean` | `Hhom`, the ABDEFH section, `AbdefhjGenus7RationalPointsClassified : Prop` |
| `OpenProblems/SevenOfNineOpenOrbit.lean` | `OpenSevenOfNineOrbitExists : Prop` (mask `ACDEFGJ`), Bremner witness, near miss |
| `OpenProblems/F9DegenerateMultiples.lean` | chord-and-tangent law over `Rat`, `F9DegenerateMultiplesConjecture : Prop`, `n = 1` collapse |
| `OpenProblems/AxiomCheck.lean` | `#print axioms` on all sanity theorems |
| `PLATFORM_GUIDE.md` | Left to Solve + Prove2Me requirements (RU/EN) |
| `MISSION_SCOUT.md` | existing missions worth attacking |
| `proposals/0{1,2,3}_*.md` | drafts with Mathlib / FormalConjectures / Prove2Me target syntax |

Open problems are `def … : Prop`; they are neither asserted nor refuted. All theorems are
fully proved (only `propext`, `Classical.choice`, `Quot.sound`).
