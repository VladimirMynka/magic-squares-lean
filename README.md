# The Arithmetic of Five Square Cells in a 3×3 Magic Square (Pure Lean 4 Verification)

**Author:** Vladimir Mynka  
**Interactive Lean 4 Proof Workbench:** [https://magic-squares.mynka.tech/en/lean](https://magic-squares.mynka.tech/en/lean) ([Русская версия](https://magic-squares.ru.mynka.tech/ru/lean))  
**Preprint PDF (24 pages, with 15 embedded Lean 4 files):** [`papers/five-of-nine-arithmetic/main.pdf`](papers/five-of-nine-arithmetic/main.pdf)

---

## Summary of Results

We give the complete arithmetic classification over $\mathbb{Q}$ of all 23 dihedral ($D_4$) orbits of five square cells in a $3\times 3$ magic square (quartic del Pezzo surfaces arising as coordinate projections of the $3\times 3$ magic square of squares), directly completing the geometric classification of Auel and Singer (*arXiv:2609.09351*, Table 1):

1. **Sharp 22-versus-1 split over $\mathbb{Q}$:**
   - **22 of the 23** signed-root surfaces are **$\mathbb{Q}$-rational** with trivial cohomological Brauer quotient $\operatorname{Br}(X)/\operatorname{Br}(\mathbb{Q}) = 0$, including **all 18 singular projective models themselves** (proved via relative Picard descent at the $A_1$ nodes).
   - **Orbit 3 (`ABCDG`, top row + left column)** is the **unique exception**: $\operatorname{Br}(X)/\operatorname{Br}(\mathbb{Q}) \cong \mathbb{Z}/2$, so it is **not stably $\mathbb{Q}$-rational**. It nevertheless admits a globally complete conic-bundle enumeration over $\mathbb{P}^1(\mathbb{Q})$ with smooth rational fibers and a finite inverse, together with an explicit positive pairwise-distinct $5/9$ witness on the $d = 23$ fiber lying outside the trivial $d = 1$ layer across all 16 root-sign lifts (both rulings).
2. **Two verified corrections to Table 1 of Auel–Singer (*arXiv:2609.09351*):**
   - **Orbit 22 (`ACEGJ`, four corners + center):** shares the exact diagonal pencil of orbits 19 and 23, with determinant $-2u^2v^2(u+v)$ and Segre symbol $[(1,1),(1,1),1]$ (**4 nodes, 4 lines**, not 2 nodes / 8 lines). Total geometric lines across the 126 projections shift from 1148 to **1144** ($28\cdot 16 + 76\cdot 8 + 22\cdot 4$); the upper bound $\rho(\tilde{V}) \le 544$ is unaffected, while the exact geometric Picard rank of the $9/9$ surface is $\rho(\tilde{V}_{\overline{\mathbb{Q}}}) = 426$ (Bąk, *aiXiv:2612.01669*; independently confirmed without Tate's conjecture).
   - **Orbit 3 (`ABCDG`):** not $\operatorname{PGL}_2(\overline{\mathbb{Q}})$-equivalent to the other four smooth orbits $\{1,2,8,9\}$ (zero harmonic quadruples with $j = 1728$ versus two). Hence there are **six** geometric isomorphism classes rather than five.
3. **100% Pure Lean 4.36.0 Verification (`MagicSquaresCert`, zero Mathlib):**
   - **243 public theorems** across 10 modules, **0 external dependencies**, **0 `sorry`**, **0 `native_decide`**, **0 custom axioms** — every theorem uses only `propext`, `Classical.choice`, `Quot.sound` (or no axioms at all).
   - Compiles cleanly from scratch in ~60 seconds in an air-gapped Lean `4.36.0` environment.
   - All 116 core definitions and 12 headline theorem statements are printed verbatim in Appendix A of `main.pdf`, and all 15 Lean source/build files are embedded directly inside `main.pdf`.

---

## Repository Structure

```text
papers/five-of-nine-arithmetic/   # 24-page LaTeX manuscript, BibTeX, and compiled PDF (with 15 embedded Lean files)
lean/magic-squares-cert/          # Pure Lean 4.36.0 verification package (243 theorems, zero dependencies)
lean/open-problems/               # 3 formalized open problems (ABDEFH->J genus 7, ACDEFGJ 7/9 hourglass, F9->F4+) + 29 sanity theorems
```

---

## Independent Verification (Lean 4.36.0, Air-Gapped)

Install Lean `v4.36.0` (pinned automatically by `lean-toolchain` via `elan`), then run:

```bash
cd lean/magic-squares-cert
lake build
! grep -rnE '\b(sorry|native_decide|axiom)\b' MagicSquaresCert MagicSquaresCert.lean
lake env lean MagicSquaresCert/AxiomCheck.lean
```

Expected result:
- `lake build` exits `0` with zero warnings.
- `grep` finds zero occurrences of `sorry`, `native_decide`, or `axiom`.
- `AxiomCheck.lean` exits `0`, printing all **243** public theorems depending only on standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms.

To verify the three open-problem non-vacuity sanity suites (29 theorems):

```bash
cd lean/open-problems
lake build
! grep -rnE '\b(sorry|native_decide|axiom)\b' OpenProblems OpenProblems.lean
lake env lean OpenProblems/AxiomCheck.lean
```

---

## Multi-Agent Workflow Disclosure

Prepared with a cross-model AI workflow across two stages under explicit role separation (no model served as sole reviewer of its own work):
- **Vladimir Mynka** (sole author): research problem, mathematical direction (2020–2026), acceptance of results, and full scientific responsibility.
- **OpenAI GPT-5.5 & GPT-5.6 Sol** (May–July 2026): initial algebraic core, 23-orbit $5/9$ structuring, initial $\operatorname{Br}(\text{ABCDG})/\operatorname{Br}(\mathbb{Q})\cong \mathbb{Z}/2$ proof, positive outside witness, and globally complete conic-bundle enumeration algorithm.
- **GPT-6.2-Astra** (December 2026): unified $\mathbb{Q}$-arithmetic classification of all 23 orbits, both corrections to Auel–Singer's Table 1, Section 5 singular Picard descent, explicit 22-chart extraction, manuscript drafting, and two full semantic audits of `MagicSquaresCert`.
- **Claude Opus 5.5** (December 2026): pure Lean 4.36.0 formalization of all 243 theorems in `MagicSquaresCert` (zero external dependencies) and independent mathematical referee review (including a direct $H^1(G_{\mathbb{Q}}, \operatorname{Pic})$ check).
- **Gemini** (December 2026): multi-agent orchestration, cross-model task routing, and independent build/axiom verification.

No claim relies on trust in any AI model: every computational and algebraic step is checked directly by the Lean 4.36.0 kernel, and every geometric deduction is explicitly stated and referenced.

## License

- Lean 4 code (`lean/`): MIT License (see `LICENSE`).
- Manuscript (`papers/`): CC BY 4.0 (see [`papers/LICENSE`](papers/LICENSE)).
