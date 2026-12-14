# Magic Squares of Squares — Preprints & Lean 4.36.0 Verification

**Author:** Vladimir Mynka  
**Interactive Lean 4 Proof Workbench:** [https://magic-squares.mynka.tech/en/lean](https://magic-squares.mynka.tech/en/lean) ([Русская версия](https://magic-squares.ru.mynka.tech/ru/lean))  

This repository contains a **six-paper series** on the arithmetic geometry of $3 \times 3$ magic squares of squares (spanning $5/9$, $6/9$, $7/9$, $8/9$, and $9/9$ partial square configurations) together with **Lean 4.36.0 verification packages** totaling **1,934 public theorems** across the six manuscripts (**1,319** embedded directly inside the six PDFs as standalone zero-Mathlib packages, **122** in the standalone pure-Lean companion `deep-kernel-cert`, **183** in the Mathlib `v4.36.0` companion `magic-squares-mathlib`, and **310** additional archival theorems in `Wave4_L_Hyperbolicity.lean` beyond the 64 embedded in `Wave4_L_Core.lean`), plus **29** sanity theorems in `lean/open-problems/`. Every theorem uses **zero `sorry`, zero `native_decide`, and zero custom axioms** (standard Lean 4 kernel axioms only: `propext`, `Classical.choice`, `Quot.sound`, or none). Every PDF embeds its standalone pure-Lean package directly via `embedfile`.

---

## Preprint Series & Lean 4.36.0 Packages

| # | Preprint | PDF (with embedded Lean) | Embedded Pure-Lean Package | Companion / Archive | Theorems |
|---:|---|---|---|---|---:|
| **1** | *The arithmetic of five square cells in a magic square* | [`papers/five-of-nine-arithmetic/main.pdf`](papers/five-of-nine-arithmetic/main.pdf) (24 pp., 15 files) | [`lean/magic-squares-cert/`](lean/magic-squares-cert/) | — | **243** |
| **2** | *Arithmetic of six-square magic K3 surfaces, degenerate multiples, and adjacent bridges* | [`papers/six-of-nine-k3-and-bridges/main.pdf`](papers/six-of-nine-k3-and-bridges/main.pdf) (49 pp., 10 files) | [`lean/six-of-nine-cert/`](lean/six-of-nine-cert/) | — | **223** |
| **3** | *Integral Picard lattices and Brauer--Manin obstructions on magic square surfaces* | [`papers/picard-brauer-magic-surfaces/main.pdf`](papers/picard-brauer-magic-surfaces/main.pdf) (26 pp., 10 files) | [`lean/picard-brauer-cert/`](lean/picard-brauer-cert/) | — | **417** |
| **4** | *Low-genus curves on seven- and eight-square magic surfaces* | [`papers/low-genus-curves-seven-eight-nine/main.pdf`](papers/low-genus-curves-seven-eight-nine/main.pdf) (86 pp., 10 files) | [`lean/curves-seven-eight-cert/`](lean/curves-seven-eight-cert/) | — | **201** |
| **5** | *Carlson's theorem, octic curves and Lean certificates for magic square surfaces* | [`papers/carlson-deep-kernel-and-mathlib/main.pdf`](papers/carlson-deep-kernel-and-mathlib/main.pdf) (56 pp., 6 files) | [`lean/carlson-wave3-cert/`](lean/carlson-wave3-cert/) (145) | [`deep-kernel-cert/`](lean/deep-kernel-cert/) (122) · [`magic-squares-mathlib/`](lean/magic-squares-mathlib/) (183, Mathlib `v4.36.0`) | **450** |
| **6** | *Effective hyperbolicity, jet differentials and orbifold covers of magic square surfaces* | [`papers/effective-hyperbolicity-and-orbifolds/main.pdf`](papers/effective-hyperbolicity-and-orbifolds/main.pdf) (62 pp., 7 files) | [`lean/hyperbolicity-wave4-cert/`](lean/hyperbolicity-wave4-cert/) (90) | [`Wave4_L_Hyperbolicity.lean`](lean/open-problems/OpenProblems/Wave4_L_Hyperbolicity.lean) (+310 archival; 374 total in L) | **400** |
| — | *Formalized open-problem targets (sanity suite)* | — | [`lean/open-problems/`](lean/open-problems/) | — | **29** |

---

## Highlights of Results

1. **Paper #1 (`5/9`, 23 orbits — 100% Lean-verified computational core):**
   - Sharp **22-versus-1 split over $\mathbb{Q}$**: 22 of the 23 signed-root surfaces are $\mathbb{Q}$-rational with $\operatorname{Br}(X)/\operatorname{Br}(\mathbb{Q}) = 0$ (including all 18 singular projective models); **Orbit 3 (`ABCDG`)** is the unique exception with $\operatorname{Br}(X)/\operatorname{Br}(\mathbb{Q}) \cong \mathbb{Z}/2$ (not stably $\mathbb{Q}$-rational), admitting a globally complete conic-bundle enumeration and an explicit positive witness on the $d = 23$ fiber outside the trivial $d = 1$ layer.
   - Two verified corrections to Table 1 of Auel–Singer (*arXiv:2609.09351*): Orbit 22 (`ACEGJ`) has 4 nodes / 4 lines (total lines `1144`, not `1148`), and Orbit 3 (`ABCDG`) forms a sixth geometric isomorphism class.

2. **Paper #2 (`6/9` K3 surfaces, degenerate multiples, and adjacent bridges):**
   - Exact arithmetic and geometric Mordell–Weil ranks, torsion groups, saturated height lattices, and geometric Picard numbers $\rho$ for all **14 nonparallel `6/9` K3 models** (identifying 4 singular K3s with $\rho = 20$ and clarifying the 2-isogenous quotient in `ABEFGH`), plus explicit genus-one rank-raising `F9-like` double covers (8 of which have no nondegenerate rational parameter).
   - **100% kernel-proved nonexistence** of rational points on the `ABDEFH → J` genus-7 curve (`Genus7Empty.lean`).
   - Complete classification of degenerate multiples in the `F9 → F4+` specialization (only $\pm G$).
   - Complete resolution of the `ABDEFH → ABDEFGH` tangent bridge: **$C_9(\mathbb{Q}) = \varnothing$** on the entire smooth completion (via 2-descent on its genus-2 quotient $H_2$: $\operatorname{Sel}^{(2)}(J/\mathbb{Q}) \cong (\mathbb{Z}/2)^2$, rank `2`, $\mathrm{Ш}[2] = 0$, local tests at 3 and 2), $\operatorname{Aut}_{\overline{\mathbb{Q}}}(C_9) \cong (\mathbb{Z}/2)^3$, and exact Jacobian conductor **$77184 = 2^7 \cdot 3^2 \cdot 67$** via Liu's theorem.
   - Uniform positive rank of all 5 elliptic factors for every rational nonzero fixed aperture (via Mazur's theorem), and exact completeness of the **32 degenerate rational points at $s = 2, 3$** ($k = 24/25$) via quartic-field 2-descent over $\mathbb{Q}(\sqrt{-2}, \sqrt{34})$ and $p = 13$ elliptic Chabauty.

3. **Paper #3 (`7/9`, `8/9`, and `9/9` integral Picard lattices and Brauer–Manin obstructions):**
   - Unconditional proof of the exact geometric Picard number **$\rho(\tilde{V}_{\overline{\mathbb{Q}}}) = 426$** (`766 − 256 − 84`) for the $9/9$ resolution without Tate or Artin–Tate (independently corroborating K. Bąk, *aiXiv:2612.01669*, and refuting the lower bound `518` in Auel–Singer), and resolution of Bąk §9.5: the posted curve records plus 256 nodes span rank exactly **424**, with the two missing directions supplied by the octic conics $Q_1: m^2 = S^2 + D^2$ and $Q_2: m^2 = S^2 - 3D^2$.
   - Exact geometric/rational Picard ranks and algebraic Brauer groups $\operatorname{Br}_1(\tilde{X})/\operatorname{Br}(\mathbb{Q})$ across all 12 surfaces (`9/9`: `426/222`, $(\mathbb{Z}/2)^3$; `8a`: `164/86`, $\mathbb{Z}/2$; `8b`: `157/86`, $(\mathbb{Z}/2)^2$; `8c`: `150/82`, $(\mathbb{Z}/2)^3$; `BE`: `54/30`, $(\mathbb{Z}/2)^2$; `AB, AE, BD, BH`: $\mathbb{Z}/2$, with `BH` carrying class `V` from `6p`; `AC, AF, AJ`: `0`), verified by exact Hilbert-symbol lower bounds and 2-adic meridian saturation (plus braid-free proofs on auxiliary masks `173, 238, 350` and full invariant agreement on `254`).
   - Finiteness of $\operatorname{Br}(\tilde{X})/\operatorname{Br}(\mathbb{Q})$ via Frobenius characteristic polynomials ($P_p(p) \neq 0$), showing $U(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}(\tilde{X})} \neq \varnothing$ (the smooth Brauer–Manin obstruction cannot explain emptiness), while the open algebraic Brauer group satisfies $U(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}_1(U)} \neq \varnothing \iff U(\mathbb{Q}) \neq \varnothing$.

4. **Paper #4 (Low-genus curves on `7/9` and `8/9` magic square surfaces):**
   - Unified arithmetic geometry of all **8 `7/9` orbits**: no nondegenerate progression sections on any of the 27 pencils, uniform **even degree $D \ge 8$ over $\mathbb{Q}$** for every nondegenerate curve of genus $\le 1$ across all 8 masks, and plane-image exclusions (no conic image for $g \le 1$, no rational quartic image).
   - **Breaking the $D = 8$ frontier in genus zero via 3-adic valuation trees:** **$D \ge 10$ on `AJ` (`BCDEFGH`)** (including nonsplit conics over $\mathbb{Q}$), $\ge 2$ nonzero base divisors on `BH` (`ACDEFGJ`), and base-free `BEH` with a simple quadratic base point on `BDJ` or `BFG` on `AC` (`BDEFGHJ`, via a mod-9 cubic obstruction).
   - **Strict even degree $N \ge 12$ over $\mathbb{Q}$** for every nondegenerate curve of genus $\le 1$ on **all three `8/9` orbits (`8a, 8b, 8c`)**, proved via mod-5 flat closure, exhaustive $\mathbb{F}_5/\mathbb{F}_{25}$ enumerations (Appendix B), first-order mod-25 and intrinsic second-order mod-125 deformation-lifting obstructions (certified in Lean for the 4 additional `8b` elliptic octics), and reducible special cycles; geometric genus-2 exclusion through $N \le 6$ ($N \ge 8$ over $\mathbb{Q}$).

5. **Paper #5 (Carlson's `9/9` theorem, `7/9` octics, deep pure-Lean kernel certificates, and Mathlib `v4.36.0` bridges):**
   - **Self-contained proof and Lean-certified audit of Carlson's all-degree exclusion of nondegenerate $g \le 1$ curves on `9/9` over $\overline{\mathbb{Q}}$**: nine symmetric differentials force a common resultant divisor of degree **`27,184` (`24,262 + 2,922`)**, saturating the specialization budget (`Wave3_H_EightNineCarlson.lean`, 114 theorems, verified at both $c = -2$ and $c = 7$).
   - **Higher arithmetic degree barriers on `7/9` and `8/9`:** genus-zero lower bound **$D \ge 10$ on `BH`** (hourglass), two explicit genus-one octics attaining $D = 8$ on **`AB`** (rank 0) and **`BE`** (no 2-adic point), plus rational **`N \ge 14` in genus zero** and **`N \ge 10` in genus two** across all three `8/9` masks (`8a, 8b, 8c`) and `9/9` (`Wave3_G_SevenNineOctics.lean`, 31 theorems).
   - **Deep pure-Lean kernel closure (`lean/deep-kernel-cert/`, 122 theorems, zero Mathlib):** moves previously external scripts directly inside the Lean 4.36.0 kernel — character-eigenspace rank bounds (`lower424`/`upper424`), all 12 meridian presentations and lattice saturation audits (`51,200` translated rows), all 100 unrestricted mod-125 `8b` lifts, and the $\mathbb{F}_5$ degree-2/4 prefix.
   - **Mathlib `v4.36.0` theoretical bridges (`lean/magic-squares-mathlib/`, 183 theorems):** proves projective-to-integral reduction (with an explicit twice-Lo-Shu counterexample disproving primitive square scaling for arbitrary $k/9$), Hilbert-symbol product formula for `ABCDG`, rational parameterizations of all 22 non-`ABCDG` `5/9` orbits, and full `ℤ`-descent for the `ABDEFHJ` genus-7 curve.

6. **Paper #6 (Effective algebraic hyperbolicity on `9/9`, jet differentials on `8/9`, orbifold covers, and `7/9` genus-1 octics):**
   - **Effective algebraic hyperbolicity on `9/9`:** unconditional all-genus degree ceiling **$N \le 1836(2g - 2)$** over $\overline{\mathbb{Q}}$ via nine symmetric differentials (implying **finiteness of nondegenerate genus-2 images on `9/9`** geometrically, with only even degrees $10 \le N \le 3672$ remaining over $\mathbb{Q}$, and forcing every nondegenerate genus-2 second-jet lift into the common zero locus of $\ge 11{,}708{,}864$ independent negatively twisted invariant jets of weight `325` and twist `-93H`), together with exact `A_1`-node codimension $\lambda_m$ and disproof of the `16/6` slope heuristic on `8a` ($\limsup s_m/m^3 \le 26/15$).
   - **Regular jet differentials & ODE bounds on `8/9`:** explicit reflexive quartic pencil on `8a` (`w \ge 4 - 4g`), order-14 jet bounds, and a second-order algebraic ODE of degree `≤ 68` on `8a` (`Wave4_L_Core.lean` 64 embedded theorems + archival `Wave4_L_Hyperbolicity.lean` 374 theorems).
   - **Quasi-étale / orbifold covers across all 12 surfaces (`Wave4_K_OrbifoldDescent.lean`, 16 theorems):** $\pi_1^{\text{orb}}(V_{\text{sm}}) \cong (\mathbb{Z}/2)^{t-1}$ (order `32,768` on `9/9` via Todd–Coxeter), geometric irregularity $q(\tilde{W}) = 0$ for every finite cover (ruling out Albanese/Chabauty descent on covers), and explicit `A_1`-node twist `34` at Bremner's `AF` witness.
   - **Complete `M = 4` rational-$Y$ genus-1 octic classification across all 8 `7/9` masks (`Wave4_M_Constructive78.lean`, 10 theorems):** exactly **5 isolated rank-zero curves** (`AB`, `BE`, plus 3 new models on `AC`, `AJ`, `BD`), with `AE`, `AF`, `BH` excluded.

---

## Independent Verification (Lean 4.36.0)

Install Lean `v4.36.0` (pinned automatically by `lean-toolchain` via `elan`). All **six embedded preprint packages** plus `lean/deep-kernel-cert/` and `lean/open-problems/` have **zero external dependencies** and build cleanly offline (`lean/magic-squares-mathlib/` pins Mathlib `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```bash
# Paper #1 (243 theorems, zero Mathlib)
(cd lean/magic-squares-cert && lake build && lake env lean MagicSquaresCert/AxiomCheck.lean)

# Paper #2 (223 theorems, zero Mathlib)
(cd lean/six-of-nine-cert && lake build && lake env lean SixOfNineCert/AxiomCheck.lean)

# Paper #3 (417 theorems, zero Mathlib)
(cd lean/picard-brauer-cert && lake build && lake env lean PicardBrauerCert/AxiomCheck.lean)

# Paper #4 (201 theorems, zero Mathlib)
(cd lean/curves-seven-eight-cert && lake build && lake env lean CurvesSevenEightCert/AxiomCheck.lean)

# Paper #5 embedded package (145 theorems, zero Mathlib)
(cd lean/carlson-wave3-cert && lake build && lake env lean AxiomCheck.lean)

# Paper #5 pure-Lean companion (122 theorems, zero Mathlib)
(cd lean/deep-kernel-cert && lake build && lake env lean DeepKernelCert/AxiomCheck.lean)

# Paper #5 Mathlib v4.36.0 companion (183 theorems)
(cd lean/magic-squares-mathlib && lake build && lake env lean MagicSquaresMathlib/AxiomCheck.lean)

# Paper #6 embedded package (90 theorems, zero Mathlib)
(cd lean/hyperbolicity-wave4-cert && lake build && lake env lean AxiomCheck.lean)
```

Every `lake build` exits `0` with zero warnings, and every `AxiomCheck.lean` exits `0` confirming that all public theorems depend exclusively on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`, or no axioms). Each PDF also embeds its standalone Lean package verbatim; to extract with poppler, run `pdfdetach -saveall main.pdf` (pre-creating the module subdirectory for Papers #1–#4, e.g., `mkdir -p SixOfNineCert`; Papers #5–#6 use a flat root layout).

---

## Multi-Agent Workflow Disclosure

Prepared with a cross-model AI workflow under strict role separation (no model served as sole reviewer of its own work):
- **Vladimir Mynka** (sole author): research problem, mathematical direction (2020–2026), acceptance of results, and full scientific responsibility.
- **OpenAI GPT-5.5 & GPT-5.6 Sol** (May–July 2026): initial algebraic core, 23-orbit $5/9$ structuring, initial $\operatorname{Br}(\text{ABCDG})/\operatorname{Br}(\mathbb{Q})\cong \mathbb{Z}/2$ proof, positive outside witness, and conic-bundle enumeration (Paper #1).
- **GPT-6.2-Astra & GPT-6.3-Astra** (December 2026): unified $\mathbb{Q}$-arithmetic classification of $5/9$ (Paper #1), mathematical proofs, computations, Lean 4.36.0 algebraic/arithmetic certificates, and manuscript drafting (Papers #2–#6).
- **Claude Opus 5.5** (December 2026): pure Lean 4.36.0 formalization of `MagicSquaresCert` (Paper #1) and independent hostile mathematical refereeing across Papers #1–#6 (including independent C/PARI/SymPy/FLINT/braid-free re-derivations, catching the `space(d,P)` frame bug and supplying the mod-125 repair on `8b` in Paper #4, auditing Carlson's $c=-2$ and $c=7$ specializations and catching the mask-367 transcription cell in Paper #5, verifying the Newton-area fix and Todd–Coxeter cover ranks in Paper #6, and full air-gapped Lean rebuild/axiom audits).
- **Gemini** (December 2026): multi-agent orchestration, cross-model routing, and independent build/verification checks.

Each manuscript states an explicit Verification Boundary separating what is checked by the Lean 4.36.0 kernel, what is certified by executable external arithmetic checks, what is proved by classical algebraic geometry in prose, and what remains open.

## License

- Lean 4 code (`lean/`): MIT License (see `LICENSE`).
- Manuscripts (`papers/`): CC BY 4.0 (see [`papers/LICENSE`](papers/LICENSE)).
