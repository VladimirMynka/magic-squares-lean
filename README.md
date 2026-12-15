# Magic Squares of Squares — Final Six-Paper Series & Lean 4.36.0 Verification

**Author:** Vladimir Mynka ([ORCID: 0009-0007-0538-3716](https://orcid.org/0009-0007-0538-3716))  
**Interactive Lean 4 Proof Workbench:** [https://magic-squares.mynka.tech/en/lean](https://magic-squares.mynka.tech/en/lean) ([Русская версия](https://magic-squares.ru.mynka.tech/ru/lean))

This umbrella archive contains the **complete six-paper series** on the arithmetic geometry of $3 \times 3$ magic squares of squares (spanning $5/9$, $6/9$, $7/9$, $8/9$, and $9/9$ partial square configurations) together with **Lean 4.36.0 verification packages** totaling **2,040 public theorems**:
- **1,547 pure-Lean TCB-0 theorems** across six dependency-free packages (zero Mathlib, zero `import Std`, zero external Lake packages; every package passes `ulimit -s 8192` `lake env leanchecker` cleanly and is mirrored in its own focused per-paper verification repository with standalone external scripts, archived evidence, and GitHub Actions CI),
- **310 additional archival pure-Lean theorems** in [`lean/open-problems/OpenProblems/Wave4_L_Hyperbolicity.lean`](lean/open-problems/OpenProblems/Wave4_L_Hyperbolicity.lean) (beyond the 64 core theorems in Paper #5; SHA-256 `235ba534e7eac12eb141a45d2659a19d81a8fc0eddb4ee83313abd5f1820b892`),
- **183 Mathlib `v4.36.0` theorems** in [`lean/magic-squares-mathlib/`](lean/magic-squares-mathlib/) (pinned to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, digest `ee2754d1a8cccabf3800ee22101f4d4edfce189f5ec7f83a8784b8f18480926d`).

Every theorem across all packages uses **zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms** — strictly standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`, or axiom-free).

---

## Preprint Series, Dedicated TCB-0 Repositories & Live CI

Each paper has its own focused GitHub repository (with `certxiv.json`, standalone scripts, `evidence/`, SHA-256 manifests, and live GitHub Actions `leanchecker` CI):

| # | Preprint | Publications | Focused TCB-0 Repo & CI | Canonical PDF (embedded Lean) | Theorems |
|---:|---|---|---|---|---:|
| **1** | *The arithmetic of five square cells in a magic square* | [certXiv:2612.00111v3](https://certxiv.org/abs/certxiv:2612.00111v3) (**TCB-0**) · [aiXiv:2612.04755](https://aixiv.online/abs/2612.04755) | [`magic-squares-paper1-five-of-nine`](https://github.com/VladimirMynka/magic-squares-paper1-five-of-nine) [![CI](https://github.com/VladimirMynka/magic-squares-paper1-five-of-nine/actions/workflows/verify.yml/badge.svg)](https://github.com/VladimirMynka/magic-squares-paper1-five-of-nine/actions/workflows/verify.yml) | [`papers/five-of-nine-arithmetic/main.pdf`](papers/five-of-nine-arithmetic/main.pdf) (26 pp., 15 files) | **243** |
| **2** | *Arithmetic of six-square magic K3 surfaces, degenerate multiples, and adjacent bridges* | [certXiv:2612.00113v2](https://certxiv.org/abs/certxiv:2612.00113v2) (**TCB-0**) · [aiXiv:2612.04756](https://aixiv.online/abs/2612.04756) | [`magic-squares-paper2-six-of-nine`](https://github.com/VladimirMynka/magic-squares-paper2-six-of-nine) [![CI](https://github.com/VladimirMynka/magic-squares-paper2-six-of-nine/actions/workflows/verify.yml/badge.svg)](https://github.com/VladimirMynka/magic-squares-paper2-six-of-nine/actions/workflows/verify.yml) | [`papers/six-of-nine-k3-and-bridges/main.pdf`](papers/six-of-nine-k3-and-bridges/main.pdf) (66 pp., 12 files) | **263** |
| **3** | *Integral Picard lattices, Brauer--Manin obstructions, and orbifold covers of magic square surfaces* | [certXiv:2612.00114v3](https://certxiv.org/abs/certxiv:2612.00114v3) (**TCB-0**) · [aiXiv:2612.04758](https://aixiv.online/abs/2612.04758) | [`magic-squares-paper3-picard-brauer`](https://github.com/VladimirMynka/magic-squares-paper3-picard-brauer) [![CI](https://github.com/VladimirMynka/magic-squares-paper3-picard-brauer/actions/workflows/verify.yml/badge.svg)](https://github.com/VladimirMynka/magic-squares-paper3-picard-brauer/actions/workflows/verify.yml) | [`papers/picard-brauer-magic-surfaces/main.pdf`](papers/picard-brauer-magic-surfaces/main.pdf) (44 pp., 13 files) | **433** |
| **4** | *Low-genus curves on seven- and eight-square magic surfaces* | [aiXiv:2612.04759](https://aixiv.online/abs/2612.04759) | [`magic-squares-paper4-low-genus`](https://github.com/VladimirMynka/magic-squares-paper4-low-genus) [![CI](https://github.com/VladimirMynka/magic-squares-paper4-low-genus/actions/workflows/verify.yml/badge.svg)](https://github.com/VladimirMynka/magic-squares-paper4-low-genus/actions/workflows/verify.yml) | [`papers/low-genus-curves-seven-eight-nine/main.pdf`](papers/low-genus-curves-seven-eight-nine/main.pdf) (141 pp., 13 files) | **249** |
| **5** | *Carlson's theorem, effective hyperbolicity, and jet differentials on eight- and nine-square magic surfaces* | [aiXiv:2612.04760](https://aixiv.online/abs/2612.04760) | [`magic-squares-paper5-hyperbolicity`](https://github.com/VladimirMynka/magic-squares-paper5-hyperbolicity) [![CI](https://github.com/VladimirMynka/magic-squares-paper5-hyperbolicity/actions/workflows/verify.yml/badge.svg)](https://github.com/VladimirMynka/magic-squares-paper5-hyperbolicity/actions/workflows/verify.yml) | [`papers/carlson-hyperbolicity-and-jets/main.pdf`](papers/carlson-hyperbolicity-and-jets/main.pdf) (163 pp., 10 files) | **547** *(237 + 310)* |
| **6** | *Pure-kernel Lean 4.36.0 certificates and Mathlib v4.36.0 bridges for magic square surfaces* | [aiXiv:2612.04761](https://aixiv.online/abs/2612.04761) | [`magic-squares-paper6-lean-kernel`](https://github.com/VladimirMynka/magic-squares-paper6-lean-kernel) [![CI](https://github.com/VladimirMynka/magic-squares-paper6-lean-kernel/actions/workflows/verify.yml/badge.svg)](https://github.com/VladimirMynka/magic-squares-paper6-lean-kernel/actions/workflows/verify.yml) | [`papers/lean-kernel-and-mathlib-architecture/main.pdf`](papers/lean-kernel-and-mathlib-architecture/main.pdf) (13 pp., 62 files) | **305** *(122 + 183)* |
| | **Series Total** | **6 preprints** | **6 focused TCB-0 repos** | **6 PDFs · 453 pages · 125 embedded files** | **2,040** |

---

## Highlights by Paper

1. **Paper #1 — `5/9` Arithmetic (`magic-squares-cert`, 243 theorems):** Complete $\mathbb{Q}$-arithmetic classification of all 23 dihedral $5/9$ orbits; exactly one signed-root surface (`ABCDG`, Orbit 3) fails stable rationality over $\mathbb{Q}$, with $\operatorname{Br}(\text{ABCDG})/\operatorname{Br}(\mathbb{Q}) \cong \mathbb{Z}/2$, explicit conic fibration, and positive witness outside the Brauer–Manin obstruction.
2. **Paper #2 — Complete `16/16` `6/9` Atlas & Adjacent Bridges (`six-of-nine-cert`, 263 theorems):** Complete rational-point / Zariski-density closure across **all 16** dihedral $6/9$ K3 orbits — including the 4 two-parallel-triples orbits (`F4+`: `ABCEFG`, `ABCDGH`, `ABDEFH`, `BCDEFH`) via rank-2 elliptic fibrations — plus degenerate multiples classification, the exact homogeneous genus-7 descent on `ABDEFHJ`, exact Mordell–Weil ranks for all 36 adjacent-bridge genus-2 quotients, and second-descent / 5-adic Coleman eliminations on Bremner's `AF` bridge.
3. **Paper #3 — Picard Lattices, Brauer–Manin & Orbifold Covers (`picard-brauer-cert`, 433 theorems):** Exact geometric Picard number $\rho(\widetilde{V}_{511}) = 426$ (resolving Auel–Singer's 518 vs. 424 gap and identifying the two missing octic conics $Q_1, Q_2$), integral Picard lattices and exact algebraic Brauer groups $\operatorname{Br}_1(X_T)/\operatorname{Br}(\mathbb{Q}) \cong (\mathbb{Z}/2)^h$ across all twelve $7/9, 8/9, 9/9$ surfaces, explicit Azumaya bases I–V, finiteness of $\operatorname{Br}(X_T)/\operatorname{Br}(\mathbb{Q})$, equivalence of the open Brauer–Manin set with $U_T(\mathbb{Q})$, and complete orbifold fundamental groups $\pi_1^{\mathrm{orb}}(V_T) \cong (\mathbb{Z}/2)^{t-1}$ (`32,768` arrangement group on `9/9` via Todd–Coxeter) with $q(\widetilde{W}) = 0$ and simultaneous compact Brauer–Manin survival on every finite cover.
4. **Paper #4 — Low-Genus Curves on `7/9` & `8/9` (`curves-seven-eight-cert`, 249 theorems):** Complete low-degree curve classification on `7/9` and `8/9` surfaces (including the `8b` mod-125 unrestricted obstruction, `8/9` genus-0 $N \ge 14$ and genus-2 $N \ge 10$ exclusions with both $e=4$ geometrically and $e=2$ over $\mathbb{Q}$ ruled out at $N=10$), the `7/9` $D = 8$ genus-0 frontier closed on **3 of 8** masks (`AJ`, `BH`, `AC`), and complete $M=4$ rational-$Y$ genus-1 octic classification across all 8 `7/9` masks (exactly 5 isolated rank-zero models on `AB`, `BE`, `AC`, `AJ`, `BD`).
5. **Paper #5 — Flagship: Carlson's Theorem, Effective Hyperbolicity & Jet Differentials (`hyperbolicity-jets-cert`, 237 focused + 310 archival = 547 theorems):** Self-contained all-degree proof and audit of Carlson's $9/9$ theorem (two independent specializations $c=-2, 7$), the tightened $D_4$-halved effective hyperbolicity ceiling **$2N \le 1833(2g-2)$** on $9/9$ narrowing the genus-2 window from both ends to **$7 \le N \le 1833$** over $\overline{\mathbb{Q}}$ ($e=1$ at $7,8$) and **even $12 \le N \le 1832$** over $\mathbb{Q}$ ($e=1$ at $12$; all $4 \mid N$ rational double covers excluded), invariant third-order Demailly–Semple jet algebra on all three `8/9` masks (regular twist $-H$ weights `40 / 56 / 87`, genus-2 vanishing thresholds $N \ge 19 / 26 / 41$), second-order ODE degree bounds ($\le 55$ exact minimum on `8a`), global cubic-envelope obstruction, reflexive vanishing on `510` through order 16, and $D_4$-halved contact bound $N \le \max(1328, 153A/4)$.
6. **Paper #6 — Formal Verification Architecture (`deep-kernel-cert` 122 pure-kernel + `magic-squares-mathlib` 183 Mathlib = 305 theorems):** Deep pure-kernel Lean 4.36.0 verification replacing external arithmetic scripts for all 12 meridian presentations (`51,200` translated rows), character rank certificates, all 100 mod-125 unrestricted lifts, and the $\mathbb{F}_5$ genus-0 degree-2/4 prefix; paired with the Mathlib `v4.36.0` theoretical bridge package (refuting arbitrary-mask primitive scaling via twice Lo Shu, proving squarefree integral normalization, arithmetic Hilbert reciprocity on `ABCDG`, all 22 rational signed-root charts, and homogeneous genus-7 descent on `ABDEFHJ`) plus the complete 2,040-theorem series accounting.

---

## Independent Verification (Lean 4.36.0)

Install Lean `v4.36.0` (pinned automatically by `lean-toolchain` via `elan`). All **six pure-kernel packages** plus `lean/open-problems/` have **zero external dependencies**, zero `import Std`, and pass `ulimit -s 8192` `lake env leanchecker` cleanly (`lean/magic-squares-mathlib/` pins Mathlib `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```bash
# Paper #1 (243 theorems, zero Mathlib)
(cd lean/magic-squares-cert && ulimit -s 8192 && lake build && lake env lean MagicSquaresCert/AxiomCheck.lean)

# Paper #2 (263 theorems, zero Mathlib)
(cd lean/six-of-nine-cert && ulimit -s 8192 && lake build && lake env lean SixOfNineCert/AxiomCheck.lean)

# Paper #3 (433 theorems, zero Mathlib)
(cd lean/picard-brauer-cert && ulimit -s 8192 && lake build && lake env lean PicardBrauerCert/AxiomCheck.lean)

# Paper #4 (249 theorems, zero Mathlib)
(cd lean/curves-seven-eight-cert && ulimit -s 8192 && lake build && lake env lean CurvesSevenEightCert/AxiomCheck.lean)

# Paper #5 focused package (237 theorems, zero Mathlib; ~13–25 min on 2 cores)
(cd lean/hyperbolicity-jets-cert && ulimit -s 8192 && LEAN_NUM_THREADS=2 lake build && lake env leanchecker -v && lake env lean AxiomCheck.lean)

# Paper #6 pure-kernel package (122 theorems, zero Mathlib; digest cfca5964...)
(cd lean/deep-kernel-cert && ulimit -s 8192 && LEAN_NUM_THREADS=2 lake build && lake env lean DeepKernelCert/AxiomCheck.lean)

# Paper #6 Mathlib v4.36.0 companion (183 theorems; digest ee2754d1...)
(cd lean/magic-squares-mathlib && lake build && lake env lean MagicSquaresMathlib/AxiomCheck.lean)
```

Every `lake build` exits `0` with zero warnings, every `leanchecker` replay exits `0` under Linux's default 8 MiB stack, and every `AxiomCheck.lean` confirms that all public theorems depend exclusively on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`, or no axioms). Each canonical PDF also embeds its standalone pure-Lean package verbatim via `embedfile`; extract with Poppler `pdfdetach -saveall main.pdf` (pre-creating the module subdirectory for Papers #1–#4 and #6, e.g., `mkdir -p DeepKernelCert`; for Paper #5, `mkdir Certificates && mv Wave*.lean Certificates/`).

---

## Multi-Agent Workflow Disclosure

Prepared with a cross-model AI workflow under strict role separation (no model served as sole reviewer of its own work):
- **Vladimir Mynka** ([ORCID: 0009-0007-0538-3716](https://orcid.org/0009-0007-0538-3716), sole author): research problem, mathematical direction (2020–2026), acceptance of results, and full scientific responsibility.
- **OpenAI GPT-5.5 & GPT-5.6 Sol** (May–July 2026): initial algebraic core, 23-orbit $5/9$ structuring, initial $\operatorname{Br}(\text{ABCDG})/\operatorname{Br}(\mathbb{Q})\cong \mathbb{Z}/2$ proof, positive outside witness, and conic-bundle enumeration (Paper #1).
- **GPT-6.2-Astra & GPT-6.3-Astra** (December 2026): unified $\mathbb{Q}$-arithmetic classification of $5/9$ (Paper #1), mathematical proofs, computations, Lean 4.36.0 algebraic/arithmetic certificates, and manuscript drafting (Papers #2–#6).
- **Claude Opus 5.5** (December 2026): pure Lean 4.36.0 formalization of `MagicSquaresCert` (Paper #1) and independent hostile mathematical refereeing across all six papers (independent C/PARI/SymPy/Singular/FLINT/braid-free/Coleman re-derivations and full air-gapped Lean rebuild & axiom audits of every embedded PDF package).
- **Gemini** (December 2026): multi-agent orchestration, cross-model routing, CI verification, and independent build checks.

Each manuscript states an explicit Verification Boundary separating what is checked by the Lean 4.36.0 kernel, what is certified by executable external arithmetic checks, what is proved by classical algebraic geometry in prose, and what remains open.

## License

- Lean 4 code (`lean/`): MIT License (see [`LICENSE`](LICENSE)).
- Manuscripts (`papers/`): CC BY 4.0 (see [`papers/LICENSE`](papers/LICENSE)).
