# MagicSquaresCert: Lean 4 certificate for Magic3 and the ABCDG surface

A pure Lean 4 (`v4.36.0`) Lake package with no dependencies (no Mathlib).
Algebraic and arithmetic universal statements are quantified over all integers,
and the Erratum 2 projective non-equivalence theorem (`erratum2_orbit3_distinct_over_char0_field`)
is quantified over every field `K` of characteristic zero (`Lean.Grind.Field K`,
`IsCharP K 0`, covering `ℚ`, `ℚ̄`, and `ℂ`). Concrete numbers
appear only where the object itself is what the theorem is about: the positive
outside witness, the point `[1:1:1:1:1]`, the five pencil roots, and the finite
residue/primality certificates for specific moduli.

No `sorry`, no `native_decide`, no `axiom` declarations. Polynomial identities
use core `grind` (its commutative-ring / Gröbner engine); linear facts use `omega`;
finite facts about specific numbers use `decide`. The larger finite tables use
`decide +kernel`: the kernel evaluates them directly, with no `Lean.ofReduceBool`.

**Theorem count: 243 public theorems**, by module:

| Module | Theorems |
|---|---|
| Arith | 8 |
| Magic3 | 15 |
| ConicBundle | 33 |
| WitnessAndCurve | 30 |
| PencilAndObstruction | 23 |
| All23Orbits | 43 |
| RationalMaps | 24 |
| OrbitExtension | 24 |
| SmoothAndNodes | 29 |
| MainTheorems | 14 |

`AxiomCheck.lean` queries all 243 of them.

**Appendix facade.** `MagicSquaresCert/MainTheorems.lean` collects 12 certificate statements reproduced in the appendix:

1. `magic3_characterization`
2. `burnside_23_orbits_126`
3. `all_23_orbits_unique_magic_extension`
4. `erratum1_orbit22_four_nodes`
5. `erratum2_orbit3_distinct_over_char0_field`
6. `all_22_rational_orbits_birational`
7. `five_smooth_discriminants_and_vav`
8. `eighteen_singular_nodes_and_split_lines`
9. `abcdg_pencil_and_brauer_inputs`
10. `abcdg_global_conic_bundle_recovery`
11. `abcdg_residue_obstruction_and_veronese_layer`
12. `abcdg_outside_curve_and_positive_witness`

The file also contains two helper lemmas: `lin5_squares` and `orbitTable_getD_mem`.

## Build and verify

```bash
cd lean/magic-squares-cert
export LEAN_NUM_THREADS=2
ulimit -s 8192
lake build
lake env leanchecker MagicSquaresCert.All23Orbits MagicSquaresCert.Arith MagicSquaresCert.ConicBundle MagicSquaresCert.Magic3 MagicSquaresCert.MainTheorems MagicSquaresCert.OrbitExtension MagicSquaresCert.PencilAndObstruction MagicSquaresCert.RationalMaps MagicSquaresCert.SmoothAndNodes MagicSquaresCert.WitnessAndCurve MagicSquaresCert
lake env lean MagicSquaresCert/AxiomCheck.lean
```

## Modules and theorem inventory (namespace `MagicSquaresCert`)

### `Arith.lean`: elementary number theory
- `not_square_of_between`: if `k*k < n < (k+1)*(k+1)` then `n` is not the square of any integer.
- `ResidueCheck q n`: a decidable finite certificate saying that modulo `q`, `i²n ≡ j²` forces `i ≡ 0`.
- `dvd_of_residueCheck`: transfers the certificate from residues to all integers.
- `no_scaled_square`: a certificate plus infinite descent on `|l|` shows that `l*l*n = m*m` forces `l = 0`, so `n` is not a rational square.
- `sqrt_two_irrational`: for all integers, `2s² = r²` forces `r = 0 ∧ s = 0`.
- `two_not_rat_square`, `three_not_rat_square`, `six_not_rat_square`.

### `Magic3.lean`: magic squares and the ABCDG equivalence
- `Sq3` is the grid with rows `A B C / D E F / G H J`. `IsMagic3With q S` says all 8 lines sum to `S`. `IsMagic3 q` says some such `S` exists.
- `param E x y = ⟨E-x, E+x-y, E+y, E+x+y, E, E-x-y, E-y, E-x+y, E+x⟩`.
- `param_isMagic3With`: every `(E,x,y)` gives a magic square with sum `3E`.
- `magic_sum_eq_three_center`: in any magic square, `S = 3E`.
- `magic_centrosymmetric`: `A+J = B+H = C+G = D+F = 2E`.
- `magic_eq_param`: any magic square equals `param E (E-A) (C-E)`.
- `isMagic3_iff_param`: the exact equivalence.
- `Qyellow b c d g = b²+c²-d²-g²` and `Qbrown a b c d g = 2a²+2b²-c²-3g²`. `HasABCDGSquares` means `A,B,C,D,G = a²,b²,c²,d²,g²`.
- `abcdg_necessity`: magic plus the five squares implies `Qyellow = 0 ∧ Qbrown = 0`.
- `brown_twice_center`: `c²+g² = 2(a²+b²-g²)`. Also `brown_two_dvd` (`2 ∣ c²+g²`) and `brown_parity` (`c ≡ g mod 2`).
- `abcdgSquare a b c d g = ⟨a², b², c², d², (c²+g²)/2, c²+g²-d², g², c²+g²-b², c²+g²-a²⟩`. `abcdgSquare_center` shows its centre is exactly `a²+b²-g²`.
- `abcdg_sufficiency`: both quadrics vanishing implies `abcdgSquare` is magic with sum `3·(c²+g²)/2`.
- `abcdg_iff`: an ABCDG magic square exists iff `Qyellow = 0 ∧ Qbrown = 0`.
- `abcdg_unique`: such a square is necessarily `abcdgSquare a b c d g`.

### `ConicBundle.lean`: the conic bundle and its global recovery
1. `detM_eq_neg_Qyellow`, `detM_eq_zero_iff`: `det [[b+d,c+g],[c-g,d-b]] = -Qyellow`.
2. `vertex_excluded`: `M = 0` together with `Qbrown = 0` forces `a=b=c=d=g=0`.
3. The forward map is `fb/fc/fd/fg`: `(rP-sQ, sP+rQ, rP+sQ, rQ-sP)`.
   - `forward_yellow`: the image satisfies `Qyellow = 0`.
   - `forward_brown`: `Qbrown = 2(a² - αP² - βQ²)`, where `α = 2s²-r²` and `β = 2r²-s²`.
   - `forward_matrix`: `M = (2rP, 2rQ; 2sP, 2sQ)`.
   - `forward_brown_iff`: on the image, `Qbrown = 0` iff the residual conic holds.
4. `alpha_ne_zero`, `beta_ne_zero`, `fiber_det_ne_zero`: for `(r,s) ≠ 0`, `αβ ≠ 0`, so every rational fiber is a smooth conic.
5. Recovery charts.
   - `RowProp r s` means `r·row₂ = s·row₁`.
   - `chart1`: `(P,Q) = (b+d, c+g)` maps to `2r·(b,c,d,g)`.
   - `chart2`: `(P,Q) = (c-g, d-b)` maps to `2s·(b,c,d,g)`.
   - `base_unique`: the base `[r:s]` is projectively unique when `M ≠ 0`.
   - `exists_base`: a base always exists.
   - `global_recovery`: every nonzero point with `Qyellow = Qbrown = 0` is the forward image, scaled by an explicit `λ ≠ 0`, of a nonzero base `(r,s)` and a nonzero fiber point `(A',P',Q')` with `A'² = αP'² + βQ'²`.
6. Universal conic projection for `F = x² - αy² - βz²`.
   - `proj_Fq`: `F(proj(O,U)) = F(U)²·F(O)`.
   - `proj_on_conic`: if `O` is on the conic, so is every projection.
   - `proj_self_on_conic`: for `X` on the conic, `proj(O,X) = 2B(O,X)·X`.
   - `lagrange_identity`: `F(O)F(X) - B² = -α·c₃² - β·c₂² + αβ·c₁²`.
   - `tangent_proportional`: if `αβ ≠ 0`, `F(O) = F(X) = B(O,X) = 0`, then `O × X = 0`.
   - `fiber_all_points`: every conic point is either recovered by the parameter `U = X` or is proportional to `O`.
   - Transverse-line parametrization (main.tex, the paragraph on soluble fibers). It uses a linear functional `ℓ = lin w` with `k = ℓ(O) ≠ 0`. Taking `w = e_j` gives the paper's chart `U_j = 0`.
     - `lin_parallel`: proportional vectors satisfy `ℓ(U)·O = ℓ(O)·U`.
     - `transverse_param_on_line`: the inverse parameter `U = kX - ℓ(X)O` satisfies `ℓ(U) = 0`.
     - `transverse_inverse`: `proj(O,U) = 2k²B(O,X)·X`.
     - `transverse_inverse_nondegenerate`: for `X` projectively distinct from `O`, the scale `2k²B(O,X)` is nonzero and `U ≠ 0`.
     - `tangent_parameter`: a nonzero `U` with `ℓ(U) = 0` and `B(O,U) = 0` has `F(U) ≠ 0` and `proj(O,U) = -F(U)·O`.
     - `tangent_parameter_exists`: such a `U` exists, namely `U = w × (o₁, -αo₂, -βo₃)`.
     - `proj_transverse_ne_zero`: a nonzero parameter never gives the zero vector.
     - `transverse_surjective`: every nonzero point of the conic is, up to nonzero scalars, `proj(O,U)` for a nonzero `U` on the line.
7. Published-cover invariants (cover condition `2s²-r² = u²`).
   - `cover_inv1`: `2(c-g)²-(b+d)² = (2Pu)²`.
   - `cover_inv2`: `2(d-b)²-(c+g)² = (2Qu)²`.
   - `cover_nonzero_column_square`: every nonzero point has a nonzero column whose invariant is a square.
   - `cover_inv1_scaled`: projective form. If `μ·image = λ·(b,c,d,g)`, then `λ²·inv1 = (2μPu)²`.

### `WitnessAndCurve.lean`
- The δ = 23 curve: `curve_base` (`α(3,4) = 23`, `β(3,4) = 2`), `curve_eq_forward`, `curve_conic` (`a(k)² = 23P(k)² + 2Q(k)²`), `curve_yellow`, `curve_brown`, `curve_magic`. All hold for every `k : Int`.
- The witness `(a,b,c,d,g) = (-24805, -3007, 33499, 33001, -6493)`:
  - `witness_yellow`, `witness_brown`.
  - `witness_construction`: `abcdgSquare` gives exactly the 9 entries.
  - `witness_magic`: the magic sum is `1746513075`.
  - `witness_positive`, `witness_pairwise_distinct` (`List.Nodup`, covering all 36 pairs).
  - `witness_squares`, `witness_{E,F,H,J}_not_square`, `witness_exactly_five_squares`.
- Published cover, for all 16 `Bool⁴` sign choices:
  - `witness_inv1_values`: the invariant takes one of the values {162072008, 1902144064, 559008036, 2299080092}.
  - `witness_col1_nonzero`: the first column is never zero.
  - `witness_sign_invariants`: the invariant is not an integer square (square brackets).
  - `witness_inv1_not_rat_square`: the invariant is not a rational square (residue certificates mod 3, 11, 7, 3).
  - `witness_not_in_published_cover`: no point of the cover equals any signed witness, for any integer data and any nonzero rescaling. This is the projective, rational statement.

### `PencilAndObstruction.lean`
- `Qpen p q = q·Qyellow + p·Qbrown`, with diagonal `(2p, 2p+q, q-p, -q, -3p-q)`. Proved by `Qpen_eq`.
- `pencilDet_factor`: `det = -2pq(2p+q)(p-q)(3p+q)`. `pencilDet_affine` gives the `q = 1` form.
- `pencilDet_eq_zero_iff`: the determinant vanishes exactly on 5 lines.
- Roots `[0:1], [-1:2], [1:1], [-1:3], [1:0]`:
  - `singularRoots_are_roots`, `singularRoots_distinct`, `singularRoots_complete`.
  - `singularRoots_rank_four`: each root member has exactly 4 nonzero diagonal entries.
- Discriminant products:
  - `rank4Disc_values`: `1, 12, 24, 24, 12`.
  - `rank4Disc_affine`: these are `1, 3/4, 24, 8/27, 12` cleared by `q⁴`.
  - `rank4Disc_square_classes`: classes `1, 3, 6, 6, 3`.
  - `rank4Disc_classes_indexed`: a single table indexed by `singularRoots`. It shows `rank4Disc = class·k²` with `k ≠ 0`, and the classes in root order are `(1, 3, 6, 6, 3)`.
  - `square_classes_nontrivial`: 2, 3 and 6 are not rational squares.
- The point `[1:1:1:1:1]`:
  - `one_on_surface`, `one_on_pencil`.
  - `hgYellow` and `hgBrown` are the half-gradients. `surface_taylor` proves the exact Taylor expansion of both quadrics at any point. `jacMinor` is the 2×2 minor of those rows. `one_jacobian_rank_two` shows the `(a,b)` minor at `[1:1:1:1:1]` is `-2 ≠ 0`, so the Jacobian has rank 2.
  - `pencil_taylor`: `Q(1+x) = 2·tangent(x) + Q(x)`.
  - `tangent_class3`: `(-2a+3c-2d+g)` and `(2a+2b-c-3g)`.
  - `tangent_class6`: `(2a+3b-d-4g)` and `(-2a+b+4c-3d)`.
  - `one_not_vertex`.
- `generic_fiber_coeffs`: the base `[t:1]` gives the fiber `x² - (2-t²)y² - (2t²-1)z²`.
- `two_thirds_not_square_in_Q_sqrt2`: there are no integers `x, y, d` with `d ≠ 0`, `3(x²+2y²) = 2d²` and `2xy = 0`.

### `All23Orbits.lean`: all 23 orbits and pencil data for comparison with Auel–Singer (arXiv:2609.09351v1, Table 1)
Data comes from `papers/five-of-nine-arithmetic/main.tex` (the orbit table and the configuration lists) and from the `FIGURE`/`ROWS` data in `scripts/prove_five_of_nine_q_arithmetic.py`. Cells `A…J` are numbered `0…8`.
- Cell coordinates.
  - `cellRow` is the paper's `ROWS` matrix.
  - `cellOf_param` identifies it with `Magic3.param` via `param h (-x) y`.
  - `linCells_param` expands `Σ cᵢ·cell(kᵢ)` in the basis `(h, x, y)`.
- `orbit_pencils_certified`: for all 23 rows of `orbitTable`:
  - both pencil rows annihilate the three basis columns on the selected cells;
  - the two rows are linearly independent, and each sums to 0;
  - the five selected cells have rank 3, so `a, b` span the full annihilator.
- `orbit_pencils_vanish_on_magic`: every magic square satisfies `Σ aᵢ·cell = Σ bᵢ·cell = 0` for every orbit.
- `d4_group`: `d4Perms` has 8 distinct elements, is closed under composition, and maps magic lines to magic lines.
- `burnside_partition`:
  - there are 126 five-subsets, and each lies in exactly one of the 23 orbits;
  - the orbit sizes are `[8,4,4,8,8,8,4,8,4,8,4,4,8,8,8,4,4,8,4,4,4,1,1]` and sum to 126.
- `orbit_types`:
  - the counts of distinct roots match the paper's S/D/F column;
  - at every root, corank equals multiplicity, so all elementary divisors are linear.
- **Erratum 1 (orbit 22, ACEGJ).**
  - `orbit22_mem`: orbit 22 is in the table.
  - `orbit22_diag`: the diagonal is `(v, u, -2(u+v), u, v)`.
  - `orbit22_det`: the determinant is `-2u²v²(u+v)`.
  - `orbit22_det_eq_zero_iff`: it vanishes exactly at `u = 0`, `v = 0` or `u + v = 0`.
  - `orbit22_ranks`: for every `t ≠ 0` the member has rank 3 at `[0:t]` and `[t:0]`, and rank 4 at `[t:-t]`. This gives Segre symbol `[(1,1),(1,1),1]`, which is type F.
- **Erratum 2 (orbit 3, ABCDG, versus orbits 1, 2, 8, 9).**
  - The canonical list follows the paper: normalize over every ordered triple of distinct support points, sort, and take the lexicographic minimum. The functions are `canonList`, `normPt`, `imgPt`, `sortPt` and `lexLt`.
  - `orbit_canonical_lists`: all 23 lists match the paper.
  - `six_configuration_classes`: exactly 6 distinct lists occur.
  - `canonical_reference_lists`:
    - Auel–Singer's smooth set `{-2,-1,0,2,∞}` normalizes to `(∞,-3,-1,0,1)`, and the ABCDG set `{0,-1/2,1,-1/3,∞}` normalizes to `(∞,-8,-2,0,1)`;
    - only orbit 3 has the second list, and orbits 1, 2, 8, 9 have the first.
  - `orbit{1,2,8,9,3}_equiv`, `asSmooth_equiv`, `asABCDG_equiv`: explicit invertible integer matrices give the projective equivalences (`ProjEquivInt`).
  - `ProjEquivInt.toField`: an integer equivalence carries over to every field of characteristic 0.
  - Non-equivalence over every field of characteristic 0. Here `K` is any `Lean.Grind.Field` with `IsCharP K 0`, for example `ℚ` (`Rat`).
    - `H4` is the cleared form of `(λ+1)(λ-2)(2λ-1)` for the cross-ratio `λ`. `j_minus_1728` proves `256(λ²-λ+1)³ - 1728λ²(λ-1)² = 64((λ+1)(λ-2)(2λ-1))²`, so `H4 = 0` means the four points are harmonic (`j = 1728`).
    - `H4K_transform`: under any matrix and any nonzero rescaling of the points, `H4` is multiplied by `(n₀n₁n₂n₃·det²)³`.
    - `H4K_cast`: computing `H4` in `K` from integer points gives the cast of the integer value.
    - `harmonic_quadruples`: `(∞,-3,-1,1)` and its counterparts in the smooth configurations are harmonic.
    - `nonharmonic_s3`, `nonharmonic_orbit3`, `nonharmonic_asABCDG`: no ordered quadruple of distinct points in these sets is harmonic.
    - `not_projEquiv_of_harmonic`: the general invariance argument.
    - `s3_not_equiv_sAS`, `asABCDG_not_equiv_asSmooth`, `orbit3_not_equiv_smooth_orbits`: the resulting non-equivalences over `K`.

### `OrbitExtension.lean`: converse and uniqueness for all 23 orbits
- `ExtCert o Δ` has three parts:
  - `Δ ≠ 0`;
  - five values `w` satisfy both pencil relations iff `Δ·w` are the marked cells of an integer magic square;
  - that magic square is unique, given its marked cells.

  Each `Δ` is a 3×3 minor of `M_T`, taken from `extDelta = [-3,…,-2]`.
- `ext_orbit1` … `ext_orbit23` prove this for each orbit, and `all_orbits_ext` collects them.
- Over `ℚ`, dividing by `Δ` gives: the marked cells can be prescribed as `zᵢ²` iff both pencil equations hold, and the rational square is then unique.

### `RationalMaps.lean`: explicit birational maps for the 22 rational orbits
The integer forms come from the recipe in main.tex ("Explicit plane coordinates…"). `RatMapCert r` bundles the following for each map:
- The data agrees with `orbitTable`.
- The two pencil members are distinct and eligible, meaning rank 3, or rank 4 with square discriminant.
- Tangent-plane factorizations `c·q = H·K + L·N` with `c > 0` hold for all `z`.
- Both quadrics vanish on `φ(t,h)` for all `t, h`.
- `φ(t,h)` lies on both planes, and the inverse is exact: `H₁(φ) = t·L₁(φ)` and `H₂(φ) = h·L₂(φ)`.
- `L₁(φ)` and `L₂(φ)` are both nonzero at an explicit point.

The proofs are `ratMap1_cert` … `ratMap23_cert` (orbit 3 omitted), collected in `all_ratMaps_cert`. The scope of these identities is described below.

### `SmoothAndNodes.lean`
- **Rational squares.** `IsRatSquare` is defined here.
  - `not_isRatSquare_neg`: negative integers are not rational squares.
  - `not_isRatSquare_of_check`: a residue certificate rules out a rational square.
  - `classValues_bridge`: for every value used, rational squareness agrees with the integer test `sqB`.
- **Smooth orbits.**
  - `smooth_discriminants`: five simple roots, each member of rank 4, and discriminant `classᵢ·kᵢ²` with the paper's class rows.
  - `vav_criterion`: no qualifying pair for orbits 1, 2, 8, 9; exactly `(1,3)` and `(2,4)` for ABCDG; no triple of equal nonsquare classes. It uses `qualifies_iff` and `triple_iff`.
  - `smooth_j_invariants`: the paper's j-multisets, as reduced fractions.
- **Singular orbits.**
  - `node_certs`: every rank-3 member has its two zero axes, the independent member is nonzero on both, and `-wᵢwⱼ = cls·k²`. The node table lists exactly the double roots.
  - `node_classes`: the class table of main.tex Section 5.
  - `class_nonsquares`: the nontrivial classes are not rational squares.
  - `four_node_disjoint`: the vertex axis pairs are disjoint in the six four-node orbits.
  - `split_cert_orbit{12,13,14,16,17,18,21}` and `split_lines`, via `SplitCert`:
    - `wᵢ + wⱼ = 0`;
    - `N`, `N'` and `V = O − N` lie on both quadrics;
    - every point `sN + tV` lies on both quadrics, for all `s, t`;
    - `N, V, N'` are independent, so `N'` is not on the line `NV`.
- **Segre types.** `segre_type_counts`: the subsets split `28, 76, 22` by type, and `28·16 + 76·8 + 22·4 = 1144`. The per-type counts are proved separately in Section 2.
- **Veronese layer.** `veronese_identity`, `verU_ne_zero`, `verS_ne_zero`, `veronese_kappa_ne_zero`, `veronese_fiber_identity`.

## Scope boundary

The TCB-0 replay covers 243 Lean theorems. The paper supplies the geometric and arithmetic deductions below.

- Section 2 derives normality, geometric integrality and the anticanonical embedding from the pencil data. It proves the six geometric classes and the line counts. Four distinct zeros give eight lines in D. Two double zeros give four lines in F. Lean checks the orbit partition, configuration data and weighted arithmetic using 16, 8 and 4.
- In Section 6, `RatMapCert` proves integer identities for the two quadrics, factorizations, plane equations and quotient recovery. Its `phi : Int → Int → List Int` field has general function type. Inspection of the 22 concrete charts gives five polynomial coordinates and expansion identifies the signed maximal minors up to projective scale. Density of the integer grid extends the identities to polynomials. A certified evaluation makes both denominators nonzero on a common nonempty open. The left inverse there and geometric integrality give birationality.
- For Sections 4–5 Lean checks ranks, discriminants with square factors, square-class comparisons, equal pairs, outside nonsquares, absence of a qualifying triple, tangent forms, node fields and split-line identities. The paper applies Várilly-Alvarado–Viray, relative Picard descent and stable birational invariance to obtain the Brauer groups and stable irrationality. Those conclusions lie outside the formal statements.
- Section 7 uses Hasse–Minkowski for a terminating enumeration with recoverable parameters on soluble fibers. The base direction and a parameter relative to a chosen fiber point recover a signed point. Section 8 establishes exclusion from the trivial square-class cover of either ruling for the positive witness.
