/-
Headline theorems of "The arithmetic of five square cells in a magic square",
stated for verbatim inclusion in the paper's appendix.  Every statement is
proved in pure Lean 4.36.0 with no Mathlib, no unfinished proofs, no native evaluation and only the
standard axioms, from the modules `Magic3`, `ConicBundle`,
`WitnessAndCurve`, `PencilAndObstruction`, `All23Orbits`, `OrbitExtension`,
`RationalMaps` and `SmoothAndNodes`.  Integer statements are the
cleared-denominator forms of the rational ones.
-/
import MagicSquaresCert.Arith
import MagicSquaresCert.Magic3
import MagicSquaresCert.ConicBundle
import MagicSquaresCert.WitnessAndCurve
import MagicSquaresCert.PencilAndObstruction
import MagicSquaresCert.All23Orbits
import MagicSquaresCert.RationalMaps
import MagicSquaresCert.OrbitExtension
import MagicSquaresCert.SmoothAndNodes

namespace MagicSquaresCert

theorem lin5_squares (v : List Int) (z0 z1 z2 z3 z4 : Int) :
    lin5 v [z0 ^ 2, z1 ^ 2, z2 ^ 2, z3 ^ 2, z4 ^ 2] = quad5 v [z0, z1, z2, z3, z4] := by
  match v with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem orbitTable_getD_mem : ∀ k, k < 23 → orbitTable.getD k orbit22 ∈ orbitTable := by
  decide +kernel

/-- **1. Magic squares.** An integer 3×3 grid is magic iff it is
`h·𝟙 + (x, y)`-parametrized, `A = E-x, B = E+x-y, C = E+y, D = E+x+y,
F = E-x-y, G = E-y, H = E-x+y, J = E+x`; the magic sum is `3E`. -/
theorem magic3_characterization (q : Sq3) :
    (IsMagic3 q ↔ ∃ E x y, q = param E x y) ∧ ∀ S, IsMagic3With q S → S = 3 * q.E :=
  ⟨isMagic3_iff_param q, fun _ h => magic_sum_eq_three_center h⟩

/-- **2. Burnside.** The 126 five-subsets of the 9 cells split into exactly the
23 dihedral orbits of Auel–Singer Figure 5, of sizes summing to 126. -/
theorem burnside_23_orbits_126 :
    orbitTable.length = 23 ∧ masks5.length = 126 ∧
    (∀ m ∈ masks5, (orbitReps.filter fun r => (orbitOf r).contains m).length = 1) ∧
    (orbitReps.map fun r => (orbitOf r).length).foldl (· + ·) 0 = 126 :=
  ⟨orbit_pencils_certified.1, burnside_partition.1, burnside_partition.2.1,
    burnside_partition.2.2.1⟩

/-- **3. Pencils and unique extension (all 23 orbits).** For each orbit the two
pencil rows `a, b` annihilate the magic-square columns on the marked cells; and
signed roots `z` satisfy `Σ aᵢzᵢ² = Σ bᵢzᵢ² = 0` iff `Δ·zᵢ²` (explicit `Δ ≠ 0`)
are the marked cells of an integer magic square, which is then unique.  Over
`ℚ`: the marked cells can be `zᵢ²` iff both pencil equations hold, uniquely. -/
theorem all_23_orbits_unique_magic_extension :
    ∀ k, k < 23 →
      let o := orbitTable.getD k orbit22
      let Δ := extDelta.getD k 0
      Δ ≠ 0 ∧
      (∀ q : Sq3, IsMagic3 q → linCells q o.a o.cells = 0 ∧ linCells q o.b o.cells = 0) ∧
      (∀ z0 z1 z2 z3 z4 : Int,
        (quad5 o.a [z0, z1, z2, z3, z4] = 0 ∧ quad5 o.b [z0, z1, z2, z3, z4] = 0) ↔
          ∃ q : Sq3, IsMagic3 q ∧
            cellsOf q o.cells = [Δ * z0 ^ 2, Δ * z1 ^ 2, Δ * z2 ^ 2, Δ * z3 ^ 2, Δ * z4 ^ 2]) ∧
      (∀ q q' : Sq3, IsMagic3 q → IsMagic3 q' → cellsOf q o.cells = cellsOf q' o.cells → q = q') := by
  intro k hk
  obtain ⟨hΔ, hiff, huniq⟩ := all_orbits_ext k hk
  refine ⟨hΔ, fun q hq => orbit_pencils_vanish_on_magic hq _ ?_, fun z0 z1 z2 z3 z4 => ?_, huniq⟩
  · exact orbitTable_getD_mem k hk
  · rw [← lin5_squares, ← lin5_squares]; exact hiff _ _ _ _ _

/-- **4. Erratum 1 (orbit 22, ACEGJ).** Its pencil equals those of orbits 19 and
23; the member `u·a + v·b` has diagonal `(v, u, -2(u+v), u, v)` and
determinant `-2u²v²(u+v)`; it has rank 3 at the two double roots `[0:1], [1:0]`
and rank 4 at the simple root `[1:-1]` (Segre symbol `[(1,1),(1,1),1]`), with two
node pairs of class `-1` (four nodes).  Summing orbit sizes by Segre type
(5, 4, 3 distinct roots) gives `28, 76, 22` subsets, and
`28·16 + 76·8 + 22·4 = 1144`. -/
theorem erratum1_orbit22_four_nodes :
    orbitTable.getD 21 orbit22 = orbit22 ∧
    (orbitTable.getD 18 orbit22).a = orbit22.a ∧ (orbitTable.getD 18 orbit22).b = orbit22.b ∧
    (orbitTable.getD 22 orbit22).a = orbit22.a ∧ (orbitTable.getD 22 orbit22).b = orbit22.b ∧
    (∀ u v : Int, penDiag orbit22 u v = [v, u, -2 * (u + v), u, v] ∧
      listProd (penDiag orbit22 u v) = -2 * u ^ 2 * v ^ 2 * (u + v)) ∧
    (∀ t : Int, t ≠ 0 → rankOf (penDiag orbit22 0 t) = 3 ∧ rankOf (penDiag orbit22 t 0) = 3 ∧
      rankOf (penDiag orbit22 t (-t)) = 4) ∧
    (nodeTable.filter fun n => n.fig == 22).map NodeCert.cls = [-1, -1] ∧
    ((orbitTable.zip (orbitReps.map fun r => (orbitOf r).length)).filter
        (fun p => numDistinctRoots p.1 == 5)).foldl (fun s p => s + p.2) 0 = 28 ∧
    ((orbitTable.zip (orbitReps.map fun r => (orbitOf r).length)).filter
        (fun p => numDistinctRoots p.1 == 4)).foldl (fun s p => s + p.2) 0 = 76 ∧
    ((orbitTable.zip (orbitReps.map fun r => (orbitOf r).length)).filter
        (fun p => numDistinctRoots p.1 == 3)).foldl (fun s p => s + p.2) 0 = 22 ∧
    28 * 16 + 76 * 8 + 22 * 4 = 1144 := by
  refine ⟨orbit22_mem.2, by decide, by decide, by decide, by decide,
    fun u v => ⟨orbit22_diag u v, orbit22_det u v⟩, fun t ht => orbit22_ranks t ht,
    by decide, segre_type_counts.1, segre_type_counts.2.1, segre_type_counts.2.2.1,
    segre_type_counts.2.2.2⟩

/-- **5. Erratum 2.** Over every field `K` of characteristic zero (e.g. `ℚ`,
`ℚ̄`, `ℂ`) the five discriminant roots of orbit 3 (ABCDG) are not projectively
equivalent to those of orbits 1, 2, 8, 9, and Auel–Singer's ABCDG configuration
`{0,-1/2,1,-1/3,∞}` is not equivalent to their row-1 configuration
`{-2,-1,0,2,∞}`.  The canonical configuration lists of all 23 orbits are those
of main.tex and form exactly six classes. -/
theorem erratum2_orbit3_distinct_over_char0_field (K : Type) [Lean.Grind.Field K]
    [Lean.Grind.IsCharP K 0] :
    ¬ ProjEquivK K orbit3Roots orbit1Roots ∧ ¬ ProjEquivK K orbit3Roots orbit2Roots ∧
    ¬ ProjEquivK K orbit3Roots orbit8Roots ∧ ¬ ProjEquivK K orbit3Roots orbit9Roots ∧
    ¬ ProjEquivK K asABCDGPts asSmoothPts ∧ ¬ ProjEquivK K s3 sAS ∧
    ProjEquivK K orbit3Roots s3 ∧ ProjEquivK K orbit1Roots sAS ∧ ProjEquivK K asSmoothPts sAS ∧
    orbitTable.map (fun o => canonList (orbitRoots o)) = canonTable ∧
    (canonTable.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []).length = 6 :=
  ⟨orbit3_not_equiv_smooth_orbits.1, orbit3_not_equiv_smooth_orbits.2.1,
    orbit3_not_equiv_smooth_orbits.2.2.1, orbit3_not_equiv_smooth_orbits.2.2.2,
    asABCDG_not_equiv_asSmooth, s3_not_equiv_sAS, orbit3_equiv.toField, orbit1_equiv.toField,
    asSmooth_equiv.toField, orbit_canonical_lists, six_configuration_classes⟩

/-- **6. Rationality of the 22 other orbits.** For every orbit except ABCDG an
explicit polynomial map `φ : ℤ² → ℤ⁵` from two eligible split pencil members
satisfies both quadrics identically, has the exact inverse
`ψ(φ(t,h)) = (H₁/L₁, H₂/L₂) = (t,h)`, and has inverse denominators not
identically zero (`RatMapCert`). -/
theorem all_22_rational_orbits_birational :
    ratMaps.map RatMap.fig =
      [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] ∧
    ∀ r ∈ ratMaps, RatMapCert r :=
  ⟨ratMaps_figs, all_ratMaps_cert⟩

/-- **7. The five smooth orbits.** Five simple rank-4 roots with discriminant
classes `ABCDE: 1,1,-2,-3,6`, `ABCDF: 1,1,1,6,6`, `ABCDG: 1,3,6,3,6`,
`ABCGH, ABCGJ: 1,1,1,3,3`; VAV equal-nonsquare pairs (`EqualNonsquarePair`)
occur at `(3,4)` for orbits 2, 8, 9 and at `(1,3), (2,4)` for orbit 3 (none for
orbit 1), while pairs producing a nonconstant Brauer class (`ProducesNonconstantBrauer`,
requiring a third nonsquare outside the pair) occur ONLY for ABCDG at `(1,3)` and
`(2,4)`, with no triple of equal nonsquare classes; the four-point `j`-multisets
distinguish ABCDG. -/
theorem five_smooth_discriminants_and_vav :
    smoothDiscTable.map (fun e => e.2.1) =
      [[1, 1, -2, -3, 6], [1, 1, 1, 6, 6], [1, 3, 6, 3, 6], [1, 1, 1, 3, 3], [1, 1, 1, 3, 3]] ∧
    (∀ e ∈ smoothDiscTable,
      numDistinctRoots (orbitTable.getD (e.1 - 1) orbit22) = 5 ∧
      ∀ i, i < 5 → rankOf (memberAt (orbitTable.getD (e.1 - 1) orbit22) i) = 4 ∧
        listProd ((memberAt (orbitTable.getD (e.1 - 1) orbit22) i).filter fun x => x != 0)
          = e.2.1.getD i 0 * e.2.2.getD i 0 ^ 2 ∧ e.2.2.getD i 0 ≠ 0) ∧
    (∀ e ∈ smoothDiscTable, ¬ TripleSameClass e.2.1 ∧
      (∀ i j, EqualNonsquarePair e.2.1 i j ↔
        ((e.1 = 2 ∨ e.1 = 8 ∨ e.1 = 9) ∧ i = 3 ∧ j = 4) ∨
        (e.1 = 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4)))) ∧
      (∀ i j, ProducesNonconstantBrauer e.2.1 i j ↔
        (e.1 = 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4))))) ∧
    [1, 2, 3, 8, 9].map (fun f => jValues (orbitRoots (orbitTable.getD (f - 1) orbit22))) =
      [[(1728, 1), (1728, 1), (21952, 9), (21952, 9), (35152, 9)],
       [(1728, 1), (1728, 1), (21952, 9), (21952, 9), (35152, 9)],
       [(21952, 9), (21952, 9), (35152, 9), (35152, 9), (1556068, 81)],
       [(1728, 1), (1728, 1), (21952, 9), (21952, 9), (35152, 9)],
       [(1728, 1), (1728, 1), (21952, 9), (21952, 9), (35152, 9)]] := by
  refine ⟨smooth_discriminants.1, fun e he => ?_, fun e he => ?_, smooth_j_invariants⟩
  · obtain ⟨h1, h2⟩ := smooth_discriminants.2.2 e he
    exact ⟨h1, fun i hi => ⟨(h2 i hi).1, (h2 i hi).2.2⟩⟩
  · exact (vav_criterion e he).2

/-- **8. The eighteen singular orbits.** Every rank-3 member across all 23
orbits appears in `nodeTable` (`node_coverage`), has two zero axes and a node
pair of the stated field class (`4,5: 2`; `6,7: -1`; `10: -2`;
`12,13,14,16,17,18,21: 1`; `11: 2,-1`; `15,20: 2,2`; `19,22,23: -1,-1`); in the
four-node orbits the vertex axis pairs are disjoint; in the seven split orbits
the line `NV` lies on both quadrics and avoids the opposite node. -/
theorem eighteen_singular_nodes_and_split_lines :
    (orbitTable.filterMap fun o =>
      let cs := (nodeTable.filter fun n => n.fig == o.fig).map NodeCert.cls
      if cs.isEmpty then none else some (o.fig, cs)) =
      [(4, [2]), (5, [2]), (6, [-1]), (7, [-1]), (10, [-2]), (11, [2, -1]), (12, [1]), (13, [1]),
       (14, [1]), (15, [2, 2]), (16, [1]), (17, [1]), (18, [1]), (19, [-1, -1]), (20, [2, 2]),
       (21, [1]), (22, [-1, -1]), (23, [-1, -1])] ∧
    (∀ o ∈ orbitTable, ∀ p ∈ orbitRoots o, rankOf (penDiag o p.1 p.2) = 3 →
      ∃ n ∈ nodeTable, n.fig = o.fig ∧ normPt n.u n.v = normPt p.1 p.2) ∧
    (∀ n ∈ nodeTable,
      rankOf (penDiag (orbitTable.getD (n.fig - 1) orbit22) n.u n.v) = 3 ∧
      (penDiag (orbitTable.getD (n.fig - 1) orbit22) n.u n.v).getD n.i 0 = 0 ∧
      (penDiag (orbitTable.getD (n.fig - 1) orbit22) n.u n.v).getD n.j 0 = 0 ∧
      n.i < n.j ∧ n.j < 5 ∧ n.w.getD n.i 0 ≠ 0 ∧ n.w.getD n.j 0 ≠ 0 ∧
      -(n.w.getD n.i 0 * n.w.getD n.j 0) = n.cls * n.k ^ 2 ∧ n.k ≠ 0) ∧
    ¬ IsRatSquare (-1) ∧ ¬ IsRatSquare 2 ∧ ¬ IsRatSquare (-2) ∧
    (∀ f ∈ [11, 15, 19, 20, 22, 23], ∀ n ∈ nodeTable, ∀ n' ∈ nodeTable, n.fig = f → n'.fig = f →
      n ≠ n' → n.i ≠ n'.i ∧ n.i ≠ n'.j ∧ n.j ≠ n'.i ∧ n.j ≠ n'.j) ∧
    (∀ n ∈ nodeTable, n.cls = 1 → SplitCert (orbitTable.getD (n.fig - 1) orbit22) n.w n.i n.j) :=
  ⟨node_classes, node_coverage, node_certs.1, class_nonsquares.1, class_nonsquares.2.1,
    class_nonsquares.2.2.1, four_node_disjoint, split_lines⟩

/-- **9. ABCDG pencil and Brauer inputs.** `q·Y + p·Z` is singular exactly at the
five simple roots `[0:1], [-1:2], [1:1], [-1:3], [1:0]`, each of rank 4 with
discriminant classes `1, 3, 6, 6, 3`; `O = [1:1:1:1:1]` lies on the surface with
Jacobian of rank 2; the tangent forms at `O` are those of the class-3 and
class-6 symbols. -/
theorem abcdg_pencil_and_brauer_inputs :
    (∀ p q : Int, pencilDet p q = 0 ↔ p = 0 ∨ q = 0 ∨ 2 * p + q = 0 ∨ p = q ∨ 3 * p + q = 0) ∧
    (∀ x ∈ singularRoots, ((penCoeffs x.1 x.2).filter (· ≠ 0)).length = 4) ∧
    discClassTable.map Prod.fst = singularRoots ∧
    discClassTable.map (fun e => e.2.1) = [1, 3, 6, 6, 3] ∧
    (∀ e ∈ discClassTable, rank4Disc e.1.1 e.1.2 = e.2.1 * e.2.2 ^ 2 ∧ e.2.2 ≠ 0) ∧
    ¬ IsRatSquare 3 ∧ ¬ IsRatSquare 6 ∧ ¬ IsRatSquare 18 ∧
    Qyellow 1 1 1 1 = 0 ∧ Qbrown 1 1 1 1 1 = 0 ∧ jacMinor 1 1 1 1 1 0 1 ≠ 0 ∧
    (∀ a b c d g : Int,
      penTangent (-1) 2 a b c d g = -2 * a + 3 * c - 2 * d + g ∧
      penTangent 1 0 a b c d g = 2 * a + 2 * b - c - 3 * g ∧
      penTangent 1 1 a b c d g = 2 * a + 3 * b - d - 4 * g ∧
      penTangent (-1) 3 a b c d g = -2 * a + b + 4 * c - 3 * d) :=
  ⟨pencilDet_eq_zero_iff, singularRoots_rank_four, rank4Disc_classes_indexed.1,
    rank4Disc_classes_indexed.2.1, rank4Disc_classes_indexed.2.2,
    class_nonsquares.2.2.2.2.1, class_nonsquares.2.2.2.2.2.1, class_nonsquares.2.2.2.2.2.2,
    one_on_surface.1, one_on_surface.2, one_jacobian_rank_two.2,
    fun a b c d g => ⟨(tangent_class3 a b c d g).1, (tangent_class3 a b c d g).2,
      (tangent_class6 a b c d g).1, (tangent_class6 a b c d g).2⟩⟩

/-- **10. ABCDG conic bundle with global recovery.** `det M = -Y`; `M = 0` and
`Z = 0` force the zero point; every rational fiber is a smooth conic; every
nonzero point is recovered (up to scale) from a base `[r:s]` and a fiber point;
on a smooth fiber with base point `O`, `ℓ(O) ≠ 0`, the explicit transverse
inverse `U = ℓ(O)·X - ℓ(X)·O` recovers `X` away from `O` and every nonzero
point is the projection of a nonzero parameter on `ℓ = 0`. -/
theorem abcdg_global_conic_bundle_recovery :
    (∀ b c d g : Int, detM b c d g = - Qyellow b c d g) ∧
    (∀ a b c d g : Int, b + d = 0 → c + g = 0 → c - g = 0 → d - b = 0 → Qbrown a b c d g = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ g = 0) ∧
    (∀ r s : Int, r ≠ 0 ∨ s ≠ 0 → alpha r s * beta r s ≠ 0) ∧
    (∀ a b c d g : Int, Qyellow b c d g = 0 → Qbrown a b c d g = 0 →
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ g ≠ 0) →
      ∃ r s A' P' Q' l : Int, l ≠ 0 ∧ (r ≠ 0 ∨ s ≠ 0) ∧ (P' ≠ 0 ∨ Q' ≠ 0) ∧
        fb r s P' Q' = l * b ∧ fc r s P' Q' = l * c ∧ fd r s P' Q' = l * d ∧
        fg r s P' Q' = l * g ∧ A' = l * a ∧ A' ^ 2 = alpha r s * P' ^ 2 + beta r s * Q' ^ 2) ∧
    (∀ α β w1 w2 w3 o1 o2 o3 x1 x2 x3 : Int,
      Fq α β o1 o2 o3 = 0 → Fq α β x1 x2 x3 = 0 →
      let k := lin w1 w2 w3 o1 o2 o3
      let lx := lin w1 w2 w3 x1 x2 x3
      proj α β o1 o2 o3 (k * x1 - lx * o1) (k * x2 - lx * o2) (k * x3 - lx * o3) =
        (2 * k ^ 2 * Bq α β o1 o2 o3 x1 x2 x3 * x1,
         2 * k ^ 2 * Bq α β o1 o2 o3 x1 x2 x3 * x2,
         2 * k ^ 2 * Bq α β o1 o2 o3 x1 x2 x3 * x3)) ∧
    (∀ α β w1 w2 w3 o1 o2 o3 x1 x2 x3 : Int, α ≠ 0 → β ≠ 0 → lin w1 w2 w3 o1 o2 o3 ≠ 0 →
      Fq α β o1 o2 o3 = 0 → Fq α β x1 x2 x3 = 0 → (x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0) →
      ∃ u1 u2 u3 : Int, (u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0) ∧ lin w1 w2 w3 u1 u2 u3 = 0 ∧
        ∃ s t : Int, s ≠ 0 ∧ t ≠ 0 ∧ s * (proj α β o1 o2 o3 u1 u2 u3).1 = t * x1 ∧
          s * (proj α β o1 o2 o3 u1 u2 u3).2.1 = t * x2 ∧
          s * (proj α β o1 o2 o3 u1 u2 u3).2.2 = t * x3) :=
  ⟨detM_eq_neg_Qyellow, fun _ _ _ _ _ h1 h2 h3 h4 hb => vertex_excluded h1 h2 h3 h4 hb,
    fun _ _ h => fiber_det_ne_zero h, fun _ _ _ _ _ hy hb hne => global_recovery hy hb hne,
    fun α β w1 w2 w3 o1 o2 o3 x1 x2 x3 hO hX =>
      @transverse_inverse α β w1 w2 w3 o1 o2 o3 x1 x2 x3 hO hX,
    fun _ _ _ _ _ _ _ _ _ _ _ hα hβ hk hO hX hX0 => transverse_surjective hα hβ hk hO hX hX0⟩

/-- **11. Residue obstruction and the trivial layer.** `2/3` is not a square in
`ℚ(√2)`; the Veronese forms `r = -m²+2mn+n², s = m²+n², u = m²+2mn-n²`
satisfy `2s² - r² = u²` with `u, s, κ = 2r²-s²` nonzero off the origin, and the
fiber identity `(u(κμ²+ν²))² = u²(κμ²-ν²)² + κ(2uμν)²` holds. -/
theorem abcdg_residue_obstruction_and_veronese_layer :
    (¬ ∃ x y d : Int, d ≠ 0 ∧ 3 * (x ^ 2 + 2 * y ^ 2) = 2 * d ^ 2 ∧ 2 * x * y = 0) ∧
    (∀ m n : Int, 2 * verS m n ^ 2 - verR m n ^ 2 = verU m n ^ 2) ∧
    (∀ m n : Int, (m ≠ 0 ∨ n ≠ 0) →
      verU m n ≠ 0 ∧ verS m n ≠ 0 ∧ 2 * verR m n ^ 2 - verS m n ^ 2 ≠ 0) ∧
    (∀ u κ μ ν : Int,
      (u * (κ * μ ^ 2 + ν ^ 2)) ^ 2 = u ^ 2 * (κ * μ ^ 2 - ν ^ 2) ^ 2 + κ * (2 * u * μ * ν) ^ 2) :=
  ⟨two_thirds_not_square_in_Q_sqrt2, veronese_identity,
    fun _ _ h => ⟨verU_ne_zero h, verS_ne_zero h, veronese_kappa_ne_zero h⟩,
    veronese_fiber_identity⟩

/-- **12. Outside the trivial layer.** The `δ = 23` curve gives ABCDG solutions
for every `k` and specializes at `k = 100` to twice the exact witness
`(a,b,c,d,g) = (-24805,-3007,33499,33001,-6493)`; this gives a positive magic
square with nine distinct entries and exactly `A,B,C,D,G` square; across all 16
sign lifts of `(b,c,d,g)` (including transposition `g ↦ -g`, covering both
rulings), the four first-column invariants have exact square-free parts
`2, 23, 47·330383, 73·407137` and no point of the trivial layer `2s²-r² = u²`
equals the witness up to nonzero scale. -/
theorem abcdg_outside_curve_and_positive_witness :
    (∀ k : Int, Qyellow (curveB k) (curveC k) (curveD k) (curveG k) = 0 ∧
      Qbrown (curveA k) (curveB k) (curveC k) (curveD k) (curveG k) = 0 ∧
      curveA k ^ 2 = 23 * curveP k ^ 2 + 2 * curveQ k ^ 2) ∧
    (curveA 100 = 2 * wa ∧ curveB 100 = 2 * wb ∧ curveC 100 = 2 * wc ∧
      curveD 100 = 2 * wd ∧ curveG 100 = 2 * wg) ∧
    abcdgSquare wa wb wc wd wg = witnessSq ∧ IsMagic3With witnessSq 1746513075 ∧
    (∀ x ∈ witnessSq.entries, 0 < x) ∧ witnessSq.entries.Nodup ∧
    HasABCDGSquares witnessSq wa wb wc wd wg ∧
    (¬ ∃ m : Int, m ^ 2 = witnessSq.E) ∧ (¬ ∃ m : Int, m ^ 2 = witnessSq.F) ∧
    (¬ ∃ m : Int, m ^ 2 = witnessSq.H) ∧ (¬ ∃ m : Int, m ^ 2 = witnessSq.J) ∧
    (162072008 = 2 * 9002 ^ 2 ∧ 2299080092 = 23 * 9998 ^ 2 ∧
      559008036 = (47 * 330383) * 6 ^ 2 ∧ 1902144064 = (73 * 407137) * 8 ^ 2) ∧
    (∀ p ∈ [2, 23, 47, 73, 330383, 407137],
      2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ p → p % d ≠ 0) ∧
    ¬ ∃ (sb sc sd sg : Bool) (r s u P Q μ l : Int), l ≠ 0 ∧ 2 * s ^ 2 - r ^ 2 = u ^ 2 ∧
      μ * fb r s P Q = l * (sgn sb * wb) ∧ μ * fc r s P Q = l * (sgn sc * wc) ∧
      μ * fd r s P Q = l * (sgn sd * wd) ∧ μ * fg r s P Q = l * (sgn sg * wg) :=
  ⟨fun k => ⟨curve_yellow k, curve_brown k, curve_conic k⟩, witness_from_curve_k100,
    witness_construction, witness_magic, witness_positive, witness_pairwise_distinct,
    witness_squares, witness_E_not_square, witness_F_not_square, witness_H_not_square,
    witness_J_not_square, witness_inv1_squarefree_parts.1, witness_inv1_squarefree_parts.2.1,
    witness_not_in_published_cover⟩

end MagicSquaresCert
