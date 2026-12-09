/-
Smooth-orbit discriminants and the Várilly-Alvarado–Viray combinatorial input,
node data of the 18 singular orbits with split-node lines, four-point
`j`-invariants of the smooth configurations, the Segre-type line count, and the
Veronese `d = 1` identities of the square-class boundary (main.tex Sections 2–5, 8).
-/
import MagicSquaresCert.Arith
import MagicSquaresCert.RationalMaps

set_option linter.unusedSimpArgs false

namespace MagicSquaresCert

/-! ## Rational squares -/

/-- `n` is a square in `ℚ`. -/
def IsRatSquare (n : Int) : Prop := ∃ l m : Int, l ≠ 0 ∧ l * l * n = m * m

theorem isRatSquare_of_sq (k : Int) : IsRatSquare (k * k) := ⟨1, k, by decide, by grind⟩

/-- Negative integers are not rational squares. -/
theorem not_isRatSquare_neg {n : Int} (hn : n < 0) : ¬ IsRatSquare n := by
  rintro ⟨l, m, hl, h⟩
  have h1 : 0 < l * l := by
    rcases Int.lt_or_gt_of_ne hl with h | h
    · exact Int.mul_pos_of_neg_of_neg h h
    · exact Int.mul_pos h h
  have h2 : 0 ≤ m * m := by rw [← Int.natAbs_mul_self']; exact Int.natCast_nonneg _
  have h3 : l * l * n < 0 := Int.mul_neg_of_pos_of_neg h1 hn
  omega

theorem not_isRatSquare_of_check {q n : Int} (hq : 1 < q) (hc : ResidueCheck q n) :
    ¬ IsRatSquare n := by
  rintro ⟨l, m, hl, h⟩
  exact hl (no_scaled_square hq hc l m h)

/-- All square-class values used below, with their certified status. -/
def classValues : List Int := [-18, -12, -3, -2, -1, 1, 2, 3, 4, 6, 9, 18, 36]

/-- For every value used, rational squareness agrees with the integer test `sqB`. -/
theorem classValues_bridge : ∀ n ∈ classValues, (IsRatSquare n ↔ sqB n = true) := by
  intro n hn
  simp only [classValues, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => absurd h (not_isRatSquare_neg (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (not_isRatSquare_neg (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (not_isRatSquare_neg (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (not_isRatSquare_neg (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (not_isRatSquare_neg (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => isRatSquare_of_sq 1⟩
  · exact ⟨fun h => absurd h (not_isRatSquare_of_check (q := 3) (by decide) (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (not_isRatSquare_of_check (q := 5) (by decide) (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => isRatSquare_of_sq 2⟩
  · exact ⟨fun h => absurd h (not_isRatSquare_of_check (q := 7) (by decide) (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => isRatSquare_of_sq 3⟩
  · exact ⟨fun h => absurd h (not_isRatSquare_of_check (q := 5) (by decide) (by decide)), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => isRatSquare_of_sq 6⟩

/-! ## Smooth orbits: discriminants -/

/-- Member of the pencil vanishing on axis `i`: `bᵢ·a - aᵢ·b`. -/
def memberAt (o : OrbitRow) (i : Nat) : List Int := penDiag o (o.b.getD i 0) (-(o.a.getD i 0))

/-- `(fig, classes in cell order, square factors)` for the five smooth orbits. -/
def smoothDiscTable : List (Nat × List Int × List Int) :=
  [(1, [1, 1, -2, -3, 6], [18, 9, 18, 9, 18]),
   (2, [1, 1, 1, 6, 6], [72, 18, 72, 18, 18]),
   (3, [1, 3, 6, 3, 6], [36, 18, 18, 18, 18]),
   (8, [1, 1, 1, 3, 3], [36, 18, 18, 18, 18]),
   (9, [1, 1, 1, 3, 3], [18, 36, 18, 18, 18])]

/-- For each smooth orbit: five simple roots, every root member has rank 4, and
its discriminant (product of the four nonzero entries) is `classᵢ · kᵢ²`,
`kᵢ ≠ 0`, with the classes `ABCDE: 1,1,-2,-3,6`; `ABCDF: 1,1,1,6,6`;
`ABCDG: 1,3,6,3,6`; `ABCGH, ABCGJ: 1,1,1,3,3`. -/
theorem smooth_discriminants :
    smoothDiscTable.map (fun e => e.2.1) =
      [[1, 1, -2, -3, 6], [1, 1, 1, 6, 6], [1, 3, 6, 3, 6], [1, 1, 1, 3, 3], [1, 1, 1, 3, 3]] ∧
    smoothDiscTable.map (fun e => e.1) = [1, 2, 3, 8, 9] ∧
    ∀ e ∈ smoothDiscTable,
      numDistinctRoots (orbitTable.getD (e.1 - 1) orbit22) = 5 ∧
      ∀ i, i < 5 →
        rankOf (memberAt (orbitTable.getD (e.1 - 1) orbit22) i) = 4 ∧
        (memberAt (orbitTable.getD (e.1 - 1) orbit22) i).getD i 0 = 0 ∧
        listProd ((memberAt (orbitTable.getD (e.1 - 1) orbit22) i).filter fun x => x != 0)
          = e.2.1.getD i 0 * e.2.2.getD i 0 ^ 2 ∧ e.2.2.getD i 0 ≠ 0 := by
  decide +kernel

/-! ## The VAV combinatorial criterion -/

/-- VAV pair condition `(⋆)`: two distinct rational roots have nonsquare
discriminant classes whose product is a rational square. -/
def EqualNonsquarePair (d : List Int) (i j : Nat) : Prop :=
  i < j ∧ j < 5 ∧ ¬ IsRatSquare (d.getD i 0) ∧ ¬ IsRatSquare (d.getD j 0) ∧
    IsRatSquare (d.getD i 0 * d.getD j 0)

/-- Nonconstant-class condition (VAV arXiv v3, Theorem 3.4 & Proposition 3.3):
an equal-nonsquare pair `(i, j)` together with a third root `k ∉ {i, j}` whose
discriminant class is also nonsquare. -/
def ProducesNonconstantBrauer (d : List Int) (i j : Nat) : Prop :=
  EqualNonsquarePair d i j ∧ ∃ k, k < 5 ∧ k ≠ i ∧ k ≠ j ∧ ¬ IsRatSquare (d.getD k 0)

/-- Three roots with the same nonsquare class. -/
def TripleSameClass (d : List Int) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < 5 ∧ ¬ IsRatSquare (d.getD i 0) ∧
    IsRatSquare (d.getD i 0 * d.getD j 0) ∧ IsRatSquare (d.getD i 0 * d.getD k 0)

def eqPairB (d : List Int) (i j : Nat) : Bool :=
  decide (i < j) && decide (j < 5) && !sqB (d.getD i 0) && !sqB (d.getD j 0) &&
    sqB (d.getD i 0 * d.getD j 0)

def prodBrauerB (d : List Int) (i j : Nat) : Bool :=
  eqPairB d i j &&
    (List.range 5).any fun k => k != i && k != j && !sqB (d.getD k 0)

def tripleB (d : List Int) : Bool :=
  (List.range 5).any fun i => (List.range 5).any fun j => (List.range 5).any fun k =>
    decide (i < j) && decide (j < k) && !sqB (d.getD i 0) &&
      sqB (d.getD i 0 * d.getD j 0) && sqB (d.getD i 0 * d.getD k 0)

/-- Values of `d` and their pairwise products lie in `classValues`. -/
def ClassesCovered (d : List Int) : Prop :=
  ∀ i, i < 5 → d.getD i 0 ∈ classValues ∧ ∀ j, j < 5 → d.getD i 0 * d.getD j 0 ∈ classValues

instance (d : List Int) : Decidable (ClassesCovered d) := by unfold ClassesCovered; infer_instance

theorem equalNonsquarePair_iff {d : List Int} (hd : ClassesCovered d) (i j : Nat) :
    EqualNonsquarePair d i j ↔ eqPairB d i j = true := by
  unfold EqualNonsquarePair eqPairB
  by_cases hij : i < j ∧ j < 5
  · obtain ⟨h1, h2⟩ := hij
    have hi := hd i (by omega)
    have hj := hd j h2
    rw [classValues_bridge _ hi.1, classValues_bridge _ hj.1, classValues_bridge _ (hi.2 j h2)]
    simp [h1, h2, and_assoc]
  · constructor
    · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hij
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd ⟨h.1.1.1.1, h.1.1.1.2⟩ hij

theorem producesNonconstantBrauer_iff {d : List Int} (hd : ClassesCovered d) (i j : Nat) :
    ProducesNonconstantBrauer d i j ↔ prodBrauerB d i j = true := by
  unfold ProducesNonconstantBrauer prodBrauerB
  rw [equalNonsquarePair_iff hd i j, Bool.and_eq_true]
  have hk : (∃ k, k < 5 ∧ k ≠ i ∧ k ≠ j ∧ ¬ IsRatSquare (d.getD k 0)) ↔
      ((List.range 5).any fun k => k != i && k != j && !sqB (d.getD k 0)) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, hk, hki, hkj, hks⟩
      rw [classValues_bridge _ (hd k hk).1] at hks
      refine ⟨k, List.mem_range.mpr hk, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
      exact ⟨⟨hki, hkj⟩, Bool.eq_false_iff.mpr hks⟩
    · rintro ⟨k, hk, hb⟩
      have hk5 := List.mem_range.mp hk
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hb
      refine ⟨k, hk5, hb.1.1, hb.1.2, ?_⟩
      rw [classValues_bridge _ (hd k hk5).1]; exact Bool.eq_false_iff.mp hb.2
  rw [hk]

theorem triple_iff {d : List Int} (hd : ClassesCovered d) :
    TripleSameClass d ↔ tripleB d = true := by
  unfold TripleSameClass tripleB
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨i, j, k, hij, hjk, hk, hi, hp1, hp2⟩
    have hi5 : i < 5 := by omega
    have hj5 : j < 5 := by omega
    rw [classValues_bridge _ (hd i hi5).1] at hi
    rw [classValues_bridge _ ((hd i hi5).2 j hj5)] at hp1
    rw [classValues_bridge _ ((hd i hi5).2 k hk)] at hp2
    simp only [Bool.not_eq_true] at hi
    exact ⟨i, hi5, j, hj5, k, hk, ⟨⟨⟨⟨hij, hjk⟩, hi⟩, hp1⟩, hp2⟩⟩
  · rintro ⟨i, hi5, j, hj5, k, hk, ⟨⟨⟨⟨hij, hjk⟩, hi⟩, hp1⟩, hp2⟩⟩
    refine ⟨i, j, k, hij, hjk, hk, ?_, ?_, ?_⟩
    · rw [classValues_bridge _ (hd i hi5).1]; exact Bool.eq_false_iff.mp hi
    · rw [classValues_bridge _ ((hd i hi5).2 j hj5)]; exact hp1
    · rw [classValues_bridge _ ((hd i hi5).2 k hk)]; exact hp2

/-- VAV input for the five smooth orbits:
- `EqualNonsquarePair` (the VAV `(⋆)` pair condition) holds at `(3,4)` for
  orbits 2, 8, 9, at `(1,3)` and `(2,4)` for orbit 3 (ABCDG), and nowhere for
  orbit 1;
- `ProducesNonconstantBrauer` (requiring an additional nonsquare class outside
  the pair, VAV arXiv v3, Theorem 3.4 & Proposition 3.3) holds ONLY for orbit 3
  at `(1,3)` (class 3) and `(2,4)` (class 6), and nowhere for orbits 1, 2, 8, 9;
- no orbit has three roots of equal nonsquare class (`¬ TripleSameClass`), so
  the ABCDG dimension is exactly 1. -/
theorem vav_criterion :
    (∀ e ∈ smoothDiscTable, ClassesCovered e.2.1 ∧ ¬ TripleSameClass e.2.1 ∧
      (∀ i j, EqualNonsquarePair e.2.1 i j ↔
        ((e.1 = 2 ∨ e.1 = 8 ∨ e.1 = 9) ∧ i = 3 ∧ j = 4) ∨
        (e.1 = 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4)))) ∧
      (∀ i j, ProducesNonconstantBrauer e.2.1 i j ↔
        (e.1 = 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4))))) := by
  have hcov : ∀ e ∈ smoothDiscTable, ClassesCovered e.2.1 := by decide +kernel
  have htrip : ∀ e ∈ smoothDiscTable, tripleB e.2.1 = false := by decide +kernel
  have heq : ∀ e ∈ smoothDiscTable, ∀ i, i < 5 → ∀ j, j < 5 →
      eqPairB e.2.1 i j =
        decide (((e.1 = 2 ∨ e.1 = 8 ∨ e.1 = 9) ∧ i = 3 ∧ j = 4) ∨
                (e.1 = 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4)))) := by decide +kernel
  have hq : ∀ e ∈ smoothDiscTable, ∀ i, i < 5 → ∀ j, j < 5 →
      prodBrauerB e.2.1 i j = decide (e.1 = 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4))) := by
    decide +kernel
  intro e he
  refine ⟨hcov e he, ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [triple_iff (hcov e he), htrip e he]; simp
  · rw [equalNonsquarePair_iff (hcov e he)]
    by_cases hi : i < 5
    · by_cases hj : j < 5
      · rw [heq e he i hi j hj]; simp
      · simp only [eqPairB, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro h; exact absurd h.1.1.1.2 hj
        · rintro (⟨_, _, _⟩ | ⟨_, h | h⟩) <;> omega
    · simp only [eqPairB, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h; omega
      · rintro (⟨_, _, _⟩ | ⟨_, h | h⟩) <;> omega
  · rw [producesNonconstantBrauer_iff (hcov e he)]
    by_cases hi : i < 5
    · by_cases hj : j < 5
      · rw [hq e he i hi j hj]; simp
      · simp only [prodBrauerB, eqPairB, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro h; exact absurd h.1.1.1.1.2 hj
        · rintro ⟨_, h | h⟩ <;> omega
    · simp only [prodBrauerB, eqPairB, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h; omega
      · rintro ⟨_, h | h⟩ <;> omega

/-- Nontrivial classes occurring: `-1, 2, -2, -3, 3, 6` are not rational squares. -/
theorem class_nonsquares :
    ¬ IsRatSquare (-1) ∧ ¬ IsRatSquare 2 ∧ ¬ IsRatSquare (-2) ∧ ¬ IsRatSquare (-3) ∧
    ¬ IsRatSquare 3 ∧ ¬ IsRatSquare 6 ∧ ¬ IsRatSquare 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact not_isRatSquare_neg (by decide)
    | exact not_isRatSquare_of_check (q := 3) (by decide) (by decide)
    | exact not_isRatSquare_of_check (q := 5) (by decide) (by decide)
    | exact not_isRatSquare_of_check (q := 7) (by decide) (by decide)

/-! ## Four-point `j`-invariants of the smooth configurations -/

/-- `j` of four points with brackets `X = [p₀,p₂][p₁,p₃]`, `Y = [p₀,p₃][p₁,p₂]`:
`256(X²-XY+Y²)³ / (X²Y²(X-Y)²)`, as a reduced fraction. -/
def jPair (p0 p1 p2 p3 : Int × Int) : Int × Int :=
  let X := brI p0 p2 * brI p1 p3
  let Y := brI p0 p3 * brI p1 p2
  normPt (256 * (X * X - X * Y + Y * Y) ^ 3) (X * X * Y * Y * (X - Y) * (X - Y))

/-- The five `j`-values obtained by omitting each root in turn. -/
def jValues (pts : List (Int × Int)) : List (Int × Int) :=
  match pts with
  | [p0, p1, p2, p3, p4] =>
    sortPt [jPair p1 p2 p3 p4, jPair p0 p2 p3 p4, jPair p0 p1 p3 p4, jPair p0 p1 p2 p4,
      jPair p0 p1 p2 p3]
  | _ => []

/-- `j`-multisets: `1728, 1728, 21952/9, 21952/9, 35152/9` for orbits 1, 2, 8, 9 and
`21952/9, 21952/9, 35152/9, 35152/9, 1556068/81` for ABCDG. -/
theorem smooth_j_invariants :
    [1, 2, 3, 8, 9].map (fun f => jValues (orbitRoots (orbitTable.getD (f - 1) orbit22))) =
      [[(1728, 1), (1728, 1), (21952, 9), (21952, 9), (35152, 9)], [(1728, 1), (1728, 1), (21952, 9), (21952, 9), (35152, 9)], [(21952, 9), (21952, 9), (35152, 9), (35152, 9), (1556068, 81)], [(1728, 1), (1728, 1), (21952, 9), (21952, 9), (35152, 9)], [(1728, 1), (1728, 1), (21952, 9), (21952, 9), (35152, 9)]] := by
  decide +kernel

/-! ## Singular orbits: nodes -/

/-- Node certificate: orbit, rank-3 member `[u:v]`, zero axes `i < j`, the
independent member used (`a` if `true`), class of `-wᵢwⱼ` and square factor. -/
structure NodeCert where
  fig : Nat
  u : Int
  v : Int
  i : Nat
  j : Nat
  useA : Bool
  cls : Int
  k : Int
  deriving DecidableEq, Repr

def nodeTable : List NodeCert :=
  [⟨4, 1, 1, 0, 1, true, 2, 1⟩,
   ⟨5, 1, -2, 0, 2, true, 2, 2⟩,
   ⟨6, 2, -1, 0, 1, true, -1, 1⟩,
   ⟨7, 2, -1, 0, 2, true, -1, 1⟩,
   ⟨10, 1, -1, 0, 1, true, -2, 1⟩,
   ⟨11, 0, 1, 0, 3, true, 2, 2⟩,
   ⟨11, 1, -1, 1, 2, true, -1, 1⟩,
   ⟨12, 1, 1, 1, 2, true, 1, 1⟩,
   ⟨13, 0, 1, 0, 3, true, 1, 2⟩,
   ⟨14, 1, -2, 0, 2, true, 1, 2⟩,
   ⟨15, 0, 1, 0, 3, true, 2, 1⟩,
   ⟨15, 1, 1, 1, 2, true, 2, 1⟩,
   ⟨16, 0, 1, 1, 3, true, 1, 1⟩,
   ⟨17, 0, 1, 0, 3, true, 1, 1⟩,
   ⟨18, 0, 1, 1, 3, true, 1, 1⟩,
   ⟨19, 1, 0, 0, 4, false, -1, 1⟩,
   ⟨19, 0, 1, 1, 3, true, -1, 1⟩,
   ⟨20, 1, 0, 0, 4, false, 2, 1⟩,
   ⟨20, 0, 1, 1, 3, true, 2, 1⟩,
   ⟨21, 1, 0, 0, 4, false, 1, 1⟩,
   ⟨22, 1, 0, 0, 4, false, -1, 1⟩,
   ⟨22, 0, 1, 1, 3, true, -1, 1⟩,
   ⟨23, 1, 0, 0, 4, false, -1, 1⟩,
   ⟨23, 0, 1, 1, 3, true, -1, 1⟩]

def NodeCert.w (n : NodeCert) : List Int :=
  if n.useA then (orbitTable.getD (n.fig - 1) orbit22).a else (orbitTable.getD (n.fig - 1) orbit22).b

/-- Every rank-3 member of every orbit: it has exactly the two zero axes `i, j`,
the independent member `w` is nonzero on both axes, and the node pair
`wᵢzᵢ² + wⱼzⱼ² = 0` has field class `cls` (`-wᵢwⱼ = cls·k²`, `k ≠ 0`).  The
table lists all rank-3 members (as many as the double roots). -/
theorem node_certs :
    (∀ n ∈ nodeTable,
      rankOf (penDiag (orbitTable.getD (n.fig - 1) orbit22) n.u n.v) = 3 ∧
      (penDiag (orbitTable.getD (n.fig - 1) orbit22) n.u n.v).getD n.i 0 = 0 ∧
      (penDiag (orbitTable.getD (n.fig - 1) orbit22) n.u n.v).getD n.j 0 = 0 ∧
      n.i < n.j ∧ n.j < 5 ∧ n.w.getD n.i 0 ≠ 0 ∧ n.w.getD n.j 0 ≠ 0 ∧
      -(n.w.getD n.i 0 * n.w.getD n.j 0) = n.cls * n.k ^ 2 ∧ n.k ≠ 0) ∧
    (orbitTable.map fun o => (nodeTable.filter fun n => n.fig == o.fig).length) =
      orbitTable.map fun o => 5 - numDistinctRoots o := by
  decide +kernel

/-- Field classes of the node pairs, grouped by orbit, exactly as in main.tex
Section 5. -/
theorem node_classes :
    (orbitTable.filterMap fun o =>
      let cs := (nodeTable.filter fun n => n.fig == o.fig).map NodeCert.cls
      if cs.isEmpty then none else some (o.fig, cs)) = [(4, [2]), (5, [2]), (6, [-1]), (7, [-1]), (10, [-2]), (11, [2, -1]), (12, [1]), (13, [1]), (14, [1]), (15, [2, 2]), (16, [1]), (17, [1]), (18, [1]), (19, [-1, -1]), (20, [2, 2]), (21, [1]), (22, [-1, -1]), (23, [-1, -1])] := by
  decide +kernel

/-- In the six four-node orbits the two vertex axis pairs are disjoint. -/
theorem four_node_disjoint :
    ∀ f ∈ [11, 15, 19, 20, 22, 23], ∀ n ∈ nodeTable, ∀ n' ∈ nodeTable, n.fig = f → n'.fig = f → n ≠ n' →
      n.i ≠ n'.i ∧ n.i ≠ n'.j ∧ n.j ≠ n'.i ∧ n.j ≠ n'.j := by
  decide +kernel

/-- Node `N = eᵢ + eⱼ`. -/
def nodeN (i j : Nat) : List Int := (List.range 5).map fun k => if k = i ∨ k = j then 1 else 0
/-- Opposite node `N' = -eᵢ + eⱼ`. -/
def nodeN' (i j : Nat) : List Int := (List.range 5).map fun k => if k = i then -1 else if k = j then 1 else 0
/-- `V = O - N`: zeros at `i, j`, ones elsewhere. -/
def nodeV (i j : Nat) : List Int := (List.range 5).map fun k => if k = i ∨ k = j then 0 else 1
/-- The point `s·N + t·V`. -/
def lineNV (i j : Nat) (s t : Int) : List Int := (List.range 5).map fun k => if k = i ∨ k = j then s else t

/-- Three 5-vectors are linearly independent (some 3×3 minor is nonzero). -/
def indep3 (x y z : List Int) : Bool :=
  (List.range 5).any fun p => (List.range 5).any fun q => (List.range 5).any fun r =>
    x.getD p 0 * (y.getD q 0 * z.getD r 0 - y.getD r 0 * z.getD q 0)
      - x.getD q 0 * (y.getD p 0 * z.getD r 0 - y.getD r 0 * z.getD p 0)
      + x.getD r 0 * (y.getD p 0 * z.getD q 0 - y.getD q 0 * z.getD p 0) != 0

/-- Split-node certificate (main.tex Section 5): `wᵢ + wⱼ = 0`; both nodes
`N, N'` and the point `V = O - N` lie on both quadrics; `N + V = O`; every point
`sN + tV` of the line `NV` lies on both quadrics; and `N'` is not on the line
`NV` (`N, V, N'` independent). -/
def SplitCert (o : OrbitRow) (w : List Int) (i j : Nat) : Prop :=
  w.getD i 0 + w.getD j 0 = 0 ∧
  quad5 o.a (nodeN i j) = 0 ∧ quad5 o.b (nodeN i j) = 0 ∧
  quad5 o.a (nodeN' i j) = 0 ∧ quad5 o.b (nodeN' i j) = 0 ∧
  quad5 o.a (nodeV i j) = 0 ∧ quad5 o.b (nodeV i j) = 0 ∧
  lineNV i j 1 0 = nodeN i j ∧ lineNV i j 0 1 = nodeV i j ∧ lineNV i j 1 1 = [1, 1, 1, 1, 1] ∧
  (∀ s t : Int, quad5 o.a (lineNV i j s t) = 0 ∧ quad5 o.b (lineNV i j s t) = 0) ∧
  indep3 (nodeN i j) (nodeV i j) (nodeN' i j) = true

theorem split_cert_orbit12 : SplitCert (orbitTable.getD 11 orbit22) (orbitTable.getD 11 orbit22).a 1 2 := by
  rw [show orbitTable.getD 11 orbit22 = ⟨12, [0, 1, 3, 5, 7], [-2, -1, 1, 2, 0], [-2, 1, -1, 0, 2]⟩ from rfl]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s t => ?_, by decide⟩
  rw [show lineNV 1 2 s t = [t, s, s, t, t] from rfl]
  simp only [quad5]; constructor <;> grind

theorem split_cert_orbit13 : SplitCert (orbitTable.getD 12 orbit22) (orbitTable.getD 12 orbit22).a 0 3 := by
  rw [show orbitTable.getD 12 orbit22 = ⟨13, [0, 1, 3, 5, 8], [-2, -1, 1, 2, 0], [0, -1, -1, 0, 2]⟩ from rfl]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s t => ?_, by decide⟩
  rw [show lineNV 0 3 s t = [s, t, t, s, t] from rfl]
  simp only [quad5]; constructor <;> grind

theorem split_cert_orbit14 : SplitCert (orbitTable.getD 13 orbit22) (orbitTable.getD 13 orbit22).a 0 2 := by
  rw [show orbitTable.getD 13 orbit22 = ⟨14, [0, 1, 4, 5, 6], [-2, -1, 2, 1, 0], [-1, -1, 1, 0, 1]⟩ from rfl]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s t => ?_, by decide⟩
  rw [show lineNV 0 2 s t = [s, t, s, t, t] from rfl]
  simp only [quad5]; constructor <;> grind

theorem split_cert_orbit16 : SplitCert (orbitTable.getD 15 orbit22) (orbitTable.getD 15 orbit22).a 1 3 := by
  rw [show orbitTable.getD 15 orbit22 = ⟨16, [0, 1, 4, 5, 8], [-2, -1, 2, 1, 0], [1, 0, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s t => ?_, by decide⟩
  rw [show lineNV 1 3 s t = [t, s, t, s, t] from rfl]
  simp only [quad5]; constructor <;> grind

theorem split_cert_orbit17 : SplitCert (orbitTable.getD 16 orbit22) (orbitTable.getD 16 orbit22).a 0 3 := by
  rw [show orbitTable.getD 16 orbit22 = ⟨17, [0, 1, 4, 6, 7], [-1, -1, 1, 1, 0], [0, 1, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s t => ?_, by decide⟩
  rw [show lineNV 0 3 s t = [s, t, t, s, t] from rfl]
  simp only [quad5]; constructor <;> grind

theorem split_cert_orbit18 : SplitCert (orbitTable.getD 17 orbit22) (orbitTable.getD 17 orbit22).a 1 3 := by
  rw [show orbitTable.getD 17 orbit22 = ⟨18, [0, 1, 4, 6, 8], [-1, -1, 1, 1, 0], [1, 0, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s t => ?_, by decide⟩
  rw [show lineNV 1 3 s t = [t, s, t, s, t] from rfl]
  simp only [quad5]; constructor <;> grind

theorem split_cert_orbit21 : SplitCert (orbitTable.getD 20 orbit22) (orbitTable.getD 20 orbit22).b 0 4 := by
  rw [show orbitTable.getD 20 orbit22 = ⟨21, [0, 1, 5, 6, 8], [0, -1, -1, 2, 0], [-1, -1, 1, 0, 1]⟩ from rfl]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s t => ?_, by decide⟩
  rw [show lineNV 0 4 s t = [s, t, t, t, s] from rfl]
  simp only [quad5]; constructor <;> grind

/-- All seven split-node orbits (the nodes of class 1). -/
theorem split_lines : ∀ n ∈ nodeTable, n.cls = 1 →
    SplitCert (orbitTable.getD (n.fig - 1) orbit22) n.w n.i n.j := by
  intro n hn hc
  simp only [nodeTable, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact split_cert_orbit12
  · exact split_cert_orbit13
  · exact split_cert_orbit14
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact split_cert_orbit16
  · exact split_cert_orbit17
  · exact split_cert_orbit18
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact split_cert_orbit21
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
/-! ## Segre types and the total line count -/

/-- Direct exhaustiveness of `nodeTable`: every rank-3 pencil root across all 23
orbits appears in `nodeTable` with matching figure number and normalized root. -/
theorem node_coverage :
    ∀ o ∈ orbitTable, ∀ p ∈ orbitRoots o,
      rankOf (penDiag o p.1 p.2) = 3 →
      ∃ n ∈ nodeTable, n.fig = o.fig ∧ normPt n.u n.v = normPt p.1 p.2 := by
  decide +kernel

/-- Subsets per Segre type (S: five simple roots, D: one double, F: two double):
`28, 76, 22`; with `16, 8, 4` lines per surface (Auel–Singer) the total is `1144`. -/
theorem segre_type_counts :
    ((orbitTable.zip (orbitReps.map fun r => (orbitOf r).length)).filter
        (fun p => numDistinctRoots p.1 == 5)).foldl (fun s p => s + p.2) 0 = 28 ∧
    ((orbitTable.zip (orbitReps.map fun r => (orbitOf r).length)).filter
        (fun p => numDistinctRoots p.1 == 4)).foldl (fun s p => s + p.2) 0 = 76 ∧
    ((orbitTable.zip (orbitReps.map fun r => (orbitOf r).length)).filter
        (fun p => numDistinctRoots p.1 == 3)).foldl (fun s p => s + p.2) 0 = 22 ∧
    28 * 16 + 76 * 8 + 22 * 4 = 1144 := by
  decide +kernel

/-! ## Veronese parametrization of the trivial layer `d = 1` -/

def verR (m n : Int) : Int := -m ^ 2 + 2 * m * n + n ^ 2
def verS (m n : Int) : Int := m ^ 2 + n ^ 2
def verU (m n : Int) : Int := m ^ 2 + 2 * m * n - n ^ 2

theorem veronese_identity (m n : Int) : 2 * verS m n ^ 2 - verR m n ^ 2 = verU m n ^ 2 := by
  simp only [verR, verS, verU]; grind

theorem verU_ne_zero {m n : Int} (h : m ≠ 0 ∨ n ≠ 0) : verU m n ≠ 0 := by
  intro hu
  have e : 2 * n ^ 2 = (m + n) ^ 2 := by simp only [verU] at hu; grind
  have := sqrt_two_irrational (m + n) n e
  omega

theorem verS_ne_zero {m n : Int} (h : m ≠ 0 ∨ n ≠ 0) : verS m n ≠ 0 := by
  intro hs
  have hm : 0 ≤ m * m := by rw [← Int.natAbs_mul_self']; exact Int.natCast_nonneg _
  have hn : 0 ≤ n * n := by rw [← Int.natAbs_mul_self']; exact Int.natCast_nonneg _
  have e : m * m + n * n = 0 := by simp only [verS] at hs; grind
  have hm0 : m * m = 0 := by omega
  have hn0 : n * n = 0 := by omega
  rcases h with h | h
  · exact h (Int.mul_eq_zero.mp hm0 |>.elim id id)
  · exact h (Int.mul_eq_zero.mp hn0 |>.elim id id)

/-- Fiber identity on the trivial layer: `(u(κμ²+ν²))² = u²(κμ²-ν²)² + κ(2uμν)²`. -/
theorem veronese_fiber_identity (u κ μ ν : Int) :
    (u * (κ * μ ^ 2 + ν ^ 2)) ^ 2 = u ^ 2 * (κ * μ ^ 2 - ν ^ 2) ^ 2 + κ * (2 * u * μ * ν) ^ 2 := by
  grind

/-- `κ = 2r² - s² ≠ 0` on the Veronese base. -/
theorem veronese_kappa_ne_zero {m n : Int} (h : m ≠ 0 ∨ n ≠ 0) :
    2 * verR m n ^ 2 - verS m n ^ 2 ≠ 0 := by
  intro hk
  have := sqrt_two_irrational (verS m n) (verR m n) (by omega)
  exact verS_ne_zero h this.1

end MagicSquaresCert
