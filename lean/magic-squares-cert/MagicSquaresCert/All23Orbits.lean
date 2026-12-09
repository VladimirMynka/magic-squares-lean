/-
All 23 dihedral orbits of five-cell masks (Auel–Singer, Figure 5), their exact
projection pencils, the Burnside partition of the 126 five-subsets, and the two
corrections to Auel–Singer Table 1 (orbit 22 type; orbit 3 configuration).

Cells are indexed `A B C D E F G H J = 0 … 8`, i.e. index `3i + j` for row `i`
and column `j`.  The magic-square space is spanned by the columns `(h, x, y)`
of `cellRow` (the paper's `ROWS` matrix); `cellOf_param` identifies it with the
parametrization of `Magic3.lean` via `param h (-x) y`.
-/
import MagicSquaresCert.Magic3

namespace MagicSquaresCert

/-! ## 1. Cell coordinates and orbit table -/

/-- Paper's `ROWS`: cell `k` equals `r₁ h + r₂ x + r₃ y`. -/
def cellRow : List (Int × Int × Int) :=
  [(1, 1, 0), (1, -1, -1), (1, 0, 1), (1, -1, 1), (1, 0, 0), (1, 1, -1), (1, 0, -1),
   (1, 1, 1), (1, -1, 0)]

def cellRowAt (k : Nat) : Int × Int × Int := cellRow.getD k (0, 0, 0)

/-- Cell `k` of a grid (`0` outside the grid). -/
def cellOf (q : Sq3) : Nat → Int
  | 0 => q.A | 1 => q.B | 2 => q.C | 3 => q.D | 4 => q.E
  | 5 => q.F | 6 => q.G | 7 => q.H | 8 => q.J | _ => 0

theorem cellOf_param (h x y : Int) : ∀ k : Nat,
    cellOf (param h (-x) y) k
      = (cellRowAt k).1 * h + (cellRowAt k).2.1 * x + (cellRowAt k).2.2 * y
  | 0 => by simp [cellOf, cellRowAt, cellRow, param] <;> omega
  | 1 => by simp [cellOf, cellRowAt, cellRow, param] <;> omega
  | 2 => by simp [cellOf, cellRowAt, cellRow, param]
  | 3 => by simp [cellOf, cellRowAt, cellRow, param] <;> omega
  | 4 => by simp [cellOf, cellRowAt, cellRow, param]
  | 5 => by simp [cellOf, cellRowAt, cellRow, param] <;> omega
  | 6 => by simp [cellOf, cellRowAt, cellRow, param] <;> omega
  | 7 => by simp [cellOf, cellRowAt, cellRow, param] <;> omega
  | 8 => by simp [cellOf, cellRowAt, cellRow, param] <;> omega
  | _ + 9 => by simp [cellOf, cellRowAt, cellRow]

/-- An orbit representative: figure number, cells, pencil rows `a`, `b`. -/
structure OrbitRow where
  fig : Nat
  cells : List Nat
  a : List Int
  b : List Int
  deriving DecidableEq, Repr

/-- The 23 representatives `ABCDE ABCDF ABCDG ABCDH ABCDJ ABCEG ABCEH ABCGH ABCGJ ABDEF ABDEJ ABDFH ABDFJ ABEFG ABEFH ABEFJ ABEGH ABEGJ ABEHJ ABFGH ABFGJ ACEGJ BDEFH` with the paper's pencils. -/
def orbitTable : List OrbitRow :=
  [⟨1, [0, 1, 2, 3, 4], [2, -1, -4, 3, 0], [-1, -1, -1, 0, 3]⟩,
   ⟨2, [0, 1, 2, 3, 5], [2, -1, -4, 3, 0], [-4, -1, 2, 0, 3]⟩,
   ⟨3, [0, 1, 2, 3, 6], [2, -1, -4, 3, 0], [-2, -2, 1, 0, 3]⟩,
   ⟨4, [0, 1, 2, 3, 7], [2, -1, -4, 3, 0], [-2, 1, -2, 0, 3]⟩,
   ⟨5, [0, 1, 2, 3, 8], [2, -1, -4, 3, 0], [1, -2, -2, 0, 3]⟩,
   ⟨6, [0, 1, 2, 4, 6], [-1, -1, -1, 3, 0], [-2, -2, 1, 0, 3]⟩,
   ⟨7, [0, 1, 2, 4, 7], [-1, -1, -1, 3, 0], [-2, 1, -2, 0, 3]⟩,
   ⟨8, [0, 1, 2, 6, 7], [-2, -2, 1, 3, 0], [-2, 1, -2, 0, 3]⟩,
   ⟨9, [0, 1, 2, 6, 8], [-2, -2, 1, 3, 0], [1, -2, -2, 0, 3]⟩,
   ⟨10, [0, 1, 3, 4, 5], [-2, -1, -1, 4, 0], [-2, -1, 1, 0, 2]⟩,
   ⟨11, [0, 1, 3, 4, 8], [-2, -1, -1, 4, 0], [0, -1, -1, 0, 2]⟩,
   ⟨12, [0, 1, 3, 5, 7], [-2, -1, 1, 2, 0], [-2, 1, -1, 0, 2]⟩,
   ⟨13, [0, 1, 3, 5, 8], [-2, -1, 1, 2, 0], [0, -1, -1, 0, 2]⟩,
   ⟨14, [0, 1, 4, 5, 6], [-2, -1, 2, 1, 0], [-1, -1, 1, 0, 1]⟩,
   ⟨15, [0, 1, 4, 5, 7], [-2, -1, 2, 1, 0], [0, 1, -2, 0, 1]⟩,
   ⟨16, [0, 1, 4, 5, 8], [-2, -1, 2, 1, 0], [1, 0, -2, 0, 1]⟩,
   ⟨17, [0, 1, 4, 6, 7], [-1, -1, 1, 1, 0], [0, 1, -2, 0, 1]⟩,
   ⟨18, [0, 1, 4, 6, 8], [-1, -1, 1, 1, 0], [1, 0, -2, 0, 1]⟩,
   ⟨19, [0, 1, 4, 7, 8], [0, 1, -2, 1, 0], [1, 0, -2, 0, 1]⟩,
   ⟨20, [0, 1, 5, 6, 7], [0, -1, -1, 2, 0], [-2, 0, 1, 0, 1]⟩,
   ⟨21, [0, 1, 5, 6, 8], [0, -1, -1, 2, 0], [-1, -1, 1, 0, 1]⟩,
   ⟨22, [0, 2, 4, 6, 8], [0, 1, -2, 1, 0], [1, 0, -2, 0, 1]⟩,
   ⟨23, [1, 3, 4, 5, 7], [0, 1, -2, 1, 0], [1, 0, -2, 0, 1]⟩]

/-- `Σ cᵢ · cell(kᵢ)`. -/
def linCells (q : Sq3) : List Int → List Nat → Int
  | c :: v, k :: ks => c * cellOf q k + linCells q v ks
  | _, _ => 0

/-- `Σ cᵢ · cellRow(kᵢ)` (the row combination). -/
def comboCells : List Int → List Nat → Int × Int × Int
  | c :: v, k :: ks =>
    let r := cellRowAt k
    let t := comboCells v ks
    (c * r.1 + t.1, c * r.2.1 + t.2.1, c * r.2.2 + t.2.2)
  | _, _ => (0, 0, 0)

theorem linCells_param (h x y : Int) : ∀ (v : List Int) (ks : List Nat),
    linCells (param h (-x) y) v ks
      = (comboCells v ks).1 * h + (comboCells v ks).2.1 * x + (comboCells v ks).2.2 * y
  | c :: v, k :: ks => by
    simp only [linCells, comboCells]
    rw [cellOf_param, linCells_param h x y v ks]; grind
  | [], _ => by simp [linCells, comboCells]
  | _ :: _, [] => by simp [linCells, comboCells]

/-- Some `2×2` minor of the pair `(a,b)` is nonzero. -/
def pairIndependent (a b : List Int) : Bool :=
  (List.range 5).any fun i => (List.range 5).any fun j =>
    a.getD i 0 * b.getD j 0 - a.getD j 0 * b.getD i 0 != 0

/-- Some `3×3` minor of the five selected rows of `cellRow` is nonzero. -/
def rankThree (ks : List Nat) : Bool :=
  (List.range 5).any fun i => (List.range 5).any fun j => (List.range 5).any fun k =>
    let r := cellRowAt (ks.getD i 0)
    let s := cellRowAt (ks.getD j 0)
    let t := cellRowAt (ks.getD k 0)
    r.1 * (s.2.1 * t.2.2 - s.2.2 * t.2.1) - r.2.1 * (s.1 * t.2.2 - s.2.2 * t.1)
      + r.2.2 * (s.1 * t.2.1 - s.2.1 * t.1) != 0

/-- Certificate for all 23 rows: both pencil rows annihilate the three basis
columns on the selected cells, are linearly independent, have zero coefficient
sum, and the five selected cells have rank three (so `a, b` span the full
annihilator). -/
theorem orbit_pencils_certified : orbitTable.length = 23 ∧
    ∀ o ∈ orbitTable, o.cells.length = 5 ∧ o.a.length = 5 ∧ o.b.length = 5 ∧
      comboCells o.a o.cells = (0, 0, 0) ∧ comboCells o.b o.cells = (0, 0, 0) ∧
      pairIndependent o.a o.b = true ∧ o.a.foldl (· + ·) 0 = 0 ∧
      o.b.foldl (· + ·) 0 = 0 ∧ rankThree o.cells = true := by
  decide +kernel

/-- Every magic square satisfies both pencil relations of every orbit:
`Σ aᵢ·cell(kᵢ) = Σ bᵢ·cell(kᵢ) = 0`.  In particular, if the five cells are the
squares `zᵢ²`, then `Σ aᵢ zᵢ² = Σ bᵢ zᵢ² = 0`. -/
theorem orbit_pencils_vanish_on_magic {q : Sq3} (hq : IsMagic3 q) :
    ∀ o ∈ orbitTable, linCells q o.a o.cells = 0 ∧ linCells q o.b o.cells = 0 := by
  intro o ho
  have hp := magic_eq_param hq
  have e : q = param q.E (-(q.A - q.E)) (q.C - q.E) := by
    rw [show -(q.A - q.E) = q.E - q.A by omega]; exact hp
  obtain ⟨_, _, _, ha, hb, _⟩ := orbit_pencils_certified.2 o ho
  rw [e, linCells_param, linCells_param, ha, hb]
  simp

/-! ## 2. The Burnside partition of the 126 five-subsets under `D₄` -/

/-- The eight symmetries of the `3×3` grid as cell permutations. -/
def d4Perms : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8], [2, 1, 0, 5, 4, 3, 8, 7, 6], [2, 5, 8, 1, 4, 7, 0, 3, 6], [8, 5, 2, 7, 4, 1, 6, 3, 0], [8, 7, 6, 5, 4, 3, 2, 1, 0], [6, 7, 8, 3, 4, 5, 0, 1, 2], [6, 3, 0, 7, 4, 1, 8, 5, 2], [0, 3, 6, 1, 4, 7, 2, 5, 8]]

/-- The eight magic lines. -/
def magicLines : List (List Nat) :=
  [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]]

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- The eight permutations are distinct, closed under composition (a group of
order 8), and map magic lines to magic lines. -/
theorem d4_group : d4Perms.length = 8 ∧
    (∀ p ∈ d4Perms, ∀ p' ∈ d4Perms, p = p' ∨ p ≠ p') ∧
    (∀ p ∈ d4Perms, ∀ p' ∈ d4Perms, p'.map (fun k => p.getD k 0) ∈ d4Perms) ∧
    (∀ p ∈ d4Perms, ∀ l ∈ magicLines, sortNat (l.map (fun k => p.getD k 0)) ∈ magicLines) ∧
    (List.range 8).all (fun i => (List.range 8).all fun j =>
      i == j || d4Perms.getD i [] != d4Perms.getD j []) = true := by
  decide +kernel

def popcount9 (m : Nat) : Nat := ((List.range 9).filter fun k => m.testBit k).length

def maskOf (cells : List Nat) : Nat := cells.foldl (fun acc k => acc ||| (1 <<< k)) 0

def applyPerm (p : List Nat) (m : Nat) : Nat :=
  (List.range 9).foldl (fun acc k => if m.testBit k then acc ||| (1 <<< p.getD k 0) else acc) 0

def dedupNat (l : List Nat) : List Nat :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The `D₄`-orbit of a mask. -/
def orbitOf (m : Nat) : List Nat := dedupNat (d4Perms.map fun p => applyPerm p m)

/-- All `C(9,5) = 126` five-subsets, as masks. -/
def masks5 : List Nat := (List.range 512).filter fun m => popcount9 m == 5

def orbitReps : List Nat := orbitTable.map fun o => maskOf o.cells

/-- Burnside partition: there are 126 five-subsets; each lies in exactly one of
the 23 orbits; orbit sizes sum to 126; distinct representatives have disjoint
orbits. -/
theorem burnside_partition :
    masks5.length = 126 ∧
    (∀ m ∈ masks5, (orbitReps.filter fun r => (orbitOf r).contains m).length = 1) ∧
    (orbitReps.map fun r => (orbitOf r).length).foldl (· + ·) 0 = 126 ∧
    (∀ r ∈ orbitReps, ∀ m ∈ orbitOf r, popcount9 m = 5) ∧
    (orbitReps.map fun r => (orbitOf r).length) =
      [8, 4, 4, 8, 8, 8, 4, 8, 4, 8, 4, 4, 8, 8, 8, 4, 4, 8, 4, 4, 4, 1, 1] := by
  decide +kernel

/-! ## 3. Pencil members, roots and types -/

/-- Diagonal of the pencil member `u·a + v·b`. -/
def penDiag (o : OrbitRow) (u v : Int) : List Int := List.zipWith (fun x y => u * x + v * y) o.a o.b

def listProd (l : List Int) : Int := l.foldl (· * ·) 1

def rankOf (l : List Int) : Nat := (l.filter fun x => x != 0).length

/-- Root `[bᵢ : -aᵢ]` of the `i`-th diagonal entry. -/
def orbitRoots (o : OrbitRow) : List (Int × Int) := List.zipWith (fun x y => (y, -x)) o.a o.b

/-- Each root kills its own diagonal entry: `bᵢ·aᵢ + (-aᵢ)·bᵢ = 0`. -/
theorem root_kills_entry (x y : Int) : y * x + (-x) * y = 0 := by grind

/-- Canonical projective representative of `[u:v]` (`(1,0)` for `∞`;
otherwise reduced with positive second coordinate). -/
def normPt (x y : Int) : Int × Int :=
  if y = 0 then (1, 0) else
    let g : Int := (Int.gcd x y : Nat)
    let s : Int := if y < 0 then -1 else 1
    (s * x / g, s * y / g)

def dedupPt (l : List (Int × Int)) : List (Int × Int) :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Number of distinct projective roots: 5 (type S), 4 (type D), 3 (type F). -/
def numDistinctRoots (o : OrbitRow) : Nat :=
  (dedupPt ((orbitRoots o).map fun p => normPt p.1 p.2)).length

/-- At each distinct root the member's corank equals the root's multiplicity
(all elementary divisors linear), and the types are exactly the paper's column
`S S S D D D D S S D F D D D F D D D F F D F F`. -/
theorem orbit_types :
    orbitTable.map numDistinctRoots = [5, 5, 5, 4, 4, 4, 4, 5, 5, 4, 3, 4, 4, 4, 3, 4, 4, 4, 3, 3, 4, 3, 3] ∧
    ∀ o ∈ orbitTable, ∀ r ∈ (orbitRoots o).map (fun p => normPt p.1 p.2),
      5 - rankOf (penDiag o r.1 r.2) =
        ((orbitRoots o).filter fun p => normPt p.1 p.2 == r).length := by
  decide +kernel

/-! ## 4. Erratum 1: orbit 22 (`ACEGJ`) has Segre symbol `[(1,1),(1,1),1]` -/

def orbit22 : OrbitRow := ⟨22, [0, 2, 4, 6, 8], [0, 1, -2, 1, 0], [1, 0, -2, 0, 1]⟩

theorem orbit22_mem : orbit22 ∈ orbitTable ∧ orbitTable.getD 21 orbit22 = orbit22 := by decide

theorem orbit22_diag (u v : Int) : penDiag orbit22 u v = [v, u, -2 * (u + v), u, v] := by
  simp only [penDiag, orbit22, List.zipWith_cons_cons, List.zipWith_nil_left, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> grind

theorem orbit22_det (u v : Int) : listProd (penDiag orbit22 u v) = -2 * u ^ 2 * v ^ 2 * (u + v) := by
  rw [orbit22_diag]; simp only [listProd, List.foldl]; grind

theorem orbit22_det_eq_zero_iff (u v : Int) :
    listProd (penDiag orbit22 u v) = 0 ↔ u = 0 ∨ v = 0 ∨ u + v = 0 := by
  rw [orbit22_det]
  constructor
  · intro h
    have h' : (-2 * (u * u) * (v * v)) * (u + v) = 0 := by grind
    rcases Int.mul_eq_zero.mp h' with h1 | h1
    · rcases Int.mul_eq_zero.mp h1 with h2 | h2
      · rcases Int.mul_eq_zero.mp h2 with h3 | h3
        · omega
        · rcases Int.mul_eq_zero.mp h3 with h4 | h4 <;> omega
      · rcases Int.mul_eq_zero.mp h2 with h3 | h3 <;> omega
    · omega
  · rintro (h | h | h)
    · subst h; simp
    · subst h; simp
    · rw [h]; simp

/-- Ranks at the three roots, for every nonzero representative: rank 3 at
`[0:1]` and `[1:0]` (corank 2 = multiplicity 2), rank 4 at `[1:-1]`
(corank 1 = multiplicity 1).  Hence Segre symbol `[(1,1),(1,1),1]`. -/
theorem orbit22_ranks (t : Int) (ht : t ≠ 0) :
    rankOf (penDiag orbit22 0 t) = 3 ∧ rankOf (penDiag orbit22 t 0) = 3 ∧
    rankOf (penDiag orbit22 t (-t)) = 4 := by
  rw [orbit22_diag, orbit22_diag, orbit22_diag]
  have h3 : (-2 * (t + -t)) = 0 := by omega
  have h4 : (-t != 0) = true := by simp; omega
  have h5 : (t != 0) = true := by simp; omega
  have h6 : (-2 * t != 0) = true := by simp; omega
  simp [rankOf, List.filter, h3, h4, h5, h6]

/-! ## 5. Erratum 2: configuration invariants of the five roots -/

def brI (p q : Int × Int) : Int := p.1 * q.2 - p.2 * q.1

/-- Image of `p` under the projectivity sending `l, m, n ↦ 0, 1, ∞`. -/
def imgPt (l m n p : Int × Int) : Int × Int :=
  normPt (brI p l * brI m n) (brI p n * brI m l)

/-- `∞` first, then finite values in increasing order. -/
def ptLe (p q : Int × Int) : Bool :=
  if p.2 = 0 then true else if q.2 = 0 then false else decide (p.1 * q.2 ≤ q.1 * p.2)

def insertPt (x : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [x]
  | y :: ys => if ptLe x y then x :: y :: ys else y :: insertPt x ys

def sortPt : List (Int × Int) → List (Int × Int)
  | [] => []
  | x :: xs => insertPt x (sortPt xs)

/-- Strict lexicographic order on sorted lists. -/
def lexLt : List (Int × Int) → List (Int × Int) → Bool
  | x :: xs, y :: ys => if x = y then lexLt xs ys else ptLe x y
  | [], _ :: _ => true
  | _, _ => false

/-- All ordered triples of distinct elements. -/
def triples (s : List (Int × Int)) : List ((Int × Int) × (Int × Int) × (Int × Int)) :=
  s.flatMap fun l => s.flatMap fun m => s.flatMap fun n =>
    if l = m ∨ l = n ∨ m = n then [] else [(l, m, n)]

/-- The paper's canonical configuration list: over all ordered triples of
distinct support points, normalize to `0, 1, ∞`, sort, take the least list. -/
def canonList (pts : List (Int × Int)) : List (Int × Int) :=
  let supp := dedupPt (pts.map fun p => normPt p.1 p.2)
  (triples supp).foldl (fun best t =>
      let cand := sortPt (pts.map (imgPt t.1 t.2.1 t.2.2))
      if best.isEmpty || lexLt cand best then cand else best) []

/-- The six canonical lists, in table order (finite `x` is `(x,1)`, `∞` is `(1,0)`). -/
def canonTable : List (List (Int × Int)) :=
  [[(1, 0), (-3, 1), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (-3, 1), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (-8, 1), (-2, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-2, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-3, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-2, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-2, 1), (0, 1), (1, 1)],
   [(1, 0), (-3, 1), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (-3, 1), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (0, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (0, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (0, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (0, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (0, 1), (0, 1), (1, 1)],
   [(1, 0), (1, 0), (0, 1), (0, 1), (1, 1)]]

/-- Canonical lists of all 23 orbits, exactly as in the paper. -/
theorem orbit_canonical_lists : orbitTable.map (fun o => canonList (orbitRoots o)) = canonTable := by
  decide +kernel

/-- Exactly six distinct canonical lists occur. -/
theorem six_configuration_classes :
    (canonTable.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []).length = 6 := by
  decide +kernel

/-- Auel–Singer's smooth configuration `{-2,-1,0,2,∞}` and the ABCDG
configuration `{0,-1/2,1,-1/3,∞}` normalize to `(∞,-3,-1,0,1)` and
`(∞,-8,-2,0,1)` respectively. -/
def sAS : List (Int × Int) := [(1, 0), (-3, 1), (-1, 1), (0, 1), (1, 1)]
def s3 : List (Int × Int) := [(1, 0), (-8, 1), (-2, 1), (0, 1), (1, 1)]
def asSmoothPts : List (Int × Int) := [(-2, 1), (-1, 1), (0, 1), (2, 1), (1, 0)]
def asABCDGPts : List (Int × Int) := [(0, 1), (-1, 2), (1, 1), (-1, 3), (1, 0)]

theorem canonical_reference_lists :
    canonList sAS = sAS ∧ canonList s3 = s3 ∧ canonList asSmoothPts = sAS ∧
    canonList asABCDGPts = s3 ∧
    (orbitTable.filter fun o => canonList (orbitRoots o) == s3).map OrbitRow.fig = [3] ∧
    (orbitTable.filter fun o => canonList (orbitRoots o) == sAS).map OrbitRow.fig = [1, 2, 8, 9] := by
  decide +kernel

/-! ### Explicit projective equivalences over `ℤ` (hence `ℚ`) -/

def ptsOf (l : List (Int × Int)) (i : Fin 5) : Int × Int := l.getD i.val (0, 0)

def matApp (M : Int × Int × Int × Int) (p : Int × Int) : Int × Int :=
  (M.1 * p.1 + M.2.1 * p.2, M.2.2.1 * p.1 + M.2.2.2 * p.2)

def mdet (M : Int × Int × Int × Int) : Int := M.1 * M.2.2.2 - M.2.1 * M.2.2.1

def finOf (l : List Nat) (j : Fin 5) : Fin 5 := ⟨l.getD j.val 0 % 5, Nat.mod_lt _ (by decide)⟩

/-- Projective equivalence of two 5-point configurations over `ℤ`: an invertible
integer matrix sending each target point's preimage to a nonzero multiple of it. -/
def ProjEquivInt (S T : List (Int × Int)) : Prop :=
  ∃ M : Int × Int × Int × Int, mdet M ≠ 0 ∧ ∃ τ : Fin 5 → Fin 5, (∀ i j, τ i = τ j → i = j) ∧
    ∀ j, ∃ c : Int, c ≠ 0 ∧ matApp M (ptsOf S (τ j)) = (c * (ptsOf T j).1, c * (ptsOf T j).2)

/-- Decidable witness check. -/
def witnessOK (S T : List (Int × Int)) (M : Int × Int × Int × Int) (tau : List Nat)
    (cs : List Int) : Prop :=
  mdet M ≠ 0 ∧ (∀ i j : Fin 5, finOf tau i = finOf tau j → i = j) ∧
    ∀ j : Fin 5, cs.getD j.val 0 ≠ 0 ∧
      matApp M (ptsOf S (finOf tau j)) = (cs.getD j.val 0 * (ptsOf T j).1, cs.getD j.val 0 * (ptsOf T j).2)

instance (S T M tau cs) : Decidable (witnessOK S T M tau cs) := by
  unfold witnessOK; infer_instance

theorem projEquivInt_of_witness (S T : List (Int × Int)) (M : Int × Int × Int × Int)
    (tau : List Nat) (cs : List Int) (h : witnessOK S T M tau cs) : ProjEquivInt S T :=
  ⟨M, h.1, finOf tau, h.2.1, fun j => ⟨cs.getD j.val 0, (h.2.2 j).1, (h.2.2 j).2⟩⟩

def orbit1Roots : List (Int × Int) := orbitRoots ((orbitTable.getD 0 orbit22))
def orbit2Roots : List (Int × Int) := orbitRoots ((orbitTable.getD 1 orbit22))
def orbit3Roots : List (Int × Int) := orbitRoots ((orbitTable.getD 2 orbit22))
def orbit8Roots : List (Int × Int) := orbitRoots ((orbitTable.getD 7 orbit22))
def orbit9Roots : List (Int × Int) := orbitRoots ((orbitTable.getD 8 orbit22))

theorem orbit_roots_figs :
    (orbitTable.getD 0 orbit22).fig = 1 ∧ (orbitTable.getD 1 orbit22).fig = 2 ∧
    (orbitTable.getD 2 orbit22).fig = 3 ∧ (orbitTable.getD 7 orbit22).fig = 8 ∧
    (orbitTable.getD 8 orbit22).fig = 9 := by decide

theorem orbit1_equiv : ProjEquivInt orbit1Roots sAS :=
  projEquivInt_of_witness orbit1Roots sAS (3, 0, -1, -1) [1, 4, 0, 3, 2] [-3, -3, 3, 3, -3] (by decide)

theorem orbit2_equiv : ProjEquivInt orbit2Roots sAS :=
  projEquivInt_of_witness orbit2Roots sAS (-3, 0, 1, -2) [0, 4, 1, 3, 2] [12, 3, -3, 6, -6] (by decide)

theorem orbit8_equiv : ProjEquivInt orbit8Roots sAS :=
  projEquivInt_of_witness orbit8Roots sAS (-3, 0, 1, -2) [2, 4, 0, 3, 1] [6, 3, -6, 6, -3] (by decide)

theorem orbit9_equiv : ProjEquivInt orbit9Roots sAS :=
  projEquivInt_of_witness orbit9Roots sAS (-3, 0, 1, -2) [2, 4, 1, 3, 0] [6, 3, -6, 6, -3] (by decide)

theorem orbit3_equiv : ProjEquivInt orbit3Roots s3 :=
  projEquivInt_of_witness orbit3Roots s3 (8, -2, -1, -2) [1, 4, 0, 2, 3] [-18, -3, 6, -9, 6] (by decide)

theorem asSmooth_equiv : ProjEquivInt asSmoothPts sAS :=
  projEquivInt_of_witness asSmoothPts sAS (-1, -1, 0, 1) [4, 3, 2, 1, 0] [-1, 1, 1, 1, 1] (by decide)

theorem asABCDG_equiv : ProjEquivInt asABCDGPts s3 :=
  projEquivInt_of_witness asABCDGPts s3 (2, -2, 2, 1) [1, 3, 0, 2, 4] [-6, 1, 1, 3, 2] (by decide)

/-! ### Non-equivalence over every field of characteristic zero

`H4(p₀,p₁,p₂,p₃) = (X+Y)(X-2Y)(2X-Y)` with `X = [p₀,p₂][p₁,p₃]`,
`Y = [p₀,p₃][p₁,p₂]`; for distinct points this is the cleared form of
`(λ+1)(λ-2)(2λ-1)` for the cross-ratio `λ = X/Y`, i.e. it vanishes iff the four
points are harmonic (`j = 1728`, see `j_minus_1728`).  It transforms by
`det(M)^6` under any matrix and by `(n₀n₁n₂n₃)^3` under rescaling of the points. -/

/-- `256(λ²-λ+1)³ - 1728 λ²(λ-1)² = 64((λ+1)(λ-2)(2λ-1))²`. -/
theorem j_minus_1728 (l : Int) :
    256 * (l ^ 2 - l + 1) ^ 3 - 1728 * l ^ 2 * (l - 1) ^ 2
      = 64 * ((l + 1) * (l - 2) * (2 * l - 1)) ^ 2 := by grind

def H4 (p0 p1 p2 p3 : Int × Int) : Int :=
  let X := brI p0 p2 * brI p1 p3
  let Y := brI p0 p3 * brI p1 p2
  (X + Y) * (X - 2 * Y) * (2 * X - Y)

def AllNonHarmonic (S : List (Int × Int)) : Prop :=
  ∀ i0 i1 i2 i3 : Fin 5, i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
    H4 (ptsOf S i0) (ptsOf S i1) (ptsOf S i2) (ptsOf S i3) ≠ 0

instance (S : List (Int × Int)) : Decidable (AllNonHarmonic S) := by
  unfold AllNonHarmonic; infer_instance

/-- No four distinct points of `s3`, of the orbit-3 roots, or of Auel–Singer's
ABCDG configuration (in any order) are harmonic. -/
theorem nonharmonic_s3 : AllNonHarmonic s3 := by decide +kernel
theorem nonharmonic_orbit3 : AllNonHarmonic orbit3Roots := by decide +kernel
theorem nonharmonic_asABCDG : AllNonHarmonic asABCDGPts := by decide +kernel

/-- Harmonic quadruples: `(∞, -3, -1, 1)` in `sAS`, the analogous points of
Auel–Singer's smooth configuration, and the first four roots of orbits 1, 2, 8, 9. -/
theorem harmonic_quadruples :
    H4 (ptsOf sAS 0) (ptsOf sAS 1) (ptsOf sAS 2) (ptsOf sAS 4) = 0 ∧
    H4 (ptsOf asSmoothPts 0) (ptsOf asSmoothPts 1) (ptsOf asSmoothPts 2) (ptsOf asSmoothPts 4) = 0 ∧
    H4 (ptsOf orbit1Roots 0) (ptsOf orbit1Roots 1) (ptsOf orbit1Roots 2) (ptsOf orbit1Roots 3) = 0 ∧
    H4 (ptsOf orbit2Roots 0) (ptsOf orbit2Roots 1) (ptsOf orbit2Roots 2) (ptsOf orbit2Roots 3) = 0 ∧
    H4 (ptsOf orbit8Roots 0) (ptsOf orbit8Roots 1) (ptsOf orbit8Roots 2) (ptsOf orbit8Roots 3) = 0 ∧
    H4 (ptsOf orbit9Roots 0) (ptsOf orbit9Roots 1) (ptsOf orbit9Roots 2) (ptsOf orbit9Roots 3) = 0 := by
  decide +kernel

section Field
open Lean.Grind
attribute [local instance] Ring.intCast

variable {K : Type} [Field K]

def brK (p q : K × K) : K := p.1 * q.2 - p.2 * q.1

def H4K (p0 p1 p2 p3 : K × K) : K :=
  (brK p0 p2 * brK p1 p3 + brK p0 p3 * brK p1 p2) *
  (brK p0 p2 * brK p1 p3 - 2 * (brK p0 p3 * brK p1 p2)) *
  (2 * (brK p0 p2 * brK p1 p3) - brK p0 p3 * brK p1 p2)

def castPt (p : Int × Int) : K × K := ((p.1 : K), (p.2 : K))

def matAppK (M : K × K × K × K) (p : K × K) : K × K :=
  (M.1 * p.1 + M.2.1 * p.2, M.2.2.1 * p.1 + M.2.2.2 * p.2)

def scaleK (n : K) (p : K × K) : K × K := (n * p.1, n * p.2)

theorem brK_transform (M : K × K × K × K) (n m : K) (p q : K × K) :
    brK (scaleK n (matAppK M p)) (scaleK m (matAppK M q))
      = n * m * (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) * brK p q := by
  simp only [brK, scaleK, matAppK]; grind

theorem brK_scale (n m : K) (p q : K × K) : brK (scaleK n p) (scaleK m q) = n * m * brK p q := by
  simp only [brK, scaleK]; grind

theorem cubic_hom (L X Y : K) :
    (L * X + L * Y) * (L * X - 2 * (L * Y)) * (2 * (L * X) - L * Y)
      = L ^ 3 * ((X + Y) * (X - 2 * Y) * (2 * X - Y)) := by grind

theorem H4K_scale (n0 n1 n2 n3 : K) (p0 p1 p2 p3 : K × K) :
    H4K (scaleK n0 p0) (scaleK n1 p1) (scaleK n2 p2) (scaleK n3 p3)
      = (n0 * n1 * n2 * n3) ^ 3 * H4K p0 p1 p2 p3 := by
  simp only [H4K, brK_scale]
  have := cubic_hom (n0 * n1 * n2 * n3) (brK p0 p2 * brK p1 p3) (brK p0 p3 * brK p1 p2)
  grind

theorem H4K_transform (M : K × K × K × K) (n0 n1 n2 n3 : K) (p0 p1 p2 p3 : K × K) :
    H4K (scaleK n0 (matAppK M p0)) (scaleK n1 (matAppK M p1)) (scaleK n2 (matAppK M p2))
        (scaleK n3 (matAppK M p3))
      = (n0 * n1 * n2 * n3 * (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) ^ 2) ^ 3 * H4K p0 p1 p2 p3 := by
  simp only [H4K, brK_transform]
  have := cubic_hom (n0 * n1 * n2 * n3 * (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) ^ 2)
    (brK p0 p2 * brK p1 p3) (brK p0 p3 * brK p1 p2)
  grind

theorem H4K_cast (p0 p1 p2 p3 : Int × Int) :
    H4K (castPt (K := K) p0) (castPt p1) (castPt p2) (castPt p3) = ((H4 p0 p1 p2 p3 : Int) : K) := by
  simp only [H4K, brK, castPt, H4, brI]; grind

variable (K) in
/-- Projective equivalence of two integral 5-point configurations over `K`:
some `M ∈ GL₂(K)` and bijection `τ` with `n_j · M(S_{τ j}) = c_j · T_j`,
`n_j, c_j ≠ 0`. -/
def ProjEquivK (S T : List (Int × Int)) : Prop :=
  ∃ M : K × K × K × K, M.1 * M.2.2.2 - M.2.1 * M.2.2.1 ≠ 0 ∧
    ∃ τ : Fin 5 → Fin 5, (∀ i j, τ i = τ j → i = j) ∧
      ∀ j, ∃ n c : K, n ≠ 0 ∧ c ≠ 0 ∧
        scaleK n (matAppK M (castPt (ptsOf S (τ j)))) = scaleK c (castPt (ptsOf T j))

theorem field_mul_ne_zero {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h; apply hy; grind

theorem field_pow3_ne_zero {x : K} (hx : x ≠ 0) : x ^ 3 ≠ 0 := by
  intro h; apply hx; grind

/-- Key lemma: harmonicity is a projective invariant.  If `T` has a harmonic
quadruple at distinct indices `j₀…j₃` and no four distinct points of `S` are
harmonic, then `S` and `T` are not projectively equivalent over any field of
characteristic zero. -/
theorem not_projEquiv_of_harmonic [IsCharP K 0] (S T : List (Int × Int))
    (j0 j1 j2 j3 : Fin 5) (hj : j0 ≠ j1 ∧ j0 ≠ j2 ∧ j0 ≠ j3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3)
    (hT : H4 (ptsOf T j0) (ptsOf T j1) (ptsOf T j2) (ptsOf T j3) = 0)
    (hS : AllNonHarmonic S) :
    ¬ ProjEquivK K S T := by
  rintro ⟨M, hM, τ, hτ, hmap⟩
  obtain ⟨n0, c0, hn0, hc0, e0⟩ := hmap j0
  obtain ⟨n1, c1, hn1, hc1, e1⟩ := hmap j1
  obtain ⟨n2, c2, hn2, hc2, e2⟩ := hmap j2
  obtain ⟨n3, c3, hn3, hc3, e3⟩ := hmap j3
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hj
  have key := H4K_transform M n0 n1 n2 n3 (castPt (ptsOf S (τ j0))) (castPt (ptsOf S (τ j1)))
    (castPt (ptsOf S (τ j2))) (castPt (ptsOf S (τ j3)))
  rw [e0, e1, e2, e3, H4K_scale, H4K_cast, H4K_cast, hT] at key
  have hS' := hS (τ j0) (τ j1) (τ j2) (τ j3) (fun h => d01 (hτ _ _ h)) (fun h => d02 (hτ _ _ h))
    (fun h => d03 (hτ _ _ h)) (fun h => d12 (hτ _ _ h)) (fun h => d13 (hτ _ _ h))
    (fun h => d23 (hτ _ _ h))
  have hcast : ((H4 (ptsOf S (τ j0)) (ptsOf S (τ j1)) (ptsOf S (τ j2)) (ptsOf S (τ j3)) : Int) : K) ≠ 0 := by
    intro h0
    have := (IsCharP.intCast_eq_zero_iff (α := K) 0 _).mp h0
    simp at this
    exact hS' this
  have hfac : (n0 * n1 * n2 * n3 * (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) ^ 2) ^ 3 ≠ 0 := by
    apply field_pow3_ne_zero
    refine field_mul_ne_zero (field_mul_ne_zero (field_mul_ne_zero (field_mul_ne_zero hn0 hn1) hn2) hn3) ?_
    rw [show (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) ^ 2
        = (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) * (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) by grind]
    exact field_mul_ne_zero hM hM
  have hzero : ((0 : Int) : K) = 0 := by grind
  rw [hzero] at key
  exact field_mul_ne_zero hfac hcast (by rw [← key]; grind)

/-- Erratum 2 (normalized form): `{∞,-8,-2,0,1}` is not projectively equivalent
to `{∞,-3,-1,0,1}` over any field of characteristic zero (e.g. `ℚ`, `ℚ̄`, `ℂ`). -/
theorem s3_not_equiv_sAS [IsCharP K 0] : ¬ ProjEquivK K s3 sAS :=
  not_projEquiv_of_harmonic s3 sAS 0 1 2 4 (by decide) harmonic_quadruples.1 nonharmonic_s3

/-- Erratum 2 in Auel–Singer's coordinates: `{0,-1/2,1,-1/3,∞}` is not
equivalent to `{-2,-1,0,2,∞}` over any field of characteristic zero. -/
theorem asABCDG_not_equiv_asSmooth [IsCharP K 0] : ¬ ProjEquivK K asABCDGPts asSmoothPts :=
  not_projEquiv_of_harmonic asABCDGPts asSmoothPts 0 1 2 4 (by decide)
    harmonic_quadruples.2.1 nonharmonic_asABCDG

/-- Erratum 2 on the actual pencils: the discriminant roots of orbit 3 (`ABCDG`)
are not projectively equivalent to those of orbits 1, 2, 8, 9 (`ABCDE`, `ABCDF`,
`ABCGH`, `ABCGJ`) over any field of characteristic zero. -/
theorem orbit3_not_equiv_smooth_orbits [IsCharP K 0] :
    ¬ ProjEquivK K orbit3Roots orbit1Roots ∧ ¬ ProjEquivK K orbit3Roots orbit2Roots ∧
    ¬ ProjEquivK K orbit3Roots orbit8Roots ∧ ¬ ProjEquivK K orbit3Roots orbit9Roots := by
  have h := harmonic_quadruples
  exact ⟨not_projEquiv_of_harmonic _ _ 0 1 2 3 (by decide) h.2.2.1 nonharmonic_orbit3,
    not_projEquiv_of_harmonic _ _ 0 1 2 3 (by decide) h.2.2.2.1 nonharmonic_orbit3,
    not_projEquiv_of_harmonic _ _ 0 1 2 3 (by decide) h.2.2.2.2.1 nonharmonic_orbit3,
    not_projEquiv_of_harmonic _ _ 0 1 2 3 (by decide) h.2.2.2.2.2 nonharmonic_orbit3⟩

/-- Integer equivalences induce equivalences over every field of characteristic 0. -/
theorem ProjEquivInt.toField [IsCharP K 0] {S T : List (Int × Int)} (h : ProjEquivInt S T) :
    ProjEquivK K S T := by
  obtain ⟨M, hM, τ, hτ, hmap⟩ := h
  refine ⟨((M.1 : K), (M.2.1 : K), (M.2.2.1 : K), (M.2.2.2 : K)), ?_, τ, hτ, fun j => ?_⟩
  · intro h0
    apply hM
    have : ((mdet M : Int) : K) = 0 := by simp only [mdet]; grind
    have := (IsCharP.intCast_eq_zero_iff (α := K) 0 _).mp this
    simpa using this
  · obtain ⟨c, hc, e⟩ := hmap j
    refine ⟨1, (c : K), by grind, ?_, ?_⟩
    · intro h0
      have := (IsCharP.intCast_eq_zero_iff (α := K) 0 _).mp h0
      simp at this; exact hc this
    · simp only [matApp, Prod.mk.injEq] at e
      simp only [scaleK, matAppK, castPt, Prod.mk.injEq]
      constructor
      · have := congrArg (fun z : Int => (z : K)) e.1; grind
      · have := congrArg (fun z : Int => (z : K)) e.2; grind

end Field

end MagicSquaresCert
