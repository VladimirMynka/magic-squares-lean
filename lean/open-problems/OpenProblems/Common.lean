/-!
# Common predicates for MagicSquares open problems

Pure Lean 4 core (no Mathlib). A `3 × 3` square is a function `Fin 3 → Fin 3 → Int`.
Cell letters follow the project convention (`kb/foundation/colored-6-patterns.md`):

```
A B C      (0,0) (0,1) (0,2)
D E F  =   (1,0) (1,1) (1,2)
G H J      (2,0) (2,1) (2,2)
```

The letter `I` is skipped. In the project's `ABC` model every magic square is
`A = E+x, B = E-x+y, C = E-y, D = E-x-y, F = E+x+y, G = E+y, H = E+x-y, J = E-x`.
-/

namespace OpenProblems

/-- A `3 × 3` integer square, indexed `(row, column)`. -/
abbrev Sq3 := Fin 3 → Fin 3 → Int

/-- `n` is the square of an integer. -/
def IsIntSquare (n : Int) : Prop := ∃ k : Int, n = k * k

/-- `n` is a strictly positive integer square. -/
def IsPosSquare (n : Int) : Prop := 0 < n ∧ IsIntSquare n

/-- All three rows, all three columns and both diagonals sum to `S`. -/
def IsMagic3 (m : Sq3) (S : Int) : Prop :=
  m 0 0 + m 0 1 + m 0 2 = S ∧
  m 1 0 + m 1 1 + m 1 2 = S ∧
  m 2 0 + m 2 1 + m 2 2 = S ∧
  m 0 0 + m 1 0 + m 2 0 = S ∧
  m 0 1 + m 1 1 + m 2 1 = S ∧
  m 0 2 + m 1 2 + m 2 2 = S ∧
  m 0 0 + m 1 1 + m 2 2 = S ∧
  m 0 2 + m 1 1 + m 2 0 = S

/-- `m` is magic for some magic sum. -/
def Magic3 (m : Sq3) : Prop := ∃ S : Int, IsMagic3 m S

/-- The nine entries are pairwise distinct; this is `Function.Injective2 m` from Mathlib,
spelled out so the file needs no Mathlib import. -/
def PairwiseDistinct (m : Sq3) : Prop :=
  ∀ i j k l : Fin 3, m i j = m k l → i = k ∧ j = l

/-- Every entry is strictly positive. -/
def AllPositive (m : Sq3) : Prop := ∀ i j : Fin 3, 0 < m i j

/-- A cell mask; `true` marks a cell that must hold a square. -/
abbrev Mask := Fin 3 → Fin 3 → Bool

/-- Every masked cell holds an integer square. -/
def MaskSquares (mask : Mask) (m : Sq3) : Prop :=
  ∀ i j : Fin 3, mask i j = true → IsIntSquare (m i j)

/-- Exactly the masked cells hold integer squares. -/
def ExactlyMaskSquares (mask : Mask) (m : Sq3) : Prop :=
  ∀ i j : Fin 3, (mask i j = true ↔ IsIntSquare (m i j))

/-- The FormalConjectures-style admissibility for a masked magic square of squares:
positive, pairwise distinct, magic, and every masked cell is a square. -/
def PosDistinctMagicWithMask (mask : Mask) (m : Sq3) : Prop :=
  AllPositive m ∧ PairwiseDistinct m ∧ Magic3 m ∧ MaskSquares mask m

/-- Build a square from its letters `A B C / D E F / G H J`. -/
def ofCells (a b c d e f g h j : Int) : Sq3 := fun r s =>
  match r.val, s.val with
  | 0, 0 => a | 0, 1 => b | 0, _ => c
  | 1, 0 => d | 1, 1 => e | 1, _ => f
  | _, 0 => g | _, 1 => h | _, _ => j

/-- The mask named by a word over the letters `ABCDEFGHJ`. -/
def maskOfLetters (w : List Char) : Mask := fun r s =>
  let letters : List Char := ['A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'J']
  w.contains (letters.getD (3 * r.val + s.val) 'Z')

/-! ## Non-squareness by bracketing -/

theorem sq_le_sq_of_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.mul_le_mul hab hab ha (Int.le_trans ha hab)

/-- If `k² < n < (k+1)²` with `k ≥ 0`, then `n` is not an integer square. -/
theorem not_isIntSquare_of_between (n k : Int) (hk : 0 ≤ k)
    (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) : ¬ IsIntSquare n := by
  intro ⟨y, hy⟩
  have habs : ((y.natAbs : Int)) * (y.natAbs : Int) = y * y := Int.natAbs_mul_self' y
  have hz : (0 : Int) ≤ (y.natAbs : Int) := Int.natCast_nonneg _
  rcases Int.le_total (y.natAbs : Int) k with h | h
  · have := sq_le_sq_of_le hz h
    omega
  · by_cases hkk : (y.natAbs : Int) = k
    · rw [hkk] at habs
      omega
    · have h' : k + 1 ≤ (y.natAbs : Int) := by omega
      have := sq_le_sq_of_le (by omega) h'
      omega

end OpenProblems
