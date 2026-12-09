/-
3×3 integer magic squares, the rank-3 `(E, x, y)` parametrization, and the exact
`ABCDG` five-square equivalence.

Layout (rows):  `A B C / D E F / G H J`.
Parametrization:
  `A = E - x, B = E + x - y, C = E + y,`
  `D = E + x + y, E = E, F = E - x - y,`
  `G = E - y, H = E - x + y, J = E + x`.
-/
namespace MagicSquaresCert

/-- A 3×3 integer grid with rows `(A,B,C)`, `(D,E,F)`, `(G,H,J)`. -/
structure Sq3 where
  A : Int
  B : Int
  C : Int
  D : Int
  E : Int
  F : Int
  G : Int
  H : Int
  J : Int
  deriving DecidableEq, Repr

/-- All 3 rows, 3 columns and both main diagonals sum to `S`. -/
def IsMagic3With (q : Sq3) (S : Int) : Prop :=
  q.A + q.B + q.C = S ∧ q.D + q.E + q.F = S ∧ q.G + q.H + q.J = S ∧
  q.A + q.D + q.G = S ∧ q.B + q.E + q.H = S ∧ q.C + q.F + q.J = S ∧
  q.A + q.E + q.J = S ∧ q.C + q.E + q.G = S

/-- `q` is magic for some common line sum. -/
def IsMagic3 (q : Sq3) : Prop := ∃ S, IsMagic3With q S

/-- The rank-3 `(E, x, y)` parametrization. -/
def param (E x y : Int) : Sq3 :=
  ⟨E - x, E + x - y, E + y, E + x + y, E, E - x - y, E - y, E - x + y, E + x⟩

/-- Every `(E, x, y)` gives a magic square with magic sum `3E`. -/
theorem param_isMagic3With (E x y : Int) : IsMagic3With (param E x y) (3 * E) := by
  simp only [IsMagic3With, param]; omega

/-- The magic sum of any integer magic square is `3E`. -/
theorem magic_sum_eq_three_center {q : Sq3} {S : Int} (h : IsMagic3With q S) :
    S = 3 * q.E := by
  obtain ⟨_, h2, _, _, h5, _, h7, h8⟩ := h; omega

/-- Centrosymmetry: `A+J = B+H = C+G = D+F = 2E`. -/
theorem magic_centrosymmetric {q : Sq3} (h : IsMagic3 q) :
    q.A + q.J = 2 * q.E ∧ q.B + q.H = 2 * q.E ∧
    q.C + q.G = 2 * q.E ∧ q.D + q.F = 2 * q.E := by
  obtain ⟨S, h⟩ := h
  have hS := magic_sum_eq_three_center h
  obtain ⟨_, h2, _, _, h5, _, h7, h8⟩ := h; omega

/-- Every integer magic square equals the parametrization with
`x = E - A` and `y = C - E`. -/
theorem magic_eq_param {q : Sq3} (h : IsMagic3 q) :
    q = param q.E (q.E - q.A) (q.C - q.E) := by
  obtain ⟨S, h⟩ := h
  have hS := magic_sum_eq_three_center h
  cases q with
  | mk A B C D E F G H J =>
    simp only [IsMagic3With] at h hS
    simp only [param, Sq3.mk.injEq, true_and]
    omega

/-- Exact equivalence: magic squares over `Int` are exactly the `(E, x, y)` family. -/
theorem isMagic3_iff_param (q : Sq3) : IsMagic3 q ↔ ∃ E x y, q = param E x y := by
  constructor
  · intro h; exact ⟨_, _, _, magic_eq_param h⟩
  · rintro ⟨E, x, y, rfl⟩; exact ⟨_, param_isMagic3With E x y⟩

/-! ## The `ABCDG` five-square mask -/

/-- Yellow quadric `b^2 + c^2 - d^2 - g^2`. -/
def Qyellow (b c d g : Int) : Int := b ^ 2 + c ^ 2 - d ^ 2 - g ^ 2

/-- Brown quadric `2a^2 + 2b^2 - c^2 - 3g^2`. -/
def Qbrown (a b c _d g : Int) : Int := 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 - 3 * g ^ 2

/-- Cells `A, B, C, D, G` are the squares `a^2, b^2, c^2, d^2, g^2`. -/
def HasABCDGSquares (q : Sq3) (a b c d g : Int) : Prop :=
  q.A = a ^ 2 ∧ q.B = b ^ 2 ∧ q.C = c ^ 2 ∧ q.D = d ^ 2 ∧ q.G = g ^ 2

/-- Necessity: an `ABCDG` magic square forces both quadrics to vanish. -/
theorem abcdg_necessity {q : Sq3} {a b c d g : Int} (h : IsMagic3 q)
    (hs : HasABCDGSquares q a b c d g) :
    Qyellow b c d g = 0 ∧ Qbrown a b c d g = 0 := by
  have hp := magic_eq_param h
  obtain ⟨hA, hB, hC, hD, hG⟩ := hs
  cases q with
  | mk A B C D E F G H J =>
    simp only [param, Sq3.mk.injEq] at hp hA hB hC hD hG
    simp only [Qyellow, Qbrown]
    omega

/-- The brown quadric forces `c^2 + g^2 = 2(a^2 + b^2 - g^2)`. -/
theorem brown_twice_center {a b c d g : Int} (h : Qbrown a b c d g = 0) :
    c ^ 2 + g ^ 2 = 2 * (a ^ 2 + b ^ 2 - g ^ 2) := by
  simp only [Qbrown] at h; omega

/-- Parity: the brown quadric forces `2 ∣ c^2 + g^2`. -/
theorem brown_two_dvd {a b c d g : Int} (h : Qbrown a b c d g = 0) :
    (2 : Int) ∣ c ^ 2 + g ^ 2 :=
  ⟨_, brown_twice_center h⟩

/-- `x^2 ≡ x (mod 2)`. -/
theorem sq_emod_two (x : Int) : x ^ 2 % 2 = x % 2 := by
  have hd : x = 2 * (x / 2) + x % 2 := (Int.mul_ediv_add_emod x 2).symm
  have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have e : x ^ 2 = 2 * (2 * (x / 2) * (x / 2) + 2 * (x / 2) * (x % 2)) + (x % 2) * (x % 2) := by
    conv => lhs; rw [hd]
    grind
  rcases hr with hr | hr <;> rw [hr] at e <;> omega

/-- Parity: the brown quadric forces `c ≡ g (mod 2)`. -/
theorem brown_parity {a b c d g : Int} (h : Qbrown a b c d g = 0) : c % 2 = g % 2 := by
  have h1 := brown_twice_center h
  have hc := sq_emod_two c
  have hg := sq_emod_two g
  omega

/-- The exact integer `ABCDG` square built from `(a,b,c,d,g)`:
`E = (c^2+g^2)/2`, `F = c^2+g^2-d^2`, `H = c^2+g^2-b^2`, `J = c^2+g^2-a^2`. -/
def abcdgSquare (a b c d g : Int) : Sq3 :=
  ⟨a ^ 2, b ^ 2, c ^ 2, d ^ 2, (c ^ 2 + g ^ 2) / 2,
   c ^ 2 + g ^ 2 - d ^ 2, g ^ 2, c ^ 2 + g ^ 2 - b ^ 2, c ^ 2 + g ^ 2 - a ^ 2⟩

/-- Under the brown quadric the center is exactly `a^2 + b^2 - g^2`. -/
theorem abcdgSquare_center {a b c d g : Int} (h : Qbrown a b c d g = 0) :
    (abcdgSquare a b c d g).E = a ^ 2 + b ^ 2 - g ^ 2 := by
  have h1 := brown_twice_center h
  simp only [abcdgSquare]; omega

/-- Sufficiency: any integer solution of both quadrics yields an exact integer
magic square with magic sum `3E = 3(c^2+g^2)/2`. -/
theorem abcdg_sufficiency {a b c d g : Int} (hy : Qyellow b c d g = 0)
    (hb : Qbrown a b c d g = 0) :
    IsMagic3With (abcdgSquare a b c d g) (3 * ((c ^ 2 + g ^ 2) / 2)) := by
  have h1 := brown_twice_center hb
  simp only [Qyellow, Qbrown] at hy hb
  simp only [IsMagic3With, abcdgSquare]
  omega

/-- The constructed square has the required five squares. -/
theorem abcdgSquare_squares (a b c d g : Int) :
    HasABCDGSquares (abcdgSquare a b c d g) a b c d g := by
  simp [HasABCDGSquares, abcdgSquare]

/-- Exact equivalence for the `ABCDG` mask over `Int`. -/
theorem abcdg_iff (a b c d g : Int) :
    (∃ q : Sq3, IsMagic3 q ∧ HasABCDGSquares q a b c d g) ↔
      (Qyellow b c d g = 0 ∧ Qbrown a b c d g = 0) := by
  constructor
  · rintro ⟨q, hm, hs⟩; exact abcdg_necessity hm hs
  · rintro ⟨hy, hb⟩
    exact ⟨_, ⟨_, abcdg_sufficiency hy hb⟩, abcdgSquare_squares a b c d g⟩

/-- Uniqueness: an `ABCDG` magic square is determined by its five squares, and is
`abcdgSquare a b c d g`. -/
theorem abcdg_unique {q : Sq3} {a b c d g : Int} (h : IsMagic3 q)
    (hs : HasABCDGSquares q a b c d g) : q = abcdgSquare a b c d g := by
  have hp := magic_eq_param h
  have ⟨_, hb⟩ := abcdg_necessity h hs
  have h1 := brown_twice_center hb
  obtain ⟨hA, hB, hC, hD, hG⟩ := hs
  cases q with
  | mk A B C D E F G H J =>
    simp only [param, Sq3.mk.injEq] at hp hA hB hC hD hG
    simp only [abcdgSquare, Sq3.mk.injEq]
    omega

end MagicSquaresCert
