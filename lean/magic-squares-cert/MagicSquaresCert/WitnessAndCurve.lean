/-
The exact `δ = 23` rational curve of `ABCDG` solutions and the exact positive
pairwise-distinct `ABCDG` witness lying outside the published yellow-brown cover.
-/
import MagicSquaresCert.Arith
import MagicSquaresCert.Magic3
import MagicSquaresCert.ConicBundle

namespace MagicSquaresCert

/-! ## 1. The `δ = 23` curve, base `(r,s) = (3,4)` -/

def curveP (k : Int) : Int := k ^ 2 - 2
def curveQ (k : Int) : Int := k ^ 2 - 10 * k + 2
def curveA (k : Int) : Int := -5 * k ^ 2 + 4 * k - 10
def curveB (k : Int) : Int := -k ^ 2 + 40 * k - 14
def curveC (k : Int) : Int := 7 * k ^ 2 - 30 * k - 2
def curveD (k : Int) : Int := 7 * k ^ 2 - 40 * k + 2
def curveG (k : Int) : Int := -k ^ 2 - 30 * k + 14

/-- Base `(3,4)` has `α = 2·4^2 - 3^2 = 23` and `β = 2·3^2 - 4^2 = 2`. -/
theorem curve_base : alpha 3 4 = 23 ∧ beta 3 4 = 2 := by decide

/-- The curve is the forward image of base `(3,4)` and fiber point `(P k, Q k)`. -/
theorem curve_eq_forward (k : Int) :
    curveB k = fb 3 4 (curveP k) (curveQ k) ∧ curveC k = fc 3 4 (curveP k) (curveQ k) ∧
    curveD k = fd 3 4 (curveP k) (curveQ k) ∧ curveG k = fg 3 4 (curveP k) (curveQ k) := by
  simp only [curveB, curveC, curveD, curveG, fb, fc, fd, fg, curveP, curveQ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Residual conic on the curve: `a(k)^2 = 23 P(k)^2 + 2 Q(k)^2` for all `k`. -/
theorem curve_conic (k : Int) : curveA k ^ 2 = 23 * curveP k ^ 2 + 2 * curveQ k ^ 2 := by
  simp only [curveA, curveP, curveQ]; grind

theorem curve_yellow (k : Int) : Qyellow (curveB k) (curveC k) (curveD k) (curveG k) = 0 := by
  simp only [Qyellow, curveB, curveC, curveD, curveG]; grind

theorem curve_brown (k : Int) :
    Qbrown (curveA k) (curveB k) (curveC k) (curveD k) (curveG k) = 0 := by
  simp only [Qbrown, curveA, curveB, curveC, curveG]; grind

/-- Every point of the curve gives an exact integer magic square. -/
theorem curve_magic (k : Int) :
    IsMagic3 (abcdgSquare (curveA k) (curveB k) (curveC k) (curveD k) (curveG k)) :=
  ⟨_, abcdg_sufficiency (curve_yellow k) (curve_brown k)⟩

/-! ## 2. The exact positive outside witness -/

def wa : Int := -24805
def wb : Int := -3007
def wc : Int := 33499
def wd : Int := 33001
def wg : Int := -6493

/-- The witness square (cells listed in row order). -/
def witnessSq : Sq3 :=
  ⟨615288025, 9042049, 1122183001, 1089066001, 582171025,
   75276049, 42159049, 1155300001, 549054025⟩

theorem witness_yellow : Qyellow wb wc wd wg = 0 := by decide
theorem witness_brown : Qbrown wa wb wc wd wg = 0 := by decide

/-- The general construction applied to the witness roots gives `witnessSq`. -/
theorem witness_construction : abcdgSquare wa wb wc wd wg = witnessSq := by decide

theorem witness_magic : IsMagic3With witnessSq 1746513075 := by
  have h := abcdg_sufficiency witness_yellow witness_brown
  rw [witness_construction] at h
  have e : 3 * ((wc ^ 2 + wg ^ 2) / 2) = 1746513075 := by decide
  rwa [e] at h

/-- All nine entries, in row order. -/
def Sq3.entries (q : Sq3) : List Int := [q.A, q.B, q.C, q.D, q.E, q.F, q.G, q.H, q.J]

theorem witness_positive : ∀ x ∈ witnessSq.entries, 0 < x := by decide

/-- All 36 pairs of entries are distinct. -/
theorem witness_pairwise_distinct : witnessSq.entries.Nodup := by decide

/-- The five selected cells are integer squares. -/
theorem witness_squares : HasABCDGSquares witnessSq wa wb wc wd wg := by
  unfold HasABCDGSquares; decide

theorem witness_E_not_square : ¬ ∃ m : Int, m ^ 2 = witnessSq.E :=
  not_square_of_between 24128 _ (by decide) (by decide) (by decide)
theorem witness_F_not_square : ¬ ∃ m : Int, m ^ 2 = witnessSq.F :=
  not_square_of_between 8676 _ (by decide) (by decide) (by decide)
theorem witness_H_not_square : ¬ ∃ m : Int, m ^ 2 = witnessSq.H :=
  not_square_of_between 33989 _ (by decide) (by decide) (by decide)
theorem witness_J_not_square : ¬ ∃ m : Int, m ^ 2 = witnessSq.J :=
  not_square_of_between 23431 _ (by decide) (by decide) (by decide)

/-- Exactly the cells `A, B, C, D, G` are integer squares. -/
theorem witness_exactly_five_squares :
    HasABCDGSquares witnessSq wa wb wc wd wg ∧
    (¬ ∃ m : Int, m ^ 2 = witnessSq.E) ∧ (¬ ∃ m : Int, m ^ 2 = witnessSq.F) ∧
    (¬ ∃ m : Int, m ^ 2 = witnessSq.H) ∧ (¬ ∃ m : Int, m ^ 2 = witnessSq.J) :=
  ⟨witness_squares, witness_E_not_square, witness_F_not_square,
   witness_H_not_square, witness_J_not_square⟩

/-! ## 3. Non-membership in the published cover for all 16 root-sign choices -/

/-- `true ↦ +1`, `false ↦ -1`. -/
def sgn : Bool → Int
  | true => 1
  | false => -1

/-- The first-column invariant of the signed witness takes one of four values. -/
theorem witness_inv1_values (sb sc sd sg : Bool) :
    let v := inv1 (sgn sb * wb) (sgn sc * wc) (sgn sd * wd) (sgn sg * wg)
    v = 162072008 ∨ v = 1902144064 ∨ v = 559008036 ∨ v = 2299080092 := by
  cases sb <;> cases sc <;> cases sd <;> cases sg <;> decide

/-- The first column of the signed witness is nonzero for every sign choice. -/
theorem witness_col1_nonzero (sb sc sd sg : Bool) :
    sgn sb * wb + sgn sd * wd ≠ 0 ∨ sgn sc * wc - sgn sg * wg ≠ 0 := by
  cases sb <;> cases sc <;> cases sd <;> cases sg <;> decide

theorem inv_162072008_not_square : ¬ ∃ m : Int, m ^ 2 = 162072008 :=
  not_square_of_between 12730 _ (by decide) (by decide) (by decide)
theorem inv_559008036_not_square : ¬ ∃ m : Int, m ^ 2 = 559008036 :=
  not_square_of_between 23643 _ (by decide) (by decide) (by decide)
theorem inv_1902144064_not_square : ¬ ∃ m : Int, m ^ 2 = 1902144064 :=
  not_square_of_between 43613 _ (by decide) (by decide) (by decide)
theorem inv_2299080092_not_square : ¬ ∃ m : Int, m ^ 2 = 2299080092 :=
  not_square_of_between 47948 _ (by decide) (by decide) (by decide)

/-- For all 16 sign choices the first column is nonzero and its published-cover
invariant `2(c-g)^2 - (b+d)^2` is not an integer square. -/
theorem witness_sign_invariants (sb sc sd sg : Bool) :
    (sgn sb * wb + sgn sd * wd ≠ 0 ∨ sgn sc * wc - sgn sg * wg ≠ 0) ∧
    ¬ ∃ m : Int, m ^ 2 = inv1 (sgn sb * wb) (sgn sc * wc) (sgn sd * wd) (sgn sg * wg) := by
  refine ⟨witness_col1_nonzero sb sc sd sg, ?_⟩
  rcases witness_inv1_values sb sc sd sg with h | h | h | h <;> rw [h]
  · exact inv_162072008_not_square
  · exact inv_1902144064_not_square
  · exact inv_559008036_not_square
  · exact inv_2299080092_not_square

/-- The four invariants are not even rational squares (residue certificates
mod 3, 11, 7, 3 plus descent). -/
theorem witness_inv1_not_rat_square (sb sc sd sg : Bool) (l m : Int)
    (h : l * l * inv1 (sgn sb * wb) (sgn sc * wc) (sgn sd * wd) (sgn sg * wg) = m * m) :
    l = 0 := by
  rcases witness_inv1_values sb sc sd sg with hv | hv | hv | hv <;> rw [hv] at h
  · exact no_scaled_square (q := 3) (by decide) (by decide) l m h
  · exact no_scaled_square (q := 11) (by decide) (by decide) l m h
  · exact no_scaled_square (q := 7) (by decide) (by decide) l m h
  · exact no_scaled_square (q := 3) (by decide) (by decide) l m h

/-- Exact specialization of the `δ = 23` curve at `k = 100` equals twice the witness. -/
theorem witness_from_curve_k100 :
    curveA 100 = 2 * wa ∧ curveB 100 = 2 * wb ∧ curveC 100 = 2 * wc ∧
    curveD 100 = 2 * wd ∧ curveG 100 = 2 * wg := by
  decide

/-- Primality helper on small naturals via bounded trial division. -/
def isPrimeBounded (p bound : Nat) : Bool :=
  decide (2 ≤ p) && decide (p < (bound + 1) * (bound + 1)) &&
    (List.range (bound - 1)).all fun idx =>
      let d := idx + 2
      decide (p ≤ d) || decide (p % d ≠ 0)

theorem isPrimeBounded_sound {p bound : Nat} (h : isPrimeBounded p bound = true) :
    2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ p → p % d ≠ 0 := by
  unfold isPrimeBounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  refine ⟨h.1.1, fun d hd hdd => ?_⟩
  have hlt : d < bound + 1 := Nat.lt_of_not_ge fun hge => by
    have : (bound + 1) * (bound + 1) ≤ d * d := Nat.mul_le_mul hge hge
    omega
  have hmem : d - 2 < bound - 1 := by omega
  have hall := h.2 (d - 2) hmem
  have hd_eq : d - 2 + 2 = d := by omega
  rw [hd_eq] at hall
  rcases hall with hle | hne
  · have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
    omega
  · exact hne

/-- The four witness invariant values all occur among the 16 sign lifts and have
the exact square-free decompositions `2`, `23`, `47·330383`, `73·407137` with
certified prime factors. -/
theorem witness_inv1_squarefree_parts :
    (162072008 = 2 * 9002 ^ 2 ∧
     2299080092 = 23 * 9998 ^ 2 ∧
     559008036 = (47 * 330383) * 6 ^ 2 ∧
     1902144064 = (73 * 407137) * 8 ^ 2) ∧
    (∀ p ∈ [2, 23, 47, 73, 330383, 407137],
      2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ p → p % d ≠ 0) ∧
    (∀ v ∈ [162072008, 1902144064, 559008036, 2299080092],
      ∃ sb sc sd sg : Bool, inv1 (sgn sb * wb) (sgn sc * wc) (sgn sd * wd) (sgn sg * wg) = v) := by
  refine ⟨by decide, ?_, by decide⟩
  have hpb : ∀ p ∈ [2, 23, 47, 73, 330383, 407137], isPrimeBounded p 638 = true := by
    decide +kernel
  intro p hp
  exact isPrimeBounded_sound (hpb p hp)

/-- Projective non-membership: no point of the published cover
(`2s^2 - r^2 = u^2`), for any integer (hence any cleared rational) data and any
nonzero rescaling, equals the witness `(b,c,d,g)` under any of the 16 root-sign
choices. -/
theorem witness_not_in_published_cover :
    ¬ ∃ (sb sc sd sg : Bool) (r s u P Q μ l : Int), l ≠ 0 ∧ 2 * s ^ 2 - r ^ 2 = u ^ 2 ∧
      μ * fb r s P Q = l * (sgn sb * wb) ∧ μ * fc r s P Q = l * (sgn sc * wc) ∧
      μ * fd r s P Q = l * (sgn sd * wd) ∧ μ * fg r s P Q = l * (sgn sg * wg) := by
  rintro ⟨sb, sc, sd, sg, r, s, u, P, Q, μ, l, hl, hu, e1, e2, e3, e4⟩
  exact hl (witness_inv1_not_rat_square sb sc sd sg l _ (cover_inv1_scaled hu e1 e2 e3 e4))

end MagicSquaresCert
