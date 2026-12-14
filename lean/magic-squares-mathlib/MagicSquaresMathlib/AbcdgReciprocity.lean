module
public import MagicSquaresMathlib.Hilbert
public import MagicSquaresMathlib.OrbitTools
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

public section
namespace MagicSquaresMathlib.Abcdg
open Hilbert

@[expose] def equations {R : Type} [CommRing R] (a b c d g : R) :=
  b^2 + c^2 = d^2 + g^2 ∧ 2*a^2 + 2*b^2 = c^2 + 3*g^2

@[expose] def alpha {R : Type} [CommRing R] (r s : R) := 2*s^2-r^2
@[expose] def conic {R : Type} [CommRing R] (r s a P Q : R) :=
  a^2 = alpha r s * P^2 + alpha s r * Q^2

theorem fiber (r s a P Q : ℚ) :
    equations a (r*P-s*Q) (s*P+r*Q) (r*P+s*Q) (r*Q-s*P) ↔ conic r s a P Q := by
  unfold equations conic alpha
  constructor
  · intro h; linear_combination h.2 / 2
  · intro h; exact ⟨by ring, by linear_combination 2*h⟩

theorem grid_of_equations {a b c d g : ℚ} (h : equations a b c d g) :
    ∃ x : Fin 9 → ℚ, Magic x (a^2+b^2+c^2) ∧ x 0 = a^2 ∧ x 1 = b^2 ∧
      x 2 = c^2 ∧ x 3 = d^2 ∧ x 6 = g^2 := by
  let e := (c^2+g^2)/2
  refine ⟨grid e (a^2-e) (c^2-e),?_,?_,?_,?_,?_,?_⟩
  · rw [show a^2+b^2+c^2 = 3*e by unfold e; linarith [h.2]]
    exact grid_magic _ _ _
  all_goals norm_num [grid,e]
  all_goals linarith [h.1,h.2]

@[expose] def witness : Fin 9 → ℚ :=
  ![615288025,9042049,1122183001,1089066001,582171025,
    75276049,42159049,1155300001,549054025]

theorem witness23 :
    alpha (3 : ℚ) 4 = 23 ∧ conic 3 4 (-24805 : ℚ) 4999 4501 ∧
    equations (-24805 : ℚ) (-3007) 33499 33001 (-6493) ∧
    Point {0,1,2,3,6} witness ∧ PositiveDistinct witness := by
  refine ⟨?_,?_,?_,⟨⟨1746513075,?_⟩,⟨0,?_⟩,?_⟩,?_⟩
  · decide +kernel
  · unfold conic; decide +kernel
  · unfold equations; decide +kernel
  · unfold Magic; decide +kernel
  · decide +kernel
  · intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨24805, by decide +kernel⟩
    · exact ⟨3007, by decide +kernel⟩
    · exact ⟨33499, by decide +kernel⟩
    · exact ⟨33001, by decide +kernel⟩
    · exact ⟨6493, by decide +kernel⟩
  · unfold PositiveDistinct; decide +kernel

/-- An inert prime occurs with even valuation in a binary norm. -/
theorem norm_even {p : ℕ} [Fact p.Prime] {D : ℤ} (h : legendreSym p D = -1)
    (x y : ℤ) : Even (padicValInt p (x^2-D*y^2)) := by
  by_cases hn : x^2-D*y^2 = 0
  · simp [hn]
  by_cases hd : (p : ℤ) ∣ x^2-D*y^2
  · obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := legendreSym.prime_dvd_of_eq_neg_one h hd
    have e : x^2-D*y^2 = ((u^2-D*v^2)*p)*p := by rw [hu,hv]; ring
    rw [e] at hn ⊢
    have ne := left_ne_zero_of_mul hn
    rw [padicValInt_mul_eq_succ _ ne, padicValInt_mul_eq_succ _ (left_ne_zero_of_mul ne)]
    obtain ⟨k,hk⟩ := norm_even h u v
    exact ⟨k+1,by omega⟩
  · simp [padicValInt.eq_zero_of_not_dvd hd]
termination_by padicValInt p (x^2-D*y^2)
decreasing_by
  rw [e,padicValInt_mul_eq_succ _ ne,padicValInt_mul_eq_succ _ (left_ne_zero_of_mul ne)]
  omega

theorem yellow_even {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {a b c d g : ℤ} (h : equations a b c d g) :
    Even (padicValInt p (b^2+c^2)) ∧ Even (padicValInt p (d^2+g^2)) := by
  have l : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four hp]
  rw [← h.1]
  exact ⟨by simpa using norm_even l b c, by simpa using norm_even l b c⟩

theorem base_even {p : ℕ} [Fact p.Prime] (hp : p % 8 = 3 ∨ p % 8 = 5)
    (r s : ℤ) : Even (padicValInt p (alpha r s)) := by
  have l : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega),ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have e : alpha r s = -(r^2-2*s^2) := by unfold alpha; ring
  rw [e]
  simpa only [padicValInt,Int.natAbs_neg] using norm_even l r s

/-- At a zero of alpha, beta = 3s². Thus a surviving Q forces (3/p)=1. -/
theorem odd_obstruction {p : ℕ} [Fact p.Prime] (hp : (3 : ZMod p) ≠ 0)
    {r s a P Q : ZMod p} (h : conic r s a P Q) (ha : alpha r s = 0)
    (hs : s ≠ 0) (hq : Q ≠ 0) : legendreSym p 3 = 1 := by
  apply legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero (by simpa using hp)
    (x := a) (mul_ne_zero hs hq)
  rw [h,ha]
  unfold alpha at *
  push_cast
  linear_combination -2 * Q^2 * ha

/-- Neither coefficient vanishes at 3 for a primitive base. -/
theorem three_units : ∀ r s : ZMod 3, (r ≠ 0 ∨ s ≠ 0) →
    alpha r s ≠ 0 ∧ alpha s r ≠ 0 := by decide +kernel

set_option maxHeartbeats 1500000 in
/-- The dyadic obstruction for r = 2 mod 4, s odd. -/
theorem two_obstruction : ∀ a P Q : ZMod 8,
    a^2 = 6*P^2 + 7*Q^2 → 4*a = 0 ∧ 4*P = 0 ∧ 4*Q = 0 := by decide +kernel

theorem real_place (r s : ℚ) (h : r ≠ 0 ∨ s ≠ 0) :
    0 < alpha r s ∨ 0 < alpha s r := by
  unfold alpha
  rcases h with hr | hs
  · by_contra! h; nlinarith [sq_pos_of_ne_zero hr,sq_nonneg s]
  · by_contra! h; nlinarith [sq_pos_of_ne_zero hs,sq_nonneg r]

private theorem class_factors (x : ℚ) (hx : x ≠ 0) :
    ∃ l : List Factor, ((l.map value).prod : ℚ) = x * (x.den : ℚ)^2 := by
  have hn : x.num ≠ 0 := by
    intro e
    exact mul_ne_zero hx (Nat.cast_ne_zero.mpr x.den_ne_zero) (by rw [Rat.mul_den_eq_num,e]; simp)
  obtain ⟨l,hl⟩ := factors (x.num * x.den) (mul_ne_zero hn (Int.ofNat_ne_zero.mpr x.den_ne_zero))
  refine ⟨l,?_⟩
  rw [hl,Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num]; ring

/-- The Hilbert signs of the rational fiber coefficients multiply to one.
Clear each coefficient by its own squared denominator. -/
theorem reciprocity (r s : ℚ) (ha : alpha r s ≠ 0) (hb : alpha s r ≠ 0) :
    ∃ a b : List Factor,
      ((a.map value).prod : ℚ) = alpha r s * ((alpha r s).den : ℚ)^2 ∧
      ((b.map value).prod : ℚ) = alpha s r * ((alpha s r).den : ℚ)^2 ∧
      ∀ S : Finset ℕ, 0 ∈ S → 2 ∈ S → 3 ∈ S → covers S a → covers S b →
        ∏ v ∈ S, symbol v a b = 1 := by
  obtain ⟨a,ea⟩ := class_factors _ ha
  obtain ⟨b,eb⟩ := class_factors _ hb
  exact ⟨a,b,ea,eb,fun _ h0 h2 _ => product_formula h0 h2 a b⟩

theorem dyadic_fiber {r s a P Q : ZMod 8} (hr : r^2 = 4) (hs : s^2 = 1)
    (h : conic r s a P Q) : 4*a = 0 ∧ 4*P = 0 ∧ 4*Q = 0 := by
  apply two_obstruction
  rw [h,show alpha r s = 6 by unfold alpha; rw [hr,hs]; decide,
    show alpha s r = 7 by unfold alpha; rw [hr,hs]; decide]

private theorem avoid_three {l : List Factor} (h : ¬ (3 : ℤ) ∣ (l.map value).prod)
    (x : Factor) (hx : x ∈ l) : place x ≠ 3 := by
  intro e
  apply h
  have he : value x = 3 := by cases x <;> simp_all [place,value]
  exact List.dvd_prod (List.mem_map.mpr ⟨x,hx,he⟩)

private theorem pair_three (x y : Factor) (hx : place x ≠ 3) (hy : place y ≠ 3) :
    pair 3 x y = 1 := by
  cases x <;> cases y <;> simp only [place] at hx hy
  all_goals simp [pair,pulse,hx,hy]

theorem symbol_three {r s : ℤ} (h : (r : ZMod 3) ≠ 0 ∨ (s : ZMod 3) ≠ 0)
    {a b : List Factor} (ha : (a.map value).prod = alpha r s)
    (hb : (b.map value).prod = alpha s r) : symbol 3 a b = 1 := by
  obtain ⟨u,v⟩ := three_units _ _ h
  have na : ¬ (3 : ℤ) ∣ (a.map value).prod := by
    rw [ha]
    simpa [alpha] using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (alpha r s) 3).mpr
      (show (alpha r s : ℤ) ≠ (0 : ZMod 3) by simpa [alpha] using u)
  have nb : ¬ (3 : ℤ) ∣ (b.map value).prod := by
    rw [hb]
    simpa [alpha] using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (alpha s r) 3).mpr
      (show (alpha s r : ℤ) ≠ (0 : ZMod 3) by simpa [alpha] using v)
  apply List.prod_eq_one
  intro m hm
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  apply List.prod_eq_one
  intro n hn
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hn
  exact pair_three x y (avoid_three na x hx) (avoid_three nb y hy)

end MagicSquaresMathlib.Abcdg
