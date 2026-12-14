module
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Factors
public import Mathlib.Tactic.Ring

public section
namespace MagicSquaresMathlib.Hilbert

/-- Generators of rational square classes. Repetitions are allowed. -/
inductive Factor
  | neg
  | two
  | odd (p : ℕ) (hp : Fact p.Prime) (ho : p ≠ 2)

@[expose] def value : Factor → ℤ
  | .neg => -1
  | .two => 2
  | .odd p _ _ => p

@[expose] def place : Factor → ℕ
  | .neg => 0
  | .two => 2
  | .odd p _ _ => p

@[expose] def pulse (p : ℕ) (s : ℤ) (v : ℕ) := if p = v then s else 1

/-- Explicit Hilbert symbol table on generators. Place 0 denotes infinity.
At 2 the entries are the mod-4 and mod-8 characters and the odd-unit sign.
At odd primes the entries are Legendre symbols. -/
@[expose] def pair (v : ℕ) : Factor → Factor → ℤ
  | .neg, .neg => pulse 0 (-1) v * pulse 2 (-1) v
  | .neg, .odd p _hp _ | .odd p _hp _, .neg =>
    pulse 2 (ZMod.χ₄ p) v * pulse p (legendreSym p (-1)) v
  | .two, .odd p _hp _ | .odd p _hp _, .two =>
    pulse 2 (ZMod.χ₈ p) v * pulse p (legendreSym p 2) v
  | .odd p _hp _, .odd q _hq _ =>
    if p = q then pulse 2 (ZMod.χ₄ p) v * pulse p (legendreSym p (-1)) v
    else pulse 2 ((-1)^(p/2*(q/2))) v * pulse p (legendreSym p q) v *
      pulse q (legendreSym q p) v
  | _, _ => 1

@[expose] def symbol (v : ℕ) (a b : List Factor) : ℤ :=
  (a.map fun x => (b.map (pair v x)).prod).prod

@[expose] def covers (s : Finset ℕ) (l : List Factor) := ∀ x ∈ l, place x ∈ s

private theorem pulse_prod {s : Finset ℕ} {p : ℕ} (h : p ∈ s) (a : ℤ) :
    ∏ v ∈ s, pulse p a v = a := by
  simpa only [pulse,ite_eq_left h] using (Finset.prod_ite_eq s p (fun _ => a))

private theorem minus (p : ℕ) [Fact p.Prime] (h : p ≠ 2) :
    ZMod.χ₄ p * legendreSym p (-1) = 1 := by
  rw [← legendreSym.at_neg_one h, ← sq]
  exact legendreSym.sq_one p (by simp)

private theorem two (p : ℕ) [Fact p.Prime] (h : p ≠ 2) :
    ZMod.χ₈ p * legendreSym p 2 = 1 := by
  rw [legendreSym.at_two h, ZMod.χ₈_nat_eq_if_mod_eight]
  have ho := (Fact.out : p.Prime).odd_of_ne_two h
  rw [ite_eq_right (by obtain ⟨k,hk⟩ := ho; omega)]
  split <;> norm_num

theorem pair_product {s : Finset ℕ} (h0 : 0 ∈ s) (h2 : 2 ∈ s)
    (x y : Factor) (hx : place x ∈ s) (hy : place y ∈ s) :
    ∏ v ∈ s, pair v x y = 1 := by
  cases x <;> cases y <;> simp only [place] at hx hy
  all_goals simp only [pair, Finset.prod_mul_distrib, pulse_prod h0, pulse_prod h2,
    pulse_prod hx, pulse_prod hy, Finset.prod_const_one, neg_mul_neg, one_mul]
  all_goals try first | apply minus; assumption | apply two; assumption
  rename_i p hp op q hq oq
  by_cases e : p = q
  · subst q
    simp only [ite_true, Finset.prod_mul_distrib,pulse_prod h2,pulse_prod hx]
    exact minus p op
  · simp only [ite_eq_right e, Finset.prod_mul_distrib,pulse_prod h2,pulse_prod hx,pulse_prod hy]
    rw [mul_assoc, mul_comm (legendreSym p q), legendreSym.quadratic_reciprocity op oq e,
      ← sq, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num

private theorem distribute {s : Finset ℕ} (l : List Factor) (f : ℕ → Factor → ℤ)
    (h : ∀ x ∈ l, ∏ v ∈ s, f v x = 1) :
    ∏ v ∈ s, (l.map (f v)).prod = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.prod_cons,Finset.prod_mul_distrib,h x (by simp),one_mul]
    exact ih fun y hy => h y (by simp [hy])

/-- Hilbert reciprocity in multiplicative notation on arbitrary signed
factorizations. The finite set can include any additional places. -/
theorem product_formula {s : Finset ℕ} (h0 : 0 ∈ s) (h2 : 2 ∈ s)
    (a b : List Factor) (ha : covers s a) (hb : covers s b) :
    ∏ v ∈ s, symbol v a b = 1 := by
  apply distribute a (fun v x => (b.map (pair v x)).prod)
  intro x hx
  exact distribute b (fun v => pair v x) fun y hy =>
    pair_product h0 h2 x y (ha x hx) (hb y hy)

private theorem factorsNat (n : ℕ) : n ≠ 0 → ∃ l : List Factor, (l.map value).prod = (n : ℤ) := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => exact fun _ => ⟨[],by simp⟩
  | prime p hp =>
    intro _
    by_cases h : p = 2
    · exact ⟨[.two],by simp [value,h]⟩
    exact ⟨[.odd p ⟨hp⟩ h],by simp [value]⟩
  | mul a b ha hb =>
    intro h
    obtain ⟨l,hl⟩ := ha (left_ne_zero_of_mul h)
    obtain ⟨r,hr⟩ := hb (right_ne_zero_of_mul h)
    exact ⟨l ++ r,by simp [hl,hr]⟩

theorem factors (z : ℤ) (hz : z ≠ 0) : ∃ l : List Factor, (l.map value).prod = z := by
  obtain ⟨l,hl⟩ := factorsNat z.natAbs (by omega)
  by_cases h : 0 ≤ z
  · exact ⟨l,by omega⟩
  exact ⟨.neg :: l,by simp [value,hl,abs_of_neg (lt_of_not_ge h)]⟩

end MagicSquaresMathlib.Hilbert
