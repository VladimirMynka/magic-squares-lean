/-
Elementary integer arithmetic used by the certificate (pure core Lean 4).

* `not_square_of_between` : strict consecutive-square bracketing.
* `ResidueCheck` / `no_scaled_square` : a finite residue certificate modulo `q`
  plus infinite descent on `|l|` shows that `l*l*n = m*m` forces `l = 0`,
  i.e. `n` is not the square of a rational number.
* `sqrt_two_irrational` : `2*s^2 = r^2 → r = 0 ∧ s = 0` over `Int`.
-/
namespace MagicSquaresCert

/-- Strict consecutive-square bracketing: if `k*k < n < (k+1)*(k+1)` with `0 ≤ k`,
then `n` is not the square of any integer. -/
theorem not_square_of_between (k n : Int) (hk : 0 ≤ k)
    (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) : ¬ ∃ m : Int, m ^ 2 = n := by
  rintro ⟨m, hm⟩
  have hmm : (m.natAbs : Int) * m.natAbs = n := by
    rw [Int.natAbs_mul_self' m, ← hm]; grind
  have ht : (0 : Int) ≤ m.natAbs := Int.natCast_nonneg _
  generalize (m.natAbs : Int) = t at hmm ht
  rcases Int.lt_or_le k t with h | h
  · have : (k + 1) * (k + 1) ≤ t * t :=
      Int.mul_le_mul (by omega) (by omega) (by omega) ht
    omega
  · have : t * t ≤ k * k := Int.mul_le_mul h h ht hk
    omega

/-- Finite residue certificate: modulo `q`, `i^2 * n ≡ j^2` forces `i ≡ 0`.
For `q` prime with `q ∤ n` this says exactly that `n` is a quadratic non-residue
modulo `q`.  It is a decidable statement about `q^2` residue pairs. -/
def ResidueCheck (q n : Int) : Prop :=
  ∀ i, i < q.toNat → ∀ j, j < q.toNat → q ∣ ((i : Int) * i * n - (j : Int) * j) → i = 0

instance (q n : Int) : Decidable (ResidueCheck q n) := by
  unfold ResidueCheck; infer_instance

/-- The residue certificate transfers from residues to all integers. -/
theorem dvd_of_residueCheck {q n : Int} (hq : 0 < q) (hc : ResidueCheck q n)
    (x y : Int) (h : q ∣ x * x * n - y * y) : q ∣ x := by
  have hx0 : 0 ≤ x % q := Int.emod_nonneg x (by omega)
  have hy0 : 0 ≤ y % q := Int.emod_nonneg y (by omega)
  have hxl : x % q < q := Int.emod_lt_of_pos x hq
  have hyl : y % q < q := Int.emod_lt_of_pos y hq
  have hxd : x = q * (x / q) + x % q := (Int.mul_ediv_add_emod x q).symm
  have hyd : y = q * (y / q) + y % q := (Int.mul_ediv_add_emod y q).symm
  have hi : (((x % q).toNat : Nat) : Int) = x % q := Int.toNat_of_nonneg hx0
  have hj : (((y % q).toNat : Nat) : Int) = y % q := Int.toNat_of_nonneg hy0
  have key : q ∣ (((x % q).toNat : Nat) : Int) * ((x % q).toNat : Nat) * n
      - (((y % q).toNat : Nat) : Int) * ((y % q).toNat : Nat) := by
    rw [hi, hj]
    have e : (x % q) * (x % q) * n - (y % q) * (y % q)
        = (x * x * n - y * y) - q * ((x / q) * (q * (x / q) + 2 * (x % q)) * n
            - (y / q) * (q * (y / q) + 2 * (y % q))) := by
      conv => rhs; rw [hxd, hyd]
      grind
    rw [e]
    exact Int.dvd_sub h (Int.dvd_mul_right _ _)
  have := hc (x % q).toNat (by omega) (y % q).toNat (by omega) key
  have hr : x % q = 0 := by omega
  exact Int.dvd_of_emod_eq_zero hr

/-- Infinite descent: under a residue certificate, `l*l*n = m*m` forces `l = 0`
(so `n` is not a square in `ℚ`). -/
theorem no_scaled_square {q n : Int} (hq : 1 < q) (hc : ResidueCheck q n) :
    ∀ l m : Int, l * l * n = m * m → l = 0 := by
  have main : ∀ N : Nat, ∀ l m : Int, l.natAbs ≤ N → l * l * n = m * m → l = 0 := by
    intro N
    induction N with
    | zero => intro l m hl _; omega
    | succ N ih =>
      intro l m hl h
      have hql : q ∣ l := dvd_of_residueCheck (by omega) hc l m (by rw [h, Int.sub_self]; exact Int.dvd_zero q)
      obtain ⟨l1, rfl⟩ := hql
      have hqm : q ∣ m := by
        apply dvd_of_residueCheck (by omega) hc m 0
        have : m * m * n - 0 * 0 = q * (q * (l1 * l1 * n * n)) := by rw [← h]; grind
        rw [this]; exact Int.dvd_mul_right _ _
      obtain ⟨m1, rfl⟩ := hqm
      have h' : (q * q) * (l1 * l1 * n - m1 * m1) = 0 := by grind
      have hqq : q * q ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
      have h1 : l1 * l1 * n = m1 * m1 := by
        have := (Int.mul_eq_zero.mp h').resolve_left hqq; omega
      by_cases hl1 : l1 = 0
      · subst hl1; simp
      · exfalso
        have hlt : l1.natAbs < (q * l1).natAbs := by
          rw [Int.natAbs_mul]
          have : 1 < q.natAbs := by omega
          have : 0 < l1.natAbs := by omega
          have := Nat.mul_le_mul_right l1.natAbs (show 2 ≤ q.natAbs by omega)
          omega
        exact hl1 (ih l1 m1 (by omega) h1)
  intro l m h
  exact main l.natAbs l m (Nat.le_refl _) h

/-- `ResidueCheck 3 2`: `2` is a non-residue modulo `3`. -/
theorem residueCheck_3_2 : ResidueCheck 3 2 := by decide

/-- Irrationality of `√2` over `Int`, by residue certificate mod 3 and descent. -/
theorem sqrt_two_irrational (r s : Int) (h : 2 * s ^ 2 = r ^ 2) : r = 0 ∧ s = 0 := by
  have hs : s = 0 := no_scaled_square (by decide) residueCheck_3_2 s r (by grind)
  subst hs
  refine ⟨?_, rfl⟩
  have : r * r = 0 := by grind
  rcases Int.mul_eq_zero.mp this with h | h <;> exact h

/-- `3` is not a rational square. -/
theorem three_not_rat_square (l m : Int) (h : l * l * 3 = m * m) : l = 0 :=
  no_scaled_square (q := 5) (by decide) (by decide) l m h

/-- `6` is not a rational square. -/
theorem six_not_rat_square (l m : Int) (h : l * l * 6 = m * m) : l = 0 :=
  no_scaled_square (q := 7) (by decide) (by decide) l m h

/-- `2` is not a rational square. -/
theorem two_not_rat_square (l m : Int) (h : l * l * 2 = m * m) : l = 0 :=
  no_scaled_square (q := 3) (by decide) residueCheck_3_2 l m h

end MagicSquaresCert
