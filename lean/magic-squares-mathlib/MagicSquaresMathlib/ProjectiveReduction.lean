module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace MagicSquaresMathlib

@[expose] def Magic {R : Type} [Add R] (x : Fin 9 → R) (s : R) : Prop :=
  x 0 + x 1 + x 2 = s ∧ x 3 + x 4 + x 5 = s ∧ x 6 + x 7 + x 8 = s ∧
  x 0 + x 3 + x 6 = s ∧ x 1 + x 4 + x 7 = s ∧ x 2 + x 5 + x 8 = s ∧
  x 0 + x 4 + x 8 = s ∧ x 2 + x 4 + x 6 = s

@[expose] def Point {R : Type} [CommRing R] (S : Set (Fin 9)) (x : Fin 9 → R) : Prop :=
  (∃ s, Magic x s) ∧ (∃ i, x i ≠ 0) ∧ ∀ i ∈ S, IsSquare (x i)

@[expose] def Equivalent (x y : Fin 9 → ℚ) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ ∀ i, y i = c * x i

@[expose] def Primitive {n : ℕ} (z : Fin n → ℤ) : Prop := Finset.univ.gcd z = 1

theorem reduction {S : Set (Fin 9)} {z : Fin 9 → ℤ} (hz : Point S z)
    (hp : Primitive z) (m : ℕ) (hm : 1 < m) :
    Point S (fun i => Int.castRingHom (ZMod m) (z i)) := by
  obtain ⟨⟨s, hs⟩, _, hsq⟩ := hz
  let f := Int.castRingHom (ZMod m)
  refine ⟨⟨f s, ?_⟩, ?_, ?_⟩
  · rcases hs with ⟨a,b,c,d,e,g,h,j⟩
    exact ⟨by simpa using congrArg f a, by simpa using congrArg f b,
      by simpa using congrArg f c, by simpa using congrArg f d,
      by simpa using congrArg f e, by simpa using congrArg f g,
      by simpa using congrArg f h, by simpa using congrArg f j⟩
  · by_contra! h
    have hd : (m : ℤ) ∣ Finset.univ.gcd z := Finset.dvd_gcd fun i _ =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h i)
    rw [show Finset.univ.gcd z = 1 from hp] at hd
    exact (ne_of_gt hm) (by exact_mod_cast Int.eq_one_of_dvd_one (by omega) hd)
  · intro i hi
    obtain ⟨r, hr⟩ := hsq i hi
    exact ⟨f r, by change f (z i) = _; rw [hr, map_mul]⟩

private def lo (i : Fin 9) : ℤ := ![8,1,6,3,5,7,4,9,2] i

theorem primitive_scaling_counterexample :
    ∃ x : Fin 9 → ℚ, Point {0,8} x ∧
      ¬ ∃ z : Fin 9 → ℤ, Primitive z ∧ Equivalent x (fun i => ↑(z i)) ∧
        ∀ i ∈ ({0,8} : Set (Fin 9)), IsSquare (z i) := by
  let x := fun i => (2 : ℚ) * lo i
  refine ⟨x, ⟨⟨30, ?_⟩, ⟨1, by decide +revert +kernel⟩, ?_⟩, ?_⟩
  · unfold Magic
    decide +revert +kernel
  · intro i hi
    rcases hi with rfl | hi
    · exact ⟨4, by decide +revert +kernel⟩
    · have : i = 8 := hi
      subst i
      exact ⟨2, by decide +revert +kernel⟩
  · rintro ⟨z, hp, ⟨c, _, hc⟩, hs⟩
    change ∀ i, (z i : ℚ) = c * x i at hc
    have scale (i) : z i = z 1 * lo i := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, hc, hc]
      change c * (2 * (lo i : ℚ)) = c * (2 * ((1 : ℤ) : ℚ)) * (lo i : ℚ)
      push_cast
      ring
    have hd : z 1 ∣ Finset.univ.gcd z :=
      Finset.dvd_gcd fun i _ => ⟨lo i, scale i⟩
    rw [show Finset.univ.gcd z = 1 from hp] at hd
    obtain ⟨r, hr⟩ := hs 0 (by simp)
    rw [scale 0, show lo 0 = 8 by decide] at hr
    have hu := Int.eq_one_of_dvd_one (show 0 ≤ z 1 by nlinarith [sq_nonneg r]) hd
    rw [hu] at hr
    have : r ≤ -3 ∨ (-2 ≤ r ∧ r ≤ 2) ∨ 3 ≤ r := by omega
    rcases this with h | h | h
    · nlinarith
    · nlinarith [h.1, h.2]
    · nlinarith

@[expose] def SquareEquivalent (x y : Fin 9 → ℚ) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ ∀ i, y i = c^2 * x i

@[expose] def gcd9 (z : Fin 9 → ℤ) := Finset.univ.gcd z

private theorem clear {n : ℕ} (x : Fin n → ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ a : Fin n → ℤ, ∀ i, (a i : ℚ) = d * x i := by
  let f := fun i => ((x i).den : ℤ)
  let d := ∏ i, f i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Int.ofNat_ne_zero.mpr (x i).den_ne_zero
  have dv (i) : f i ∣ d := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  choose b hb using dv
  refine ⟨d,hd,fun i => b i * (x i).num,fun i => ?_⟩
  rw [hb i]
  simp only [f, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num]
  ring

private theorem divideTuple {n : ℕ} {a : Fin n → ℤ} {b t : ℤ} (hb : b ≠ 0)
    (ht : b * t = Finset.univ.gcd a) :
    ∃ z : Fin n → ℤ, (∀ i, a i = b * z i) ∧ Finset.univ.gcd z ∣ t := by
  have dv (i) : b ∣ a i := dvd_trans (show b ∣ Finset.univ.gcd a from ⟨t, ht.symm⟩)
    (Finset.gcd_dvd (Finset.mem_univ i))
  choose z hz using dv
  refine ⟨z,hz,(mul_dvd_mul_iff_left hb).mp ?_⟩
  rw [ht]
  exact Finset.dvd_gcd fun i hi => by
    rw [hz i]
    exact mul_dvd_mul_left _ (Finset.gcd_dvd hi)

theorem projective_clear {n : ℕ} (x : Fin n → ℚ) (hx : ∃ i, x i ≠ 0) :
    ∃ z : Fin n → ℤ, Primitive z ∧ ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (z i : ℚ) = c * x i := by
  obtain ⟨d,hd,a,ha⟩ := clear x
  obtain ⟨i,hi⟩ := hx
  let g := Finset.univ.gcd a
  have hg : g ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨i,Finset.mem_univ i,by
    intro h
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) hi (by rw [← ha, h, Int.cast_zero])⟩
  obtain ⟨z,hz,hu⟩ := divideTuple (a := a) hg (mul_one g)
  refine ⟨z, ?_, d / (g : ℚ), div_ne_zero (by exact_mod_cast hd) (by exact_mod_cast hg), ?_⟩
  · exact Finset.normalize_gcd.symm.trans (normalize_eq_one.mpr (isUnit_of_dvd_one hu))
  · intro j
    have e := ha j
    rw [hz, Int.cast_mul] at e
    have ng : (g : ℚ) ≠ 0 := by exact_mod_cast hg
    field_simp
    linear_combination e

-- Root primitivity concerns the selected coordinates alone.
theorem primitive_roots {n : ℕ} (r : Fin n → ℚ) (hr : ∃ i, r i ≠ 0) :
    ∃ z : Fin n → ℤ, Primitive z ∧ ∃ c : ℚ, c ≠ 0 ∧
      ∀ i, (z i : ℚ) = c * r i ∧ (z i : ℚ)^2 = c^2 * (r i)^2 := by
  obtain ⟨z,hz,c,hc,h⟩ := projective_clear r hr
  exact ⟨z,hz,c,hc,fun i => ⟨h i, by rw [h, mul_pow]⟩⟩

theorem squarefree_integral_representative {S : Set (Fin 9)} {x : Fin 9 → ℚ}
    (hx : Point S x) :
    ∃ z : Fin 9 → ℤ, SquareEquivalent x (fun i => ↑(z i)) ∧ Point S z ∧
      Squarefree (gcd9 z) ∧ ∀ i, IsSquare (x i) ↔ IsSquare (z i) := by
  obtain ⟨⟨s,hs⟩,⟨i,hi⟩,hsq⟩ := hx
  obtain ⟨d,hd,a,ha⟩ := clear x
  let y := fun j => d * a j
  have hy (j) : (y j : ℚ) = (d : ℚ)^2 * x j := by
    simp only [y, Int.cast_mul, ha]; ring
  have nd : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hg : Finset.univ.gcd y ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨i,Finset.mem_univ i,by
    intro h
    exact mul_ne_zero (pow_ne_zero 2 nd) hi (by rw [← hy, h, Int.cast_zero])⟩
  obtain ⟨b,t,ht,hf⟩ := exists_sq_mul_squarefree (Finset.univ.gcd y)
  have nb : b ≠ 0 := by intro h; simp [← ht,h] at hg
  obtain ⟨z,hz,hu⟩ := divideTuple (pow_ne_zero 2 nb) ht
  let c : ℚ := d / (b : ℚ)
  have nb' : (b : ℚ) ≠ 0 := by exact_mod_cast nb
  have nc : c ≠ 0 := div_ne_zero nd nb'
  have eq (j) : (z j : ℚ) = c^2 * x j := by
    have e := hy j
    rw [hz, Int.cast_mul, Int.cast_pow] at e
    unfold c
    field_simp
    linear_combination e
  have iffSq (j) : IsSquare (x j) ↔ IsSquare (z j) := by
    rw [← Rat.isSquare_intCast_iff, eq]
    have sc : IsSquare (c^2) := ⟨c, sq c⟩
    exact ⟨sc.mul,fun h => by simpa [nc] using h.div sc⟩
  refine ⟨z,⟨c,nc,eq⟩,⟨⟨z 0 + z 1 + z 2,?_⟩,⟨i,?_⟩,fun j hj => (iffSq j).mp (hsq j hj)⟩,
    hf.squarefree_of_dvd hu,iffSq⟩
  · obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := hs
    unfold Magic
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      apply Int.cast_injective (α := ℚ) <;>
      simp only [Int.cast_add, eq, ← mul_add, a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈]
  · intro h
    exact mul_ne_zero (pow_ne_zero 2 nc) hi (by rw [← eq, h, Int.cast_zero])

theorem reduction_squarefree {S : Set (Fin 9)} {z : Fin 9 → ℤ} (hz : Point S z)
    (hf : Squarefree (gcd9 z)) {p : ℕ} (hp : p.Prime) :
    ((∃ i, (z i : ZMod p) ≠ 0) ∨ ((p : ℤ) ∣ gcd9 z ∧ ¬ (p : ℤ)^2 ∣ gcd9 z)) ∧
    ∀ i ∈ S, (p : ℤ) ∣ z i → (p : ℤ)^2 ∣ z i := by
  have pr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  constructor
  · by_cases h : ∃ i, (z i : ZMod p) ≠ 0
    · exact .inl h
    push Not at h
    exact .inr ⟨Finset.dvd_gcd fun i _ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h i),
      fun h2 => pr.not_isUnit (hf _ (by rwa [← sq]))⟩
  · intro i hi h
    obtain ⟨r,hr⟩ := hz.2.2 i hi
    rw [hr, ← sq] at h ⊢
    exact pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow h) _

/-- Zero padding records only the marked roots in the gcd. This normalization
need not keep the unmarked coordinates integral. -/
theorem coprime_marked {S : Set (Fin 9)} {x : Fin 9 → ℚ} (h : Point S x)
    (hn : ∃ i ∈ S, x i ≠ 0) :
    ∃ r : Fin 9 → ℤ, Primitive r ∧ (∀ i ∉ S, r i = 0) ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∀ i ∈ S, (r i : ℚ)^2 = c^2 * x i := by
  classical
  have root (i : Fin 9) : ∃ u : ℚ, (i ∈ S → u^2 = x i) ∧ (i ∉ S → u = 0) := by
    by_cases hi : i ∈ S
    · obtain ⟨u,hu⟩ := h.2.2 i hi
      exact ⟨u,fun _ => by rw [hu,sq],fun e => (e hi).elim⟩
    exact ⟨0,fun e => (hi e).elim,fun _ => rfl⟩
  choose u hu using root
  obtain ⟨i,hi,hx⟩ := hn
  have ne : u i ≠ 0 := by
    intro e
    exact hx (by rw [← (hu i).1 hi,e]; norm_num)
  obtain ⟨r,hr,c,hc,he⟩ := primitive_roots u ⟨i,ne⟩
  refine ⟨r,hr,?_,c,hc,fun j hj => by rw [(he j).2,(hu j).1 hj]⟩
  intro j hj
  exact Int.cast_injective (α := ℚ) (by rw [(he j).1,(hu j).2 hj,mul_zero,Int.cast_zero])

/-- Integral square-free entry normalization with roots of the same scaling.
No common divisor condition on the roots is imposed here. -/
theorem integral_marked_roots {S : Set (Fin 9)} {x : Fin 9 → ℚ} (h : Point S x)
    (u : Fin 9 → ℚ) (hu : ∀ i ∈ S, u i ^ 2 = x i) :
    ∃ z : Fin 9 → ℤ, Point S z ∧ Squarefree (gcd9 z) ∧
      ∃ c : ℚ, c ≠ 0 ∧ (∀ i, (z i : ℚ) = c^2 * x i) ∧
        ∀ i ∈ S, ∃ r : ℤ, (r : ℚ) = c * u i ∧ r^2 = z i := by
  obtain ⟨z,⟨c,hc,he⟩,hz,hf,_⟩ := squarefree_integral_representative h
  refine ⟨z,hz,hf,c,hc,he,?_⟩
  intro i hi
  obtain ⟨r,hr⟩ := hz.2.2 i hi
  have e : (r : ℚ)^2 = (c*u i)^2 := by
    rw [mul_pow,hu i hi,← show (z i : ℚ) = _ from he i,hr,Int.cast_mul,sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h1 | h1
  · exact ⟨r,h1,by rw [sq,hr]⟩
  exact ⟨-r,by rw [Int.cast_neg,h1,neg_neg],by rw [neg_sq,sq,hr]⟩

end MagicSquaresMathlib
