namespace SixOfNineCert.F9

/-- A point of a short Weierstrass curve: the point at infinity or an affine point. -/
inductive Pt where
  | zero : Pt
  | affine (x y : Rat) : Pt
  deriving DecidableEq, Repr

/-- `P` lies on `y² = x³ + A·x + B`. -/
def OnCurve (A B : Rat) : Pt → Prop
  | .zero => True
  | .affine x y => y * y = x * x * x + A * x + B

instance (A B : Rat) (P : Pt) : Decidable (OnCurve A B P) := by
  cases P <;> unfold OnCurve <;> infer_instance

def neg : Pt → Pt
  | .zero => .zero
  | .affine x y => .affine x (-y)

/-- Chord-and-tangent addition on `y² = x³ + A·x + B`. -/
def add (A : Rat) : Pt → Pt → Pt
  | .zero, P => P
  | P, .zero => P
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ = x₂ then
      if y₁ + y₂ = 0 then .zero
      else
        let l := (3 * x₁ * x₁ + A) / (2 * y₁)
        let x₃ := l * l - x₁ - x₂
        .affine x₃ (l * (x₁ - x₃) - y₁)
    else
      let l := (y₂ - y₁) / (x₂ - x₁)
      let x₃ := l * l - x₁ - x₂
      .affine x₃ (l * (x₁ - x₃) - y₁)

/-- `n • P` for `n : Nat`. -/
def nsmul (A : Rat) : Nat → Pt → Pt
  | 0, _ => .zero
  | n + 1, P => add A (nsmul A n P) P

/-- `n • P` for `n : Int`. -/
def zsmul (A : Rat) (n : Int) (P : Pt) : Pt :=
  if 0 ≤ n then nsmul A n.toNat P else neg (nsmul A n.natAbs P)

/-! ### The source curve and point -/

/-- `E_F9 : s² = x³ - 2x` has `A = -2`, `B = 0`. -/
def aF9 : Rat := -2
def bF9 : Rat := 0
def G : Pt := .affine 2 2

/-! ### The `F4+` fibre and its three sections -/

def aF4 (ρ : Rat) : Rat := -3 * ρ^4
def bF4 (ρ : Rat) : Rat := ρ^4 * (ρ^4 + 1)
def secP (ρ : Rat) : Pt := .affine (ρ^2) (ρ^2 * (ρ^2 - 1))
def secQ (ρ : Rat) : Pt := .affine (ρ^4) (ρ^2 * (ρ^4 - 1))
def secR (x : Rat) : Pt := .affine (-1 / (x^2 - 2)) (-(x^2 - 1) / (x^2 * (x^2 - 2)^2))

/-- The point `a·P + b·Q + c·R` on the fibre `E_ρ`. -/
def lin (ρ : Rat) (a b c : Int) (P Q R : Pt) : Pt :=
  add (aF4 ρ) (add (aF4 ρ) (zsmul (aF4 ρ) a P) (zsmul (aF4 ρ) b Q)) (zsmul (aF4 ρ) c R)

/-- The specialisation at the affine point `(x, s)` of `E_F9` is *degenerate*: some
nontrivial integer relation `aP + bQ + cR = 0` holds on the fibre `ρ = 1/s`. -/
def DegenerateAt (x s : Rat) : Prop :=
  ∃ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    lin (1 / s) a b c (secP (1 / s)) (secQ (1 / s)) (secR x) = .zero

def F9DegenerateMultiplesConjecture : Prop :=
  ∀ n : Int, n ≠ 0 → n ≠ 1 → n ≠ -1 →
    ∀ x s : Rat, zsmul aF9 n G = .affine x s → ¬ DegenerateAt x s


/-- `G = (2, 2)` lies on `E_F9`: `2² = 2³ - 2·2`. -/
theorem G_on_curve : OnCurve aF9 bF9 G := by
  unfold OnCurve G aF9 bF9; decide +kernel
/-- `1·G = G`, so the `n = 1` fibre has `ρ = 1/2`. -/
theorem one_G : zsmul aF9 1 G = .affine 2 2 := by decide +kernel

/-- The three sections lie on the `ρ = 1/2` fibre and have the recorded coordinates
`P = (1/4, -3/16)`, `Q = (1/16, -15/64)`, `R = (-1/2, -3/16)`. -/
theorem sections_at_half :
    secP (1/2) = .affine (1/4) (-3/16) ∧ secQ (1/2) = .affine (1/16) (-15/64) ∧
    secR 2 = .affine (-1/2) (-3/16) ∧
    OnCurve (aF4 (1/2)) (bF4 (1/2)) (secP (1/2)) ∧
    OnCurve (aF4 (1/2)) (bF4 (1/2)) (secQ (1/2)) ∧
    OnCurve (aF4 (1/2)) (bF4 (1/2)) (secR 2) := by
  decide +kernel

/-- The `n = 1` collapse, first relation: `5P + 2Q = 0` on `E_{1/2}`. -/
theorem collapse_5P_2Q : lin (1/2) 5 2 0 (secP (1/2)) (secQ (1/2)) (secR 2) = .zero := by
  decide +kernel

/-- The `n = 1` collapse, second relation: `R = -2P`, i.e. `2P + R = 0` on `E_{1/2}`. -/
theorem collapse_2P_R : lin (1/2) 2 0 1 (secP (1/2)) (secQ (1/2)) (secR 2) = .zero := by
  decide +kernel

/-- Non-vacuity of the excluded case: the specialisation at `G` (`n = 1`) is degenerate.
So the conjecture's exclusion `n ≠ ±1` is necessary, and `DegenerateAt` is satisfiable. -/
theorem degenerate_at_G : DegenerateAt 2 2 :=
  ⟨5, 2, 0, Or.inl (by decide), collapse_5P_2Q⟩

/-- Same for `n = -1`: `-G = (2, -2)` gives `ρ = -1/2`, the same fibre and sections. -/
theorem neg_one_G : zsmul aF9 (-1) G = .affine 2 (-2) := by decide +kernel

theorem degenerate_at_neg_G : DegenerateAt 2 (-2) :=
  ⟨5, 2, 0, Or.inl (by decide), by decide +kernel⟩

/-! ### Generic identities (symbolic in `ρ`) -/

/-- `P(ρ)` lies on `E_ρ` for every `ρ` (polynomial identity in `ρ`). -/
theorem secP_on_fibre (ρ : Rat) : OnCurve (aF4 ρ) (bF4 ρ) (secP ρ) := by
  unfold OnCurve secP aF4 bF4; grind

/-- `Q(ρ)` lies on `E_ρ` for every `ρ`. -/
theorem secQ_on_fibre (ρ : Rat) : OnCurve (aF4 ρ) (bF4 ρ) (secQ ρ) := by
  unfold OnCurve secQ aF4 bF4; grind

/-- `R(x)` lies on `E_{1/s}` for every affine point `(x, s)` of `E_F9` with `x ≠ 0` and
`x² ≠ 2` (symbolic: this is the embedding identity of `f9-into-f4-plus`). The
hypotheses hold at every `n·G`, `n ≠ 0`, because `x = 0` is the 2-torsion point `(0,0)` and
`x² = 2` has no rational solution. -/
theorem secR_on_fibre (x s : Rat) (hs : s * s = x^3 - 2*x) (hx : x ≠ 0) (hx2 : x^2 - 2 ≠ 0) :
    OnCurve (aF4 (1/s)) (bF4 (1/s)) (secR x) := by
  unfold OnCurve secR aF4 bF4
  have hs0 : s ≠ 0 := by
    intro h; subst h
    apply hx2; grind
  grind

end SixOfNineCert.F9

/-! Exact parts of the P3 argument. The local estimates, height theory, and the
interpretation of the character tests are proved in the accompanying paper. -/
namespace SixOfNineCert.F9.P3

def scale (s : Rat) : Pt → Pt
  | .zero => .zero
  | .affine x y => .affine (s^2*x) (s^3*y)

def B (s : Rat) := s^2 + 1/s^2
def P (s : Rat) := Pt.affine 1 (1/s - s)
def F (s : Rat) := Pt.affine (-1) (1/s + s)
def Q (s : Rat) := Pt.affine (1/s^2) (1/s^3 - s)
def R (x s : Rat) := Pt.affine (-x) ((1-x^2)/s)

theorem inverse_scale (s : Rat) (hs : s ≠ 0) (T : Pt) :
    scale (1/s) (scale s T) = T := by
  cases T <;> simp [scale] <;> grind

theorem on_scaled (s : Rat) (hs : s ≠ 0) (T : Pt) :
    OnCurve (aF4 (1/s)) (bF4 (1/s)) T ↔ OnCurve (-3) (B s) (scale s T) := by
  cases T <;> simp [OnCurve, scale, B, aF4, bF4] <;> grind

theorem scaled_sections (x s : Rat) (hs : s ≠ 0) (he : s^2 = x^3 - 2*x) :
    scale s (secP (1/s)) = P s ∧ scale s (secQ (1/s)) = Q s ∧
    scale s (secR x) = R x s := by
  have hx : x ≠ 0 := by grind
  have ht : x^2 - 2 ≠ 0 := by grind
  simp [scale, secP, secQ, secR, P, Q, R]
  grind

theorem discriminant (s : Rat) (hs : s ≠ 0) :
    -16 * (4 * (-3)^3 + 27 * (B s)^2) = -432 * (s^2 - 1/s^2)^2 := by
  unfold B
  grind

theorem add_scale (s : Rat) (hs : s ≠ 0) (T U : Pt) :
    scale s (add (aF4 (1/s)) T U) = add (-3) (scale s T) (scale s U) := by
  cases T with
  | zero => rfl
  | affine x y =>
    cases U with
    | zero => rfl
    | affine z w =>
      have h₁ : s^2*x = s^2*z ↔ x = z := by grind
      have h₂ : s^3*y + s^3*w = 0 ↔ y+w = 0 := by grind
      have hd : (3*(s^2*x)*(s^2*x) + -3)/(2*(s^3*y)) =
          s*((3*x*x + aF4 (1/s))/(2*y)) := by
        unfold aF4
        by_cases hy : y = 0
        · subst y; simp [Rat.div_def]
        · have : 2*(s^3*y) ≠ 0 := by grind
          have : 2*y ≠ 0 := by grind
          grind
      have hc : x ≠ z → (s^3*w - s^3*y)/(s^2*z - s^2*x) = s*((w-y)/(z-x)) := by
        intro h
        have : z-x ≠ 0 := by grind
        have : s^2*z-s^2*x ≠ 0 := by grind
        grind
      by_cases h : x = z
      · by_cases hw : y+w = 0
        · simp only [scale, add, h₁, h₂, ite_eq_left h, ite_eq_left hw]
        · simp only [scale, add, h₁, h₂, ite_eq_left h, ite_eq_right hw, hd, Pt.affine.injEq]
          grind
      · simp only [scale, add, h₁, ite_eq_right h, hc h, Pt.affine.injEq]
        grind

theorem zsmul_scale (s : Rat) (hs : s ≠ 0) (n : Int) (T : Pt) :
    scale s (zsmul (aF4 (1/s)) n T) = zsmul (-3) n (scale s T) := by
  have hn (k : Nat) : scale s (nsmul (aF4 (1/s)) k T) = nsmul (-3) k (scale s T) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [nsmul, nsmul, add_scale s hs, ih]
  have hneg (U : Pt) : scale s (neg U) = neg (scale s U) := by
    cases U <;> simp [neg, scale] <;> grind
  unfold zsmul
  split
  · apply hn
  · rw [hneg, hn]

theorem relation_iff (x s : Rat) (hs : s ≠ 0) (he : s^2 = x^3 - 2*x)
    (a b c : Int) :
    lin (1/s) a b c (secP (1/s)) (secQ (1/s)) (secR x) = .zero ↔
      add (-3) (add (-3) (zsmul (-3) a (P s)) (zsmul (-3) b (Q s)))
        (zsmul (-3) c (R x s)) = .zero := by
  have hz (T : Pt) : scale s T = .zero ↔ T = .zero := by cases T <;> simp [scale]
  obtain ⟨hp,hq,hr⟩ := scaled_sections x s hs he
  rw [← hz, lin, add_scale s hs, add_scale s hs, zsmul_scale s hs,
      zsmul_scale s hs, zsmul_scale s hs, hp, hq, hr]

theorem pq (s : Rat) (hs : s ≠ 0) (hf : s^2 ≠ 1) :
    add (-3) (P s) (Q s) = F s := by
  have h : (1 : Rat) ≠ 1/s^2 := by grind
  have h' : 1/s^2 - 1 ≠ 0 := by grind
  have hl : (1/s^3 - s - (1/s - s))/(1/s^2 - 1) = 1/s := by grind
  simp only [P, Q, F, add, ite_eq_right h, hl, Pt.affine.injEq]
  grind

def abscissa : Pt → Rat
  | .zero => 0
  | .affine x _ => x

theorem differences (x s : Rat) (hs : s ≠ 0) (he : s^2 = x^3 - 2*x)
    (hp : x ≠ -1) (hm : x ≠ 1) :
    abscissa (add (-3) (P s) (neg (R x s))) = 2*x - 1 - 2/x ∧
    abscissa (add (-3) (F s) (neg (R x s))) = 2*x + 1 - 2/x := by
  have hx : x ≠ 0 := by grind
  have h₁ : (1 : Rat) ≠ -x := by grind
  have h₂ : (-1 : Rat) ≠ -x := by grind
  have h₃ : -x - 1 ≠ 0 := by grind
  have h₄ : -x - -1 ≠ 0 := by grind
  have hl : (-((1-x^2)/s) - (1/s - s))/(-x-1) = -(x^2-2)/s := by grind
  have hr : (-((1-x^2)/s) - (1/s + s))/(-x - -1) = (x^2-2)/s := by grind
  simp only [P, F, R, neg, add, ite_eq_right h₁, ite_eq_right h₂, abscissa, hl, hr]
  grind

theorem source_step (x s : Rat) (he : s^2 = x^3 - 2*x) (hx : x ≠ 2) :
    x * abscissa (add aF9 (.affine x s) G) = 2*((s-x)/(x-2))^2 := by
  have : 2-x ≠ 0 := by grind
  have : x-2 ≠ 0 := by grind
  simp only [G, add, ite_eq_right hx, abscissa]
  grind

theorem bad_locus (x : Rat) (hx : x ≠ 0) :
    x^3 - 2*x - 1 = (x+1)*(x^2-x-1) ∧
    x^3 - 2*x + 1 = (x-1)*(x^2+x-1) ∧
    (x^3 - 2*x)*x + 1 = (x^2-1)^2 ∧
    x*(2*x-1-2/x-1) = 2*(x^2-x-1) ∧
    x*(2*x+1-2/x+1) = 2*(x^2+x-1) ∧
    x*(2*x-2/x) = 2*(x-1)*(x+1) := by
  grind

def num (w a b : Rat) := w^4+6*a^2*w^2-8*b*w+9*a^4
def den (w a b : Rat) := 4*(w^3-3*a^2*w+b)

theorem duplicate (w y a b : Rat) (he : y^2 = w^3 - 3*a^2*w + b) (hy : y ≠ 0) :
    abscissa (add (-3*a^2) (.affine w y) (.affine w y)) * den w a b = num w a b := by
  have h : y+y ≠ 0 := by grind
  have : 2*y ≠ 0 := by grind
  simp only [add, ↓reduceIte, ite_eq_right h, abscissa, den, num]
  grind

theorem duplication_identities (w a b : Rat) :
    num w a b + 2*w*den w a b = 9*(w^2-a^2)^2 ∧
    num w a b - a*den w a b = (w-a)^4 - 4*(2*w+a)*(b-2*a^3) ∧
    den w a b = 4*((w-a)^2*(w+2*a)+(b-2*a^3)) := by
  unfold num den
  grind

theorem node_parameter (f : Rat) (hf : f ≠ 0) :
    f+1/f-2 = (f-1)^2/f ∧ f+1/f+2 = (f+1)^2/f := by grind

/-- Evaluation at a cubic root in the chord argument for the square-class map. -/
theorem chord_factor (r u v l b : Rat)
    (hu : (l*u+b)^2 = u^3-3*u + (-r^3+3*r))
    (hv : (l*v+b)^2 = v^3-3*v + (-r^3+3*r)) (hne : u ≠ v) :
    (u-r)*(v-r)*(l^2-u-v-r) = (l*r+b)^2 := by
  grind

def gram (a b c : Rat) := a^2 - 2*a*b + 2*b^2 + 2*a*c/3 + 2*c^2

theorem gram_bound_identity (a b c : Rat) :
    3*gram (a+b) b c = 2*(a^2+b^2+c^2) + (a+c)^2 + (b+c)^2 + 2*c^2 := by
  unfold gram
  grind

theorem determinant :
    (1 : Rat)*(2*2-0*0) - (-1)*((-1)*2-0*(1/3)) + (1/3)*((-1)*0-2*(1/3)) = 16/9 := by
  decide +kernel

/-- Source duplication, iterated eight times from the abscissa of G. -/
def sourceX : Nat → Rat
  | 0 => 2
  | k+1 =>
    let x := sourceX k
    (x^2+2)^2/(4*x*(x^2-2))

theorem source_double (x s : Rat) (he : s^2 = x^3-2*x) (hs : s ≠ 0) :
    abscissa (add aF9 (.affine x s) (.affine x s)) = (x^2+2)^2/(4*x*(x^2-2)) := by
  have h : s+s ≠ 0 := by grind
  have : 2*s ≠ 0 := by grind
  have : 4*x*(x^2-2) ≠ 0 := by grind
  simp only [add, ↓reduceIte, ite_eq_right h, aF9, abscissa]
  grind

theorem source_bits :
    2^57552 ≤ (sourceX 8).num.natAbs ∧ (sourceX 8).num.natAbs < 2^57553 := by
  decide +kernel

abbrev Test := Nat × Nat × Nat
abbrev Certificate := Nat × Nat × List Test

def certificates : List Certificate := [
  (2,19,[(11,4,7),(23,19,5),(41,7,4)]),
  (3,7,[(23,19,5),(29,3,4),(43,20,3)]),
  (4,19,[(23,13,5),(41,18,6),(53,9,4)]),
  (5,13,[(23,17,7),(29,26,2),(41,7,4)]),
  (6,31,[(29,22,4),(41,23,6),(59,36,5)]),
  (7,37,[(19,10,7),(19,12,4),(29,22,5)]),
  (8,19,[(23,13,5),(53,38,3),(59,35,2)]),
  (9,37,[(23,19,5),(41,18,7),(59,56,3)]),
  (10,37,[(11,4,7),(23,19,5),(71,33,4)]),
  (11,37,[(11,8,2),(29,7,3),(43,5,6)]),
  (12,19,[(71,33,5),(83,45,4),(151,85,7)]),
  (13,73,[(19,10,7),(19,12,4),(43,5,6)]),
  (14,97,[(43,24,6),(43,30,2),(59,40,3)]),
  (15,19,[(29,7,3),(59,54,4),(71,15,2)]),
  (16,19,[(41,34,2),(43,24,6),(43,30,3)]),
  (17,37,[(41,18,7),(53,15,4),(71,67,1)])]

def primeTest (p : Nat) : Bool :=
  5 ≤ p && (List.range (p-2)).all fun i => p % (i+2) != 0

def residue (x : Rat) (p : Nat) : Nat :=
  ((x.num % (p : Int)).toNat * (x.den % p)^(p-2)) % p

def good (x s : Rat) (p : Nat) : Bool :=
  let f := (residue s p)^2 % p
  primeTest p && x.den % p != 0 && s.den % p != 0 &&
    f != 0 && f != 1 && f != p-1

def rootTest (s : Rat) (p r : Nat) : Bool :=
  let f := (residue s p)^2 % p
  (f * r^3 + f^2 + 1) % p == (3 * f * r) % p

def bitTest (p r u b : Nat) : Bool :=
  ((u+p-r)^((p-1)/2)) % p == (if b == 0 then 1 else p-1)

def rowTest (x s : Rat) (w : Test) : Bool :=
  let (p,r,k) := w
  good x s p && r < p && rootTest s p r && 0 < k && k < 8 &&
    bitTest p r 1 (k/4) && bitTest p r (p-1) (k/2%2) &&
    bitTest p r (p - residue x p) (k%2)

def dot (i k : Nat) : Nat :=
  ((i/4)*(k/4) + (i/2%2)*(k/2%2) + (i%2)*(k%2))%2

def fullRank (rows : List Test) : Bool :=
  (List.range 7).all fun j => rows.any fun w => dot (j+1) w.2.2 == 1

def localData (x s : Rat) (p : Nat) (rows : List Test) : Bool :=
  good x s p && (List.range p).all (fun r => !(rootTest s p r)) &&
    rows.all (rowTest x s)

def verify (w : Certificate) : Bool :=
  let (n,p,rows) := w
  match nsmul aF9 n G with
  | .zero => false
  | .affine x s => localData x s p rows && fullRank rows

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem finite_data :
    certificates.map Prod.fst = (List.range 16).map (· + 2) ∧
    certificates.all verify = true := by decide +kernel

theorem coverage (n : Nat) (lo : 2 ≤ n) (hi : n < 18) (x s : Rat)
    (h : nsmul aF9 n G = .affine x s) :
    ∃ p rows, localData x s p rows = true ∧ fullRank rows = true := by
  have hm : n ∈ certificates.map Prod.fst := by
    rw [finite_data.1, List.mem_map]
    exact ⟨n-2, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨⟨k,p,rows⟩, hw, hk⟩ := List.mem_map.mp hm
  change k = n at hk
  subst k
  have hv := List.all_eq_true.mp finite_data.2 _ hw
  exact ⟨p,rows,by simpa [verify, h] using hv⟩

def relation (x s : Rat) (a b c : Int) : Prop :=
  lin (1/s) a b c (secP (1/s)) (secQ (1/s)) (secR x) = .zero

/-- Change from P,Q,R to P,F,R before encoding parity. -/
def mask (a b c : Int) : Nat :=
  4*((a-b)%2).toNat + 2*(b%2).toNat + (c%2).toNat

/-- Two consequences of descent on a smooth rational fibre. -/
def DescentInput : Prop :=
  ∀ x s p rows, localData x s p rows = true → OnCurve aF9 bF9 (.affine x s) →
    ∀ a b c, relation x s a b c →
      (∀ w ∈ rows, dot (mask a b c) w.2.2 = 0) ∧
      (a%2 = 0 → b%2 = 0 → c%2 = 0 → relation x s (a/2) (b/2) (c/2))

theorem descend (input : DescentInput) (x s : Rat) (p : Nat) (rows : List Test)
    (dataOk : localData x s p rows = true) (rankOk : fullRank rows = true)
    (curve : OnCurve aF9 bF9 (.affine x s)) (a b c : Int) (rel : relation x s a b c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases triv : a = 0 ∧ b = 0 ∧ c = 0
  · exact triv
  obtain ⟨orth,half⟩ := input x s p rows dataOk curve a b c rel
  have even : a%2 = 0 ∧ b%2 = 0 ∧ c%2 = 0 := by
    apply Classical.byContradiction
    intro hn
    have hm : 1 ≤ mask a b c ∧ mask a b c ≤ 7 := by unfold mask; omega
    have hit := List.all_eq_true.mp rankOk (mask a b c - 1) (List.mem_range.mpr (by omega))
    obtain ⟨w, hw, hw'⟩ := List.any_eq_true.mp hit
    rw [show mask a b c - 1 + 1 = mask a b c by omega, orth w hw] at hw'
    contradiction
  have dh := descend input x s p rows dataOk rankOk curve (a/2) (b/2) (c/2)
    (half even.1 even.2.1 even.2.2)
  omega
termination_by a.natAbs + b.natAbs + c.natAbs
decreasing_by omega

def normSq (a b c : Int) := (a-b)^2 + b^2 + c^2
def tripleGram (a b c : Int) := 3*a^2 - 6*a*b + 6*b^2 + 2*a*c + 6*c^2

theorem large_exclusion (n a b c : Int) (hn : 18 ≤ n)
    (h : (9*n^2-8)*tripleGram a b c ≤ 5760*normSq a b c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hid : tripleGram a b c = 2*normSq a b c + (a-b+c)^2 + (b+c)^2 + 2*c^2 := by
    unfold tripleGram normSq
    grind
  have sq (k : Int) : k^2 = k*k := by grind
  have hsq (k : Int) : 0 ≤ k^2 := by
    by_cases hk : 0 ≤ k
    · rw [sq]; exact Int.mul_nonneg hk hk
    · rw [show k^2 = (-k)*(-k) by grind]
      exact Int.mul_nonneg (by omega) (by omega)
  have hnorm : 0 ≤ normSq a b c := by unfold normSq; grind
  have hlow : 2*normSq a b c ≤ tripleGram a b c := by grind
  have hn2 : 324 ≤ n^2 := by
    rw [sq]
    exact Int.mul_le_mul hn hn (by decide) (by omega)
  have := Int.mul_le_mul_of_nonneg_right (show 2908 ≤ 9*n^2-8 by omega)
    (show 0 ≤ tripleGram a b c by omega)
  have hz : normSq a b c = 0 := by omega
  unfold normSq at hz
  have sz (k : Int) (h : k^2 = 0) : k = 0 := by
    rw [sq, Int.mul_eq_zero] at h
    omega
  have ha := hsq (a-b)
  have hb := hsq b
  have hc := hsq c
  have := sz (a-b) (by omega)
  exact ⟨by have := sz b (by omega); omega, sz b (by omega), sz c (by omega)⟩

/-- Integer consequence of the height bound for a relation. -/
def HeightInput : Prop :=
  ∀ (n : Nat) (x s : Rat), 18 ≤ n → nsmul aF9 n G = .affine x s →
    ∀ a b c, relation x s a b c →
      (9*(n : Int)^2-8)*tripleGram a b c ≤ 5760*normSq a b c

theorem sign (x s : Rat) : DegenerateAt x (-s) ↔ DegenerateAt x s := by
  have h : (1/(-s))^2 = (1/s)^2 ∧ (1/(-s))^4 = (1/s)^4 := by
    by_cases hz : s = 0
    · subst s; simp
    · have : -s ≠ 0 := by grind
      grind
  simp only [DegenerateAt, lin, aF4, secP, secQ, h.1, h.2]

theorem source_closed (n : Nat) : OnCurve aF9 bF9 (nsmul aF9 n G) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [nsmul]
    cases h : nsmul aF9 n G with
    | zero => exact G_on_curve
    | affine x y =>
      rw [h] at ih
      change y*y = x*x*x + -2*x + 0 at ih
      by_cases hx : x = 2
      · subst x
        by_cases hy : y+2 = 0
        · simp only [G, add, ↓reduceIte, ite_eq_left hy, OnCurve]
        · have : y = 2 := by grind
          subst y
          decide +kernel
      · let l := (2-y)/(2-x)
        have hne : 2-x ≠ 0 := by grind
        have hl : l*(2-x) = 2-y := by unfold l; grind
        have hc : l^2*(2-x) + 2*l*y = x^2+2*x+2 := by grind
        simp only [G, add, ite_eq_right hx, OnCurve, aF9, bF9]
        change (l*(x-(l*l-x-2))-y)*(l*(x-(l*l-x-2))-y) =
          (l*l-x-2)*(l*l-x-2)*(l*l-x-2) + -2*(l*l-x-2) + 0
        grind

/-- Formal reduction. The two inputs are discharged mathematically in the paper. -/
theorem reduction
    (small : DescentInput) (large : HeightInput) : F9DegenerateMultiplesConjecture := by
  have positive (k : Nat) (hk : 2 ≤ k) (x s : Rat) (h : nsmul aF9 k G = .affine x s) :
      ¬ DegenerateAt x s := by
    rintro ⟨a,b,c,nonzero,rel⟩
    have zero : a = 0 ∧ b = 0 ∧ c = 0 := by
      by_cases hi : k < 18
      · obtain ⟨p,rows,dataOk,rankOk⟩ := coverage k hk hi x s h
        exact descend small x s p rows dataOk rankOk (h ▸ source_closed k) a b c rel
      · exact large_exclusion k a b c (by omega) (large k x s (by omega) h a b c rel)
    omega
  intro n h0 h1 hm x s h
  unfold zsmul at h
  split at h
  · exact positive n.toNat (by omega) x s h
  · have he : nsmul aF9 n.natAbs G = .affine x (-s) := by
      cases ht : nsmul aF9 n.natAbs G <;> simp [ht,neg] at h <;> grind
    exact fun hd => positive n.natAbs (by omega) x (-s) he ((sign x s).mpr hd)

end SixOfNineCert.F9.P3

