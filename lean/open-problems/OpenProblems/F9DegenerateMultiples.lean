/-!
# `F9 → F4+`: degenerate multiples of the source point `G = (2, 2)`

**Provenance.** `scripts/embed_f9_into_f4_plus.py`, `reports/runs/f9-into-f4-plus/report.md`,
`reports/runs/f9-degenerate-frontier/report.md`, `kb/foundation/f4-plus.md`,
`tasks/f9-degenerate-multiples-classification.md`.

* Source curve `E_F9 : s² = x³ - 2x`, source point `G = (2, 2)`.
* A point `(x, s)` of `E_F9` with `s ≠ 0` gives the `F4+` parameter `ρ = 1/s`.
* `F4+` fibre `E_ρ : Y² = X³ - 3ρ⁴·X + ρ⁴(ρ⁴ + 1)` with the visible sections
  `P(ρ) = (ρ², ρ²(ρ² - 1))`, `Q(ρ) = (ρ⁴, ρ²(ρ⁴ - 1))`.
* The `F9`-induced point `R(x) = (-1/(x² - 2), -(x² - 1)/(x²(x² - 2)²))`.

Over the function field `ℚ(E_F9)` the sections `P, Q, R` are independent (project result,
generic rank ≥ 3). At `G` itself (`ρ = 1/2`) they collapse: `5P + 2Q = 0` and `R = -2P`.

Points are affine pairs over core `Rat` plus the point at infinity; the group law is the
standard chord-and-tangent law for a short Weierstrass curve `y² = x³ + A·x + B`
(the law does not use `B`). No Mathlib `WeierstrassCurve` is needed.
-/

namespace OpenProblems.F9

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

/-- **Open problem (conjecture).** For every integer `n` with `|n| ≥ 2`, the specialisation
of `F4+` at `n·G` is non-degenerate: `P, Q, R` are linearly independent in the
Mordell–Weil group of `E_{1/s(nG)}(ℚ)`. (`n = ±1` *is* degenerate, see below; `n·G` and
`-n·G` give the same fibre because `P, Q, R` depend only on `ρ²` and `x`.) -/
def F9DegenerateMultiplesConjecture : Prop :=
  ∀ n : Int, n ≠ 0 → n ≠ 1 → n ≠ -1 →
    ∀ x s : Rat, zsmul aF9 n G = .affine x s → ¬ DegenerateAt x s

/-! ### Sanity theorems (exact, kernel-checked arithmetic over `Rat`) -/

/-- `G = (2, 2)` lies on `E_F9`: `2² = 2³ - 2·2`. -/
theorem G_on_curve : OnCurve aF9 bF9 G := by
  unfold OnCurve G aF9 bF9; decide +kernel

/-- The group law reproduces the recorded `2G = (9/4, -21/8)` (report row `n = 2`). -/
theorem two_G : zsmul aF9 2 G = .affine (9/4) (-21/8) := by decide +kernel

/-- The group law reproduces the recorded `3G = (338, 6214)` (report row `n = 3`). -/
theorem three_G : zsmul aF9 3 G = .affine 338 6214 := by decide +kernel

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

end OpenProblems.F9
