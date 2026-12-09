/-
Conic-bundle geometry of the `ABCDG` surface
  `Qyellow = b^2+c^2-d^2-g^2 = 0`, `Qbrown = 2a^2+2b^2-c^2-3g^2 = 0`
over `Int` (homogeneous coordinates; every rational statement is cleared of
denominators).
-/
import MagicSquaresCert.Arith
import MagicSquaresCert.Magic3

namespace MagicSquaresCert

/-! ## 1. Rank-one matrix -/

/-- Determinant of `M(b,c,d,g) = [[b+d, c+g], [c-g, d-b]]`. -/
def detM (b c d g : Int) : Int := (b + d) * (d - b) - (c + g) * (c - g)

theorem detM_eq_neg_Qyellow (b c d g : Int) : detM b c d g = - Qyellow b c d g := by
  simp only [detM, Qyellow]; grind

theorem detM_eq_zero_iff (b c d g : Int) : detM b c d g = 0 ↔ Qyellow b c d g = 0 := by
  rw [detM_eq_neg_Qyellow]; omega

/-! ## 2. Vertex exclusion -/

/-- If `M = 0` and the brown quadric vanishes, then the point is the zero vector. -/
theorem vertex_excluded {a b c d g : Int}
    (h1 : b + d = 0) (h2 : c + g = 0) (h3 : c - g = 0) (h4 : d - b = 0)
    (hb : Qbrown a b c d g = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ g = 0 := by
  have hb0 : b = 0 := by omega
  have hc0 : c = 0 := by omega
  have hd0 : d = 0 := by omega
  have hg0 : g = 0 := by omega
  subst hb0 hc0 hd0 hg0
  simp only [Qbrown] at hb
  have : a * a = 0 := by grind
  exact ⟨Int.mul_eq_zero.mp this |>.elim id id, rfl, rfl, rfl, rfl⟩

/-! ## 3. Forward conic-bundle map -/

def fb (r s P Q : Int) : Int := r * P - s * Q
def fc (r s P Q : Int) : Int := s * P + r * Q
def fd (r s P Q : Int) : Int := r * P + s * Q
def fg (r s P Q : Int) : Int := r * Q - s * P

/-- Fiber coefficients `α = 2s^2 - r^2`, `β = 2r^2 - s^2`. -/
def alpha (r s : Int) : Int := 2 * s ^ 2 - r ^ 2
def beta (r s : Int) : Int := 2 * r ^ 2 - s ^ 2

theorem forward_yellow (r s P Q : Int) :
    Qyellow (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q) = 0 := by
  simp only [Qyellow, fb, fc, fd, fg]; grind

theorem forward_brown (r s a P Q : Int) :
    Qbrown a (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q)
      = 2 * (a ^ 2 - alpha r s * P ^ 2 - beta r s * Q ^ 2) := by
  simp only [Qbrown, fb, fc, fg, alpha, beta]; grind

/-- The rows of `M` on the forward image: `b+d = 2rP`, `c+g = 2rQ`,
`c-g = 2sP`, `d-b = 2sQ`. -/
theorem forward_matrix (r s P Q : Int) :
    fb r s P Q + fd r s P Q = 2 * r * P ∧ fc r s P Q + fg r s P Q = 2 * r * Q ∧
    fc r s P Q - fg r s P Q = 2 * s * P ∧ fd r s P Q - fb r s P Q = 2 * s * Q := by
  simp only [fb, fc, fd, fg]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- On the forward image, the brown quadric vanishes iff the residual conic holds. -/
theorem forward_brown_iff (r s a P Q : Int) :
    Qbrown a (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q) = 0 ↔
      a ^ 2 = alpha r s * P ^ 2 + beta r s * Q ^ 2 := by
  rw [forward_brown]; omega

/-! ## 4. Smoothness of every rational fiber -/

theorem alpha_ne_zero {r s : Int} (h : r ≠ 0 ∨ s ≠ 0) : alpha r s ≠ 0 := by
  intro ha
  have := sqrt_two_irrational r s (by simp only [alpha] at ha; omega)
  omega

theorem beta_ne_zero {r s : Int} (h : r ≠ 0 ∨ s ≠ 0) : beta r s ≠ 0 := by
  intro hb
  have := sqrt_two_irrational s r (by simp only [beta] at hb; omega)
  omega

/-- Every projective rational base `[r:s]` has a smooth diagonal fiber conic
`a^2 - α P^2 - β Q^2 = 0`: its determinant `α β` is nonzero. -/
theorem fiber_det_ne_zero {r s : Int} (h : r ≠ 0 ∨ s ≠ 0) : alpha r s * beta r s ≠ 0 :=
  Int.mul_ne_zero (alpha_ne_zero h) (beta_ne_zero h)

/-! ## 5. Inverse recovery charts -/

/-- `(r,s)` is a row proportion of `M`: `r * row2 = s * row1`. -/
def RowProp (r s b c d g : Int) : Prop :=
  r * (c - g) = s * (b + d) ∧ r * (d - b) = s * (c + g)

/-- Chart 1 (`r ≠ 0`): `(P,Q) = (b+d, c+g)` recovers the point scaled by `2r`. -/
theorem chart1 {r s b c d g : Int} (h : RowProp r s b c d g) :
    fb r s (b + d) (c + g) = 2 * r * b ∧ fc r s (b + d) (c + g) = 2 * r * c ∧
    fd r s (b + d) (c + g) = 2 * r * d ∧ fg r s (b + d) (c + g) = 2 * r * g := by
  obtain ⟨h1, h2⟩ := h
  simp only [fb, fc, fd, fg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Chart 2 (`s ≠ 0`): `(P,Q) = (c-g, d-b)` recovers the point scaled by `2s`. -/
theorem chart2 {r s b c d g : Int} (h : RowProp r s b c d g) :
    fb r s (c - g) (d - b) = 2 * s * b ∧ fc r s (c - g) (d - b) = 2 * s * c ∧
    fd r s (c - g) (d - b) = 2 * s * d ∧ fg r s (c - g) (d - b) = 2 * s * g := by
  obtain ⟨h1, h2⟩ := h
  simp only [fb, fc, fd, fg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The base `[r:s]` is unique: two row proportions of a nonzero `M` are
projectively equal. -/
theorem base_unique {r s r' s' b c d g : Int} (h : RowProp r s b c d g)
    (h' : RowProp r' s' b c d g)
    (hM : b + d ≠ 0 ∨ c + g ≠ 0 ∨ c - g ≠ 0 ∨ d - b ≠ 0) : r * s' = r' * s := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have e1 : (r * s' - r' * s) * (b + d) = 0 := by grind
  have e2 : (r * s' - r' * s) * (c + g) = 0 := by grind
  have e3 : (r * s' - r' * s) * (c - g) = 0 := by grind
  have e4 : (r * s' - r' * s) * (d - b) = 0 := by grind
  have : r * s' - r' * s = 0 := by
    rcases hM with hM | hM | hM | hM
    · exact (Int.mul_eq_zero.mp e1).resolve_right hM
    · exact (Int.mul_eq_zero.mp e2).resolve_right hM
    · exact (Int.mul_eq_zero.mp e3).resolve_right hM
    · exact (Int.mul_eq_zero.mp e4).resolve_right hM
  omega

/-- Every point of the yellow quadric with `M ≠ 0` has a nonzero row proportion. -/
theorem exists_base {b c d g : Int} (hy : Qyellow b c d g = 0) :
    ∃ r s : Int, (r ≠ 0 ∨ s ≠ 0) ∧ RowProp r s b c d g ∧
      (b + d ≠ 0 ∨ c + g ≠ 0 → r ≠ 0) ∧ (b + d = 0 ∧ c + g = 0 → r = 0 ∧ s = 1) := by
  simp only [Qyellow] at hy
  by_cases h1 : b + d = 0
  · by_cases h2 : c + g = 0
    · refine ⟨0, 1, by omega, ⟨by omega, by omega⟩, by omega, fun _ => ⟨rfl, rfl⟩⟩
    · refine ⟨c + g, d - b, Or.inl h2, ⟨?_, ?_⟩, fun _ => h2, by omega⟩
      · grind
      · grind
  · refine ⟨b + d, c - g, Or.inl h1, ⟨?_, ?_⟩, fun _ => h1, by omega⟩
    · grind
    · grind

/-- Global recovery: every nonzero integer point `(a,b,c,d,g)` of the `ABCDG`
surface is, after an explicit nonzero scaling `λ`, the forward image of an
explicit nonzero base `(r,s)` and fiber point `(A', P', Q')` on the residual conic
`A'^2 = (2s^2-r^2) P'^2 + (2r^2-s^2) Q'^2`. -/
theorem global_recovery {a b c d g : Int}
    (hy : Qyellow b c d g = 0) (hb : Qbrown a b c d g = 0)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ g ≠ 0) :
    ∃ r s A' P' Q' l : Int, l ≠ 0 ∧ (r ≠ 0 ∨ s ≠ 0) ∧ (P' ≠ 0 ∨ Q' ≠ 0) ∧
      fb r s P' Q' = l * b ∧ fc r s P' Q' = l * c ∧
      fd r s P' Q' = l * d ∧ fg r s P' Q' = l * g ∧ A' = l * a ∧
      A' ^ 2 = alpha r s * P' ^ 2 + beta r s * Q' ^ 2 := by
  obtain ⟨r, s, hrs, hp, hr, hr0⟩ := exists_base hy
  -- residual conic from the scaled brown equation
  have resid : ∀ P' Q' l : Int, fb r s P' Q' = l * b → fc r s P' Q' = l * c →
      fd r s P' Q' = l * d → fg r s P' Q' = l * g →
      (l * a) ^ 2 = alpha r s * P' ^ 2 + beta r s * Q' ^ 2 := by
    intro P' Q' l e1 e2 e3 e4
    have hscaled : Qbrown (l * a) (l * b) (l * c) (l * d) (l * g) = 0 := by
      have : Qbrown (l * a) (l * b) (l * c) (l * d) (l * g) = l ^ 2 * Qbrown a b c d g := by
        simp only [Qbrown]; grind
      rw [this, hb]; simp
    rw [← e1, ← e2, ← e3, ← e4] at hscaled
    exact (forward_brown_iff r s (l * a) P' Q').mp hscaled
  by_cases hrow : b + d ≠ 0 ∨ c + g ≠ 0
  · have hr' := hr hrow
    obtain ⟨e1, e2, e3, e4⟩ := chart1 hp
    refine ⟨r, s, 2 * r * a, b + d, c + g, 2 * r, by omega, hrs, by omega,
      e1, e2, e3, e4, rfl, resid _ _ _ e1 e2 e3 e4⟩
  · have h0 : b + d = 0 ∧ c + g = 0 := by omega
    obtain ⟨rfl, rfl⟩ := hr0 h0
    obtain ⟨e1, e2, e3, e4⟩ := chart2 hp
    have hrow2 : c - g ≠ 0 ∨ d - b ≠ 0 := by
      by_cases hcg : c - g = 0
      · by_cases hdb : d - b = 0
        · have := vertex_excluded h0.1 h0.2 hcg hdb hb
          omega
        · exact Or.inr hdb
      · exact Or.inl hcg
    refine ⟨0, 1, 2 * 1 * a, c - g, d - b, 2 * 1, by omega, hrs, hrow2,
      e1, e2, e3, e4, rfl, resid _ _ _ e1 e2 e3 e4⟩

/-! ## 6. Universal conic projection on diagonal ternary forms -/

/-- `F(x,y,z) = x^2 - α y^2 - β z^2`. -/
def Fq (α β x y z : Int) : Int := x ^ 2 - α * y ^ 2 - β * z ^ 2

/-- Associated symmetric bilinear form. -/
def Bq (α β x1 y1 z1 x2 y2 z2 : Int) : Int := x1 * x2 - α * y1 * y2 - β * z1 * z2

/-- Reflection/projection of `O` along `U`: `-F(U) O + 2 B(O,U) U`. -/
def proj (α β o1 o2 o3 u1 u2 u3 : Int) : Int × Int × Int :=
  (-(Fq α β u1 u2 u3) * o1 + 2 * Bq α β o1 o2 o3 u1 u2 u3 * u1,
   -(Fq α β u1 u2 u3) * o2 + 2 * Bq α β o1 o2 o3 u1 u2 u3 * u2,
   -(Fq α β u1 u2 u3) * o3 + 2 * Bq α β o1 o2 o3 u1 u2 u3 * u3)

/-- Universal identity `F(proj(O,U)) = F(U)^2 F(O)`. -/
theorem proj_Fq (α β o1 o2 o3 u1 u2 u3 : Int) :
    Fq α β (proj α β o1 o2 o3 u1 u2 u3).1 (proj α β o1 o2 o3 u1 u2 u3).2.1
        (proj α β o1 o2 o3 u1 u2 u3).2.2
      = (Fq α β u1 u2 u3) ^ 2 * Fq α β o1 o2 o3 := by
  simp only [proj, Fq, Bq]; grind

/-- If `O` lies on the conic, every projection lies on the conic. -/
theorem proj_on_conic {α β o1 o2 o3 : Int} (hO : Fq α β o1 o2 o3 = 0)
    (u1 u2 u3 : Int) :
    Fq α β (proj α β o1 o2 o3 u1 u2 u3).1 (proj α β o1 o2 o3 u1 u2 u3).2.1
        (proj α β o1 o2 o3 u1 u2 u3).2.2 = 0 := by
  rw [proj_Fq, hO]; simp

/-- Inverse: for `X` on the conic, `proj(O, X) = 2 B(O,X) • X`. -/
theorem proj_self_on_conic {α β o1 o2 o3 x1 x2 x3 : Int} (hX : Fq α β x1 x2 x3 = 0) :
    proj α β o1 o2 o3 x1 x2 x3 =
      (2 * Bq α β o1 o2 o3 x1 x2 x3 * x1, 2 * Bq α β o1 o2 o3 x1 x2 x3 * x2,
       2 * Bq α β o1 o2 o3 x1 x2 x3 * x3) := by
  simp only [proj, hX]; simp

/-- Lagrange identity: `F(O)F(X) - B(O,X)^2 = -α(o1x2-o2x1)^2 - β(o1x3-o3x1)^2
+ αβ(o2x3-o3x2)^2`. -/
theorem lagrange_identity (α β o1 o2 o3 x1 x2 x3 : Int) :
    Fq α β o1 o2 o3 * Fq α β x1 x2 x3 - (Bq α β o1 o2 o3 x1 x2 x3) ^ 2
      = -α * (o1 * x2 - o2 * x1) ^ 2 - β * (o1 * x3 - o3 * x1) ^ 2
        + α * β * (o2 * x3 - o3 * x2) ^ 2 := by
  simp only [Fq, Bq]; grind

/-- Tangent-line lemma on a smooth conic: if `O, X` both lie on
`x^2 - α y^2 - β z^2 = 0` with `α β ≠ 0` and `B(O,X) = 0`, then `X × O = 0`
(`X` and `O` are proportional). -/
theorem tangent_proportional {α β o1 o2 o3 x1 x2 x3 : Int} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hO : Fq α β o1 o2 o3 = 0) (hX : Fq α β x1 x2 x3 = 0)
    (hB : Bq α β o1 o2 o3 x1 x2 x3 = 0) :
    o2 * x3 - o3 * x2 = 0 ∧ o3 * x1 - o1 * x3 = 0 ∧ o1 * x2 - o2 * x1 = 0 := by
  simp only [Fq, Bq] at hO hX hB
  -- With c = O × X, p = D O, q = D X (D = diag(1,-α,-β)) one has
  -- c_k (p × q)_k ∈ (hO, hX, hB) and p × q = adj(D) c; grind's Gröbner engine
  -- certifies each of the three ideal memberships below.
  have k1 : (o2 * x3 - o3 * x2) * (o2 * x3 - o3 * x2) * (α * β) = 0 := by grind
  have k2 : (o3 * x1 - o1 * x3) * (o3 * x1 - o1 * x3) * β = 0 := by grind
  have k3 : (o1 * x2 - o2 * x1) * (o1 * x2 - o2 * x1) * α = 0 := by grind
  have z : ∀ t w : Int, w ≠ 0 → t * t * w = 0 → t = 0 := by
    intro t w hw h
    rcases Int.mul_eq_zero.mp h with h | h
    · rcases Int.mul_eq_zero.mp h with h | h <;> exact h
    · exact absurd h hw
  exact ⟨z _ _ (Int.mul_ne_zero hα hβ) k1, z _ _ hβ k2, z _ _ hα k3⟩

/-- All-point parametrization of a smooth fiber: for a base point `O` and any
point `X` of the conic, either `proj(O,X)` is the nonzero multiple `2B(O,X)·X`
(so the parameter `U = X` recovers `X` projectively), or `X` is proportional to `O`. -/
theorem fiber_all_points {α β o1 o2 o3 x1 x2 x3 : Int} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hO : Fq α β o1 o2 o3 = 0) (hX : Fq α β x1 x2 x3 = 0) :
    (Bq α β o1 o2 o3 x1 x2 x3 ≠ 0 ∧ proj α β o1 o2 o3 x1 x2 x3 =
      (2 * Bq α β o1 o2 o3 x1 x2 x3 * x1, 2 * Bq α β o1 o2 o3 x1 x2 x3 * x2,
       2 * Bq α β o1 o2 o3 x1 x2 x3 * x3)) ∨
    (o2 * x3 - o3 * x2 = 0 ∧ o3 * x1 - o1 * x3 = 0 ∧ o1 * x2 - o2 * x1 = 0) := by
  by_cases hB : Bq α β o1 o2 o3 x1 x2 x3 = 0
  · exact Or.inr (tangent_proportional hα hβ hO hX hB)
  · exact Or.inl ⟨hB, proj_self_on_conic hX⟩

/-! ### 6b. Everywhere-defined parametrization by a transverse line

Fix a linear functional `ℓ(V) = w₁V₁ + w₂V₂ + w₃V₃` with `k := ℓ(O) ≠ 0`
(for the coordinate chart of the paper take `w = e_j`, so `k = O_j`).
Parameters `U` range over the line `ℓ(U) = 0`. -/

/-- The linear functional `ℓ_w`. -/
def lin (w1 w2 w3 v1 v2 v3 : Int) : Int := w1 * v1 + w2 * v2 + w3 * v3

/-- Proportional vectors: if `O × U = 0` then `ℓ(U)·O = ℓ(O)·U`. -/
theorem lin_parallel {w1 w2 w3 o1 o2 o3 u1 u2 u3 : Int}
    (h1 : o2 * u3 - o3 * u2 = 0) (h2 : o3 * u1 - o1 * u3 = 0) (h3 : o1 * u2 - o2 * u1 = 0) :
    lin w1 w2 w3 u1 u2 u3 * o1 = lin w1 w2 w3 o1 o2 o3 * u1 ∧
    lin w1 w2 w3 u1 u2 u3 * o2 = lin w1 w2 w3 o1 o2 o3 * u2 ∧
    lin w1 w2 w3 u1 u2 u3 * o3 = lin w1 w2 w3 o1 o2 o3 * u3 := by
  simp only [lin]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The inverse parameter `U = ℓ(O)·X - ℓ(X)·O` lies on the transverse line. -/
theorem transverse_param_on_line (w1 w2 w3 o1 o2 o3 x1 x2 x3 : Int) :
    lin w1 w2 w3 (lin w1 w2 w3 o1 o2 o3 * x1 - lin w1 w2 w3 x1 x2 x3 * o1)
      (lin w1 w2 w3 o1 o2 o3 * x2 - lin w1 w2 w3 x1 x2 x3 * o2)
      (lin w1 w2 w3 o1 o2 o3 * x3 - lin w1 w2 w3 x1 x2 x3 * o3) = 0 := by
  simp only [lin]; grind

/-- Exact inverse identity: for `O, X` on the conic and `U = kX - ℓ(X)O`,
`proj(O,U) = (2 k^2 B(O,X))·X`. -/
theorem transverse_inverse {α β w1 w2 w3 o1 o2 o3 x1 x2 x3 : Int}
    (hO : Fq α β o1 o2 o3 = 0) (hX : Fq α β x1 x2 x3 = 0) :
    let k := lin w1 w2 w3 o1 o2 o3
    let lx := lin w1 w2 w3 x1 x2 x3
    proj α β o1 o2 o3 (k * x1 - lx * o1) (k * x2 - lx * o2) (k * x3 - lx * o3) =
      (2 * k ^ 2 * Bq α β o1 o2 o3 x1 x2 x3 * x1, 2 * k ^ 2 * Bq α β o1 o2 o3 x1 x2 x3 * x2,
       2 * k ^ 2 * Bq α β o1 o2 o3 x1 x2 x3 * x3) := by
  simp only [Fq] at hO hX
  simp only [proj, Fq, Bq, lin, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Away from `O` the inverse is genuine: if `X` is projectively distinct from `O`
(`O × X ≠ 0`) on a smooth conic, then the scale `2k^2 B(O,X)` is nonzero and
the parameter `U = kX - ℓ(X)O` is nonzero. -/
theorem transverse_inverse_nondegenerate {α β w1 w2 w3 o1 o2 o3 x1 x2 x3 : Int}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hk : lin w1 w2 w3 o1 o2 o3 ≠ 0)
    (hO : Fq α β o1 o2 o3 = 0) (hX : Fq α β x1 x2 x3 = 0)
    (hcross : o2 * x3 - o3 * x2 ≠ 0 ∨ o3 * x1 - o1 * x3 ≠ 0 ∨ o1 * x2 - o2 * x1 ≠ 0) :
    2 * (lin w1 w2 w3 o1 o2 o3) ^ 2 * Bq α β o1 o2 o3 x1 x2 x3 ≠ 0 ∧
    (lin w1 w2 w3 o1 o2 o3 * x1 - lin w1 w2 w3 x1 x2 x3 * o1 ≠ 0 ∨
     lin w1 w2 w3 o1 o2 o3 * x2 - lin w1 w2 w3 x1 x2 x3 * o2 ≠ 0 ∨
     lin w1 w2 w3 o1 o2 o3 * x3 - lin w1 w2 w3 x1 x2 x3 * o3 ≠ 0) := by
  generalize hkdef : lin w1 w2 w3 o1 o2 o3 = k at hk ⊢
  generalize lin w1 w2 w3 x1 x2 x3 = lx
  constructor
  · intro h0
    have hB : Bq α β o1 o2 o3 x1 x2 x3 = 0 := by
      rcases Int.mul_eq_zero.mp h0 with h | h
      · exfalso
        rcases Int.mul_eq_zero.mp h with h | h
        · omega
        · have : k * k = 0 := by grind
          rcases Int.mul_eq_zero.mp this with h | h <;> exact hk h
      · exact h
    have := tangent_proportional hα hβ hO hX hB
    omega
  · by_cases hU : k * x1 - lx * o1 = 0 ∧ k * x2 - lx * o2 = 0 ∧ k * x3 - lx * o3 = 0
    · exfalso
      obtain ⟨e1, e2, e3⟩ := hU
      have m1 : k * (o2 * x3 - o3 * x2) = 0 := by grind
      have m2 : k * (o3 * x1 - o1 * x3) = 0 := by grind
      have m3 : k * (o1 * x2 - o2 * x1) = 0 := by grind
      rcases hcross with h | h | h
      · exact h ((Int.mul_eq_zero.mp m1).resolve_left hk)
      · exact h ((Int.mul_eq_zero.mp m2).resolve_left hk)
      · exact h ((Int.mul_eq_zero.mp m3).resolve_left hk)
    · omega

/-- Tangent parameter at `O`: a nonzero `U` on the transverse line with
`B(O,U) = 0` has `F(U) ≠ 0` and `proj(O,U) = -F(U)·O`. -/
theorem tangent_parameter {α β w1 w2 w3 o1 o2 o3 u1 u2 u3 : Int}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hk : lin w1 w2 w3 o1 o2 o3 ≠ 0)
    (hO : Fq α β o1 o2 o3 = 0) (hU : u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0)
    (hl : lin w1 w2 w3 u1 u2 u3 = 0) (hB : Bq α β o1 o2 o3 u1 u2 u3 = 0) :
    Fq α β u1 u2 u3 ≠ 0 ∧
    proj α β o1 o2 o3 u1 u2 u3 =
      (-(Fq α β u1 u2 u3) * o1, -(Fq α β u1 u2 u3) * o2, -(Fq α β u1 u2 u3) * o3) := by
  constructor
  · intro hF
    obtain ⟨c1, c2, c3⟩ := tangent_proportional hα hβ hO hF hB
    obtain ⟨p1, p2, p3⟩ := lin_parallel (w1 := w1) (w2 := w2) (w3 := w3) c1 c2 c3
    rw [hl] at p1 p2 p3
    rcases hU with h | h | h
    · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * u1 = 0)).resolve_left hk)
    · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * u2 = 0)).resolve_left hk)
    · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * u3 = 0)).resolve_left hk)
  · simp only [proj, hB]; simp

/-- A tangent parameter exists: `U = w × (o₁, -α o₂, -β o₃)`. -/
theorem tangent_parameter_exists {α β w1 w2 w3 o1 o2 o3 : Int}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hk : lin w1 w2 w3 o1 o2 o3 ≠ 0)
    (hO : Fq α β o1 o2 o3 = 0) :
    ∃ u1 u2 u3 : Int, (u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0) ∧ lin w1 w2 w3 u1 u2 u3 = 0 ∧
      Bq α β o1 o2 o3 u1 u2 u3 = 0 := by
  refine ⟨w2 * (-β * o3) - w3 * (-α * o2), w3 * o1 - w1 * (-β * o3),
    w1 * (-α * o2) - w2 * o1, ?_, by simp only [lin]; grind, by simp only [Bq]; grind⟩
  by_cases h0 : w2 * (-β * o3) - w3 * (-α * o2) = 0 ∧ w3 * o1 - w1 * (-β * o3) = 0 ∧
      w1 * (-α * o2) - w2 * o1 = 0
  · exfalso
    obtain ⟨e1, e2, e3⟩ := h0
    simp only [Fq] at hO
    have q1 : lin w1 w2 w3 o1 o2 o3 * o1 = 0 := by simp only [lin]; grind
    have q2 : lin w1 w2 w3 o1 o2 o3 * (α * o2) = 0 := by simp only [lin]; grind
    have q3 : lin w1 w2 w3 o1 o2 o3 * (β * o3) = 0 := by simp only [lin]; grind
    have z1 : o1 = 0 := (Int.mul_eq_zero.mp q1).resolve_left hk
    have z2 : o2 = 0 := ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp q2).resolve_left hk)).resolve_left hα)
    have z3 : o3 = 0 := ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp q3).resolve_left hk)).resolve_left hβ)
    apply hk; simp only [lin, z1, z2, z3]; omega
  · omega

/-- The projection from `O` never returns the zero vector on a nonzero parameter
of the transverse line. -/
theorem proj_transverse_ne_zero {α β w1 w2 w3 o1 o2 o3 u1 u2 u3 : Int}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hk : lin w1 w2 w3 o1 o2 o3 ≠ 0)
    (hO : Fq α β o1 o2 o3 = 0) (hU : u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0)
    (hl : lin w1 w2 w3 u1 u2 u3 = 0) :
    proj α β o1 o2 o3 u1 u2 u3 ≠ (0, 0, 0) := by
  intro h0
  simp only [proj, Prod.mk.injEq] at h0
  obtain ⟨e1, e2, e3⟩ := h0
  generalize hF : Fq α β u1 u2 u3 = F at e1 e2 e3
  generalize hBd : Bq α β o1 o2 o3 u1 u2 u3 = B at e1 e2 e3
  -- in both cases `O × U = 0`
  have cross : o2 * u3 - o3 * u2 = 0 ∧ o3 * u1 - o1 * u3 = 0 ∧ o1 * u2 - o2 * u1 = 0 := by
    by_cases hB : B = 0
    · subst hB
      have hO' : o1 ≠ 0 ∨ o2 ≠ 0 ∨ o3 ≠ 0 := by
        by_cases ho : o1 = 0 ∧ o2 = 0 ∧ o3 = 0
        · exfalso; apply hk; simp only [lin, ho.1, ho.2.1, ho.2.2]; omega
        · omega
      have hF0 : F = 0 := by
        rcases hO' with h | h | h
        · exact (Int.mul_eq_zero.mp (by grind : F * o1 = 0)).resolve_right h
        · exact (Int.mul_eq_zero.mp (by grind : F * o2 = 0)).resolve_right h
        · exact (Int.mul_eq_zero.mp (by grind : F * o3 = 0)).resolve_right h
      subst hF0
      exact tangent_proportional hα hβ hO hF hBd
    · have m1 : (2 * B) * (o2 * u3 - o3 * u2) = 0 := by grind
      have m2 : (2 * B) * (o3 * u1 - o1 * u3) = 0 := by grind
      have m3 : (2 * B) * (o1 * u2 - o2 * u1) = 0 := by grind
      have h2B : 2 * B ≠ 0 := by omega
      exact ⟨(Int.mul_eq_zero.mp m1).resolve_left h2B, (Int.mul_eq_zero.mp m2).resolve_left h2B,
        (Int.mul_eq_zero.mp m3).resolve_left h2B⟩
  obtain ⟨c1, c2, c3⟩ := cross
  obtain ⟨p1, p2, p3⟩ := lin_parallel (w1 := w1) (w2 := w2) (w3 := w3) c1 c2 c3
  rw [hl] at p1 p2 p3
  rcases hU with h | h | h
  · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * u1 = 0)).resolve_left hk)
  · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * u2 = 0)).resolve_left hk)
  · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * u3 = 0)).resolve_left hk)

/-- Surjectivity of the transverse-line parametrization: every nonzero point `X`
of a smooth conic with base point `O` (`ℓ(O) ≠ 0`) is, up to nonzero scalars,
`proj(O,U)` for a nonzero parameter `U` with `ℓ(U) = 0`. -/
theorem transverse_surjective {α β w1 w2 w3 o1 o2 o3 x1 x2 x3 : Int}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hk : lin w1 w2 w3 o1 o2 o3 ≠ 0)
    (hO : Fq α β o1 o2 o3 = 0) (hX : Fq α β x1 x2 x3 = 0)
    (hX0 : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0) :
    ∃ u1 u2 u3 : Int, (u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0) ∧ lin w1 w2 w3 u1 u2 u3 = 0 ∧
      ∃ s t : Int, s ≠ 0 ∧ t ≠ 0 ∧
        s * (proj α β o1 o2 o3 u1 u2 u3).1 = t * x1 ∧
        s * (proj α β o1 o2 o3 u1 u2 u3).2.1 = t * x2 ∧
        s * (proj α β o1 o2 o3 u1 u2 u3).2.2 = t * x3 := by
  by_cases hc : o2 * x3 - o3 * x2 ≠ 0 ∨ o3 * x1 - o1 * x3 ≠ 0 ∨ o1 * x2 - o2 * x1 ≠ 0
  · obtain ⟨ht, hU⟩ := transverse_inverse_nondegenerate (w1 := w1) (w2 := w2) (w3 := w3)
      hα hβ hk hO hX hc
    have hinv := transverse_inverse (w1 := w1) (w2 := w2) (w3 := w3) hO hX
    simp only at hinv
    refine ⟨_, _, _, hU, transverse_param_on_line w1 w2 w3 o1 o2 o3 x1 x2 x3,
      1, _, by omega, ht, ?_, ?_, ?_⟩ <;> rw [hinv] <;> simp
  · have c : o2 * x3 - o3 * x2 = 0 ∧ o3 * x1 - o1 * x3 = 0 ∧ o1 * x2 - o2 * x1 = 0 := by omega
    obtain ⟨p1, p2, p3⟩ := lin_parallel (w1 := w1) (w2 := w2) (w3 := w3) c.1 c.2.1 c.2.2
    obtain ⟨u1, u2, u3, hU, hl, hB⟩ := tangent_parameter_exists hα hβ hk hO
    obtain ⟨hF, hp⟩ := tangent_parameter hα hβ hk hO hU hl hB
    have hlx : lin w1 w2 w3 x1 x2 x3 ≠ 0 := by
      intro h0
      rw [h0] at p1 p2 p3
      rcases hX0 with h | h | h
      · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * x1 = 0)).resolve_left hk)
      · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * x2 = 0)).resolve_left hk)
      · exact h ((Int.mul_eq_zero.mp (by omega : lin w1 w2 w3 o1 o2 o3 * x3 = 0)).resolve_left hk)
    refine ⟨u1, u2, u3, hU, hl, lin w1 w2 w3 x1 x2 x3,
      -(Fq α β u1 u2 u3) * lin w1 w2 w3 o1 o2 o3, hlx,
      Int.mul_ne_zero (by omega) hk, ?_, ?_, ?_⟩ <;> rw [hp] <;> simp only <;> grind

/-! ## 7. Published yellow-brown cover invariant -/

/-- First-column invariant `2(c-g)^2 - (b+d)^2`. -/
def inv1 (b c d g : Int) : Int := 2 * (c - g) ^ 2 - (b + d) ^ 2
/-- Second-column invariant `2(d-b)^2 - (c+g)^2`. -/
def inv2 (b c d g : Int) : Int := 2 * (d - b) ^ 2 - (c + g) ^ 2

theorem cover_inv1 {r s u : Int} (P Q : Int) (hu : 2 * s ^ 2 - r ^ 2 = u ^ 2) :
    inv1 (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q) = (2 * P * u) ^ 2 := by
  have e : inv1 (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q)
      = 4 * P ^ 2 * (2 * s ^ 2 - r ^ 2) := by
    simp only [inv1, fb, fc, fd, fg]; grind
  rw [e, hu]; grind

theorem cover_inv2 {r s u : Int} (P Q : Int) (hu : 2 * s ^ 2 - r ^ 2 = u ^ 2) :
    inv2 (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q) = (2 * Q * u) ^ 2 := by
  have e : inv2 (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q)
      = 4 * Q ^ 2 * (2 * s ^ 2 - r ^ 2) := by
    simp only [inv2, fb, fc, fd, fg]; grind
  rw [e, hu]; grind

/-- Every nonzero point of the published cover has a nonzero column of `M`
whose invariant is an exact integer square. -/
theorem cover_nonzero_column_square {r s u P Q : Int} (hu : 2 * s ^ 2 - r ^ 2 = u ^ 2)
    (hne : fb r s P Q ≠ 0 ∨ fc r s P Q ≠ 0 ∨ fd r s P Q ≠ 0 ∨ fg r s P Q ≠ 0) :
    ((fb r s P Q + fd r s P Q ≠ 0 ∨ fc r s P Q - fg r s P Q ≠ 0) ∧
        ∃ m, m ^ 2 = inv1 (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q)) ∨
    ((fc r s P Q + fg r s P Q ≠ 0 ∨ fd r s P Q - fb r s P Q ≠ 0) ∧
        ∃ m, m ^ 2 = inv2 (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q)) := by
  by_cases h : fb r s P Q + fd r s P Q = 0 ∧ fc r s P Q - fg r s P Q = 0
  · right
    refine ⟨?_, _, (cover_inv2 P Q hu).symm⟩
    omega
  · left
    exact ⟨by omega, _, (cover_inv1 P Q hu).symm⟩

/-- Projective form: if `μ · (forward image) = λ · (b,c,d,g)` with `λ ≠ 0`
for a base in the published cover, then `λ^2 · inv1(b,c,d,g)` is a square. -/
theorem cover_inv1_scaled {r s u P Q μ l b c d g : Int} (hu : 2 * s ^ 2 - r ^ 2 = u ^ 2)
    (e1 : μ * fb r s P Q = l * b) (e2 : μ * fc r s P Q = l * c)
    (e3 : μ * fd r s P Q = l * d) (e4 : μ * fg r s P Q = l * g) :
    l * l * inv1 b c d g = (μ * (2 * P * u)) * (μ * (2 * P * u)) := by
  have h := cover_inv1 (r := r) (s := s) P Q hu
  have e : l * l * inv1 b c d g
      = μ * μ * inv1 (fb r s P Q) (fc r s P Q) (fd r s P Q) (fg r s P Q) := by
    simp only [inv1]
    have : l * l * (2 * (c - g) ^ 2 - (b + d) ^ 2)
        = 2 * (l * c - l * g) ^ 2 - (l * b + l * d) ^ 2 := by grind
    rw [this, ← e1, ← e2, ← e3, ← e4]; grind
  rw [e, h]; grind

end MagicSquaresCert
