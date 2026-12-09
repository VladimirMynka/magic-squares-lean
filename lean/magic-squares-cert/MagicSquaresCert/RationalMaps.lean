/-
Explicit birational parametrizations of the 22 rational orbits (all except
orbit 3 = ABCDG), following main.tex, "Explicit plane coordinates for the
rational maps".  For each orbit two eligible pencil members `m₁, m₂` are
factored on the tangent hyperplane at `[1:1:1:1:1]` as `c·q = H·K + L·N`
(integer forms, `c > 0`); the planes `H - tL = N + tK = 0` and
`H - hL = N + hK = 0` meet in the point `φ(t,h)` whose coordinates are the signed
maximal minors of the 4×5 matrix of these planes.  Every identity below is
proved for all integers (hence, by homogeneity, all rationals).
-/
import MagicSquaresCert.All23Orbits

namespace MagicSquaresCert

/-- `Σ vᵢ zᵢ` for 5-vectors. -/
def lin5 : List Int → List Int → Int
  | [v0, v1, v2, v3, v4], [z0, z1, z2, z3, z4] => v0 * z0 + v1 * z1 + v2 * z2 + v3 * z3 + v4 * z4
  | _, _ => 0

/-- `Σ vᵢ zᵢ²` for 5-vectors. -/
def quad5 : List Int → List Int → Int
  | [v0, v1, v2, v3, v4], [z0, z1, z2, z3, z4] =>
    v0 * z0 ^ 2 + v1 * z1 ^ 2 + v2 * z2 ^ 2 + v3 * z3 ^ 2 + v4 * z4 ^ 2
  | _, _ => 0

/-- Perfect-square test on small integers. -/
def sqB (n : Int) : Bool := (List.range (n.toNat + 1)).any fun k => (k : Int) * k == n

/-- A pencil member is eligible if it has rank 3, or rank 4 with square discriminant. -/
def eligible (m : List Int) : Bool :=
  rankOf m == 3 || (rankOf m == 4 && sqB (listProd (m.filter fun x => x != 0)))

/-- Data of the explicit rational map of one orbit. -/
structure RatMap where
  fig : Nat
  a : List Int
  b : List Int
  u1 : Int
  v1 : Int
  L1 : List Int
  H1 : List Int
  K1 : List Int
  N1 : List Int
  c1 : Int
  u2 : Int
  v2 : Int
  L2 : List Int
  H2 : List Int
  K2 : List Int
  N2 : List Int
  c2 : Int
  phi : Int → Int → List Int
  t0 : Int
  h0 : Int

/-- The certificate of one rational map. -/
def RatMapCert (r : RatMap) : Prop :=
  -- data agrees with the orbit table and the members are distinct eligible members
  (orbitTable.getD (r.fig - 1) orbit22).a = r.a ∧ (orbitTable.getD (r.fig - 1) orbit22).b = r.b ∧
  (orbitTable.getD (r.fig - 1) orbit22).fig = r.fig ∧
  r.L1 = List.zipWith (fun x y => r.u1 * x + r.v1 * y) r.a r.b ∧
  r.L2 = List.zipWith (fun x y => r.u2 * x + r.v2 * y) r.a r.b ∧
  r.u1 * r.v2 - r.u2 * r.v1 ≠ 0 ∧ eligible r.L1 = true ∧ eligible r.L2 = true ∧
  0 < r.c1 ∧ 0 < r.c2 ∧
  -- tangent-plane factorizations  c·q = H·K + L·N
  (∀ z0 z1 z2 z3 z4 : Int, r.c1 * quad5 r.L1 [z0, z1, z2, z3, z4] =
      lin5 r.H1 [z0, z1, z2, z3, z4] * lin5 r.K1 [z0, z1, z2, z3, z4] +
      lin5 r.L1 [z0, z1, z2, z3, z4] * lin5 r.N1 [z0, z1, z2, z3, z4]) ∧
  (∀ z0 z1 z2 z3 z4 : Int, r.c2 * quad5 r.L2 [z0, z1, z2, z3, z4] =
      lin5 r.H2 [z0, z1, z2, z3, z4] * lin5 r.K2 [z0, z1, z2, z3, z4] +
      lin5 r.L2 [z0, z1, z2, z3, z4] * lin5 r.N2 [z0, z1, z2, z3, z4]) ∧
  -- the image lies on the surface
  (∀ t h : Int, quad5 r.a (r.phi t h) = 0 ∧ quad5 r.b (r.phi t h) = 0) ∧
  -- φ(t,h) lies on both planes; the inverse ψ = (H₁/L₁, H₂/L₂) recovers (t,h)
  (∀ t h : Int, lin5 r.H1 (r.phi t h) = t * lin5 r.L1 (r.phi t h) ∧
      lin5 r.N1 (r.phi t h) + t * lin5 r.K1 (r.phi t h) = 0 ∧
      lin5 r.H2 (r.phi t h) = h * lin5 r.L2 (r.phi t h) ∧
      lin5 r.N2 (r.phi t h) + h * lin5 r.K2 (r.phi t h) = 0) ∧
  -- generic non-degeneracy of the inverse denominators
  lin5 r.L1 (r.phi r.t0 r.h0) ≠ 0 ∧ lin5 r.L2 (r.phi r.t0 r.h0) ≠ 0

/-- Orbit 1 (ABCDE). -/
def ratMap1 : RatMap where
  fig := 1
  a := [2, -1, -4, 3, 0]
  b := [-1, -1, -1, 0, 3]
  u1 := 1
  v1 := 2
  L1 := [0, -3, -6, 3, 6]
  H1 := [0, 0, 1, 0, -1]
  K1 := [0, 0, -18, 12, 6]
  N1 := [0, 1, -2, 1, 2]
  c1 := 1
  u2 := 1
  v2 := -1
  L2 := [3, 0, -3, 3, -3]
  H2 := [0, 0, 0, 1, -1]
  K2 := [0, 0, -6, 6, 0]
  N2 := [1, 0, 1, -1, 1]
  c2 := 1
  phi := fun t h => [324*h^2*t^2 + 108*h^2*t + 18*h^2 + 36*h*t - 54*t^2 - 18*t - 1, 324*h^2*t^2 - 18*h^2 + 72*h*t + 12*h + 54*t^2 - 1, 324*h^2*t^2 + 216*h^2*t + 18*h^2 - 324*h*t^2 - 108*h*t - 6*h + 54*t^2 + 18*t + 1, 324*h^2*t^2 + 216*h^2*t + 18*h^2 - 432*h*t^2 - 144*h*t - 12*h + 54*t^2 + 12*t + 1, 324*h^2*t^2 + 108*h^2*t + 18*h^2 - 108*h*t^2 - 36*h*t - 6*h + 54*t^2 + 12*t + 1]
  t0 := -3
  h0 := -3

theorem ratMap1_cert : RatMapCert ratMap1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap1, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap1, quad5, lin5]; grind
  · intro t h; simp only [ratMap1, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap1, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 2 (ABCDF). -/
def ratMap2 : RatMap where
  fig := 2
  a := [2, -1, -4, 3, 0]
  b := [-4, -1, 2, 0, 3]
  u1 := 2
  v1 := 1
  L1 := [0, -3, -6, 6, 3]
  H1 := [0, 0, 1, -1, 0]
  K1 := [0, 0, -18, 6, 12]
  N1 := [0, 1, -2, 2, 1]
  c1 := 1
  u2 := 1
  v2 := -1
  L2 := [6, 0, -6, 3, -3]
  H2 := [0, 0, 0, 1, -1]
  K2 := [0, 0, -12, 9, 3]
  N2 := [2, 0, 2, -1, 1]
  c2 := 2
  phi := fun t h => [1620*h^2*t^2 - 108*h^2*t - 18*h^2 + 72*h*t - 108*t^2 - 36*t - 2, 1620*h^2*t^2 + 18*h^2 - 1944*h*t^2 - 288*h*t - 12*h + 108*t^2 - 2, 1620*h^2*t^2 + 108*h^2*t - 18*h^2 - 648*h*t^2 - 216*h*t - 12*h + 108*t^2 + 36*t + 2, 1620*h^2*t^2 + 216*h^2*t - 18*h^2 - 1512*h*t^2 - 288*h*t - 12*h + 108*t^2 + 24*t + 2, 1620*h^2*t^2 - 216*h^2*t - 18*h^2 - 216*h*t^2 + 144*h*t + 12*h + 108*t^2 + 24*t + 2]
  t0 := -3
  h0 := -3

theorem ratMap2_cert : RatMapCert ratMap2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap2, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap2, quad5, lin5]; grind
  · intro t h; simp only [ratMap2, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap2, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 4 (ABCDH). -/
def ratMap4 : RatMap where
  fig := 4
  a := [2, -1, -4, 3, 0]
  b := [-2, 1, -2, 0, 3]
  u1 := 1
  v1 := 1
  L1 := [0, 0, -6, 3, 3]
  H1 := [0, 0, 0, 1, -1]
  K1 := [0, 0, 0, 3, -3]
  N1 := [0, 0, 2, 1, 1]
  c1 := 2
  u2 := 1
  v2 := -2
  L2 := [6, -3, 0, 3, -6]
  H2 := [0, 1, 0, -1, 0]
  K2 := [0, -3, 0, -9, 12]
  N2 := [2, 1, 0, -1, 2]
  c2 := 2
  phi := fun t h => [324*h^2*t^2 + 1080*h^2*t - 36*h^2 + 288*h*t + 36*t^2 + 24*t - 4, 324*h^2*t^2 + 1512*h^2*t - 36*h^2 + 216*h*t^2 + 432*h*t - 24*h - 36*t^2 + 24*t + 4, 324*h^2*t^2 + 36*h^2 - 216*h*t^2 - 24*h - 36*t^2 - 4, 324*h^2*t^2 - 216*h^2*t - 36*h^2 - 216*h*t^2 + 144*h*t + 24*h - 36*t^2 + 24*t + 4, 324*h^2*t^2 + 216*h^2*t - 36*h^2 - 216*h*t^2 - 144*h*t + 24*h - 36*t^2 - 24*t + 4]
  t0 := -3
  h0 := -3

theorem ratMap4_cert : RatMapCert ratMap4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap4, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap4, quad5, lin5]; grind
  · intro t h; simp only [ratMap4, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap4, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 5 (ABCDJ). -/
def ratMap5 : RatMap where
  fig := 5
  a := [2, -1, -4, 3, 0]
  b := [1, -2, -2, 0, 3]
  u1 := 1
  v1 := -2
  L1 := [0, 3, 0, 3, -6]
  H1 := [0, 0, 0, 1, -1]
  K1 := [0, 0, 0, 6, -6]
  N1 := [0, 1, 0, -1, 2]
  c1 := 1
  u2 := 2
  v2 := -1
  L2 := [3, 0, -6, 6, -3]
  H2 := [0, 0, 1, -3, 2]
  K2 := [0, 0, 6, -6, 0]
  N2 := [1, 0, 2, -2, 1]
  c2 := 1
  phi := fun t h => [-324*h^2*t^2 + 108*h^2*t - 18*h^2 - 72*h*t + 18*t^2 - 30*t + 1, -324*h^2*t^2 + 18*h^2 - 216*h*t^2 + 12*h - 18*t^2 + 1, -324*h^2*t^2 + 216*h^2*t - 18*h^2 - 108*h*t^2 + 108*h*t - 6*h - 18*t^2 + 24*t - 1, -324*h^2*t^2 + 216*h^2*t - 18*h^2 - 216*h*t^2 + 144*h*t - 12*h - 18*t^2 + 12*t - 1, -324*h^2*t^2 + 108*h^2*t - 18*h^2 - 216*h*t^2 + 72*h*t - 12*h - 18*t^2 + 6*t - 1]
  t0 := -3
  h0 := -3

theorem ratMap5_cert : RatMapCert ratMap5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap5, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap5, quad5, lin5]; grind
  · intro t h; simp only [ratMap5, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap5, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 6 (ABCEG). -/
def ratMap6 : RatMap where
  fig := 6
  a := [-1, -1, -1, 3, 0]
  b := [-2, -2, 1, 0, 3]
  u1 := 2
  v1 := -1
  L1 := [0, 0, -3, 6, -3]
  H1 := [0, 0, 0, 1, -1]
  K1 := [0, 0, 0, -6, 6]
  N1 := [0, 0, 1, 2, -1]
  c1 := 1
  u2 := 1
  v2 := 1
  L2 := [-3, -3, 0, 3, 3]
  H2 := [0, 1, 0, -1, 0]
  K2 := [0, -6, 0, 0, 6]
  N2 := [1, -1, 0, 1, 1]
  c2 := 1
  phi := fun t h => [324*h^2*t^2 - 108*h^2*t + 18*h^2 + 36*h*t - 18*t^2 + 12*t - 1, 324*h^2*t^2 - 216*h^2*t + 18*h^2 + 216*h*t^2 - 108*h*t + 12*h + 18*t^2 - 6*t + 1, 324*h^2*t^2 - 18*h^2 + 108*h*t^2 - 6*h + 18*t^2 - 1, 324*h^2*t^2 - 108*h^2*t + 18*h^2 + 108*h*t^2 - 36*h*t + 6*h + 18*t^2 - 6*t + 1, 324*h^2*t^2 - 216*h^2*t + 18*h^2 + 108*h*t^2 - 72*h*t + 6*h + 18*t^2 - 12*t + 1]
  t0 := -3
  h0 := -3

theorem ratMap6_cert : RatMapCert ratMap6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap6, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap6, quad5, lin5]; grind
  · intro t h; simp only [ratMap6, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap6, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 7 (ABCEH). -/
def ratMap7 : RatMap where
  fig := 7
  a := [-1, -1, -1, 3, 0]
  b := [-2, 1, -2, 0, 3]
  u1 := 2
  v1 := -1
  L1 := [0, -3, 0, 6, -3]
  H1 := [0, 0, 0, 1, -1]
  K1 := [0, 0, 0, -6, 6]
  N1 := [0, 1, 0, 2, -1]
  c1 := 1
  u2 := 1
  v2 := 1
  L2 := [-3, 0, -3, 3, 3]
  H2 := [0, 0, 1, -1, 0]
  K2 := [0, 0, -6, 0, 6]
  N2 := [1, 0, -1, 1, 1]
  c2 := 1
  phi := fun t h => [-324*h^2*t^2 + 108*h^2*t - 18*h^2 - 36*h*t + 18*t^2 - 12*t + 1, -324*h^2*t^2 + 18*h^2 - 108*h*t^2 + 6*h - 18*t^2 + 1, -324*h^2*t^2 + 216*h^2*t - 18*h^2 - 216*h*t^2 + 108*h*t - 12*h - 18*t^2 + 6*t - 1, -324*h^2*t^2 + 108*h^2*t - 18*h^2 - 108*h*t^2 + 36*h*t - 6*h - 18*t^2 + 6*t - 1, -324*h^2*t^2 + 216*h^2*t - 18*h^2 - 108*h*t^2 + 72*h*t - 6*h - 18*t^2 + 12*t - 1]
  t0 := -3
  h0 := -3

theorem ratMap7_cert : RatMapCert ratMap7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap7, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap7, quad5, lin5]; grind
  · intro t h; simp only [ratMap7, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap7, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 8 (ABCGH). -/
def ratMap8 : RatMap where
  fig := 8
  a := [-2, -2, 1, 3, 0]
  b := [-2, 1, -2, 0, 3]
  u1 := 1
  v1 := -1
  L1 := [0, -3, 3, 3, -3]
  H1 := [0, 0, 0, 1, -1]
  K1 := [0, 0, -6, 0, 6]
  N1 := [0, 1, 1, 1, -1]
  c1 := 1
  u2 := 1
  v2 := 2
  L2 := [-6, 0, -3, 3, 6]
  H2 := [0, 0, 1, -1, 0]
  K2 := [0, 0, -9, -3, 12]
  N2 := [2, 0, -1, 1, 2]
  c2 := 2
  phi := fun t h => [324*h^2*t^2 - 54*h^2 - 72*h*t + 36*t^2 - 24*t + 2, 324*h^2*t^2 + 54*h^2 + 216*h*t^2 - 144*h*t + 36*h - 36*t^2 + 2, 324*h^2*t^2 + 324*h^2*t - 54*h^2 - 216*h*t^2 + 216*h*t - 36*h - 36*t^2 + 12*t - 2, 324*h^2*t^2 - 108*h^2*t - 54*h^2 + 216*h*t^2 - 72*h*t - 12*h - 36*t^2 + 12*t - 2, 324*h^2*t^2 + 216*h^2*t - 54*h^2 - 216*h*t^2 + 144*h*t - 12*h - 36*t^2 + 24*t - 2]
  t0 := -3
  h0 := -3

theorem ratMap8_cert : RatMapCert ratMap8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap8, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap8, quad5, lin5]; grind
  · intro t h; simp only [ratMap8, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap8, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 9 (ABCGJ). -/
def ratMap9 : RatMap where
  fig := 9
  a := [-2, -2, 1, 3, 0]
  b := [1, -2, -2, 0, 3]
  u1 := 1
  v1 := 2
  L1 := [0, -6, -3, 3, 6]
  H1 := [0, 0, 1, -1, 0]
  K1 := [0, 0, -9, -3, 12]
  N1 := [0, 2, -1, 1, 2]
  c1 := 2
  u2 := 1
  v2 := -1
  L2 := [-3, 0, 3, 3, -3]
  H2 := [0, 0, 0, 1, -1]
  K2 := [0, 0, -6, 0, 6]
  N2 := [1, 0, 1, 1, -1]
  c2 := 1
  phi := fun t h => [-324*h^2*t^2 - 216*h^2*t + 36*h^2 + 144*h*t - 54*t^2 - 36*t - 2, -324*h^2*t^2 - 36*h^2 + 72*h*t + 24*h + 54*t^2 - 2, -324*h^2*t^2 + 216*h^2*t + 36*h^2 - 324*h*t^2 - 216*h*t - 12*h + 54*t^2 + 36*t + 2, -324*h^2*t^2 - 216*h^2*t + 36*h^2 + 108*h*t^2 + 72*h*t - 12*h + 54*t^2 + 12*t + 2, -324*h^2*t^2 + 216*h^2*t + 36*h^2 - 216*h*t^2 - 144*h*t - 24*h + 54*t^2 + 12*t + 2]
  t0 := -3
  h0 := -3

theorem ratMap9_cert : RatMapCert ratMap9 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap9, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap9, quad5, lin5]; grind
  · intro t h; simp only [ratMap9, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap9, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 10 (ABDEF). -/
def ratMap10 : RatMap where
  fig := 10
  a := [-2, -1, -1, 4, 0]
  b := [-2, -1, 1, 0, 2]
  u1 := 1
  v1 := -1
  L1 := [0, 0, -2, 4, -2]
  H1 := [0, 0, 0, 1, -1]
  K1 := [0, 0, 0, -4, 4]
  N1 := [0, 0, 1, 2, -1]
  c1 := 1
  u2 := 1
  v2 := 1
  L2 := [-4, -2, 0, 4, 2]
  H2 := [0, 1, 0, 0, -1]
  K2 := [0, -6, 0, 8, -2]
  N2 := [2, -1, 0, 2, 1]
  c2 := 2
  phi := fun t h => [192*h^2*t^2 - 160*h^2*t + 24*h^2 - 32*h*t - 16*t^2 + 8*t - 2, 192*h^2*t^2 - 64*h^2*t + 24*h^2 + 192*h*t^2 - 128*h*t + 24*h + 16*t^2 - 16*t + 2, 192*h^2*t^2 - 24*h^2 + 64*h*t^2 - 8*h + 16*t^2 - 2, 192*h^2*t^2 - 96*h^2*t + 24*h^2 + 64*h*t^2 - 32*h*t + 8*h + 16*t^2 - 8*t + 2, 192*h^2*t^2 - 192*h^2*t + 24*h^2 + 64*h*t^2 - 64*h*t + 8*h + 16*t^2 - 16*t + 2]
  t0 := -3
  h0 := -3

theorem ratMap10_cert : RatMapCert ratMap10 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap10, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap10, quad5, lin5]; grind
  · intro t h; simp only [ratMap10, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap10, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 11 (ABDEJ). -/
def ratMap11 : RatMap where
  fig := 11
  a := [-2, -1, -1, 4, 0]
  b := [0, -1, -1, 0, 2]
  u1 := 0
  v1 := 1
  L1 := [0, -1, -1, 0, 2]
  H1 := [0, 0, 1, 0, -1]
  K1 := [0, 0, -2, 0, 2]
  N1 := [0, 1, -1, 0, 2]
  c1 := 1
  u2 := 1
  v2 := -1
  L2 := [-2, 0, 0, 4, -2]
  H2 := [0, 0, 0, 1, -1]
  K2 := [0, 0, 0, -4, 4]
  N2 := [1, 0, 0, 2, -1]
  c2 := 1
  phi := fun t h => [16*h^2*t^2 + 16*h^2*t + 8*h^2 - 2*t^2 - 2*t - 1, 16*h^2*t^2 - 8*h^2 - 16*h*t^2 + 8*h + 2*t^2 - 1, 16*h^2*t^2 + 32*h^2*t + 8*h^2 - 16*h*t^2 - 32*h*t - 8*h + 2*t^2 + 4*t + 1, 16*h^2*t^2 + 16*h^2*t + 8*h^2 - 8*h*t^2 - 8*h*t - 4*h + 2*t^2 + 2*t + 1, 16*h^2*t^2 + 16*h^2*t + 8*h^2 - 16*h*t^2 - 16*h*t - 8*h + 2*t^2 + 2*t + 1]
  t0 := -3
  h0 := -3

theorem ratMap11_cert : RatMapCert ratMap11 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap11, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap11, quad5, lin5]; grind
  · intro t h; simp only [ratMap11, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap11, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 12 (ABDFH). -/
def ratMap12 : RatMap where
  fig := 12
  a := [-2, -1, 1, 2, 0]
  b := [-2, 1, -1, 0, 2]
  u1 := 1
  v1 := -1
  L1 := [0, -2, 2, 2, -2]
  H1 := [0, 0, 0, 1, -1]
  K1 := [0, 0, -4, 0, 4]
  N1 := [0, 1, 1, 1, -1]
  c1 := 1
  u2 := 1
  v2 := 1
  L2 := [-4, 0, 0, 2, 2]
  H2 := [0, 0, 0, 1, -1]
  K2 := [0, 0, 0, 2, -2]
  N2 := [2, 0, 0, 1, 1]
  c2 := 2
  phi := fun t h => [-64*h^2*t^2 + 32*h^2*t - 16*t^2 + 8*t, -64*h^2*t^2 + 64*h*t^2 - 64*h*t + 16*h + 16*t^2, -64*h^2*t^2 - 64*h*t^2 + 64*h*t - 16*h + 16*t^2, -64*h^2*t^2 + 32*h^2*t + 64*h*t^2 - 32*h*t + 16*t^2 - 8*t, -64*h^2*t^2 + 32*h^2*t - 64*h*t^2 + 32*h*t + 16*t^2 - 8*t]
  t0 := -3
  h0 := -3

theorem ratMap12_cert : RatMapCert ratMap12 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap12, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap12, quad5, lin5]; grind
  · intro t h; simp only [ratMap12, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap12, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 13 (ABDFJ). -/
def ratMap13 : RatMap where
  fig := 13
  a := [-2, -1, 1, 2, 0]
  b := [0, -1, -1, 0, 2]
  u1 := 0
  v1 := 1
  L1 := [0, -1, -1, 0, 2]
  H1 := [0, 0, 1, 0, -1]
  K1 := [0, 0, -2, 0, 2]
  N1 := [0, 1, -1, 0, 2]
  c1 := 1
  u2 := 1
  v2 := -1
  L2 := [-2, 0, 2, 2, -2]
  H2 := [0, 0, 0, 1, -1]
  K2 := [0, 0, -4, 0, 4]
  N2 := [1, 0, 1, 1, -1]
  c2 := 1
  phi := fun t h => [-16*h^2*t + 8*h*t - 2*t^2 - 4*t - 1, -8*h*t^2 + 4*h + 2*t^2 - 1, -8*h*t^2 - 16*h*t - 4*h + 2*t^2 + 4*t + 1, -16*h^2*t + 8*h*t + 2*t^2 + 2*t + 1, -8*h*t^2 - 8*h*t - 4*h + 2*t^2 + 2*t + 1]
  t0 := -3
  h0 := -3

theorem ratMap13_cert : RatMapCert ratMap13 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap13, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap13, quad5, lin5]; grind
  · intro t h; simp only [ratMap13, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap13, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 14 (ABEFG). -/
def ratMap14 : RatMap where
  fig := 14
  a := [-2, -1, 2, 1, 0]
  b := [-1, -1, 1, 0, 1]
  u1 := 1
  v1 := -2
  L1 := [0, 1, 0, 1, -2]
  H1 := [0, 0, 0, 1, -1]
  K1 := [0, 0, 0, 2, -2]
  N1 := [0, 1, 0, -1, 2]
  c1 := 1
  u2 := 1
  v2 := -1
  L2 := [-1, 0, 1, 1, -1]
  H2 := [0, 0, 0, 1, -1]
  K2 := [0, 0, -2, 0, 2]
  N2 := [1, 0, 1, 1, -1]
  c2 := 1
  phi := fun t h => [-4*h^2*t^2 + 8*h^2*t - 2*h^2 - 4*h*t + 2*t, -4*h^2*t^2 + 2*h^2 + 4*h*t^2 - 2*h, -4*h^2*t^2 + 4*h^2*t - 2*h^2 + 4*h*t - 2*t, -4*h^2*t^2 + 8*h^2*t - 2*h^2 + 4*h*t^2 - 8*h*t + 2*h, -4*h^2*t^2 + 4*h^2*t - 2*h^2 + 4*h*t^2 - 4*h*t + 2*h]
  t0 := -3
  h0 := -3

theorem ratMap14_cert : RatMapCert ratMap14 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap14, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap14, quad5, lin5]; grind
  · intro t h; simp only [ratMap14, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap14, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 15 (ABEFH). -/
def ratMap15 : RatMap where
  fig := 15
  a := [-2, -1, 2, 1, 0]
  b := [0, 1, -2, 0, 1]
  u1 := 0
  v1 := 1
  L1 := [0, 1, -2, 0, 1]
  H1 := [0, 0, 1, 0, -1]
  K1 := [0, 0, 2, 0, -2]
  N1 := [0, 1, 2, 0, -1]
  c1 := 1
  u2 := 1
  v2 := 1
  L2 := [-2, 0, 0, 1, 1]
  H2 := [0, 0, 0, 1, -1]
  K2 := [0, 0, 0, 1, -1]
  N2 := [2, 0, 0, 1, 1]
  c2 := 2
  phi := fun t h => [-4*h^2*t^2 - 8*h^2*t - 2*h^2 - 4*t^2 - 8*t - 2, -4*h^2*t^2 + 2*h^2 - 8*h*t^2 + 4*h + 4*t^2 - 2, -4*h^2*t^2 - 4*h^2*t - 2*h^2 - 8*h*t^2 - 8*h*t - 4*h + 4*t^2 + 4*t + 2, -4*h^2*t^2 - 8*h^2*t - 2*h^2 + 8*h*t^2 + 16*h*t + 4*h + 4*t^2 + 8*t + 2, -4*h^2*t^2 - 8*h^2*t - 2*h^2 - 8*h*t^2 - 16*h*t - 4*h + 4*t^2 + 8*t + 2]
  t0 := -3
  h0 := -3

theorem ratMap15_cert : RatMapCert ratMap15 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap15, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap15, quad5, lin5]; grind
  · intro t h; simp only [ratMap15, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap15, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 16 (ABEFJ). -/
def ratMap16 : RatMap where
  fig := 16
  a := [-2, -1, 2, 1, 0]
  b := [1, 0, -2, 0, 1]
  u1 := 1
  v1 := 2
  L1 := [0, -1, -2, 1, 2]
  H1 := [0, 0, 1, 0, -1]
  K1 := [0, 0, -6, 4, 2]
  N1 := [0, 1, -2, 1, 2]
  c1 := 1
  u2 := 0
  v2 := 1
  L2 := [1, 0, -2, 0, 1]
  H2 := [0, 0, 1, 0, -1]
  K2 := [0, 0, 2, 0, -2]
  N2 := [1, 0, 2, 0, -1]
  c2 := 1
  phi := fun t h => [8*h^2*t^2 + 4*h^2*t - 4*t^2 - 2*t, 8*h^2*t^2 + 20*h*t^2 + 8*h*t + 2*h + 4*t^2, 8*h^2*t^2 + 4*h^2*t + 8*h*t^2 + 4*h*t + 4*t^2 + 2*t, 8*h^2*t^2 + 4*h*t^2 - 8*h*t - 2*h + 4*t^2, 8*h^2*t^2 + 4*h^2*t + 16*h*t^2 + 8*h*t + 4*t^2 + 2*t]
  t0 := -3
  h0 := -3

theorem ratMap16_cert : RatMapCert ratMap16 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap16, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap16, quad5, lin5]; grind
  · intro t h; simp only [ratMap16, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap16, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 17 (ABEGH). -/
def ratMap17 : RatMap where
  fig := 17
  a := [-1, -1, 1, 1, 0]
  b := [0, 1, -2, 0, 1]
  u1 := 0
  v1 := 1
  L1 := [0, 1, -2, 0, 1]
  H1 := [0, 0, 1, 0, -1]
  K1 := [0, 0, 2, 0, -2]
  N1 := [0, 1, 2, 0, -1]
  c1 := 1
  u2 := 1
  v2 := 1
  L2 := [-1, 0, -1, 1, 1]
  H2 := [0, 0, 1, -1, 0]
  K2 := [0, 0, -2, 0, 2]
  N2 := [1, 0, -1, 1, 1]
  c2 := 1
  phi := fun t h => [4*h^2*t + 4*h*t + 2*t^2 + 4*t + 1, -4*h*t^2 + 2*h - 2*t^2 + 1, -4*h*t^2 - 4*h*t - 2*h - 2*t^2 - 2*t - 1, 4*h^2*t + 4*h*t - 2*t^2 - 2*t - 1, -4*h*t^2 - 8*h*t - 2*h - 2*t^2 - 4*t - 1]
  t0 := -3
  h0 := -3

theorem ratMap17_cert : RatMapCert ratMap17 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap17, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap17, quad5, lin5]; grind
  · intro t h; simp only [ratMap17, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap17, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 18 (ABEGJ). -/
def ratMap18 : RatMap where
  fig := 18
  a := [-1, -1, 1, 1, 0]
  b := [1, 0, -2, 0, 1]
  u1 := 1
  v1 := 1
  L1 := [0, -1, -1, 1, 1]
  H1 := [0, 0, 1, -1, 0]
  K1 := [0, 0, -2, 0, 2]
  N1 := [0, 1, -1, 1, 1]
  c1 := 1
  u2 := 0
  v2 := 1
  L2 := [1, 0, -2, 0, 1]
  H2 := [0, 0, 1, 0, -1]
  K2 := [0, 0, 2, 0, -2]
  N2 := [1, 0, 2, 0, -1]
  c2 := 1
  phi := fun t h => [4*h^2*t + 2*h^2 - 2*t - 1, -2*h^2 - 4*h*t^2 - 4*h*t - 4*h - 1, 4*h^2*t + 2*h^2 + 4*h*t + 2*h + 2*t + 1, 2*h^2 - 4*h*t^2 - 4*h*t + 2*h + 1, 4*h^2*t + 2*h^2 + 8*h*t + 4*h + 2*t + 1]
  t0 := -3
  h0 := -3

theorem ratMap18_cert : RatMapCert ratMap18 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap18, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap18, quad5, lin5]; grind
  · intro t h; simp only [ratMap18, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap18, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 19 (ABEHJ). -/
def ratMap19 : RatMap where
  fig := 19
  a := [0, 1, -2, 1, 0]
  b := [1, 0, -2, 0, 1]
  u1 := 1
  v1 := 0
  L1 := [0, 1, -2, 1, 0]
  H1 := [0, 0, 1, -1, 0]
  K1 := [0, 0, 2, -2, 0]
  N1 := [0, 1, 2, -1, 0]
  c1 := 1
  u2 := 0
  v2 := 1
  L2 := [1, 0, -2, 0, 1]
  H2 := [0, 0, 1, 0, -1]
  K2 := [0, 0, 2, 0, -2]
  N2 := [1, 0, 2, 0, -1]
  c2 := 1
  phi := fun t h => [4*h^2*t^2 + 4*h^2*t + 2*h^2 - 2*t^2 - 2*t - 1, 4*h^2*t^2 - 2*h^2 + 4*h*t^2 - 2*h + 2*t^2 - 1, 4*h^2*t^2 + 4*h^2*t + 2*h^2 + 4*h*t^2 + 4*h*t + 2*h + 2*t^2 + 2*t + 1, 4*h^2*t^2 + 8*h^2*t + 2*h^2 + 4*h*t^2 + 8*h*t + 2*h + 2*t^2 + 4*t + 1, 4*h^2*t^2 + 4*h^2*t + 2*h^2 + 8*h*t^2 + 8*h*t + 4*h + 2*t^2 + 2*t + 1]
  t0 := -3
  h0 := -3

theorem ratMap19_cert : RatMapCert ratMap19 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap19, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap19, quad5, lin5]; grind
  · intro t h; simp only [ratMap19, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap19, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 20 (ABFGH). -/
def ratMap20 : RatMap where
  fig := 20
  a := [0, -1, -1, 2, 0]
  b := [-2, 0, 1, 0, 1]
  u1 := 1
  v1 := 0
  L1 := [0, -1, -1, 2, 0]
  H1 := [0, 0, 1, -1, 0]
  K1 := [0, 0, -2, 2, 0]
  N1 := [0, 1, -1, 2, 0]
  c1 := 1
  u2 := 0
  v2 := 1
  L2 := [-2, 0, 1, 0, 1]
  H2 := [0, 0, 1, 0, -1]
  K2 := [0, 0, 1, 0, -1]
  N2 := [2, 0, 1, 0, 1]
  c2 := 2
  phi := fun t h => [-4*h^2*t^2 - 8*h^2*t - 2*h^2 - 4*t^2 - 8*t - 2, -4*h^2*t^2 + 2*h^2 + 8*h*t^2 - 4*h + 4*t^2 - 2, -4*h^2*t^2 - 8*h^2*t - 2*h^2 + 8*h*t^2 + 16*h*t + 4*h + 4*t^2 + 8*t + 2, -4*h^2*t^2 - 4*h^2*t - 2*h^2 + 8*h*t^2 + 8*h*t + 4*h + 4*t^2 + 4*t + 2, -4*h^2*t^2 - 8*h^2*t - 2*h^2 - 8*h*t^2 - 16*h*t - 4*h + 4*t^2 + 8*t + 2]
  t0 := -3
  h0 := -3

theorem ratMap20_cert : RatMapCert ratMap20 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap20, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap20, quad5, lin5]; grind
  · intro t h; simp only [ratMap20, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap20, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 21 (ABFGJ). -/
def ratMap21 : RatMap where
  fig := 21
  a := [0, -1, -1, 2, 0]
  b := [-1, -1, 1, 0, 1]
  u1 := 1
  v1 := 0
  L1 := [0, -1, -1, 2, 0]
  H1 := [0, 0, 1, -1, 0]
  K1 := [0, 0, -2, 2, 0]
  N1 := [0, 1, -1, 2, 0]
  c1 := 1
  u2 := 1
  v2 := -1
  L2 := [1, 0, -2, 2, -1]
  H2 := [0, 0, 1, -3, 2]
  K2 := [0, 0, 2, -2, 0]
  N2 := [1, 0, 2, -2, 1]
  c2 := 1
  phi := fun t h => [4*h^2*t + 8*h*t + 4*t^2 + 10*t + 2, -4*h*t^2 + 2*h - 4*t^2 + 2, -4*h*t^2 - 8*h*t - 2*h - 4*t^2 - 8*t - 2, -4*h*t^2 - 4*h*t - 2*h - 4*t^2 - 4*t - 2, 4*h^2*t + 8*h*t - 4*t^2 - 2*t - 2]
  t0 := -3
  h0 := -3

theorem ratMap21_cert : RatMapCert ratMap21 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap21, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap21, quad5, lin5]; grind
  · intro t h; simp only [ratMap21, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap21, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 22 (ACEGJ). -/
def ratMap22 : RatMap where
  fig := 22
  a := [0, 1, -2, 1, 0]
  b := [1, 0, -2, 0, 1]
  u1 := 1
  v1 := 0
  L1 := [0, 1, -2, 1, 0]
  H1 := [0, 0, 1, -1, 0]
  K1 := [0, 0, 2, -2, 0]
  N1 := [0, 1, 2, -1, 0]
  c1 := 1
  u2 := 0
  v2 := 1
  L2 := [1, 0, -2, 0, 1]
  H2 := [0, 0, 1, 0, -1]
  K2 := [0, 0, 2, 0, -2]
  N2 := [1, 0, 2, 0, -1]
  c2 := 1
  phi := fun t h => [4*h^2*t^2 + 4*h^2*t + 2*h^2 - 2*t^2 - 2*t - 1, 4*h^2*t^2 - 2*h^2 + 4*h*t^2 - 2*h + 2*t^2 - 1, 4*h^2*t^2 + 4*h^2*t + 2*h^2 + 4*h*t^2 + 4*h*t + 2*h + 2*t^2 + 2*t + 1, 4*h^2*t^2 + 8*h^2*t + 2*h^2 + 4*h*t^2 + 8*h*t + 2*h + 2*t^2 + 4*t + 1, 4*h^2*t^2 + 4*h^2*t + 2*h^2 + 8*h*t^2 + 8*h*t + 4*h + 2*t^2 + 2*t + 1]
  t0 := -3
  h0 := -3

theorem ratMap22_cert : RatMapCert ratMap22 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap22, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap22, quad5, lin5]; grind
  · intro t h; simp only [ratMap22, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap22, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Orbit 23 (BDEFH). -/
def ratMap23 : RatMap where
  fig := 23
  a := [0, 1, -2, 1, 0]
  b := [1, 0, -2, 0, 1]
  u1 := 1
  v1 := 0
  L1 := [0, 1, -2, 1, 0]
  H1 := [0, 0, 1, -1, 0]
  K1 := [0, 0, 2, -2, 0]
  N1 := [0, 1, 2, -1, 0]
  c1 := 1
  u2 := 0
  v2 := 1
  L2 := [1, 0, -2, 0, 1]
  H2 := [0, 0, 1, 0, -1]
  K2 := [0, 0, 2, 0, -2]
  N2 := [1, 0, 2, 0, -1]
  c2 := 1
  phi := fun t h => [4*h^2*t^2 + 4*h^2*t + 2*h^2 - 2*t^2 - 2*t - 1, 4*h^2*t^2 - 2*h^2 + 4*h*t^2 - 2*h + 2*t^2 - 1, 4*h^2*t^2 + 4*h^2*t + 2*h^2 + 4*h*t^2 + 4*h*t + 2*h + 2*t^2 + 2*t + 1, 4*h^2*t^2 + 8*h^2*t + 2*h^2 + 4*h*t^2 + 8*h*t + 2*h + 2*t^2 + 4*t + 1, 4*h^2*t^2 + 4*h^2*t + 2*h^2 + 8*h*t^2 + 8*h*t + 4*h + 2*t^2 + 2*t + 1]
  t0 := -3
  h0 := -3

theorem ratMap23_cert : RatMapCert ratMap23 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro z0 z1 z2 z3 z4; simp only [ratMap23, quad5, lin5]; grind
  · intro z0 z1 z2 z3 z4; simp only [ratMap23, quad5, lin5]; grind
  · intro t h; simp only [ratMap23, quad5]; constructor <;> grind
  · intro t h; simp only [ratMap23, lin5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The 22 rational maps, in figure order (orbit 3 omitted). -/
def ratMaps : List RatMap := [ratMap1, ratMap2, ratMap4, ratMap5, ratMap6, ratMap7, ratMap8, ratMap9, ratMap10, ratMap11, ratMap12, ratMap13, ratMap14, ratMap15, ratMap16, ratMap17, ratMap18, ratMap19, ratMap20, ratMap21, ratMap22, ratMap23]

theorem ratMaps_figs : ratMaps.map RatMap.fig =
    [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by decide

/-- All 22 rational orbits carry a certified explicit birational map. -/
theorem all_ratMaps_cert : ∀ r ∈ ratMaps, RatMapCert r := by
  intro r hr
  simp only [ratMaps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ratMap1_cert
  · exact ratMap2_cert
  · exact ratMap4_cert
  · exact ratMap5_cert
  · exact ratMap6_cert
  · exact ratMap7_cert
  · exact ratMap8_cert
  · exact ratMap9_cert
  · exact ratMap10_cert
  · exact ratMap11_cert
  · exact ratMap12_cert
  · exact ratMap13_cert
  · exact ratMap14_cert
  · exact ratMap15_cert
  · exact ratMap16_cert
  · exact ratMap17_cert
  · exact ratMap18_cert
  · exact ratMap19_cert
  · exact ratMap20_cert
  · exact ratMap21_cert
  · exact ratMap22_cert
  · exact ratMap23_cert

end MagicSquaresCert
