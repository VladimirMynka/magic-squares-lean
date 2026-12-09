/-
Converse and uniqueness of the magic-square extension for all 23 orbits.
For each orbit an explicit nonzero integer `Δ` (a 3×3 minor of `M_T`) is used:
five values `w` satisfy both pencil relations iff `Δ·w` are the marked cells of an
integer magic square, and the square is unique.  Over `ℚ` this says: the marked
cells can be prescribed to be `w` (e.g. `wᵢ = zᵢ²`) iff both pencil equations
hold, and then the rational magic square is unique (divide by `Δ`).
-/
import MagicSquaresCert.RationalMaps

set_option linter.unusedSimpArgs false

namespace MagicSquaresCert

/-- The marked cells of a grid. -/
def cellsOf (q : Sq3) (ks : List Nat) : List Int := ks.map (cellOf q)

/-- Extension certificate for an orbit with scale `Δ`. -/
def ExtCert (o : OrbitRow) (Δ : Int) : Prop :=
  Δ ≠ 0 ∧
  (∀ w0 w1 w2 w3 w4 : Int,
    (lin5 o.a [w0, w1, w2, w3, w4] = 0 ∧ lin5 o.b [w0, w1, w2, w3, w4] = 0) ↔
      ∃ q : Sq3, IsMagic3 q ∧ cellsOf q o.cells = [Δ * w0, Δ * w1, Δ * w2, Δ * w3, Δ * w4]) ∧
  (∀ q q' : Sq3, IsMagic3 q → IsMagic3 q' → cellsOf q o.cells = cellsOf q' o.cells → q = q')

theorem ext_orbit1 : ExtCert (orbitTable.getD 0 orbit22) (-3) := by
  rw [show orbitTable.getD 0 orbit22 = ⟨1, [0, 1, 2, 3, 4], [2, -1, -4, 3, 0], [-1, -1, -1, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit2 : ExtCert (orbitTable.getD 1 orbit22) (-3) := by
  rw [show orbitTable.getD 1 orbit22 = ⟨2, [0, 1, 2, 3, 5], [2, -1, -4, 3, 0], [-4, -1, 2, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit3 : ExtCert (orbitTable.getD 2 orbit22) (-3) := by
  rw [show orbitTable.getD 2 orbit22 = ⟨3, [0, 1, 2, 3, 6], [2, -1, -4, 3, 0], [-2, -2, 1, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit4 : ExtCert (orbitTable.getD 3 orbit22) (-3) := by
  rw [show orbitTable.getD 3 orbit22 = ⟨4, [0, 1, 2, 3, 7], [2, -1, -4, 3, 0], [-2, 1, -2, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit5 : ExtCert (orbitTable.getD 4 orbit22) (-3) := by
  rw [show orbitTable.getD 4 orbit22 = ⟨5, [0, 1, 2, 3, 8], [2, -1, -4, 3, 0], [1, -2, -2, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit6 : ExtCert (orbitTable.getD 5 orbit22) (-3) := by
  rw [show orbitTable.getD 5 orbit22 = ⟨6, [0, 1, 2, 4, 6], [-1, -1, -1, 3, 0], [-2, -2, 1, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit7 : ExtCert (orbitTable.getD 6 orbit22) (-3) := by
  rw [show orbitTable.getD 6 orbit22 = ⟨7, [0, 1, 2, 4, 7], [-1, -1, -1, 3, 0], [-2, 1, -2, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit8 : ExtCert (orbitTable.getD 7 orbit22) (-3) := by
  rw [show orbitTable.getD 7 orbit22 = ⟨8, [0, 1, 2, 6, 7], [-2, -2, 1, 3, 0], [-2, 1, -2, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit9 : ExtCert (orbitTable.getD 8 orbit22) (-3) := by
  rw [show orbitTable.getD 8 orbit22 = ⟨9, [0, 1, 2, 6, 8], [-2, -2, 1, 3, 0], [1, -2, -2, 0, 3]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit10 : ExtCert (orbitTable.getD 9 orbit22) (-4) := by
  rw [show orbitTable.getD 9 orbit22 = ⟨10, [0, 1, 3, 4, 5], [-2, -1, -1, 4, 0], [-2, -1, 1, 0, 2]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-2*w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (2*w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit11 : ExtCert (orbitTable.getD 10 orbit22) (-4) := by
  rw [show orbitTable.getD 10 orbit22 = ⟨11, [0, 1, 3, 4, 8], [-2, -1, -1, 4, 0], [0, -1, -1, 0, 2]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-2*w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (2*w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit12 : ExtCert (orbitTable.getD 11 orbit22) (-4) := by
  rw [show orbitTable.getD 11 orbit22 = ⟨12, [0, 1, 3, 5, 7], [-2, -1, 1, 2, 0], [-2, 1, -1, 0, 2]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-2*w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (2*w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit13 : ExtCert (orbitTable.getD 12 orbit22) (-4) := by
  rw [show orbitTable.getD 12 orbit22 = ⟨13, [0, 1, 3, 5, 8], [-2, -1, 1, 2, 0], [0, -1, -1, 0, 2]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-2*w0 - w1 - w2) (-(-2*w0 + w1 + w2)) (2*w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit14 : ExtCert (orbitTable.getD 13 orbit22) (-1) := by
  rw [show orbitTable.getD 13 orbit22 = ⟨14, [0, 1, 4, 5, 6], [-2, -1, 2, 1, 0], [-1, -1, 1, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w2) (-(-w0 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit15 : ExtCert (orbitTable.getD 14 orbit22) (-1) := by
  rw [show orbitTable.getD 14 orbit22 = ⟨15, [0, 1, 4, 5, 7], [-2, -1, 2, 1, 0], [0, 1, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w2) (-(-w0 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit16 : ExtCert (orbitTable.getD 15 orbit22) (-1) := by
  rw [show orbitTable.getD 15 orbit22 = ⟨16, [0, 1, 4, 5, 8], [-2, -1, 2, 1, 0], [1, 0, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w2) (-(-w0 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit17 : ExtCert (orbitTable.getD 16 orbit22) (-1) := by
  rw [show orbitTable.getD 16 orbit22 = ⟨17, [0, 1, 4, 6, 7], [-1, -1, 1, 1, 0], [0, 1, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w2) (-(-w0 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit18 : ExtCert (orbitTable.getD 17 orbit22) (-1) := by
  rw [show orbitTable.getD 17 orbit22 = ⟨18, [0, 1, 4, 6, 8], [-1, -1, 1, 1, 0], [1, 0, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w2) (-(-w0 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit19 : ExtCert (orbitTable.getD 18 orbit22) (-1) := by
  rw [show orbitTable.getD 18 orbit22 = ⟨19, [0, 1, 4, 7, 8], [0, 1, -2, 1, 0], [1, 0, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-w2) (-(-w0 + w2)) (w0 + w1 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit20 : ExtCert (orbitTable.getD 19 orbit22) (2) := by
  rw [show orbitTable.getD 19 orbit22 = ⟨20, [0, 1, 5, 6, 7], [0, -1, -1, 2, 0], [-2, 0, 1, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (2*w0 + w1 - w2) (-(-w1 + w2)) (2*w0 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit21 : ExtCert (orbitTable.getD 20 orbit22) (2) := by
  rw [show orbitTable.getD 20 orbit22 = ⟨21, [0, 1, 5, 6, 8], [0, -1, -1, 2, 0], [-1, -1, 1, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (2*w0 + w1 - w2) (-(-w1 + w2)) (2*w0 - 2*w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit22 : ExtCert (orbitTable.getD 21 orbit22) (1) := by
  rw [show orbitTable.getD 21 orbit22 = ⟨22, [0, 2, 4, 6, 8], [0, 1, -2, 1, 0], [1, 0, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (w2) (-(w0 - w2)) (w1 - w2), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

theorem ext_orbit23 : ExtCert (orbitTable.getD 22 orbit22) (-2) := by
  rw [show orbitTable.getD 22 orbit22 = ⟨23, [1, 3, 4, 5, 7], [0, 1, -2, 1, 0], [1, 0, -2, 0, 1]⟩ from rfl]
  refine ⟨by decide, fun w0 w1 w2 w3 w4 => ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨q, hq, hc⟩ => ?_⟩, ?_⟩
  · refine ⟨param (-2*w2) (-(w0 + w1 - 2*w2)) (w0 - w1), ⟨_, param_isMagic3With _ _ _⟩, ?_⟩
    simp only [lin5] at ha hb
    simp only [cellsOf, List.map, cellOf, param, List.cons.injEq, and_true, true_and]
    omega
  · obtain ⟨S, hS⟩ := hq
    cases q
    simp only [IsMagic3With] at hS
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [lin5]
    omega
  · intro q q' ⟨S, hS⟩ ⟨S', hS'⟩ hc
    cases q; cases q'
    simp only [IsMagic3With] at hS hS'
    simp only [cellsOf, List.map, cellOf, List.cons.injEq, and_true, true_and] at hc
    simp only [Sq3.mk.injEq]
    omega

/-- The scales `Δ` for the 23 orbits. -/
def extDelta : List Int := [-3, -3, -3, -3, -3, -3, -3, -3, -3, -4, -4, -4, -4, -1, -1, -1, -1, -1, -1, 2, 2, 1, -2]

/-- Unique extension for all 23 orbits. -/
theorem all_orbits_ext : ∀ k, k < 23 → ExtCert (orbitTable.getD k orbit22) (extDelta.getD k 0) := by
  intro k hk
  match k, hk with
  | 0, _ => exact ext_orbit1
  | 1, _ => exact ext_orbit2
  | 2, _ => exact ext_orbit3
  | 3, _ => exact ext_orbit4
  | 4, _ => exact ext_orbit5
  | 5, _ => exact ext_orbit6
  | 6, _ => exact ext_orbit7
  | 7, _ => exact ext_orbit8
  | 8, _ => exact ext_orbit9
  | 9, _ => exact ext_orbit10
  | 10, _ => exact ext_orbit11
  | 11, _ => exact ext_orbit12
  | 12, _ => exact ext_orbit13
  | 13, _ => exact ext_orbit14
  | 14, _ => exact ext_orbit15
  | 15, _ => exact ext_orbit16
  | 16, _ => exact ext_orbit17
  | 17, _ => exact ext_orbit18
  | 18, _ => exact ext_orbit19
  | 19, _ => exact ext_orbit20
  | 20, _ => exact ext_orbit21
  | 21, _ => exact ext_orbit22
  | 22, _ => exact ext_orbit23
  | n + 23, h => exact absurd h (by omega)

end MagicSquaresCert
