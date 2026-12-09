import OpenProblems.Common

/-!
# An open `7/9` orbit: mask `ACDEFGJ` (opposite edge midpoints `B`, `H` free)

The complement of a `7/9` mask is a pair of cells. Under the dihedral group `D₄` the 36 pairs
fall into exactly 8 orbits (corner+centre, edge+centre, adjacent corners, opposite corners,
adjacent edges, opposite edges, corner+adjacent edge, corner+knight-move edge).

* Only the knight-move orbit is known to be inhabited by a positive, pairwise distinct
  magic square; the representative used in the project is `BCDEGHJ` (Bremner's square).
* We formalize the opposite-edges orbit, representative `ACDEFGJ`. It is the `7/9` mask with
  the most fully-square magic lines (five: `AEJ`, `CEG`, `DEF`, `ADG`, `CFJ`).
* In the `ABC` model, `ACDEFGJ` asks for one centre `E = e²` and three offsets `x`, `y`, `x + y`
  such that `E ± x`, `E ± y`, `E ± (x+y)` are all squares. These are three "apertures"
  (Pythagorean triangles of hypotenuse `e`, offset `2·leg₁·leg₂`) whose offsets add up.

The open question is stated as a `Prop`; it is neither asserted nor refuted here.
-/

namespace OpenProblems.SevenOfNine

open OpenProblems

/-- Mask of the open orbit representative `ACDEFGJ`. -/
def maskACDEFGJ : Mask := maskOfLetters "ACDEFGJ".toList

/-- Mask of the known orbit representative `BCDEGHJ`. -/
def maskBCDEGHJ : Mask := maskOfLetters "BCDEGHJ".toList

/-- **Open problem.** Is there a `3 × 3` magic square of pairwise distinct positive integers
whose seven cells `A, C, D, E, F, G, J` are perfect squares? (`B` and `H` unrestricted.) -/
def OpenSevenOfNineOrbitExists : Prop :=
  ∃ m : Sq3, PosDistinctMagicWithMask maskACDEFGJ m

/-- The same question in `ABC` coordinates: a centre square and three offsets `x`, `y`, `x+y`.
Positivity and distinctness of all nine cells are kept explicitly. -/
def OpenSevenOfNineApertureForm : Prop :=
  ∃ e x y : Int,
    PosDistinctMagicWithMask maskACDEFGJ
      (ofCells (e*e + x) (e*e - x + y) (e*e - y)
               (e*e - x - y) (e*e) (e*e + x + y)
               (e*e + y) (e*e + x - y) (e*e - x))

/-! ## Elementary structure -/

theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Centre identity: every `3 × 3` magic square has magic sum `3 · centre`. -/
theorem center_identity (m : Sq3) (S : Int) (h : IsMagic3 m S) : S = 3 * m 1 1 := by
  unfold IsMagic3 at h
  omega

/-- Every magic square is in `ABC` form, so the aperture form is equivalent to the open
problem once the centre is a square. (Direction: aperture form ⇒ open problem.) -/
theorem apertureForm_imp (h : OpenSevenOfNineApertureForm) : OpenSevenOfNineOrbitExists := by
  obtain ⟨e, x, y, hm⟩ := h
  exact ⟨_, hm⟩

/-! ## Sanity 1: the surrounding predicate is inhabited (known orbit, Bremner's square)

Bremner's `7/9` square rotated by 180°, so that its two non-square cells sit at `A` and `F`:

```
222121   527²   205²
  23²    425²  360721
 565²    289²   373²
```
Magic sum `541875 = 3 · 425²`.
-/

def bremner : Sq3 :=
  ofCells 222121 (527*527) (205*205)
          (23*23) (425*425) 360721
          (565*565) (289*289) (373*373)

theorem bremner_magic : IsMagic3 bremner 541875 := by
  unfold IsMagic3 bremner ofCells; decide

theorem bremner_pos : AllPositive bremner := by
  unfold AllPositive bremner ofCells; decide

theorem bremner_distinct : PairwiseDistinct bremner := by
  unfold PairwiseDistinct bremner ofCells; decide

theorem bremner_A_not_square : ¬ IsIntSquare 222121 :=
  not_isIntSquare_of_between 222121 471 (by decide) (by decide) (by decide)

theorem bremner_F_not_square : ¬ IsIntSquare 360721 :=
  not_isIntSquare_of_between 360721 600 (by decide) (by decide) (by decide)

/-- Exact `7/9`: the square cells of `bremner` are precisely `B C D E G H J`. -/
theorem bremner_exact_mask : ExactlyMaskSquares maskBCDEGHJ bremner := by
  unfold ExactlyMaskSquares
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h bremner_A_not_square⟩
  · exact ⟨fun _ => ⟨527, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨205, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨23, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨425, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h bremner_F_not_square⟩
  · exact ⟨fun _ => ⟨565, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨289, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨373, rfl⟩, fun _ => by decide⟩

/-- The FormalConjectures-style predicate is satisfiable for the known orbit: the
definitions are not vacuous. -/
theorem known_orbit_inhabited : ∃ m : Sq3, PosDistinctMagicWithMask maskBCDEGHJ m := by
  refine ⟨bremner, bremner_pos, bremner_distinct, ⟨541875, bremner_magic⟩, ?_⟩
  intro i j h
  exact ((bremner_exact_mask i j).mp h)

/-! ## Sanity 2: the open mask is one cell away from a realized configuration

Centre `845²`, offsets `x = 205656`, `y = 507000`. Six of the seven `ACDEFGJ` cells are
squares (`A = 959², C = 455², D = 37², E = 845², G = 1105², J = 713²`); only `F` fails.
-/

def nearMiss : Sq3 :=
  ofCells (959*959) 1015369 (455*455)
          (37*37) (845*845) 1426681
          (1105*1105) 412681 (713*713)

theorem nearMiss_magic : IsMagic3 nearMiss (3 * (845*845)) := by
  unfold IsMagic3 nearMiss ofCells; decide

theorem nearMiss_pos : AllPositive nearMiss := by
  unfold AllPositive nearMiss ofCells; decide

theorem nearMiss_distinct : PairwiseDistinct nearMiss := by
  unfold PairwiseDistinct nearMiss ofCells; decide

theorem nearMiss_F_not_square : ¬ IsIntSquare 1426681 :=
  not_isIntSquare_of_between 1426681 1194 (by decide) (by decide) (by decide)

/-- `nearMiss` satisfies every requirement of `OpenSevenOfNineOrbitExists` except
squareness of `F`; in particular it is not itself a solution. -/
theorem nearMiss_six_of_seven :
    AllPositive nearMiss ∧ PairwiseDistinct nearMiss ∧ Magic3 nearMiss ∧
    IsIntSquare (nearMiss 0 0) ∧ IsIntSquare (nearMiss 0 2) ∧ IsIntSquare (nearMiss 1 0) ∧
    IsIntSquare (nearMiss 1 1) ∧ IsIntSquare (nearMiss 2 0) ∧ IsIntSquare (nearMiss 2 2) ∧
    ¬ IsIntSquare (nearMiss 1 2) :=
  ⟨nearMiss_pos, nearMiss_distinct, ⟨_, nearMiss_magic⟩,
   ⟨959, rfl⟩, ⟨455, rfl⟩, ⟨37, rfl⟩, ⟨845, rfl⟩, ⟨1105, rfl⟩, ⟨713, rfl⟩,
   nearMiss_F_not_square⟩

end OpenProblems.SevenOfNine
