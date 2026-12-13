import SixOfNineCert.SixNineK3
import SixOfNineCert.Genus7Empty
import SixOfNineCert.F9Multiples
import SixOfNineCert.AdjacentBridge

namespace SixOfNineCert

def GenusSevenPoint : Prop :=
  ∃ u v w : Int, (u ≠ 0 ∨ v ≠ 0) ∧ w * w = Genus7.Hhom u v

theorem genusSevenEmpty : ¬ GenusSevenPoint :=
  Genus7.abdefhjGenus7RationalPointsClassified

theorem strongerDescent {r c l w : Int} (hc : c ≠ 0)
    (h : r^2 + l^2 = 2*c^2) (hw : w^2 = Genus7.Qhom (r^2) (c^2)) :
    False :=
  Genus7.P1.conic_empty hc h hw

open F9

def ExceptionalMultiplesOnly : Prop :=
  ∀ n : Int, n ≠ 0 → n ≠ 1 → n ≠ -1 →
    ∀ x s : Rat, zsmul aF9 n G = .affine x s → ¬ DegenerateAt x s

theorem multiples (small : P3.DescentInput) (large : P3.HeightInput) :
    ExceptionalMultiplesOnly ∧ DegenerateAt 2 2 ∧ DegenerateAt 2 (-2) :=
  ⟨P3.reduction small large, degenerate_at_G, degenerate_at_neg_G⟩

theorem smallRange :
    P3.certificates.map Prod.fst = (List.range 16).map (· + 2) ∧
    P3.certificates.all P3.verify = true :=
  P3.finite_data

variable {S : Type} [Lean.Grind.CommRing S]

theorem aperture (t : S) :
    Atlas.L t ^ 2 = Atlas.C t ^ 2 - Atlas.K t ∧
    Atlas.Rr t ^ 2 = Atlas.C t ^ 2 + Atlas.K t :=
  ⟨(Atlas.conic t).1, (Atlas.conic t).2.1⟩

theorem splitChange (A B x y r : S) (h : y^2 = Atlas.cub A B x) :
    (r^3*y)^2 = Atlas.cub (r^2*A) (r^2*B) (r^2*x) :=
  Atlas.twist A B x y r h

open Bridge

theorem adjacent (w h k : S) (hw : w^2 = Bridge.F h)
    (hk : k*D h^2 = (2+h)*D h^2 - 2*(1+h)*N h^2) :
    2*w^2 = (2+h+k)*D h^2 ∧ 2*(1+h)*N h^2 = (2+h-k)*D h^2 :=
  seventh w h k hw hk

theorem quotientModel (x : S) :
    Bridge.F (8*x+5) = 4096*(4*Bridge.P x+x^4) :=
  (integralModel x).1

theorem dyadicExclusion :
    !possible.contains ab ∧ !possible.contains (mul (3,0,0,2) (3,0,0,1)) :=
  ⟨dyadic.2.1, dyadic.2.2.2⟩

open Bridge.Cover

theorem quarticData :
    (List.range 34).foldl reduceRows rows = [0,0,0,0] ∧
    rows.length = 34 ∧ count13 7 = 180 ∧ count13 5 = 148 :=
  ⟨selmerMatrix.1, selmerMatrix.2, reduction13.1, reduction13.2.1⟩

end SixOfNineCert
