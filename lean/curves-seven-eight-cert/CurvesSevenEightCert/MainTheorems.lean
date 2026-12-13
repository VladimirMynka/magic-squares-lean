import CurvesSevenEightCert.HourglassP2
import CurvesSevenEightCert.SevenNineAll8
import CurvesSevenEightCert.EightNineCurves
import CurvesSevenEightCert.OcticsTree

namespace CurvesSevenEightCert

def Aperture (D m d : Nat) : Prop :=
  D = m + 2*d ∧ m%2 = 0 ∧ 2 ≤ d

theorem sevenCases {D m d : Nat} (h : Aperture D m d) (low : D < 8) :
    (D = 4 ∧ d = 2 ∧ m = 0) ∨
    (D = 6 ∧ ((d = 2 ∧ m = 2) ∨ (d = 3 ∧ m = 0))) := by
  unfold Aperture at h
  omega

theorem octicCases {m d : Nat} (h : Aperture 8 m d) :
    (m = 0 ∧ d = 4) ∨ (m = 2 ∧ d = 3) ∨ (m = 4 ∧ d = 2) := by
  unfold Aperture at h
  omega

theorem sevenOrbits :
    StrategicB.reps.map (fun p => (StrategicB.orbit p).length) =
      [8,4,4,8,2,4,4,2] := StrategicB.burnside.2.1

theorem hourglassUnits (n X a b c d : Int)
    (hx : 0 < X) (hy : X < 2*n)
    (hu : a*a - 2*b*b = 1) (hv : c*c - 2*d*d = 1)
    (he : a*(2*n-X) = 2*n+X) (hf : c*X = 4*n-X) : X = n :=
  Hourglass.nodal_rigidity n X a b c d hx hy hu hv he hf

theorem endpointCubic (c : Int) (unit : c%3 ≠ 0) : (3*c*2)%9 ≠ 0 :=
  StrategicF.Endpoint.cubicObstruction c unit

open StrategicE
theorem eightOrbits : eight.map (fun r => (orbit r).length) = [4,4,1] :=
  burnside.2.1

open StrategicE.SecondOrder
def Obstructed (i : Nat) : Prop := cert lifts[i]! = true

theorem fourObstructions :
    Obstructed 0 ∧ Obstructed 1 ∧ Obstructed 2 ∧ Obstructed 3 :=
  ⟨obstructionI, obstructionII, obstructionIII, obstructionIV⟩

theorem eightBound {N m d : Nat} (h : Aperture N m d) (excluded : 10 < N) :
    N%2 = 0 ∧ 12 ≤ N ∧ 24 ≤ 2*N ∧ (d = 2 → 8 ≤ m) :=
  degLower N m d h.1 h.2.1 excluded

end CurvesSevenEightCert
