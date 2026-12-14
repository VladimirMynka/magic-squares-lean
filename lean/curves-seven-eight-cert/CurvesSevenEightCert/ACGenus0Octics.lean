import Std

namespace Wave6S
open Lean.Grind
set_option maxHeartbeats 6000000
variable {K : Type} [CommRing K]

theorem contactBudget (m other : Nat) (hm : 1 ≤ m)
    (ho : 1 ≤ other) (hc : 4 + 2*m + other ≤ 8) : m = 1 ∧ other ≤ 2 := by
  omega

theorem repeatedBudget (r s : Nat) (hr : 4 ≤ r) (hs : 4 ≤ s)
    (h : r+s = 8) : r = 4 ∧ s = 4 := by omega

def res (a b c d e f : K) := (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

theorem commonRoot (a b c d e f t : K)
    (h : a*t^2+b*t+c=0) (k : d*t^2+e*t+f=0) :
    res a b c d e f = 0 := by
  unfold res
  grind

def A (s : K) := -2*s^2-5*s-1
def B (s : K) := -3*s^2+16*s+3
def C (s : K) := s^2-3*s-6

theorem contactResultant (s : K) :
    res (A s) (s^2*B s) (s^4*C s) (C s) (s^3*B s) (s^6*A s) =
      4*s^8*(s-1)^4*(s+1)^2*(s+3)^2*(s^2+3*s+36)*(4*s^2+3*s+1) := by
  unfold res A B C
  grind

theorem exceptional (d : K) :
    (d+81)^2-18^2*21 = d^2+162*d-243 := by grind

theorem otherQuadratics (s : K) :
    4*(s^2+3*s+36)=(2*s+3)^2+135 ∧
    16*(4*s^2+3*s+1)=(8*s+3)^2+7 := by grind

theorem repeatedQuadratic (c : K) :
    (3*c-2)^2-5=9*c^2-12*c-1 := by grind

end Wave6S
