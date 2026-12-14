import Std

namespace Wave6S
open Lean.Grind
set_option maxHeartbeats 6000000
variable {K : Type} [CommRing K]

def quartic (x : K) := x^4-64*x^3-336*x^2-544*x+1024

theorem descent (x : K) :
    quartic x + 1904 = (x-2)*(x^3-62*x^2-460*x-1464) := by
  unfold quartic
  grind

theorem witness :
    (25 : Int)^4 * 1024 - 544*16*25^3 - 336*16^2*25^2 -
      64*16^3*25 + 16^4 = 34*2448^2 := by decide

theorem reciprocal (s t : K) (h : s^2=1) :
    let a := t+8*s
    let b := 3*t
    let d := 4*s-t
    let u := 16+8*s*t
    let v := 48
    let w := 4*s*t-16
    t*(u^2+v^2)^2 = 1024*t*(a^2+d^2)^2 ∧
    16*(u^2+w^2)^2 = 1024*(a^2+b^2)^2 ∧
    t*4*u*v*(u^2-v^2) = -1024*s*4*a*b*(a^2-b^2) := by
  grind

theorem residueFive :
    (∀ x y : Fin 5, (y.val^2)%5 =
      (x.val*(x.val^4+x.val^3+4*x.val^2+x.val+4))%5 →
      x.val = 0 ∨ x.val = 1) ∧
    (∀ x y : Fin 5, (y.val^2)%5 =
      (3*x.val*(x.val^4+x.val^3+4*x.val^2+x.val+4))%5 →
      x.val = 0 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) := by decide

end Wave6S
