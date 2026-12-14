import Std
set_option Elab.async false
namespace Wave6Q

theorem edge (a b k : Nat) (ha : a % 2 = 0) (hb : b % 2 = 0)
    (degree : 10 = a+b+4*k) : a % 4 = 2 ∨ b % 4 = 2 := by omega
#print axioms edge

theorem adjacent (m d : Nat) (degree : 10 = m+2*d)
    (fibre : 4 ≤ d) : (m = 0 ∧ d = 5) ∨ (m = 2 ∧ d = 4) := by omega
#print axioms adjacent


theorem doubleInside (N b a : Nat) (parity : N % 4 = 0)
    (branch : b = 2 ∨ b = 6) (degree : N = b+2*a) : a % 2 = 1 := by omega
#print axioms doubleInside

theorem paritySupport (d a : Nat) (small : a ≤ 3) (evenCount : d % 2 = 1 → a = 9) :
    d % 2 = 0 := by omega
#print axioms paritySupport

theorem outside (ab ac bc : Nat) (ha : ab+ac ≤ 3)
    (hb : ab+bc ≤ 3) (hc : ac+bc ≤ 3) : ab+ac+bc+5 ≤ 9 := by omega
#print axioms outside

theorem seven (a d : Nat) (degree : 7 = a+2*d) (gon : d ≥ 2) :
    (a = 3 ∧ d = 2) ∨ (a = 1 ∧ d = 3) := by omega
#print axioms seven

theorem eight (a d : Nat) (degree : 8 = a+2*d) (gon : d ≥ 2) :
    (a = 4 ∧ d = 2) ∨ (a = 2 ∧ d = 3) ∨ (a = 0 ∧ d = 4) := by omega
#print axioms eight

theorem charges :
    2*52*24 = 4*128+4*200+212+324+36+1+611 ∧ 611*24 = 8*1833 := by decide
#print axioms charges

theorem orbit (N d e s r b H : Nat) (he : e ≤ 2*H) (hs : s ≤ 8)
    (hd : 2*N = e*d)
    (cases : d ≤ 310 ∨ 8*d ≤ 664*s ∨ (8*d ≤ 611*r*b ∧ e*(r*b) ≤ 24*H)) :
    2*N ≤ 1833*H := by
  rcases cases with h|h|⟨h,hb⟩
  · have := Nat.mul_le_mul he h
    omega
  · have := Nat.mul_le_mul he (show d ≤ 664 by omega)
    omega
  · have := Nat.mul_le_mul_left e h
    have w : e*(611*r*b) = 611*(e*(r*b)) := by grind
    have y : e*(8*d) = 8*(e*d) := by grind
    omega
#print axioms orbit

theorem rationalWindow (N e : Nat) (low : 10 ≤ N) (par : N % 2 = 0)
    (up : 2*N ≤ 1833*2) (covers : e = 1 ∨ e = 2 ∨ e = 4)
    (ten : N = 10 → e = 1) (bir : e = 1 → N ≠ 10)
    (dbl : e = 2 → N % 4 ≠ 0) (four : e = 4 → N ≥ 18) :
    12 ≤ N ∧ N ≤ 1832 ∧ (N = 12 → e = 1) ∧ (e = 2 → N ≥ 14) := by omega
#print axioms rationalWindow
open Lean.Grind
theorem oddParts {K : Type} [Field K] (x y c d k : K) (h : x ≠ y) (hk : k ≠ 0)
    (hx : d = k*x*c) (hy : d = k*y*c) : c = 0 ∧ d = 0 := by
  have hh : k*(x-y)*c = 0 := by grind
  grind
#print axioms oddParts

theorem progression {K : Type} [CommRing K] (f h : K) :
    (h*(f^2+2*f-1))^2 - (h*(f^2+1))^2 = 4*h^2*f*(f^2-1) ∧
    (h*(f^2+1))^2 - (h*(f^2-2*f-1))^2 = 4*h^2*f*(f^2-1) := by
  constructor <;> grind
#print axioms progression

theorem localUnits {K : Type} [CommRing K] (t : K) :
    (1-t^2)^2 - (1+t^2)^3 = -t^2*(5+2*t^2+t^4) ∧
    (1-t^2) - (1+t^2)^2 = -t^2*(3+t^2) := by
  constructor <;> grind
#print axioms localUnits
end Wave6Q
