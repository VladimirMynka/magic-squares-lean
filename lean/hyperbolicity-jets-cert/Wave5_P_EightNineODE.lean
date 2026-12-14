import Std
namespace Wave5P
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def chi (m k : Nat) : Int :=
  ((List.range (k+1)).map fun j =>
    let n : Int := (m-3*j : Nat)
    let b : Int := 1 - 2*(j:Int)
    (n+1)*(32 + 16*(b*b+2*b*(1-n))) +
      (n+1)*n*((n-1)*128-(n+2)*256)/6).sum

def mult (m k w b : Nat) :=
  min (min k w) (min b ((m-b)/2)) + 1 - (m-w-b)

theorem indexRange (m k w b j : Nat) (hb : b ≤ m) :
    (j ≤ k ∧ j ≤ w ∧ j ≤ b ∧ b+2*j ≤ m ∧ m ≤ w+b+j) ↔
    (m-w-b ≤ j ∧ j ≤ min (min k w) (min b ((m-b)/2))) := by omega
#print axioms indexRange

def gain (m : Nat) (a : Nat → Nat → Nat) :=
  ((List.range m).map fun w =>
    ((List.range (m-w)).map fun i =>
      (2*i+1)*(a w (w+i+1) - (if i ≤ w then a w (w-i) else 0))).sum).sum

def checkInv (m k : Nat) (x : Int) (g n : Nat) :=
  3*k ≤ m && m > 4 && chi m k == x && gain m (mult m k) == g &&
    x + 96*(g:Int) == (n:Int) && n > 0

theorem original : checkInv 205 58 (-2044380208) 21300173 436400 = true := by decide +kernel
#print axioms original
theorem smaller : checkInv 176 55 (-1112516160) 11590827 203232 = true := by decide +kernel
#print axioms smaller
theorem early : checkInv 172 57 (-1014616272) 10571805 277008 = true := by decide +kernel
#print axioms early

def geom (m d : Nat) :=
  let z := 2^80
  (z^(d*(m/d+1))-1)/(z^d-1)

def row (m w : Nat) :=
  let z := 2^80
  let r := (z^(w+1)-1)*(z^(w+2)-1)*(z^(w+3)-1)/((z-1)*(z^2-1)*(z^3-1))
  r * geom m 1 * geom m 2

def ggMult (m w b : Nat) :=
  let a := row m w
  let read := fun i => if i ≤ m then (a >>> (80*(m-i))) % (2^80) else 0
  read b + read (3*b+3) - read (2*b+1) - read (2*b+2)

def ggChi (m : Nat) : Int :=
  let f := [geom m 1, geom m 2, geom m 3]
  let r := (f.foldl (· * ·) 1)^2
  let l := (f.map fun y => y-1).sum
  let q := (f.map fun y => y*(y-1)).sum
  let read := fun x => (((x >>> (80*m)) % (2^80) : Nat) : Int)
  80*read r - 128*read (r*l) + 64*read (r*l*l) - 192*read (r*q)

def checkGG (m nodes : Nat) (x : Int) (g n : Nat) :=
  m > 9 && 9*(m+1)^8 < 2^80 && ggChi m == x && gain m (ggMult m) == g &&
    x + (nodes:Int)*g == (n:Int) && n > 0

theorem thirdA : checkGG 70 96 (-7700821856) 80229624 1222048 = true := by decide +kernel
#print axioms thirdA
theorem thirdB : checkGG 109 80 (-117058830976) 1465502258 181349664 = true := by decide +kernel
#print axioms thirdB
theorem thirdC : checkGG 216 64 (-9398677543408) 146879930789 1638027088 = true := by decide +kernel
#print axioms thirdC

theorem valuation (j q a l : Int) (hj : 1 ≤ j) (hq : 1 ≤ q)
    (hl : 0 ≤ l) (ha : l ≤ a) (he : 24 ≤ a + 2*l) :
    2*(16*j - 24 + 8*min j q) ≤ (a+24)*j - 48 + 2*l*q := by
  have h8 : 8 ≤ a := by omega
  by_cases h : j ≤ q
  · rw [show min j q = j by omega]
    have h₁ := Int.mul_nonneg (show 0 ≤ a+2*l-24 by omega) (show 0 ≤ j by omega)
    have h₂ := Int.mul_nonneg hl (show 0 ≤ q-j by omega)
    grind
  · rw [show min j q = q by omega]
    have h₁ := Int.mul_nonneg (show 0 ≤ a+2*l-24 by omega) (show 0 ≤ q by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ a-8 by omega) (show 0 ≤ j-q by omega)
    grind
#print axioms valuation

theorem crossing (j q : Int) (hj : 1 ≤ j) (hq : 1 ≤ q) :
    32*j - 48 + 8*min (2*j) q =
      2*(16*j - 24 + 4*min (2*j) q) ∧
    (16*j - 24 + 4*min (2*j) q ≥ -4) ∧
    (16*j - 24 + 4*min (2*j) q < 0 ↔ j = 1 ∧ q = 1) := by omega
#print axioms crossing

theorem transfer (N d e b A : Int) (he : 0 < e) (hd : e*d = 2*N)
    (h : 4*d ≤ 612*b) (ha : e*b ≤ A) : 2*N ≤ 153*A := by
  have h₁ := Int.mul_nonneg (show 0 ≤ e by omega) (show 0 ≤ 612*b - 4*d by omega)
  grind
#print axioms transfer

theorem wronskian (a b u v x y : Int) :
    (a*x^4)*(v*x^5+4*b*x^3*y) - (b*x^4)*(u*x^5+4*a*x^3*y) =
      (a*v-b*u)*x^9 := by grind
#print axioms wronskian

theorem principal (a b u v c e p q r : Int) :
    a*p^4 * (v*q*p^4 + 4*b*p^3*r + p*(2*v*p^3*q+e*p^4)) -
    b*p^4 * (u*q*p^4 + 4*a*p^3*r + p*(2*u*p^3*q+c*p^4)) =
    3*(a*v-b*u)*p^8*q + (a*e-b*c)*p^9 := by grind
#print axioms principal

theorem pole (m d k : Nat) (h : m = 4*d + 9*k) :
    2*(2*d+4*k)+k = m := by omega
#print axioms pole
end Wave5P
