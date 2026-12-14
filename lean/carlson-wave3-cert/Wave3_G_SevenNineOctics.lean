import Std
namespace Wave3G
open Lean.Grind
set_option maxHeartbeats 4000000

theorem distinctMisses (other m : Nat) (ho : 2 ≤ other) (hm : 1 ≤ m)
    (h : 4+2*m+other-1 ≤ 8) : m = 1 := by omega

theorem opposition (n same : Nat) (hn : n = 2 ∨ n = 3)
    (h : 6+2*same+n-1 ≤ 8) : same = 0 := by omega

variable {K : Type} [Field K] [IsCharP K 0]

theorem fourthPower (a b e : K) (ha : a ≠ 0) (_hb : b ≠ 0) (he : e ≠ 0)
    (h0 : 2*a*a*b = (a+b)*e)
    (h1 : (2*b-a)*e = 0)
    (h2 : (b*(b-a)+e)^4 = (b*(b-a))^4) : False := by
  have h3 : a = 2*b := by grind
  have h4 : 3*e = 8*b^2 := by
    have : b*(3*e-8*b^2) = 0 := by grind
    grind
  have : 544*b^8 = 0 := by grind
  grind

theorem coefficient (x p q r k : K) (hx : x ≠ 0) (hp : p ≠ 0)
    (h : 2*x*p = -3*x*q) (h' : -3*x*p = 2*x*r)
    (hc : k*r = -p^2) (hm : q-k = x^2+2*p) :
    3*q = -2*p ∧ 3*x^2 = -10*p := by
  have hq : 3*q = -2*p := by
    have : x*(3*q+2*p) = 0 := by grind
    grind
  have hr : 2*r = -3*p := by
    have : x*(2*r+3*p) = 0 := by grind
    grind
  have hk : 3*k = 2*p := by
    have : p*(3*k-2*p) = 0 := by grind
    grind
  grind

theorem cyclicProduct (p q r u v w : K) (hp : p*q*r ≠ 0)
    (h : u*v*w = p*q*r) (hu : 3*u = -2*p)
    (hv : 3*v = -2*q) (hw : 3*w = -2*r) : False := by
  have : 35*(p*q*r) = 0 := by grind
  grind

theorem zeroSum (a b B C : K) (hb : b ≠ 0) (hB : B ≠ 0)
    (hc : C = -B) (hs : a+C = 2*(b+B))
    (h : 3*(a*C) = -2*(b*B)) (ht : 3*(b+B)^2 = -10*(b*B)) : False := by
  have ha : 3*a = 2*b := by
    have : B*(3*a-2*b) = 0 := by grind
    grind
  have : 95*b^2 = 0 := by grind
  grind

#print axioms distinctMisses
#print axioms opposition
#print axioms fourthPower
#print axioms coefficient
#print axioms cyclicProduct
#print axioms zeroSum

theorem cycleImpossible (n : Nat) (hn : n = 7) (h : 2*n ≤ 4*3) : False := by omega

theorem supportBounds (a b s r : Nat) (ha : a ≤ 2) (hb : b ≤ a)
    (hs : s ≤ 1) (hr : r ≤ 4) (h : a+b+s+r = 7) :
    2 ≤ r ∧ 1 ≤ a ∧ (s = 1 ∨ a = 2) := by omega

theorem doubleNode (m j : Nat) (hj : 0 < j) (hm : 4*j ≤ m)
    (hu : m ≤ 4) : m = 4 ∧ j = 1 := by omega

theorem oddUnit (a : Nat) (ha : a%2 = 1) : a^2%8 = 1 := by
  let k := a / 2
  have he : a = 2*k+1 := by unfold k; omega
  have ht : a^2 = 4*(k*(k+1))+1 := by grind
  have hp : k*(k+1)%2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    have : k%2 = 0 ∨ k%2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  omega

theorem farResidue (a b : Nat) (ha : a%8 = 0) (hb : b%8 = 1)
    (c : Nat) (hc : c%8 = 0) : (a+7*b+c)%8 = 7 := by omega

theorem doubledValuation (u v : Int) (hu : u ≤ v-3) : u-2 ≤ v-3 ∧
    4*u-(2+u+2*u) = u-2 := by omega

#print axioms cycleImpossible
#print axioms supportBounds
#print axioms doubleNode
#print axioms oddUnit
#print axioms farResidue
#print axioms doubledValuation

theorem repeatedParity (d e : Nat) (h : d+e = 8) (hd : 4 ≤ d)
    (he : 4 ≤ e) (hp : d%2 = 7%2) : False := by omega

theorem repeatedRatio (a k m n : K) (ha : a ≠ 0) (hne : a ≠ 1)
    (hk : 4*k = -2*a*(a+1)) (hn : k*n = -a^2)
    (hm : m = a^2*n)
    (hd : 4*a*m-2*a*(a+1)*n = (2*a-2)*m*n) :
    3*a = -1 ∧ 9*m = -1 := by
  have hn' : (a+1)*n = 2*a := by
    have : a*((a+1)*n-2*a) = 0 := by grind
    grind
  have hn0 : n ≠ 0 := by grind
  have h : (3*a+1)*(a-1) = 0 := by
    have : a*n*((3*a+1)*(a-1)) = 0 := by grind
    grind
  grind

theorem discriminant (c d : K) (h : 3*(c+d) = 4) (hp : 9*(c*d) = -1) :
    (3*c-2)^2 = 5 := by grind

#print axioms repeatedParity
#print axioms repeatedRatio
#print axioms discriminant

omit [IsCharP K 0] in
theorem reciprocalPfaffian (a b c d e f A B C D E F : K)
    (ha : a*A = 1) (hb : b*B = 1) (hc : c*C = 1)
    (hd : d*D = 1) (he : e*E = 1) (hf : f*F = 1)
    (hp : A*F-B*E+C*D = 0) : b*c*d*e-a*c*d*f+a*b*e*f = 0 := by
  have t : a*b*c*d*e*f*(A*F-B*E+C*D) =
      (a*A)*(f*F)*b*c*d*e-(b*B)*(e*E)*a*c*d*f+(c*C)*(d*D)*a*b*e*f := by grind
  rw [ha,hb,hc,hd,he,hf,hp] at t
  grind

omit [IsCharP K 0] in
theorem plucker (a b c d e f g h : K) :
    (a*d-b*c)*(e*h-f*g)-(a*f-b*e)*(c*h-d*g)+(a*h-b*g)*(c*f-d*e) = 0 := by grind

theorem polarSquare (h b s t : K) (hb : b ≠ 0) (hs : 2*b*s^2 = -h) :
    2*h*(-h^2*b)*t^2 = (2*h*b*s*t)^2 := by grind

theorem aePolar :
    (2 : Int)*(-24*4+3*16-48)*(-24*3*48) = 2*576^2 := by decide

theorem twoNotSquarePrimitive (a b : Nat) (h : a^2 = 2*b^2)
    (hp : a%2 = 1 ∨ b%2 = 1) : False := by
  have ha : a%2 = 0 := by
    apply Classical.byContradiction
    intro hn
    have := oddUnit a (by omega)
    omega
  have h4 : a^2%4 = 0 := by
    have ht : a = 2*(a/2) := by omega
    have : a^2 = 4*((a/2)^2) := by grind
    omega
  have := oddUnit b (by omega)
  omega

#print axioms reciprocalPfaffian
#print axioms plucker
#print axioms polarSquare
#print axioms aePolar
#print axioms twoNotSquarePrimitive

def Magic (a b c d e f g h j : K) : Prop :=
  a+b+c = 3*e ∧ d+e+f = 3*e ∧ g+h+j = 3*e ∧
  a+d+g = 3*e ∧ b+e+h = 3*e ∧ c+f+j = 3*e ∧
  a+e+j = 3*e ∧ c+e+g = 3*e

theorem abOctic (t u v : K) (hu : u^2 = 1+4*t^2) (hv : v^2 = t^2-2) :
    Magic (1+10*t+5*t^2+4*t^3+4*t^4) (4-4*t+17*t^2+20*t^3+4*t^4)
      ((u*v)^2) (((1+2*t)*v)^2) (((1+t)*u)^2) ((2+3*t+2*t^2)^2)
      (((2+t)*u)^2) (((1-2*t)*v)^2) ((1-3*t-2*t^2)^2) := by
  unfold Magic
  grind

theorem beOctic (t u v : K) (hu : u^2 = 25-32*t^2) (hv : v^2 = 4*t^2-2) :
    Magic (((1+2*t)*u)^2) (100+40*t-220*t^2+64*t^3+256*t^4)
      (((5+4*t)*v)^2) (((5+8*t)*v)^2) (25+20*t-28*t^2+32*t^3+64*t^4)
      (((2+2*t)*u)^2) ((10+6*t-8*t^2)^2) ((u*v)^2) ((5-6*t-16*t^2)^2) := by
  unfold Magic
  grind

theorem abQuotient (t u v : K) (hu : u^2 = 1+4*t^2) (hv : v^2 = t^2-2) :
    (4*t*u*v)^2 = (4*t^2)*(4*t^2-8)*(4*t^2+1) := by grind

theorem beLocal (a : Nat) (ha : a%2 = 1) :
    (a^2+6)%8 = 7 ∧ (25+6*a^2)%8 = 7 := by
  have := oddUnit a ha
  omega

def countCubic (p : Nat) : Nat :=
  1 + ((List.range p).flatMap fun x => (List.range p).filter fun y =>
    y^2 % p == x*(x+8*p-8)*(x+1) % p).length

theorem abOrders : countCubic 5 = 8 ∧ countCubic 7 = 8 := by decide

theorem descentThree :
    ((List.range 9).all (fun a => (List.range 9).all (fun b =>
      a%3 == 0 || (List.range 9).all (fun w =>
        w^2%9 != (3*a^4+14*a^2*b^2+27*b^4)%9)))) = true ∧
    ((List.range 9).all (fun a => (List.range 9).all (fun b =>
      b%3 == 0 || (List.range 9).all (fun w =>
        w^2%9 != (27*a^4+14*a^2*b^2+3*b^4)%9)))) = true := by decide

#print axioms abOctic
#print axioms beOctic
#print axioms abQuotient
#print axioms beLocal
#print axioms abOrders
#print axioms descentThree

theorem beQuotient (t w : K) (hw : w^2 = (25-32*t^2)*(4*t^2-2)) :
    (16*t*w)^2 = (-32*t^2)*(-32*t^2+16)*(-32*t^2+25) := by grind

theorem abProduct (t w : K) (hw : w^2 = (1+4*t^2)*(t^2-2)) :
    (4*t*w)^2 = (4*t^2)*(4*t^2-8)*(4*t^2+1) := by grind

theorem beDescent :
    (List.range 8).all (fun a => (List.range 8).all (fun b =>
      (List.range 8).all (fun w =>
        (a%2 == 0 || w^2%8 != (2*a^4+41*a^2*b^2+200*b^4)%8) &&
        (b%2 == 0 || w^2%8 != (8*a^4+41*a^2*b^2+50*b^4)%8)))) = true := by decide

theorem beThree :
    ((List.range 9).all (fun a => (List.range 9).all (fun b =>
      a%3 == 0 || (List.range 9).all (fun w =>
        w^2%9 != (3*a^4+8*a^2*b^2+27*b^4)%9)))) = true ∧
    ((List.range 9).all (fun a => (List.range 9).all (fun b =>
      b%3 == 0 || (List.range 9).all (fun w =>
        w^2%9 != (27*a^4+8*a^2*b^2+3*b^4)%9)))) = true := by decide

def countBE (p : Nat) : Nat :=
  1 + ((List.range p).flatMap fun x => (List.range p).filter fun y =>
    y^2 % p == x*(x+16)*(x+25) % p).length

theorem beOrders : countBE 7 = 8 ∧ countBE 11 = 16 := by decide

#print axioms beQuotient
#print axioms abProduct
#print axioms beDescent
#print axioms beThree
#print axioms beOrders
end Wave3G
