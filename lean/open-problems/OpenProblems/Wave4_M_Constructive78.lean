import Std
namespace Wave4M
open Lean.Grind
set_option maxHeartbeats 6000000

theorem supports (r a b s : Nat) (hr : 2 ≤ r) (hr' : r ≤ 4)
    (ha : a ≤ 2) (hb : b ≤ a) (hs : s ≤ 1) (h : r+a+b+s = 7) :
    (r,a,b,s) = (2,2,2,1) ∨ (r,a,b,s) = (3,2,2,0) ∨
    (r,a,b,s) = (3,2,1,1) ∨ (r,a,b,s) = (4,2,1,0) ∨
    (r,a,b,s) = (4,2,0,1) ∨ (r,a,b,s) = (4,1,1,1) := by
  simp only [Prod.mk.injEq]
  omega

variable {K : Type} [Field K] [IsCharP K 0]
def Magic (a b c d e f g h j : K) : Prop :=
  a+b+c = 3*e ∧ d+e+f = 3*e ∧ g+h+j = 3*e ∧
  a+d+g = 3*e ∧ b+e+h = 3*e ∧ c+f+j = 3*e ∧
  a+e+j = 3*e ∧ c+e+g = 3*e

theorem ac (x u v : K) (hu : u^2 = 2+4*x^2) (hv : v^2 = 1+x^2) :
    Magic (4*x^4+4*x^3+7*x^2+2*x+3) ((2*x*v)^2)
      (4*x^4-4*x^3+7*x^2-2*x+3) (((1-x)*u)^2) ((u*v)^2)
      (((1+x)*u)^2) ((2*x^2+x+1)^2) ((2*x^2+2)^2) ((2*x^2-x+1)^2) ∧
    (4*x*u*v)^2 = (4*x^2)*(4*x^2+2)*(4*x^2+4) := by
  unfold Magic
  grind

theorem aj (x u v : K) (hu : u^2 = 1+9*x^2) (hv : v^2 = 1+x^2) :
    Magic (9*x^4+6*x^3+10*x^2-2*x+1) (((1-x)*u)^2)
      ((3*x^2+2*x+1)^2) (((3*x+1)*v)^2) ((u*v)^2)
      (((3*x-1)*v)^2) ((3*x^2-2*x+1)^2) (((1+x)*u)^2)
      (9*x^4-6*x^3+10*x^2+2*x+1) ∧
    (9*x*u*v)^2 = (9*x^2)*(9*x^2+1)*(9*x^2+9) := by
  unfold Magic
  grind

theorem bd (x u v : K) (hu : u^2 = 2*x^2-2) (hv : v^2 = 1+x^2) :
    Magic ((u*v)^2) (-4*x^3+4*x^2+4*x+4) ((x^2+2*x-1)^2)
      (4*x^3+4*x^2-4*x+4) ((x^2+1)^2) (((x-1)*u)^2)
      ((x^2-2*x-1)^2) (((x+1)*u)^2) ((2*v)^2) ∧
    (2*x*u*v)^2 = (2*x^2)*(2*x^2-2)*(2*x^2+2) := by
  unfold Magic
  grind

omit [IsCharP K 0] in
theorem remainder (a b c t r : K) :
    (a+b*t+c*(t^2+r))^2 = a^2-r*b^2+2*a*b*t+
      (t^2+r)*(b^2+2*c*(a+b*t)+c^2*(t^2+r)) := by grind

theorem etaleSquare (m n r : K) (h : 2*m*n = 0) :
    m = 0 ∧ m^2-r*n^2 = -r*n^2 ∨ n = 0 ∧ m^2-r*n^2 = m^2 := by grind

omit [IsCharP K 0] in
theorem companion (m n : K) :
    2*(2*m)^4-20*(2*m)^2*n^2+32*n^4 =
    16*(2*m^4-5*m^2*n^2+2*n^4) := by grind

def residues (a b c : Nat) : Bool :=
  (List.range 8).all fun m => (List.range 8).all fun n =>
    (m%2 == 0 && n%2 == 0) || (List.range 8).all fun w =>
    w^2%8 != (a*m^4+b*m^2*n^2+c*n^4)%8

theorem ajDescent : residues 2 3 2 = true := by decide

theorem oddFirst :
    ((List.range 8).all fun m => (List.range 8).all fun n =>
      m%2 == 0 || (List.range 8).all fun w =>
      w^2%8 != (2*m^4+4*m^2*n^2)%8) = true := by decide

def count (a b p : Nat) : Nat :=
  1 + ((List.range p).flatMap fun x => (List.range p).filter fun y =>
    y^2 % p == x*(x^2+a*x+b) % p).length

theorem orders : count 0 1 5 = 4 ∧ count 0 3 7 = 8 ∧
    count 10 9 5 = 8 ∧ count 10 9 7 = 8 := by decide

#print axioms supports
#print axioms ac
#print axioms aj
#print axioms bd
#print axioms remainder
#print axioms etaleSquare
#print axioms companion
#print axioms ajDescent
#print axioms oddFirst
#print axioms orders
end Wave4M
