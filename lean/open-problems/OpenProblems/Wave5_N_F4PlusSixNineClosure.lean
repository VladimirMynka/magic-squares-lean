import Std
namespace Wave5N
open Lean.Grind
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [IsCharP K 0]

def L (a b : K) := a^2-2*a*b-b^2
def M (a b : K) := a^2+b^2
def H (a b : K) := a^2+2*a*b-b^2
def gap (a b : K) := 4*a*b*(a^2-b^2)
def n (t : K) := t^3-t
def W (t X Y : K) := Y^2-X^3+3*t^2*X-t^2*(t^2+1)
def F (t x y : K) := x^2-1-t*y*(x^2-y^2)

section
omit [IsCharP K 0]
theorem progression (a b : K) :
    L a b ^ 2 = M a b ^ 2 - gap a b ∧ H a b ^ 2 = M a b ^ 2 + gap a b ∧
    2*M a b+L a b+H a b=4*a^2 ∧ H a b-L a b=4*a*b := by
  unfold L M H gap
  grind

theorem inverseConic (l m h : K) (e : l^2+h^2=2*m^2) :
    let A := 2*m+l+h
    let B := h-l
    L A B=4*A*l ∧ M A B=4*A*m ∧ H A B=4*A*h := by
  unfold L M H
  grind

theorem commonGap (a b d r : K) :
    gap a b-r^2*gap a d=4*a*(b*(a^2-b^2)-r^2*d*(a^2-d^2)) := by
  unfold gap
  grind

theorem symmetric (x y r : K) (hx : x ≠ 0) :
    x^3*(n (1/x)-r^2*n (y/x)) = -F (r^2) x y := by
  unfold n F
  grind

theorem congruent (t s r : K) :
    (n t)^4-r^2*((n t*s)^3-(n t)^2*(n t*s)) =
      (n t)^3*(n t-r^2*n s) := by
  unfold n
  grind

theorem forward (t x y : K) :
    let d := 1-t*y
    let a := t*(t-y)
    let b := t*(t^2-1)*x
    b^2*d-a^3+3*t^2*a*d^2-t^2*(t^2+1)*d^3 =
      t^2*(t^2-1)^2*F t x y ∧
    a-d=t^2-1 ∧ a-t^2*d=t*y*(t^2-1) := by
  unfold F
  grind

theorem backward (t X Y : K) :
    let d := t*(X-1)
    let a := X-t^2
    d*(Y^2-d^2)-t*a*(Y^2-a^2)=t*(t^2-1)*W t X Y ∧
    d-t*a=t*(t^2-1) ∧ t*(t*d-a)=X*t*(t^2-1) := by
  unfold W
  grind

theorem invariants (t : K) :
    -16*(4*(-3*t^2)^3+27*(t^2*(t^2+1))^2) = -432*t^4*(t^2-1)^2 ∧
    (-48*(-3*t^2))^3 = (-432*t^4)*(-6912*t^2) ∧
    -16*(4*((-1 : K)*(n t)^2)^3)=64*(n t)^6 ∧ (48*(n t)^2)^3=1728*64*(n t)^6 := by
  unfold n
  grind

theorem chord (t : K) :
    let m := -(t+2)
    let X := 3*t+4
    let Y := (t+1)*(t+8)
    W t t (t*(t-1))=0 ∧ W t (t^2) (t*(t^2-1))=0 ∧
    m*(t^2-t)= -t*(t^2-1)-t*(t-1) ∧ X=m^2-t-t^2 ∧
    Y=m*(t-X)-t*(t-1) ∧ W t X Y=0 ∧
    X-t^2=(t+1)*(4-t) ∧ t*(X-1)=3*t*(t+1) := by
  unfold W
  grind

theorem twist (r w : K) (e : w^2=r^4+1) : W (r^2) 0 (r^2*w)=0 := by
  unfold W
  grind

theorem bridge (a b d r : K) (e : gap a b=r^2*gap a d) :
    let R := M a b ^ 2
    let S := (r*M a d)^2
    let z := gap a b
    (r*L a d)^2=S-z ∧ (r*H a d)^2=S+z ∧
    2*R-S-z=2*R-(r*H a d)^2 ∧ 2*R-S+z=2*R-(r*L a d)^2 ∧
    2*S-R-z=2*S-H a b ^ 2 ∧ 2*S-R+z=2*S-L a b ^ 2 ∧
    R+S-2*z=L a b ^ 2+(r*L a d)^2 ∧ R+S+2*z=H a b ^ 2+(r*H a d)^2 := by
  unfold M gap at *
  unfold L H
  grind

theorem bremnerCurve (t : K) :
    let a := t+8
    let b := 3*t
    let d := 4-t
    2*M a b ^ 2-t*M a d ^ 2-gap a b =
      4*(2048-2112*t-128*t^2+208*t^3+66*t^4-t^5) := by
  unfold M gap
  grind
end

theorem bremner :
    let t : Int := 16
    let a := t+8*25
    let b := 3*t
    let d := 4*25-t
    2*a=9*b ∧ 4*d=7*b ∧ a=12*18 ∧ b=12*4 ∧ d=12*7 ∧
    5*(18^2+4^2)=4*425 ∧ 4*(18^2+7^2)=4*373 ∧
    25*18*4*(18^2-4^2)=4*138600 ∧
    2*425^2-373^2-138600=289^2 := by decide

theorem heights :
    (12-4-4-3 : Int)=1 ∧ (12-4-3-3 : Int)=2 ∧ (6-4-3 : Int)= -1 ∧
    (24-8-8-6 : Int)=2 ∧ (24-8-6-6 : Int)=4 ∧ (12-8-6 : Int)= -2 ∧
    (4*2-4 : Int)=4 ∧ (2*1-1 : Int)=1 := by decide

theorem saturation (i : Nat) (hi : 0<i) (e : 16*i*i=9*16*4/36) : i=1 := by
  by_cases h : i=1
  · exact h
  have h2 : 2 ≤ i := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 h2) h2
  omega

theorem torsion (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 ≤ 2-b) :
    12+12*a-4*b > 0 ∧ 24+12*a-8*b > 0 := by omega

-- A,B are four times the abscissae and C,D eight times the ordinates.
def Trace (t A C B D l h a b d : K) : Prop :=
  let j := 4*l^2-h^2*(A+B)
  let w := 2*l*(A*h^2-j)-C*h^3
  2*l*(B-A)=h*(D-C) ∧
  w*b=2*h*t*(j-4*h^2)*a ∧ (j-4*t^2*h^2)*b=t*(j-4*h^2)*d ∧
  b*(a^2-b^2)=t*d*(a^2-d^2)

section
omit [IsCharP K 0]
theorem twicePminusQ (t : K) :
    Trace t (-8*t) (-8*t*(t-1)) (4*t^2) (-8*t*(t^2-1))
      (t-t^2) (t+2) (8+20*t-t^2) (8-4*t-4*t^2) (-16-10*t-t^2) := by
  unfold Trace
  grind

theorem PminusTwiceQ (t : K) :
    Trace t (4*t) (8*t*(t-1)) (t^2) (-8*t-t^3)
      (8*t+t^2) (8-2*t) (64+80*t+44*t^2+t^3)
      (-64-80*t+4*t^2+5*t^3) (-64-32*t+16*t^2-t^3) := by
  unfold Trace
  grind

theorem PplusTwiceQ (t : K) :
    Trace t (4*t) (8*t*(t-1)) (t^2) (8*t+t^3)
      (t-4) 2 (t-8) (-3*t) (-4-t) := by
  unfold Trace
  grind

theorem boundary (t : K) :
    (t-1)*(t^2+2*t)=t*(t^2-1)+t*(t-1) ∧
    (t-1)^2+2*t-t^2=1 ∧ (t-1)*(-2*t-1)+t*(t-1)=1-t^2 := by grind

theorem congruentSections (t i : K) (hi : i^2= -1) :
    let m := n t
    (m^2)^2=(m*t)^3-m^2*(m*t) ∧
    (i*m^2)^2=(-m*t)^3-m^2*(-m*t) ∧
    (t^2+1)^2-4*m=(t^2-2*t-1)^2 := by
  unfold n
  grind

theorem gram (a b : K) :
    a^2-2*a*b+2*b^2=(a-b)^2+b^2 ∧
    (a+b)^2+(a-b)^2=2*(a^2+b^2) := by grind

theorem magic (e x y : K) :
    let a := e+x
    let b := e-x+y
    let c := e-y
    let d := e-x-y
    let f := e+x+y
    let g := e+y
    let h := e+x-y
    let j := e-x
    a+b+c=3*e ∧ d+e+f=3*e ∧ g+h+j=3*e ∧ a+d+g=3*e ∧
    b+e+h=3*e ∧ c+f+j=3*e ∧ a+e+j=3*e ∧ c+e+g=3*e := by grind
end

theorem componentBound (p : Nat) (hp : 1<p) (h : p ∣ 3) : p=3 := by
  obtain ⟨k,hk⟩ := h
  have hh : k ≤ 1 := by
    by_cases h2 : k ≤ 1
    · exact h2
    have := Nat.mul_le_mul hp (show 2 ≤ k by omega)
    omega
  have : k=0 ∨ k=1 := by omega
  rcases this with h0 | h1
  · simp [h0] at hk
  · simpa [h1] using hk.symm

theorem discriminants :
    (4^4 : Nat)=16*4^2 ∧ (3^2*2^2 : Nat)=6^2 ∧
    (3^2*2^4 : Nat)=16*3^2 ∧ (4*4 : Nat)=16 := by decide
omit [IsCharP K 0] in
theorem descent (t : K) :
    2048-2112*t-128*t^2+208*t^3+66*t^4-t^5 =
    (2-t)*(t^4-64*t^3-336*t^2-544*t+1024) ∧
    t^4-64*t^3-336*t^2-544*t+1024 =
    (t-2)*(t^3-62*t^2-460*t-1464)-16*119 := by grind

omit [IsCharP K 0] in
theorem doubles (t : K) :
    3*t^2-3*t^2=0 ∧ W t (-2*t) (-t*(t-1))=0 ∧
    3*t*(t*(t^2-1))=3*(t^2)^2-3*t^2 ∧
    (3*t)^2-8*t^2=t^2 ∧ 3*t*(4*t^2-t^2)-8*t*(t^2-1)=8*t+t^3 := by
  unfold W
  grind

omit [IsCharP K 0] in
theorem congruentInverse (t u v s r : K) (hn : n t ≠ 0) (hv : v ≠ 0)
    (hu : u=n t*s) (hr : v*r=(n t)^2) (he : v^2=u^3-(n t)^2*u) :
    n t=r^2*n s := by
  have h := congruent t s r
  have h1 : (n t)^4=r^2*((n t*s)^3-(n t)^2*(n t*s)) := by
    rw [← hu, ← he]
    grind
  rw [← h1] at h
  grind

theorem divisorBound (j : Nat) (hj : 0<j) (d : Nat) (hd : 0<d)
    (e : d*j*j=1) : j=1 := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hd hj) (Nat.le_refl j)
  simp at hh
  omega

theorem witnessCells :
    (180625+138600 : Int)=565^2 ∧ (180625-138600 : Int)=205^2 ∧
    (139129+138600 : Int)=527^2 ∧ (139129-138600 : Int)=23^2 ∧
    (471^2 : Int)<222121 ∧ (222121 : Int)<472^2 ∧
    (600^2 : Int)<360721 ∧ (360721 : Int)<601^2 := by decide
omit [IsCharP K 0] in
theorem placementIII (R S E D : K) (h : 2*E=R+S) :
    4*(E-D)=2*(R+S-2*D) ∧ 4*E=2*(R+S) ∧ 4*(E+D)=2*(R+S+2*D) ∧
    E+(R-E)=R ∧ E-(R-E)=S := by grind

omit [IsCharP K 0] in
theorem congruentGram (a b : K) :
    (a+b)^2+(a-b)^2-a^2-b^2=a^2+b^2 ∧
    (a+1)^2+(b+1)^2-(a^2+b^2)=2*(a+b)+2 := by grind

theorem congruentHeight :
    (4-3 : Int)=1 ∧ (2-1-1 : Int)=0 ∧ (4^4/4^2 : Nat)=16 := by decide

theorem bremnerLift :
    let a : Int := 18
    let b : Int := 4
    let d : Int := 7
    5*(a^2-2*a*b-b^2)=4*205 ∧ 5*(a^2+2*a*b-b^2)=4*565 ∧
    a^2-2*a*d-d^2=23 ∧ a^2+2*a*d-d^2=527 ∧
    2*425^2-373^2=222121 ∧ 2*425^2-373^2+138600=360721 ∧
    25*b*(a^2-b^2)=16*d*(a^2-d^2) := by decide

omit [IsCharP K 0] in
theorem minusTrace (t : K) :
    Trace t (4*t) (8*t*(t-1)) (4*t^2) (-8*t*(t^2-1))
      (-(t+2)) 1 (t+8) (3*t) (4-t) := by
  unfold Trace
  grind

omit [IsCharP K 0] in
theorem rootScale (x y r : K) :
    2*M x 1+L x 1+H x 1=4*x^2 ∧
    2*(r*M x y)+r*L x y+r*H x y=r*(4*x^2) ∧
    x*(H x 1-L x 1)=4*x^2 ∧
    x*(r*H x y-r*L x y)=y*(r*(4*x^2)) := by
  unfold M L H
  grind
#print axioms progression
#print axioms inverseConic
#print axioms commonGap
#print axioms symmetric
#print axioms congruent
#print axioms forward
#print axioms backward
#print axioms invariants
#print axioms chord
#print axioms twist
#print axioms bridge
#print axioms bremnerCurve
#print axioms bremner
#print axioms heights
#print axioms saturation
#print axioms torsion
#print axioms twicePminusQ
#print axioms PminusTwiceQ
#print axioms PplusTwiceQ
#print axioms boundary
#print axioms congruentSections
#print axioms gram
#print axioms magic
#print axioms componentBound
#print axioms discriminants
#print axioms descent
#print axioms doubles
#print axioms congruentInverse
#print axioms divisorBound
#print axioms witnessCells
#print axioms placementIII
#print axioms congruentGram
#print axioms congruentHeight
#print axioms bremnerLift
#print axioms minusTrace
#print axioms rootScale
end Wave5N
