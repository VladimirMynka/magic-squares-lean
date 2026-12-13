import Std

/-! Exact algebra and finite certificates for the adjacent bridge. Geometry, local
field interpretation, descent theory and the PARI ranks are in the paper. -/
namespace SixOfNineCert.Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {R : Type} [Lean.Grind.CommRing R]
def den (t : R) := (t^2+1)^2
def num (t : R) := 4*t*(t^2-1)
def F (h : R) := 409+580*h-282*h^2-484*h^3+9*h^4+24*h^5
def D (h : R) := 17+6*h-7*h^2
def N (h : R) := 13-2*h+5*h^2

theorem offsets (t : R) :
    (t^2-1+2*t)^2=den t+num t ∧ (t^2-1-2*t)^2=den t-num t := by
  unfold den num
  grind

theorem bridge (h : R) : F h = (2+h)*D h^2-(1+h)*N h^2 := by
  unfold F D N
  grind

theorem seventh (w h k : R) (hw : w^2=F h)
    (hk : k*D h^2=(2+h)*D h^2-2*(1+h)*N h^2) :
    2*w^2=(2+h+k)*D h^2 ∧ 2*(1+h)*N h^2=(2+h-k)*D h^2 := by
  have := bridge h
  grind

def P (x : R) := 48*x^5+152*x^4+178*x^3+93*x^2+20*x+1
theorem integralModel (x : R) :
    F (8*x+5)=4096*(4*P x+x^4) ∧
    P x-1-x^2=20*x+92*x^2+178*x^3+152*x^4+48*x^5 := by
  unfold F P
  grind

theorem pointed (h k : R) :
    let X := -2*(h+1)
    8*(1-h)*(1+h)*(2+h+k) = X*(X+4)*(X-2*(1+k)) := by
  dsimp
  grind

theorem fixedTwo (h : R) :
    let X := -50*h-49
    5000*(1-h)*(1+h)*(74+25*h) = (X-1)*(X-99)*(X+99) := by
  dsimp
  grind

theorem marks : F (-3 : Int)=64^2 ∧ F (5 : Int)=128^2 ∧
    F (-1 : Int)=4^2 ∧ F (1 : Int)=16^2 ∧
    2*(25:Int)+24+24=2*7^2 ∧ 2*(25:Int)+24-24=2*5^2 := by decide

def g (z : R) := z^5+7*z^4+12*z^3-6*z-2
def alpha (z : R) := z^4+20*z^3+80*z^2+80*z+2
def mono (X : R) := X^5+9*X^4-11616*X^3-162432*X^2+8017920*X+135696384
def unitA (z : R) := -42928*z^4-274850*z^3-350576*z^2+211048*z+129883
def unitB (z : R) := -347749207*z^4-2253964400*z^3-3000852293*z^2+1577401606*z+1288842487
def unitC (z : R) := 3230219135*z^4+20807473093*z^3+27100440016*z^2-15382484024*z-11022459767

theorem scaling (h : R) : mono (24*h)=24^4*F h := by
  unfold mono F
  grind

theorem field (z : R) (h : g z=0) :
    mono (alpha z)=0 ∧
    z^12*unitA z= -alpha z ∧ z^24*unitB z= -72-alpha z ∧
    z^26*unitC z=120-alpha z := by
  unfold g at h
  unfold mono alpha unitA unitB unitC
  grind

theorem localUnits (z : R) (h : z^4=2) (c : (4:R)=0) :
    unitA z=3+2*z^3 ∧ unitB z=1+2*z+3*z^2 ∧ unitC z=3+z^3 := by
  unfold unitA unitB unitC
  grind

abbrev Vec := Nat × Nat × Nat × Nat
def mul (u v : Vec) : Vec :=
  let (a,b,c,d) := u
  let (e,f,h,i) := v
  ((a*e+2*(b*i+c*h+d*f))%4,(a*f+b*e+2*(c*i+d*h))%4,
   (a*h+b*f+c*e+2*d*i)%4,(a*i+b*h+c*f+d*e)%4)
def bits (n : Nat) : Vec := (n%2,n/2%2,n/4%2,n/8%2)
def possible := (List.range 16).map fun i => mul (bits i) (bits i)
def ab := mul (3,0,0,2) (1,2,3,0)
theorem dyadic :
    ab=(3,2,1,2) ∧ !possible.contains ab ∧
    !possible.contains (mul ab (3,0,0,1)) ∧
    !possible.contains (mul (3,0,0,2) (3,0,0,1)) := by decide

theorem rationalParameter :
    ((List.range 24).all fun a => (List.range 24).all fun b =>
      let s := a*a+b*b
      let n := a*b*(a*a+576-b*b)
      ((a%2==0 && b%2==0) || (s%2 == 1 && n%2 == 0) ||
       (s%4 == 2 && n%8 == 0)) &&
      ((a%3==0 && b%3==0) || (s%3 != 0 && n%3 == 0))) = true := by decide

def timesZ (v : List Int) : List Int :=
  let e := v[4]!
  [2*e,v[0]!+6*e,v[1]!,v[2]!-12*e,v[3]!-7*e]
def det : Nat → List (List Int) → Int
  | 0, _ => 1
  | n+1, M =>
    ((List.range (n+1)).map fun j =>
      (if j%2==0 then 1 else -1)*M[0]![j]!*
        det n (M.tail.map fun row => row.eraseIdx j)).sum
def norm (v : List Int) : Int :=
  let a := timesZ v
  let b := timesZ a
  let c := timesZ b
  det 5 [v,a,b,c,timesZ c]
theorem norms :
    ([[0,1,0,0,0],[1,1,0,0,0],[7,10,-17,-13,-2],
      [-7,-7,18,13,2],[-1,-2,7,6,1],[9,7,-18,-13,-2],
      [5,9,-13,-12,-2],[2,80,80,20,1],[-6,0,36,28,5]].map norm) =
    [2,2,-3,-11,19,1,1,-135696384,-205824] := by decide +kernel

theorem badThree (z : R) :
    g z=(z-1)^2*(z^3+2*z+1)+3*(3*z^4+3*z^3+z^2-2*z-1) ∧
    alpha z=(z-1)*(z^3+2*z+1)+3*(7*z^3+26*z^2+27*z+1) := by
  unfold g alpha
  grind

theorem fieldResidues (z : R) :
    g z=(z-1)*(z^4-2)+4*(2*z^4+3*z^3-z-1) ∧
    g z=(z+10)^2*(z^3+54*z^2+38*z+4)-
        67*(z^4+18*z^3+92*z^2+58*z+6) := by
  unfold g
  grind

theorem cubicTests (k : R) :
    let T := fun a b c => a^2-k^2-(a-b)*(a-c)
    T 1 (-2-k) (-2+k) = -8 ∧
    T (-1) (-2-k) (-2+k) = 0 ∧
    T (-1) 1 (-2+k) = -(k-1)*(k+3) ∧
    T (-1) 1 (-2-k) = -(k+1)*(k-3) ∧
    T (-2+k) 1 (-1) = 1-k^2 ∧
    T (-2-k) 1 (-1) = 1-k^2 ∧
    T (-2-k) 1 (-2+k) = -2*(k-1)*(k+2) := by
  dsimp
  grind

theorem quarticTests (k : R) :
    let U := fun b c d => (k^2-b)*(c+d)-(k^2+c*d)*(b-1)
    U 1 (-2-k) (-2+k) = 4*(1-k^2) ∧
    U (-2-k) (-2+k) 1 = 2*(k-1)*(k^2+3*k+4) ∧
    U (-2+k) 1 (-2-k) = -2*(k+1)*(k^2-3*k+4) := by
  dsimp
  grind

theorem doubleTest (k : R) :
    let x := 1+k
    let a := 1-k^2
    4*(x^2-a)^2=k^2*(4*x*(x+1+k)*(x+1-k)) ∧
    k^4-16*a=(k^2+8)^2-80 := by
  dsimp
  grind

theorem otherCubics (h : R) :
    let a := 74+25*h
    let b := 26+25*h
    let x := -25*h-25
    let y := 25*h+42
    let z := -50*h-17
    (x-49)*(x-1)*(x+50)=25*(1-h)*a*b ∧
    (y-17)*(y-16)*(y+32)=25*(1+h)*a*b ∧
    (z-35)*(z-33)*(z+67)=5000*(1-h)*(1+h)*b := by
  dsimp
  grind

theorem quarticFive (t : R) :
    let x := 49*t+409
    (x-384)*(x+816)*(2*x-867)=
      49^2*(98*t^3+2451*t^2-625) := by
  dsimp
  grind

theorem inertCovers :
    let squares := (List.range 32).map fun i => i^2%32
    ((List.range 4).all fun j =>
     let h := 8*j
     [2*(5+3*h),32*8-3*(2+3*h),32*8-(2+3*h),6*(2+3*h),
       15*(2+h),5*(32+3*h-1)].all fun g0 => !squares.contains (g0%32)) = true := by
  decide

theorem gCover (t w : R) (h : w^2=(t^2+1)^2+16*t^2) :
    (t*w)^2 = t^2*((t^2)^2+18*t^2+1) := by grind

theorem descentG :
    ((List.range 4).all fun a => (List.range 4).all fun b =>
      (a%2==0 || ![0,1].contains ((2*a^4+160*b^4+4096-36*a^2*b^2)%4)) &&
      (b%2==0 || ![0,1].contains ((2*a^4+10*b^4+1024-9*a^2*b^2)%4))) = true := by
  decide

theorem aperture (a b : R) :
    (a^2+b^2)^2+4*a*b*(a^2-b^2)=(a^2+2*a*b-b^2)^2 ∧
    (a^2+b^2)^2-4*a*b*(a^2-b^2)=(a^2-2*a*b-b^2)^2 := by grind

end SixOfNineCert.Bridge
namespace SixOfNineCert.Bridge
variable {R : Type} [Lean.Grind.CommRing R]

theorem tangentMap (t : R) :
    let a := 4*t^5+t^4-12*t^3+2*t^2-8*t+1
    let b := t^5+8*t^4+2*t^3+12*t^2+t-4
    let U := den t
    let T := num t
    let d := 17*U^2+6*U*T-7*T^2
    let n := 13*U^2-2*U*T+5*T^2
    a^2+b^2=(t^2+1)*d ∧
    4*a*b*(a^2-b^2)=(2*U+T)*d^2-2*(U+T)*n^2 := by
  dsimp [den,num]
  grind

theorem atTwo (t : R) :
    37*den t+50*t*(t^2-1)=37*t^4+50*t^3+74*t^2-50*t+37 := by
  unfold den
  grind

theorem atTwoMark :
    37*den (2:Int)+50*2*(2^2-1)=35^2 ∧ num (2:Int)=24 ∧ den (2:Int)=25 := by decide

theorem ct2 (x u v : R) (h : x^2*u=2) :
    let z := x^2*v
    z*(z+2+x^2)-(20*x+92*x^2+178*x^3+152*x^4+48*x^5) =
    x^4*(v*(v+u+1)-(5*x*u^2+23*x^2*u^2+89*x*u+19*x^6*u^3+3*x^9*u^4)) := by
  dsimp
  grind

theorem ellipticMarks :
    let cub := fun (x a b c : Int) => (x-a)*(x-b)*(x-c)
    cub (-23) (-50) 1 49=216^2 ∧ cub 193 (-50) 1 49=2592^2 ∧
    cub (-11) (-32) 16 17=126^2 ∧
    cub 1 (-67) 33 35=272^2 ∧ cub 69 (-67) 33 35=408^2 ∧
    cub (-55) (-99) 1 99=616^2 ∧ cub 253 (-99) 1 99=3696^2 ∧
    ((2:Int)*5349-303)^2=((-303)-192)*((-303)+408)*(4*(-303)-867) ∧
    ((2:Int)*2654+82)^2=(82-192)*(82+408)*(4*82-867) := by decide

end SixOfNineCert.Bridge
namespace SixOfNineCert.Bridge.Cover
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {R : Type} [Lean.Grind.CommRing R]

theorem entries (a b y u v : R)
    (hy : y^2=50*b^2-a^2) (hu : 2*u^2=a^2+49*b^2) (hv : 2*v^2=a^2+b^2) :
    2*u^2+y^2=99*b^2 ∧ 34*u^2-16*y^2=66*v^2 ∧
    100*u^2-49*y^2=99*a^2 ∧ 2*u^2+2*v^2=2*a^2+50*b^2 := by grind

theorem signs (b y u v : R) (hu : 2*u^2+y^2=99*b^2)
    (hv : 17*u^2-8*y^2=33*v^2) :
    (10*u-7*y+99*b)*(10*u-7*y-99*b) = -2*(7*u+5*y)^2 ∧
    (85*u+56*y+33*v)*(85*u+56*y-33*v) = 136*(7*u+5*y)^2 ∧
    10*(7*u+5*y)-7*(10*u-7*y)=99*y ∧
    85*(7*u+5*y)-7*(85*u+56*y)=33*y := by grind

theorem traces (u y r s : R) (hr : 2*r^2= -1) (hs : 17*s^2=8) :
    (u-r*y)*(5-7*r)+(u+r*y)*(5+7*r)=10*u-7*y ∧
    17*((u-s*y)*(5-7*s)+(u+s*y)*(5+7*s))=2*(85*u+56*y) ∧
    4*((u-r*y)*(5-7*r))*((u+r*y)*(5+7*r))=99*(2*u^2+y^2) ∧
    17^2*((u-s*y)*(5-7*s))*((u+s*y)*(5+7*s))=33*(17*u^2-8*y^2) := by
  grind

theorem traceSquare (j k n : R) (hh : j*k=n^2) :
    j*(j+k+2*n)=(j+n)^2 := by grind

theorem change (t d u v w : R) :
    let a := d*(u+w)*(v-w)
    let b := d*(u-w)*(v+w)
    let x := d*(u^2-w^2)*(t-v)
    x*(x-a*(t-u))*(x-b*(t-u))*(t-u)=
      (d*(u^2-w^2)*(u-v))^2*(d*(t-u)*(t-v)*(t^2-w^2)) := by
  dsimp
  grind

theorem quarticField (z : R) (h : z^4-64*z^2+1296=0) :
    let a := -z^3+28*z
    let b := -z^3+100*z
    2*a^2= (-20736:R) ∧ 17*b^2=(2996352:R) ∧ b-a=72*z := by
  dsimp
  grind

theorem signs11 :
    ((List.range 11).all fun u => (List.range 11).all fun y =>
      ((10*u+4*y)%11==0) == ((u+7*y)%11==0) &&
      ((85*u+56*y)%11==0) == ((u+7*y)%11==0)) = true := by decide

def sq13 (x : Nat) := [0,1,3,4,9,10,12].contains (x%13)
theorem residues :
    ((List.range 13).map fun x => x*x%13).eraseDups =
       [0,1,4,9,3,12,10] ∧
    ((List.range 13).filter fun a =>
      sq13 (180-a*a) && sq13 (2*(a*a+49)) && sq13 (2*(a*a+1))) =
      [1,6,7,12] ∧ sq13 12 = true ∧ sq13 2 = false := by decide

def rows := [31224,60727,39203,4092618360,7995934453,3438306936,1010310684,
  12490336801,524292,14609658722,1152599,13634606679,2184948,11505500160,
  32,4233214,64,8425478,128,11710,256,21438,512,67108864,1024,134217728,
  2048,268435456,4096,536870912,8192,1073741824,16384,2147483648]
def reduceRows (rs : List Nat) (i : Nat) : List Nat :=
  match rs.find? (fun n => n.testBit i) with
  | none => rs
  | some p => ((rs.erase p).map (fun n => if n.testBit i then n ^^^ p else n))
theorem selmerMatrix :
    ((List.range 34).foldl reduceRows rows) = [0,0,0,0] ∧ rows.length = 34 := by
  decide +kernel

abbrev Col := List Int
def det4 (a b c d : Col) := SixOfNineCert.Bridge.det 4 [a,b,c,d]
def left : Col := [11,7,12,7]
def right : Col := [8,8,2,8]
def derivs : List Col := [[0,2,7,2],[5,6,8,4],[0,6,0,8],[7,8,4,10],
  [11,4,10,12],[11,7,12,9],[0,4,0,11],[0,8,8,10]]
def logs : List Col := [left,right,[3,1,10,0],[10,1,9,3],
  [5,1,8,3],[1,3,6,9],[4,6,2,12],[11,7,1,7]]
theorem independent :
    ((List.range 8).all fun j =>
     let d := derivs[j]!
     if j < 2 then
       ([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] : List Col).any fun e =>
         det4 left right d e % 13 != 0
     else det4 left right d logs[j]! % 13 != 0) = true := by decide +kernel

theorem recover (U Y X B : R)
    (h : 2*U^2=X^2+49*B^2) (k : Y^2=50*B^2-X^2) :
    2*(49*U^2-25*Y^2)=99*(X^2-B^2) ∧
    2*(U^2-49*Y^2)=99*(X^2-49*B^2) := by grind

end SixOfNineCert.Bridge.Cover
namespace SixOfNineCert.Bridge.Cover
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

-- Four radix-2^20 digits for polynomials mod (169, z^4-64z^2-56).
-- The unreduced convolution coefficient bound is 4*168^2 < 2^20.
def radix : Nat := 1048576
def pk (a b c d : Nat) := a+radix*(b+radix*(c+radix*d))
def dig (a j : Nat) := a / radix^j % radix
def red (a : Nat) :=
  let e := dig a 4 + 64*dig a 6
  pk ((dig a 0 + 56*e)%169) ((dig a 1 + 56*dig a 5)%169)
    ((dig a 2 + 64*e + 56*dig a 6)%169) ((dig a 3 + 64*dig a 5)%169)
def times (a b : Nat) := red (a*b)
def plus (a b : Nat) := red (a+b)
def minus (a b : Nat) := red (pk 169 169 169 169+a-b)
def sq (a : Nat) := times a a
def cube (a : Nat) := times a (sq a)

def rootA := pk 147 85 154 153
def rootB := pk 142 7 154 42
def aTwo := minus 0 (plus rootA rootB)
def aFour := times rootA rootB
def bTwo := times 4 aTwo
def bFour := times 2 aFour
def bEight := minus 0 (sq aFour)
def dd3 (x : Nat) :=
  plus (times 3 (sq (sq x))) (plus (times bTwo (cube x))
    (plus (times (times 3 bFour) (sq x)) bEight))
def dd4 (x : Nat) :=
  plus (times 2 (sq (cube x))) (plus (times bTwo (times x (sq (sq x))))
    (plus (times (times 5 bFour) (sq (sq x)))
      (plus (times (times 10 bEight) (sq x))
        (plus (times (times bTwo bEight) x) (times bFour bEight)))))

-- D_j = psi_j for odd j, psi_j/(2y) for even j.
-- A moving window stores D_{n-4}, ..., D_{n+4}.
def advance (c : Nat) (st : Nat × List Nat) (bit : Nat) : Nat × List Nat :=
  let (n,w) := st
  (2*n+bit,(List.range 9).map fun i =>
    let j := 2+(i+bit)/2
    let r := w[j-2]!
    let s := w[j-1]!
    let t := w[j]!
    let u := w[j+1]!
    let v := w[j+2]!
    if (i+bit)%2 == 0 then times t (minus (times v (sq s)) (times r (sq u)))
    else
      let a := times v (cube t)
      let b := times s (cube u)
      if (n+j)%2 == 0 then minus (times c a) b else minus a (times c b))
def win (x y : Nat) :=
  let a := dd3 x
  let b := dd4 x
  let start := [minus 0 b,minus 0 a,168,168,0,1,1,a,b]
  ([1,1,0,1,0,0,0,0,0,0,1,0,0].foldl (advance (times 16 (sq (sq y)))) (0,start)).2

def nz (a : Nat) (d : Nat) :=
  let x := dig a 0 + d*dig a 2
  let y := dig a 1 + d*dig a 3
  (x*x+(13-d)*y*y)%13 != 0

def checkLog (x y l : Nat) : Bool :=
  let w := win x y
  let phi := minus (times x (times (times 4 (sq y)) (sq w[4]!))) (times w[3]! w[5]!)
  let den := minus (times w[6]! (sq w[3]!)) (times w[2]! (sq w[5]!))
  sq y == times x (times (minus x rootA) (minus x rootB)) &&
  nz den 7 && nz den 5 &&
  plus (times (times 13 l) den) (times (times 4 y) (times phi w[4]!)) == 0

theorem logOne : checkLog (pk 164 31 0 167) (pk 153 146 1 104) (pk 11 7 12 7) = true := by decide +kernel

theorem logTwo : checkLog (pk 132 130 44 164) (pk 128 64 152 18) (pk 8 8 2 8) = true := by decide +kernel
theorem logThree : checkLog (pk 159 122 0 56) (pk 126 22 47 22) (pk 3 1 10 0) = true := by decide +kernel
theorem logFour : checkLog (pk 133 78 44 51) (pk 133 101 13 94) (pk 10 1 9 3) = true := by decide +kernel

def u0 := pk 0 80 0 142
def shift0 := pk 65 50 59 37
def numer0 := pk 82 130 0 29
def flip0 := pk 6 0 116 0
def checkD (t x y l d f g : Nat) :=
  let v := minus t u0
  let a := times (times (2*13) y) (times (sq v) d)
  let b := times ((13*6660)%169) numer0
  times (minus x shift0) v == numer0 && plus a b == 0 &&
  times 13 (times flip0 l) == times 13 f &&
  times 13 (times flip0 d) == times 13 g

theorem signsAndDerivatives :
    sq flip0 = 1 ∧ flip0 ≠ 1 ∧ flip0 ≠ 168 ∧
    checkD 49 (pk 164 31 0 167) (pk 153 146 1 104)
      (pk 11 7 12 7) (pk 0 2 7 2) (pk 5 1 8 3) (pk 11 4 10 12) ∧
    checkD 162 (pk 132 130 44 164) (pk 128 64 152 18)
      (pk 8 8 2 8) (pk 5 6 8 4) (pk 1 3 6 9) (pk 11 7 12 9) ∧
    checkD 120 (pk 159 122 0 56) (pk 126 22 47 22)
      (pk 3 1 10 0) (pk 0 6 0 8) (pk 4 6 2 12) (pk 0 4 0 11) ∧
    checkD 7 (pk 133 78 44 51) (pk 133 101 13 94)
      (pk 10 1 9 3) (pk 7 8 4 10) (pk 11 7 1 7) (pk 0 8 8 10) := by
  decide +kernel

def norm13 (k a : Nat) :=
  let x := dig a 0 + k*dig a 2
  let y := dig a 1 + k*dig a 3
  (x*x+(13-k)*y*y)%13

def count13 (k : Nat) :=
  1+((List.range 169).map fun i =>
    let x := pk (i%13) (i/13) 0 0
    let m := (norm13 k x * norm13 k (minus x rootA) * norm13 k (minus x rootB))%13
    if m == 0 then 1 else if [1,3,4,9,10,12].contains m then 2 else 0).sum
theorem reduction13 : count13 7 = 180 ∧ count13 5 = 148 ∧
    6660 = 37*180 ∧ 6660 = 45*148 := by decide +kernel

end SixOfNineCert.Bridge.Cover

namespace SixOfNineCert.Bridge.Cover
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem reductionModel :
    let z := pk 0 1 0 0
    let v := pk 0 9 0 103
    let w := 119
    let d := pk 117 168 36 77
    times 144 u0 = minus (times 28 z) (cube z) ∧
    times (612%169) v = minus (times 100 z) (cube z) ∧
    times 10 w = 7 ∧
    times ((11*340^2)%169) (times (minus 5 (times 7 u0)) (minus 5 (times 7 v))) = d ∧
    times d (times (plus u0 w) (minus v w)) = rootA ∧
    times d (times (minus u0 w) (plus v w)) = rootB ∧
    times d (minus (sq u0) (sq w)) = shift0 ∧
    times shift0 (minus u0 v) = numer0 ∧
    times 7 49 = 5 ∧ times 7 120 = 164 ∧
    (([rootA, rootB, minus rootA rootB, pk 153 146 1 104,
       pk 128 64 152 18, pk 126 22 47 22, pk 133 101 13 94] ++
       [49,162,120,7].map (fun t => minus t u0)).all (fun x => nz x 7 && nz x 5)) = true := by
  decide +kernel

theorem globalMarks {R : Type} [Lean.Grind.CommRing R]
    (z : R) (h : z^4-64*z^2+1296=0) :
    let a := -1655885*z^3 - 444312*z^2 + 170772140*z - 711491616
    let b := -215985*z^3 - 444312*z^2 + 6047580*z + 14217984
    let x := -143990*z^3 + 14399000*z - 60500484
    let y := -720964101*z^3 + 5816044080*z^2 + 4214867052*z - 93056705280
    let r := -359975*z^3 + 1777248*z^2 + 14226212*z - 82271772
    let s := -5246318847*z^3 + 22545723816*z^2 + 258838670244*z - 1371696890256
    36*y^2=x*(12*x-a)*(12*x-b) ∧ 36*s^2=r*(12*r-a)*(12*r-b) := by
  dsimp
  grind

end SixOfNineCert.Bridge.Cover
namespace SixOfNineCert.Bridge.Twists
variable {R : Type} [Lean.Grind.CommRing R]
def hn (a b : R) := 4*a*b*(a^2-b^2)
def hd (a b : R) := (a^2+b^2)^2

theorem deck (a b : R) :
    hn (-b) a=hn a b ∧ hd (-b) a=hd a b ∧
    hn (a+b) (a-b)=4*hn a b ∧ hd (a+b) (a-b)=4*hd a b ∧
    hn (a-b) (-(a+b))=4*hn a b ∧ hd (a-b) (-(a+b))=4*hd a b := by
  unfold hn hd
  grind

theorem characters (a b : R) :
    hd a b+hn a b=(a^2-b^2+2*a*b)^2 ∧
    hd a b-hn a b=(a^2-b^2-2*a*b)^2 ∧
    (a+b)^2-(a-b)^2+2*(a+b)*(a-b)=2*(a^2-b^2+2*a*b) ∧
    (a+b)^2-(a-b)^2-2*(a+b)*(a-b)= -2*(a^2-b^2-2*a*b) := by
  unfold hn hd
  grind

def phi (n : Nat) := ((List.range n).filter (fun j => Nat.gcd j n == 1)).length

theorem rotations :
    ((List.range 10).map fun i => phi (2*i+2))=[1,2,2,4,4,4,6,8,6,8] ∧
    ((List.range 10).all fun i => phi (2*i+2)%5 != 0) = true := by
  decide +kernel

end SixOfNineCert.Bridge.Twists
