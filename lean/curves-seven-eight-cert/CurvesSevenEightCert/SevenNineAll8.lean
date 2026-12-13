import CurvesSevenEightCert.HourglassP2

/-! Exact finite geometry and algebra for the eight masks.
The surface theory, Kummer argument and specialization are in the paper. -/
namespace StrategicB
open Hourglass
/-- Build a square from its letters `A B C / D E F / G H J`. -/
def ofCells (a b c d e f g h j : Int) : Sq3 := fun r s =>
  match r.val, s.val with
  | 0, 0 => a | 0, 1 => b | 0, _ => c
  | 1, 0 => d | 1, 1 => e | 1, _ => f
  | _, 0 => g | _, 1 => h | _, _ => j


set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev Pair := Nat × Nat
def cells := List.range 9
def pairs := cells.flatMap fun i => (cells.filter (i < ·)).map (i, ·)
def reps : List Pair := [(0,1),(0,2),(0,4),(0,5),(0,8),(1,3),(1,4),(1,7)]
def turn (i : Nat) := (i%3)*3 + (2-i/3)
def mirror (i : Nat) := i/3*3 + (2-i%3)
def sym : List (Nat → Nat) :=
  [id,turn,turn ∘ turn,turn ∘ turn ∘ turn,mirror,
   turn ∘ mirror,turn ∘ turn ∘ mirror,turn ∘ turn ∘ turn ∘ mirror]
def act (f : Nat → Nat) (p : Pair) : Pair :=
  let a := f p.1
  let b := f p.2
  (min a b, max a b)
def orbit (p : Pair) := (sym.map (fun f => act f p)).eraseDups

theorem burnside :
    sym.map (fun f => (pairs.filter (fun p => act f p == p)).length) =
      [36,0,4,0,6,6,6,6] ∧
    reps.map (fun p => (orbit p).length) = [8,4,4,8,2,4,4,2] ∧
    (pairs.all fun p => (reps.flatMap orbit).contains p) = true ∧
    36+0+4+0+6+6+6+6 = 8*8 := by decide

-- Dual coordinates for A,B,C,D,E,F,G,H,J.
def grid : List (Int × Int) :=
  [(1,0),(-1,-1),(0,1),(-1,1),(0,0),(1,-1),(0,-1),(1,1),(-1,0)]
def area (i j k : Nat) : Int :=
  let (a,b) := grid[i]!
  let (c,d) := grid[j]!
  let (e,f) := grid[k]!
  (c-a)*(f-b)-(d-b)*(e-a)
def triples := pairs.flatMap fun (i,j) =>
  (cells.filter (j < ·)).map (fun k => (i,j,k))
def lines := triples.filter fun (i,j,k) => area i j k == 0
def avoiding (p : Pair) := lines.filter fun (i,j,k) =>
  ![i,j,k].contains p.1 && ![i,j,k].contains p.2

theorem configurations :
    triples.length = 84 ∧
    lines = [(0,4,8),(0,5,7),(1,3,8),(1,4,7),(1,5,6),(2,3,7),(2,4,6),(3,4,5)] ∧
    (triples.all (fun (i,j,k) => (area i j k).natAbs ≤ 4)) = true ∧
    reps.map (fun p => (avoiding p).length * 2^(7-3-1)) =
      [24,32,24,32,40,24,16,24] := by decide

-- Capital letters denote entries (squares on the seven retained cells).
theorem quadAB (C D E F G H J : Int) :
    D+H=2*C ∧ C+G=2*E ∧ E+G=F+J ∧ D+F=2*E ↔
    ∃ A B : Int, IsMagic3 (ofCells A B C D E F G H J) (3*E) := by
  simp only [IsMagic3, ofCells, Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    exact ⟨2*E-J,2*E-H, by omega⟩
  · rintro ⟨_,_,h⟩
    omega

theorem quadAC (B D E F G H J : Int) :
    B+D=2*J ∧ B+H=2*E ∧ B+F=2*G ∧ D+F=2*E ↔
    ∃ A C : Int, IsMagic3 (ofCells A B C D E F G H J) (3*E) := by
  simp only [IsMagic3, ofCells, Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    exact ⟨2*E-J,2*E-G, by omega⟩
  · rintro ⟨_,_,h⟩
    omega

theorem quadAE (B C D F G H J : Int) :
    B+D=2*J ∧ B+F=2*G ∧ D+H=2*C ∧ C+G=B+H ↔
    ∃ A E : Int, IsMagic3 (ofCells A B C D E F G H J) (3*E) := by
  simp only [IsMagic3, ofCells, Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    exact ⟨B+H-J,(B+H)/2, by omega⟩
  · rintro ⟨_,_,h⟩
    omega

theorem quadAF (B C D E G H J : Int) :
    B+D=2*J ∧ B+H=2*E ∧ C+G=2*E ∧ D+H=2*C ↔
    ∃ A F : Int, IsMagic3 (ofCells A B C D E F G H J) (3*E) := by
  simp only [IsMagic3, ofCells, Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    exact ⟨2*E-J,2*E-D, by omega⟩
  · rintro ⟨_,_,h⟩
    omega

theorem quadAJ (B C D E F G H : Int) :
    B+H=2*E ∧ B+F=2*G ∧ D+H=2*C ∧ C+G=2*E ↔
    ∃ A J : Int, IsMagic3 (ofCells A B C D E F G H J) (3*E) := by
  simp only [IsMagic3, ofCells, Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    exact ⟨F+C-E,D+G-E, by omega⟩
  · rintro ⟨_,_,h⟩
    omega

theorem quadBD (A C E F G H J : Int) :
    A+J=2*E ∧ F+H=2*A ∧ C+G=2*E ∧ A+C=E+H ↔
    ∃ B D : Int, IsMagic3 (ofCells A B C D E F G H J) (3*E) := by
  simp only [IsMagic3, ofCells, Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    exact ⟨2*E-H,2*E-F, by omega⟩
  · rintro ⟨_,_,h⟩
    omega

theorem quadBE (A C D F G H J : Int) :
    F+H=2*A ∧ D+H=2*C ∧ A+J=C+G ∧ A+D=H+J ↔
    ∃ B E : Int, IsMagic3 (ofCells A B C D E F G H J) (3*E) := by
  simp only [IsMagic3, ofCells, Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    exact ⟨A+J-H,(A+J)/2, by omega⟩
  · rintro ⟨_,_,h⟩
    omega

theorem quadBH (A C D E F G J : Int) :
    A+J=2*E ∧ C+G=2*E ∧ D+F=2*E ∧ A+D=C+E ↔
    ∃ B H : Int, IsMagic3 (ofCells A B C D E F G H J) (3*E) := by
  simp only [IsMagic3, ofCells, Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    exact ⟨J+G-E,A+C-E, by omega⟩
  · rintro ⟨_,_,h⟩
    omega

section
variable {R : Type} [Lean.Grind.CommRing R]

theorem circle (c s : R) (h : c^2+s^2=1) :
    (s-c)^2=1-2*s*c ∧ (s+c)^2=1+2*s*c := by grind

theorem rotation (c s a b : R) (h : c^2+s^2=1) :
    (c*a-s*b)^2+(s*a+c*b)^2=a^2+b^2 := by grind

theorem pencil (u v : R) :
    (v^2+2*u*v-u^2)^2=(v^2+u^2)^2+4*u*v*(v^2-u^2) ∧
    (v^2-2*u*v-u^2)^2=(v^2+u^2)^2-4*u*v*(v^2-u^2) := by grind

-- Residuals after denominator clearing. x,y,z are the three sines.
theorem angles (x y z l m c s r j : R) (hl : l^2=1-x) (hm : m^2=1-y) :
    (l*m)^2+(c-s*r)^2-2=(1-x)*(1-y)+(c-s*r)^2-2 ∧
    (1+x)*(1-y)*(1-z)+(1-x)*(1+z)*(1-y)-2*(1-x)*(1-z)=
      2*((1-2*x+x*y)*z-(y-x)) ∧
    (1+x)*(1-y)+(1-x)*(1-z)-(1-x)*(1-y)*(1-z)-(1+x)*(1+z)*(1-y)=
      (y*(1-x)-(1+x-2*x*y)*z) ∧
    (1+x)*(1-y)+(1-x)*(1+y)-2*(1-x)*(1-z)=
      2*((1-x)*z+x*(1-y)) ∧
    (1+x)*(1-y)+(1-x)*(1+z)-2*(1-y)*(1+z)=
      y*(1-x)-(1+x-2*y)*z ∧
    (1-x)+(1-z)-1-(1-x)*(1+y)= -(z+(1-x)*y) ∧
    (1+j^2*(-1))*(1+y)+(1-x)*(1-y)-(1-x)*(1+y)=
      1-y+2*x*y-j^2*(1+y) ∧
    (1-x)+(1-z)-(1-y)-1=y-x-z := by grind

theorem nodeModel (a b c : R) :
    (a+b)^2+(a-b)^2-2*c^2=2*(a^2+b^2-c^2) := by grind

theorem twist (w a b y d k : R) (hk : k^2=d) (h : y^2=w*(w-a)*(w-b)) :
    (d*k*y)^2=d*w*(d*w-d*a)*(d*w-d*b) := by grind

theorem central (w x u v z : R)
    (hu : u^2=w) (hv : v^2=2-w) (hz : z^2=2+x-w) :
    (u*v*z)^2=w*(w-2)*(w-(2+x)) := by grind

theorem centralMarks (x r s : R) (hr : r^2=1+x) (hs : s^2=1-x) :
    r^2=1*(1-2)*(1-(2+x)) ∧
    (r*s)^2=(1+x)*(1+x-2)*(1+x-(2+x)) ∧
    ((1+x)*s)^2=(1+x)*(1+x-2)*(1+x-(2+2*x)) := by grind

-- W is the far cell, u and v come from the middle row.
theorem far (w a b u v z : R) (hu : 2*u^2=w+a) (hv : 2*v^2=w+b)
    (hz : z^2=w) : (2*u*v*z)^2=w*(w+a)*(w+b) := by grind

-- W is the middle cell. The monic equation has abscissa W and ordinate uvz/2.
theorem middle (w a b u v z : R) (hu : u^2=2*w-a) (hv : v^2=2*w-b)
    (hz : z^2=w) : (u*v*z)^2=w*(2*w-a)*(2*w-b) := by grind

theorem outerMarks (x r s : R) (hr : r^2=1+x) (hs : s^2=1-x) :
    (2*(1-x))^2=(1-x)*(1-x+1-x)*(1-x+1+x) ∧
    (2*(1+x)*s)^2=(1+x)*(1+x+1-3*x)*(1+x+1+x) ∧
    (r*(1-x))^2=(1-x)*(2*(1-x)-(1-x))*(2*(1-x)-(1-3*x)) ∧
    (1+x)^2=(1+x)*(2*(1+x)-(1+2*x))*(2*(1+x)-(1+x)) := by grind

theorem nodalNorm (a h : R) :
    (h^2+a)^2-a*(2*h)^2=(h^2-a)^2 := by grind
end

namespace Descent
-- 0 encodes x, j ≠ 0 encodes 1+jx. 99 denotes the infinite place.
abbrev Factors := List Int
def res1 (r j : Int) : Int :=
  if j == 98 then 1 else
  if r == 99 then (if j == 0 then 1 else j)
  else if r == 0 then 1
  else if j == 0 then -r
  else if j == r then j
  else (r-j)*r
def res (r : Int) (f : Factors) := (f.map (res1 r)).prod
def odd (r : Int) (f : Factors) :=
  (if r == 99 then (f.filter (· != 98)).length else f.count r) % 2 == 1
def square (n : Int) : Bool := n > 0 && (Nat.sqrt n.natAbs)^2 == n.natAbs
def subsets : Factors → List Factors
  | [] => [[]]
  | j :: l => let s := subsets l; s ++ s.map (j :: ·)

def allows (a p q : Int) (d : Factors) (u v : Factors) (r : Int) : Bool :=
  let n := d.headD 99
  let i := odd r u
  let j := odd r v
  let A := p :: d
  let B := q :: d
  let C := 0 :: d
  let b := res r u * res n u
  let c := res r v * res n v
  if r == n then !i && !j
  else if d.contains r || (r == 99 && d.length == 2) then
    let eq := fun (e : Int) (f : Factors) (g : Int) (h : Factors) =>
      i == odd r f && j == odd r h && square (b*e*res r f) && square (c*g*res r h)
    eq 1 [] 1 [] || eq 1 (A++B) (-a) A ||
      eq a A ((if p == 98 then 0 else p)-q) (A++C) ||
      eq a B (a*(q-(if p == 98 then 0 else p))) C
  else if r == 99 && p == 98 then i == j && (!i || square (-a*b*c*res r B))
  else if r == 99 then !i && !j
  else if r == p then i == j && (!i || square (-a*b*c*res r B))
  else if r == q then !j && (!i || square (-a*c*res r A))
  else !i && (!j || square (b*a))

def candidates (a p q : Int) (d : Factors) :=
  let places := ((0 :: p :: q :: d).eraseDups).erase 98
  let fs := subsets (places.erase (d.headD 99))
  fs.flatMap fun u => (fs.filter fun v =>
    (places ++ [99]).all (allows a p q d u v)).map (u, ·)
def sizes (a p q : Int) :=
  [[],[1],[-1],[1,-1]].map fun d => (candidates a p q d).length

theorem acFar : sizes (-1) (-1) 1 = [2,1,1,1] := by decide +kernel
theorem aeFar : sizes (-1) (-3) 1 = [1,1,2,1] := by decide +kernel
theorem acMiddle : sizes 2 (-1) (-3) = [1,2,1,1] := by decide +kernel
theorem beMiddle : sizes 2 2 1 = [2,1,1,1] := by decide +kernel
end Descent
namespace Descent
-- 98 in the p slot means the constant polynomial 1.
def centralSizes (k : Int) :=
  [[],[k],[-k],[k,-k]].map fun d => (candidates 2 98 1 d).length
theorem centralOne : centralSizes 2 = [1,2,1,2] := by decide +kernel
theorem centralTwo : centralSizes 1 = [1,1,2,1] := by decide +kernel
end Descent
namespace Descent
theorem abFar : sizes (-1) (-3) (-1) = [1,1,1,2] := by decide +kernel
theorem abMiddle : sizes 2 98 (-1) = [1,2,1,1] := by decide +kernel
theorem ajMiddle : sizes 2 (-1) 1 = [1,1,1,2] := by decide +kernel
theorem bdCentral :
    ([[],[2],[-2],[2,-2]].map fun d => (candidates 2 (-1) 1 d).length) =
    [1,1,1,2] := by decide +kernel
theorem bdOuter : sizes (-1) (-2) 2 = [2,1,1,2] := by decide +kernel
end Descent

section
variable {R : Type} [Lean.Grind.CommRing R]
theorem moreMarks (x r s : R) (hr : r^2=1+x) (hs : s^2=1-x) :
    (2*r*s)^2=(1+x)*(1+x+1-3*x)*(1+x+1-x) ∧
    r^2=1*(2-1)*(2-(1-x)) ∧
    (r*s)^2=1*(2-(1-x))*(2-(1+x)) ∧
    (r*s)^2=1*(1-(2-x))*(1-(2+x)) ∧
    (2*r*s)^2=1*(1+1-2*x)*(1+1+2*x) ∧
    (2*x)^2= -1*(-1+1-2*x)*(-1+1+2*x) := by grind

theorem diagonal (d f g x : R) (hd : d^2+f^2=2)
    (hg : 2*g^2=3-x-d^2) :
    2*(d*f*g)^2=d^2*(d^2-2)*(d^2-(3-x)) := by grind

theorem diagonalMarks (z r s : R) (hr : r^2=2*(1-z)) (hs : s^2=2*z) :
    (r*s)^2=4*z*(z-1)*(z-(1+z)) ∧
    (z*r)^2=(1-z)*(1-z-1)*(1-z-(1+z)) := by grind

theorem iso (t x a b c : R) (ha : a^2=t) (hb : b^2=t-x) (hc : c^2=t+x) :
    (a*b*c)^2=t*(t-x)*(t+x) := by grind

theorem exceptional (n c z : R) :
    n*((c*z)^3-c*z)-c^2*(z^3-z)=c*z*((n*c^2-c)*z^2+c-n) := by grind
end

theorem apertureDegree (D m d : Int) (h : D=m+2*d) (hm : 0 ≤ m)
    (hd : 1 < d) (hb : D ≤ 7) (he : D%2=0) :
    (D=4 ∧ d=2 ∧ m=0) ∨ (D=6 ∧ ((d=2 ∧ m=2) ∨ (d=3 ∧ m=0))) := by omega

theorem distinctSecants (a b c d : Int)
    (_ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (_hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (h : 4*a-b=4*c-d) : a=c ∧ b=d := by omega

-- No five grid forms can all become squares of linear forms on a conic.
def quadOK (i j k l : Nat) :=
  let n := area i j k * area i j l * area i k l * area j k l
  Descent.square n

def fiveOK (i j k l m : Nat) :=
  quadOK i j k l && quadOK i j k m && quadOK i j l m &&
    quadOK i k l m && quadOK j k l m

theorem noFive :
    (triples.all fun (i,j,k) =>
      pairs.all fun (l,m) => k >= l || !(fiveOK i j k l m)) = true := by decide +kernel

namespace Tangents
abbrev Form := Int × Int × Int
def restrictPair (i j k l m n : Nat) : Form :=
  (area i j m * area k l m,
   area i j m * area k l n + area i j n * area k l m,
   area i j n * area k l n)

def discriminant (u v : Form) : Form :=
  let (a,b,c) := u
  let (d,e,f) := v
  (b^2-4*a*c, 2*b*e-4*a*f-4*c*d, e^2-4*d*f)

def resultant (u v : Form) :=
  let (a,b,c) := u
  let (d,e,f) := v
  (a*f-c*d)^2-(a*e-d*b)*(b*f-c*e)

def obstruction (i j k l m n o : Nat) : Bool :=
  if !quadOK i j k l || area m n o == 0 then true else
  let test := fun a b => discriminant (restrictPair i j k l a b) (restrictPair i k j l a b)
  let u := test m n
  let v := test m o
  let w := test n o
  resultant u v != 0 || resultant u w != 0 || resultant v w != 0

def check (p : Pair) :=
  let s := (cells.erase p.1).erase p.2
  (triples.filter (fun (i,j,k) => s.contains i && s.contains j && s.contains k)).all
    fun (m,n,o) =>
      match ((s.erase m).erase n).erase o with
      | [i,j,k,l] => obstruction i j k l m n o
      | _ => false

theorem noTriangle : reps.all check = true := by decide +kernel
end Tangents

section
variable {R : Type} [Lean.Grind.CommRing R]
theorem parity (a b c d h y z : R) :
    (a+b*h*y+c*h*z+d*y*z)^2 =
    (a^2+b^2*h^2*y^2+c^2*h^2*z^2+d^2*y^2*z^2) +
    2*h*y*(a*b+c*d*z^2)+2*h*z*(a*c+b*d*y^2)+2*y*z*(a*d+b*c*h^2) := by grind
theorem oddFactors (a b c d h y z : R) (hd : a*d+b*c*h^2=0) :
    d*(a*b+c*d*z^2)=c*(d^2*z^2-b^2*h^2) ∧
    d*(a*c+b*d*y^2)=b*(d^2*y^2-c^2*h^2) := by grind
end

-- Exact special fibre at the known pair of progressions.
theorem half {R : Type} [Lean.Grind.CommRing R] (a b c n : R)
    (hb : b^2=a^2-n) (hc : c^2=a^2+n) :
    let U := (a+b)*(a+c)
    let V := (a+b)*(a+c)*(b+c)
    U-n=(a+b)*(b+c) ∧ U+n=(a+c)*(b+c) ∧
    V^2=U*(U-n)*(U+n) ∧ (U^2+n^2)^2=4*V^2*a^2 := by
  dsimp
  grind

theorem jump :
    (205:Int)^2=425^2-138600 ∧ (565:Int)^2=425^2+138600 ∧
    (23:Int)^2=373^2-138600 ∧ (527:Int)^2=373^2+138600 ∧
    (138600:Int)=154*30^2 ∧
    ((425:Int)+205)*(425+565)=77*90^2 ∧
    ((373:Int)+23)*(373+527)=11*180^2 ∧
    2*(425:Int)^2-373^2-138600=289^2 ∧
    2*(373:Int)^2-425^2-138600<0 ∧
    (425:Int)^2+373^2=2*159877 := by decide

theorem noReuse :
    ¬ IsIntSquare 222121 ∧ ¬ IsIntSquare 360721 ∧
    ¬ IsIntSquare 21277 ∧ ¬ IsIntSquare 159877 ∧ ¬ IsIntSquare 298477 := by
  exact ⟨not_isIntSquare_of_between 222121 471 (by decide) (by decide) (by decide),
    not_isIntSquare_of_between 360721 600 (by decide) (by decide) (by decide),
    not_isIntSquare_of_between 21277 145 (by decide) (by decide) (by decide),
    not_isIntSquare_of_between 159877 399 (by decide) (by decide) (by decide),
    not_isIntSquare_of_between 298477 546 (by decide) (by decide) (by decide)⟩

namespace Sextic

-- The two additive degrees from the nodes and the biquadratic remainder.
theorem mixed (u v n : Nat) (hu : u=0 ∨ u=2) (hv : v=0 ∨ v=2)
    (h : u+v+4*n=6) : u+v=2 ∧ n=1 := by omega

-- Complete finite-field count for y²=x³-x, including the point at infinity.
def order (p : Nat) :=
  1 + ((List.range p).flatMap fun x => (List.range p).filter fun y =>
    (y*y+x)%p == (x*x*x)%p).length

theorem reduction : order 17 = 16 ∧ order 41 = 32 := by decide +kernel

-- From an odd 2-adic class of U=2a² and U+2=2c² at valuation one.
theorem oddUnit (a c : Int) (ha : a%2=1) (h : a^2+1=c^2) : False := by
  have sq (x : Int) : x^2%4 = x%2 := by
    have e : x=2*(x/2)+x%2 := by omega
    have f : x^2=4*((x/2)^2+(x/2)*(x%2))+(x%2)^2 := by
      conv => lhs; rw [e]
      grind
    rcases (show x%2=0 ∨ x%2=1 by omega) with t|t <;> rw [t] at f <;> omega
  have := sq a
  have := sq c
  omega

section
variable {R : Type} [Lean.Grind.CommRing R]
theorem toCubic (x a b c i : R) (hi : i^2 = -1)
    (ha : a^2=x-1) (hb : b^2=x) (hc : c^2=x+1) :
    (a*b*c)^2=x^3-x ∧ ((i*a)*b*c)^2=x-x^3 := by grind

theorem af (e d : R) (h : d=-e ∨ d= -2*e) :
    (-d=e ∧ e+d=0) ∨ (-d=2*e ∧ 2*e+d=0) := by
  rcases h with h | h <;> grind

theorem bd (e h : R) (v : h=e ∨ h= -e) :
    (e+h=2*e ∧ e-h=0) ∨ (e-h=2*e ∧ e+h=0) := by
  rcases v with v | v <;> grind
end

-- If all four conjugates contribute double contact, degree six is insufficient.
theorem contact (m : Nat) (h : 4*2 ≤ m) (b : m ≤ 6) : False := by omega
end Sextic

namespace Endpoint

-- If A,B,C stand for the three g-values the cyclic left hand sides agree.
section
variable {R : Type} [Lean.Grind.CommRing R]
def contact (a b c : R) := (a-b)^2+2*(c-1)
theorem cyclic (a b c : R) :
    contact a b c - contact a c b = (b-c)*(b+c-2*a-2) := by
  unfold contact
  grind

-- Trace of the logarithmic derivative ratio, P=0,P'=infinity.
-- The points in the other two pairs have coordinates (u,v) and (w,z).
theorem logTrace (u v w z : R) :
    (v+u)*(z+w)+((u-z)*(v-w)+(u-w)*(v-z))=2*(u*v+w*z) ∧
    (u-z)*(v-w)-(u-w)*(v-z)= -((v-u)*(z-w)) := by grind

theorem ellipticNorm (x i j k y : R) (h : y^2=(x-i)*(x-j)*(x-k)) :
    (2*y)*(-2*(k-i)*(k-j)*y) =
      (-4*(k-i))*(x-j)*(k-j)*(x-i)*(x-k) := by grind

theorem boundIdentity (a : R) :
    (1+a)^2-(1-a)^2=4*a ∧
    2*((1+a)-(1-a))*(1-a)=4*a*(1-a) := by grind
end

theorem primitive (p q : Int) (h : p^4+p*q^3=q^4) :
    p%2=0 ∧ q%2=0 := by
  have h2 := congrArg (fun x : Int => x%2) h
  change (p^4+p*q^3)%2=q^4%2 at h2
  have t (x : Int) : x^4%2=x%2 ∧ x^3%2=x%2 := by
    have c3 : x^3%2=((((x%2)*(x%2))%2)*(x%2))%2 := by
      rw [show x^3=x*x*x by grind, Int.mul_emod, Int.mul_emod x x]
    have c4 : x^4%2=(x^3%2*(x%2))%2 := by
      rw [show x^4=x^3*x by grind, Int.mul_emod]
    rw [c4,c3]
    rcases (show x%2=0 ∨ x%2=1 by omega) with e | e <;> rw [e] <;> decide
  rw [Int.add_emod, (t p).1, (t q).1, Int.mul_emod, (t q).2] at h2
  rcases (show p%2=0 ∨ p%2=1 by omega) with e | e <;>
    rcases (show q%2=0 ∨ q%2=1 by omega) with f | f <;>
      rw [e,f] at h2 <;> first | omega | contradiction
end Endpoint
namespace Parallel
section
variable {R : Type} [Lean.Grind.CommRing R]
def fifth (a b c d e f : R) :=
  128*a^4*f-64*a^3*(b*e+c*d)+48*a^2*(b^2*d+b*c^2)-40*a*b^3*c+7*b^5
def obstruction (v : R) :=
  -16-36*v+768*v^2+183*v^3-82*v^4-17*v^5

theorem vanishing (p q r s t : R) :
    fifth (p^2) (2*p*q) (q^2+2*p*r) (2*p*s+2*q*r)
      (2*p*t+2*q*s+r^2) (2*q*t+2*r*s)=0 := by
  unfold fifth
  grind

theorem obstructionFormula (v : R) :
    fifth (2*v+v^2) (4*v^2) (6*v^2-26*v) (4*v^2) (1+80*v+v^2) (-4) =
      512*v^4*obstruction v := by
  unfold fifth obstruction
  grind

theorem difference (v : R) :
    obstruction v - (-16*v^5-36*v^4+768*v^3+183*v^2-82*v-17)=
      (1-v)*(1+47*v+632*v^2+47*v^3+v^4) ∧ obstruction (1:R)=800 := by
  unfold obstruction
  grind

theorem disc (u v : R) :
    v*(-6*(u^4-6*u^2+1))^2 -
      4*(v*(u+1)^4-4*u^4)*((u-1)^4-4*v) =
    16*((2*v+v^2)+4*v^2*u+(6*v^2-26*v)*u^2+4*v^2*u^3+
      (1+80*v+v^2)*u^4-4*u^5+(6-26*v)*u^6-4*u^7+(1+2*v)*u^8) := by grind

theorem boosts (u k t : R) :
    (k^2*t^2*(u+1)^2-(u-1)^2)^2-4*k^2*(t^2*u^2-1)^2-
      k^2*t^2*(4*(u^2-1)^2-16*u^2) =
    k^2*(k^2*(u+1)^4-4*u^4)*t^4-6*k^2*(u^4-6*u^2+1)*t^2+
      ((u-1)^4-4*k^2) := by grind
end
end Parallel
namespace EndpointReduction
def order (p : Nat) :=
  1 + ((List.range p).flatMap fun x => (List.range p).filter fun y =>
    (y*y)%p == (x*(x+1)*(x+4))%p).length

theorem orders : order 7=8 ∧ order 17=16 := by decide +kernel

theorem limiting :
    ((-4+2*6:Int)%5≠0 ∧ (-4-2*6:Int)%5≠0) ∧
    ((20-2*6:Int)%3≠0 ∧ (20+2*6:Int)%3≠0) := by decide

section
variable {R : Type} [Lean.Grind.CommRing R]
theorem hyperbola (a b : R) :
    (a^2+4*a*b+2*b^2)^2+(a^2-2*b^2)^2=2*(a^2+2*a*b+2*b^2)^2 := by grind

theorem move (s x h j d : R) (eq : h^2+d^2=2*j^2) :
    ((s^2+2*x^2)*h+4*s*x*j)^2+((s^2-2*x^2)*d)^2 =
      2*((s^2+2*x^2)*j+2*s*x*h)^2 := by grind

theorem comparison (u v r s : R) (hu : u*r=1) (hv : v*s=1) :
    (u*v-r*s)*(u*s-r*v)=(u^2+r^2)-(v^2+s^2) := by grind
end
end EndpointReduction
namespace Torus25
-- Code x+5y represents x+y√2.
def add (a b : Nat) := (a%5+b%5)%5 + 5*((a/5+b/5)%5)
def mul (a b : Nat) :=
  ((a%5)*(b%5)+2*(a/5)*(b/5))%5 + 5*((a/5*(b%5)+b/5*(a%5))%5)
def bar (a : Nat) := a%5+5*((4*(a/5))%5)
def sq (a : Nat) := mul a a
def inv (a : Nat) := mul (bar a) ((mul a (bar a))^3%5)
def nonzero := (List.range 24).map (·+1)
def issq (a : Nat) := (mul a (bar a)) == 0 || (mul a (bar a)) == 1 ||
  (mul a (bar a)) == 4

def ok (a b e t m n : Nat) : Bool :=
  let r := mul 4 (mul (bar a) (inv a))
  let s := mul (inv a) (add e (add (mul b t) (mul (bar b) (inv t))))
  let w := add (sq s) (mul 3 r)
  let h := add m (mul n (sq (inv t)))
  let k := add m (mul n (sq t))
  issq (add (add (sq (mul h r)) (sq (mul k (inv r))))
    (mul (mul h k) (add (sq (mul w (inv r))) 3)))

def reduced (a b e : Nat) := nonzero.all fun t =>
  ok a b e t 1 2 && ok a b e t 2 1

def survives (e : Nat) :=
  nonzero.flatMap fun a =>
    if e == 1 || a%5 == 1 || a == 5 then
      (nonzero.filter fun b => reduced a b e).map (a, ·)
    else []

theorem empty : survives 1 = [] := by decide +kernel
theorem eight : survives 0 = [(6,13),(6,17),(11,7),(11,23),
    (16,8),(16,22),(21,12),(21,18)] := by decide +kernel

theorem properties : ((survives 0).all fun (a,b) =>
    add (mul a (bar a)) (mul b (bar b)) == 0 &&
    sq (mul (bar b) (inv a)) == 4) = true := by decide +kernel
end Torus25
section
variable {R : Type} [Lean.Grind.CommRing R]
-- Cleared quadratic norm, where x,y are the conjugate values of v.
theorem normFormula (x y h k : R) :
    (h*x^4+k)*(h*y^4+k) =
      h^2*(x*y)^4+k^2+h*k*(((x+y)^2-2*x*y)^2-2*(x*y)^2) := by grind

theorem residualSquare (a b m n : R) (ha : a^2= -n)
    (hb : b^2 + 2*a^2=0) (hm : 2*a*b=m) :
    m^2+8*n^2=0 := by grind

theorem opposite (a c : R) (hp : a+c=0) (hm : a-c=0) :
    2*a=0 ∧ 2*c=0 := by grind
end

end StrategicB
