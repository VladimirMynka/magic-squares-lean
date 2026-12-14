import Std

/-! Strategic E. Finite arithmetic on the exact character ledger of Strategic C,
and symbolic identities for the curve argument. See the report for the
geometric deductions and the separate finite-field enumeration. -/
namespace StrategicE
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev V := Int × Int × Int
def grid : List V := ([-1,0,1] : List Int).flatMap fun i => [-1,0,1].map fun j => (1,i,j)
def cross (u v : V) : V :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)
def dot (u v : V) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cells := List.range 9
def pick (r : Nat) := cells.filter (fun i => r.testBit i)
def forms (r : Nat) := (pick r).map (fun i => grid[i]!)
def mask (s : List Nat) : Nat := (s.map (2^·)).sum
def sym (s i : Nat) :=
  let x := if s.testBit 0 then 2-i/3 else i/3
  let y := if s.testBit 1 then 2-i%3 else i%3
  if s.testBit 2 then 3*y+x else 3*x+y
def group := List.range 8
def orbit (r : Nat) := (group.map (fun s => mask ((pick r).map (sym s)))).eraseDups
def eight := [383,255,495]
theorem burnside :
    group.map (fun s => (cells.filter (fun i => sym s i == i)).length) = [9,3,3,1,3,1,1,3] ∧
    eight.map (fun r => (orbit r).length) = [4,4,1] ∧
    cells.all (fun i => (eight.flatMap orbit).contains (511-2^i)) = true ∧
    (9+4*3+3*1)/8 = 3 := by decide +kernel

def triples := [7,73,273,146,84,292,56,448]
def triple (r : Nat) := triples.filter (fun t => t &&& r == t)
def pt (t : Nat) := cross (forms t)[0]! (forms t)[1]!
def incidence := (List.range 512).filter fun r =>
  (pick r).length == 3 && dot (pt r) (forms r)[2]! == 0
def stats (r : Nat) :=
  let n := (pick r).length
  let t := (triple r).length
  (t,n*(n-1)/2-3*t,t*2^(n-4))
theorem nodes :
    incidence = [7,56,73,84,146,273,292,448] ∧
    triples.all (fun t => (cells.filter fun i => dot (pt t) grid[i]! == 0) == pick t) = true ∧
    (eight ++ [511]).map stats = [(6,10,96),(5,13,80),(4,16,64),(8,12,256)] := by
  decide +kernel

-- One square class per independent split difference, ordered 6a through 6p.
def six : List (Nat × List Int) :=
  [(500,[-2]),(380,[]),(469,[1]),(504,[1,-1]),(492,[]),(476,[1]),(444,[]),
   (252,[1]),(442,[1]),(485,[-2]),(365,[1,-1]),(490,[1,-3]),(378,[1,3]),
   (462,[1]),(350,[1,1,2]),(238,[1,1,-1,3])]
def ledger := six.flatMap fun (r,l) => (orbit r).map fun s => (s,l)
def chars (r : Nat) := (List.range 512).filter fun s => s &&& r == s && (pick s).length % 2 == 0
theorem completeSix :
    ledger.length = 84 ∧ ((List.range 512).filter fun r => (pick r).length == 6).all
      (fun r => (ledger.map Prod.fst).contains r) = true := by decide +kernel
def four (a b c d : V) : Int :=
  dot (cross a b) c * dot (cross a b) d * dot (cross c d) a * dot (cross c d) b
def core (s : Nat) : List Int :=
  match forms s with
  | [] => [1]
  | [a,b,c,d] => let k := four a b c d; if k == 0 then [] else [k]
  | [_,_,_,_,_,_] => (ledger.lookup s).getD []
  | _ => if s == 495 then [1,-1,3] else []
def nodePart (r s : Nat) := ((triple r).filter (fun t => t &&& s == 0)).map fun t =>
  ((forms s).map (dot (pt t))).prod
def part (r s : Nat) := core s ++ nodePart r s
def classes : List Int := [-6,-3,-2,-1,1,2,3,6]
def square (i : Int) := i > 0 && (Nat.sqrt i.toNat)^2 == i.toNat
def summary (r : Nat) :=
  let cs := chars r
  let l := cs.flatMap (part r)
  (cs.length,l.length,classes.map fun d => (l.filter (fun k => square (k*d))).length)
theorem ranksA : summary 383 = (128,164,[0,2,15,18,86,34,5,4]) := by decide +kernel
theorem ranksB : summary 255 = (128,157,[0,5,7,23,86,21,11,4]) := by decide +kernel
theorem ranksC : summary 495 = (128,150,[0,4,4,5,82,32,15,8]) := by decide +kernel
theorem ranksNine : summary 511 = (256,426,[0,8,28,57,222,84,19,8]) := by decide +kernel

def invariants (n : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let h := 2^(n-3)
  let k := (n-6)^2*h
  let pg := if n == 8 then 8*9/2-5 else 9*10*11/6-6*9
  let e := 12*(1+pg)-k
  (h,k,pg,e,e-2,e-2-2*pg,1+h*(n-6)/4)
theorem numbers : invariants 8 = (32,128,31,256,254,192,17) ∧
    invariants 9 = (64,576,111,768,766,544,49) := by constructor <;> rfl

section Identities
variable {R : Type} [Lean.Grind.CommRing R]

theorem ap (a b : R) :
    (a^2-2*a*b-b^2)^2+(a^2+2*a*b-b^2)^2=2*(a^2+b^2)^2 := by grind

theorem norm (t r w h : R) (hh : h^2=2) (hr : t^2+r^2=2*w^2) :
    (r+h*w)*(r-h*w)= -t^2 ∧ (r+h*w)-(r-h*w)=2*h*w := by grind

theorem gridId (t w v : R) (i j : R) :
    t^2+i*(v^2-t^2)+j*(w^2-t^2)=i*v^2+j*w^2+(1-i-j)*t^2 := by grind

theorem jet (x dx p : R) :
    (x+p*dx)^2=x^2+p*(2*x*dx)+p^2*dx^2 := by grind
theorem liftProduct (x y dx dy p : R) :
    (x+p*dx)*(y+p*dy)=x*y+p*(x*dy+y*dx)+p^2*dx*dy := by grind
theorem shiftTen (a b c t : R) :
    45*a*t^2+9*b*t+c=5*(9*a*t^2)+9*b*t+c := by grind
theorem splitFour (a b u v : R) :
    (a*u)*(b*u)*v*(a*b*v)=(a*b*u*v)^2 := by grind

def oct (m s d : R) :=
  (m+s)*(m-s)*(m+d)*(m-d)*(m+s+d)*(m+s-d)*(m-s+d)*(m-s-d)
theorem octic (m s d : R) :
    oct m s d = (m^2-s^2)*(m^2-d^2)*((m^2-s^2-d^2)^2-4*s^2*d^2) := by
  unfold oct
  grind
theorem centre (s d : R) : oct 0 s d = (s*d*(s^2-d^2))^2 := by
  rw [octic]
  grind
theorem Qone (m s d i : R) (h : m^2=s^2+d^2) (hi : i^2= -1) :
    oct m s d = (2*i*s^2*d^2)^2 := by
  rw [octic,h]
  grind
theorem Qtwo (m s d r : R) (h : m^2=s^2-3*d^2) (hr : r^2=3) :
    oct m s d = (2*r*d^2*(s^2-4*d^2))^2 := by
  rw [octic,h]
  grind
theorem firstParam (u v : R) :
    let m := u^2+v^2
    let s := u^2-v^2
    let d := 2*u*v
    m^2=s^2+d^2 ∧ m+s=2*u^2 ∧ m-s=2*v^2 ∧ m+d=(u+v)^2 ∧ m-d=(u-v)^2 ∧
    m+s+d=2*u*(u+v) ∧ m+s-d=2*u*(u-v) ∧
    m-s+d=2*v*(v+u) ∧ m-s-d=2*v*(v-u) := by dsimp; grind
theorem secondParam (u v : R) :
    let m := u^2-3*v^2
    let s := u^2+3*v^2
    let d := 2*u*v
    m^2=s^2-3*d^2 ∧ m+s=2*u^2 ∧ m-s= -6*v^2 ∧
    m+d=(u+3*v)*(u-v) ∧ m-d=(u-3*v)*(u+v) ∧
    m+s+d=2*u*(u+v) ∧ m+s-d=2*u*(u-v) ∧
    m-s+d=2*v*(u-3*v) ∧ m-s-d= -2*v*(u+3*v) := by dsimp; grind
end Identities

def span (edges : List Nat) := edges.foldl
  (fun s e => (s ++ s.map (fun x => x ^^^ e)).eraseDups) [0]
def qdata (n : Nat) (edges : List Nat) :=
  let b := edges.foldl (· ||| ·) 0
  let k := (span edges).length
  (k,2^(n-1)/k,1+k*((pick b).length-4)/4)
theorem conicCovers :
    qdata 8 [5,9,6,10] = (8,16,1) ∧ qdata 9 [5,9,6,10,48] = (16,16,9) ∧
    qdata 8 [5,9,18,34,40,20] = (32,4,17) ∧
    qdata 9 [5,9,18,34,40,20,192] = (64,4,65) := by decide +kernel

theorem charFive :
    ((List.range 5).flatMap fun w => ((List.range 5).filter (fun r =>
      (1+r*r)%5 == 2*w*w%5)).map (fun r => (w,r))) =
      [(0,2),(0,3),(1,1),(1,4),(4,1),(4,4)] ∧
    ((List.range 5).flatMap fun a => ((List.range 3).filter (fun b =>
       (4*a^3+27*b^2)%5 != 0)).map (fun b => (a,b))).length = 12 := by decide +kernel

theorem switchClass : four grid[2]! grid[7]! grid[0]! grid[5]! = 24 := by decide +kernel
theorem degLower (D m d : Nat) (h : D=m+2*d) (hm : m%2=0) (excluded : 10<D) :
    D%2=0 ∧ 12≤D ∧ 24≤2*D ∧ (d=2 → 8≤m) := by omega
theorem limitAtTen (D m d : Nat) (h : D=m+2*d) (hm : m%2=0) (hd : D≤10) :
    D=0 ∨ D=2 ∨ D=4 ∨ D=6 ∨ D=8 ∨ D=10 := by omega

-- Arithmetic used for special-fibre intersection bounds.
theorem pairConflict (r s a b : Nat) (hr : 1≤r) (hs : 1≤s)
    (budget : r+s+a+b≤5) (first : 4*r≤2*s+a) (second : 4*s≤2*r+b) :
    False := by omega
theorem noMultiple (r n : Nat) (hr : 2≤r) (budget : r+n≤5) (h : 4*r≤2*n) :
    False := by omega
theorem noMixed (r n k : Nat) (hr : 1≤r) (hk : 1≤k) (budget : r+n+2*k≤5)
    (h : 4*r≤n+k) : False := by omega
theorem smallGenusTwo (D : Nat) (hd : D≤6) (h : D≥3)
    (rr : 6≤D-1) : False := by omega

-- Lines over F5, counting proportionality classes including vanishing cells.
def f5reps : List V :=
  let f : List Int := [0,1,2,3,4]
  (f.flatMap fun i => f.map fun j => (1,i,j)) ++ (f.map fun j => (0,1,j)) ++ [(0,0,1)]
def red (x : V) : V := (x.1%5,x.2.1%5,x.2.2%5)
def times (a : Int) (x : V) : V := red (a*x.1,a*x.2.1,a*x.2.2)
def linear (r : Nat) := f5reps.filterMap fun v =>
  let us := ((forms r).map (fun x => red (cross v x))).filter (· != (0,0,0))
  let b := (us.map fun u => f5reps.find? fun q => red (cross q u) == (0,0,0)).eraseDups.length
  if b ≤ 4 && us.all (fun u => !(us.contains (times 2 u) || us.contains (times 3 u)))
  then some (v,b) else none
def axisLines : List (V × Nat) := [((1,0,0),4),((0,1,0),3),((0,0,1),3)]
theorem linesFive :
    linear 383 = axisLines ∧
    linear 255 = [((1,0,0),4),((0,1,0),3),((0,1,4),4),((0,0,1),3)] ∧
    linear 495 = [((1,0,0),4),((0,1,0),3),((0,1,2),4),((0,1,3),4),((0,0,1),3)] := by
  decide +kernel

section Cubic
variable {R : Type} [Lean.Grind.CommRing R]
theorem poles (a b c d t : R) :
    ((a*t+b)*t*(t-1)+c*(t-1)+d*t)^2 =
    c^2*(t-1)^2+d^2*t^2+
    t*(t-1)*((a*t+b)^2*t*(t-1)+2*(a*t+b)*(c*(t-1)+d*t)+2*c*d) := by grind
theorem slope (a b c d : R) (h : b=d) (k : a+b+c=0) :
    (a^2-c^2-d^2)^2=4*c^2*d^2 := by grind
theorem threeDirections (x y z : R)
    (p : (x+2*y)^2=8*z) (q : (2*x+y)^2=8*z) (r : (x+y)^2=4*z) :
    144*z^2=0 := by
  have h : 2*x*y=4*z := by grind
  have j : x^2+y^2=0 := by grind
  have l : 3*x^2=3*y^2 := by grind
  calc
    144*z^2 = (6*x^2)*(6*y^2) := by grind
    _ = 0 := by grind
theorem cancellation (a b c : R) :
    a*(c+1)^2+b*c^2=(a+b)*c^2+2*a*c+a := by grind
theorem constantStep (x y : R) :
    (x+y)^2-(x-y)^2=4*x*y ∧ (x+y)^2+(x-y)^2=2*(x^2+y^2) := by grind
end Cubic

theorem pairAtTwelve (r s a b : Nat) (hr : 1≤r) (hs : 1≤s)
    (budget : r+s+a+b≤6) (first : 4*r≤2*s+a) (second : 4*s≤2*r+b) :
    r=1 ∧ s=1 ∧ a=2 ∧ b=2 := by omega
theorem liftCases :
    471^2 < 222121 ∧ 222121 < 472^2 ∧
    600^2 < 360721 ∧ 360721 < 601^2 ∧
    425^2-205^2=138600 ∧ 565^2-425^2=138600 ∧
    373^2-23^2=138600 ∧ 527^2-373^2=138600 := by decide +kernel

-- Possible collisions of moving radicals at finite aperture, on the full grid.
def collision (t : Nat) (allowed : List (Int × Int)) : Bool :=
  let rest := forms (511-t)
  rest.all fun u => rest.all fun v =>
    let p := cross u v
    let y := dot (forms t)[1]! p
    let x := dot (forms t)[0]! p - y
    y == 0 || allowed.any (fun (a,b) => b*x == a*y || b*x == -(a*y))
theorem apertures :
    collision 7 [(0,1),(1,1),(1,2),(1,3)] = true ∧
    collision 56 [(0,1),(1,1),(2,1)] = true ∧
    collision 273 [(0,1),(1,1),(2,1),(3,1)] = true := by decide +kernel

theorem twoPencils (N d f m k : Nat)
    (a : N=m+2*d) (b : N=k+2*f) (c : m+k≤N) (e : 12≤N) :
    N≤2*(d+f) ∧ (d=2 → 8≤m ∧ 4≤f) := by omega

-- Shift and multiplication in local frames, including the first lift.
section Frame
variable {R : Type} [Lean.Grind.CommRing R]
theorem veronese (a b : R) :
    (a^2-2*a*b-b^2)+(a^2+2*a*b-b^2)+2*(a^2+b^2)=4*a^2 ∧
    2*(a^2+b^2)-((a^2-2*a*b-b^2)+(a^2+2*a*b-b^2))=4*b^2 ∧
    (a^2+2*a*b-b^2)-(a^2-2*a*b-b^2)=4*a*b := by grind
theorem ellBasis (x y u v a b : R)
    (p : y^2=x^3+a*x+b) (q : v^2=u^3+a*u+b) :
    (y+v)*(y-v)=(x-u)*(x^2+x*u+u^2+a) := by grind
theorem ellFrame (t Y a b : R) (h : Y^2=1+a*t^4+b*t^6) :
    (Y*t)^2=t^2+a*t^6+b*t^8 := by grind
theorem normPair (a b c d t : R) (h : c*d=1) :
    (c*a^2+d*b^2)^2*t^2=t^2*(c^2*a^4+2*a^2*b^2+d^2*b^4) := by grind
theorem poleSquare (a b x y : R) (p : x*y=1) :
    (a*x+b*y)^2=a^2*x^2+2*a*b+b^2*y^2 := by grind
theorem exceptionalCorrection (x p q : R) :
    4*x+2*p*q+2*q*p-2*p*q=2*(2*x+p*q) := by grind
end Frame

theorem jetSizes :
    2+8*8=66 ∧ (2*8+1)*5=85 ∧ (64:Nat)<65 ∧ 2*8-14=2 ∧
    5^21<2^53 := by decide +kernel

-- Five tangencies determine the dual conic. Work with twice its matrix.
abbrev Mat := V × V × V
def lin (s t : Int) (a b : V) : V :=
  (s*a.1+t*b.1,s*a.2.1+t*b.2.1,s*a.2.2+t*b.2.2)
def prodMat (a b : V) : Mat :=
  (lin a.1 b.1 b a,lin a.2.1 b.2.1 b a,lin a.2.2 b.2.2 b a)
def evaluate (q : Mat) (v : V) : Int :=
  dot v (dot q.1 v,dot q.2.1 v,dot q.2.2 v)
def adj (q : Mat) : Mat :=
  (cross q.2.1 q.2.2,cross q.2.2 q.1,cross q.1 q.2.1)
def dual (a b c d f : V) : Mat :=
  let p := prodMat (cross a b) (cross c d)
  let q := prodMat (cross a c) (cross b d)
  let s := evaluate q f
  let t := -(evaluate p f)
  (lin s t p.1 q.1,lin s t p.2.1 q.2.1,lin s t p.2.2 q.2.2)
def tangentRow (r m : Nat) : Option (Nat × Nat) :=
  if m &&& r != m || !(triple m).isEmpty then none else
  match forms m with
  | [a,b,c,d,f] =>
    let q := dual a b c d f
    let x := adj q
    let s := (forms r).filter (fun u => evaluate q u != 0)
    let pairs := s.flatMap fun u => s.filter fun v =>
      u != v && evaluate x (cross u v) == 0
    if dot q.1 x.1 == 0 then some (0,0) else some (s.length,pairs.length/2)
  | _ => none
def tangencies (r : Nat) :=
  let rows := (List.range 512).filterMap (tangentRow r)
  (rows.length,rows.count (3,0),rows.count (3,1),rows.count (2,0))
theorem tangentCheck : eight.map tangencies = [(9,8,1,0),(14,8,0,6),(20,4,4,12)] := by
  decide +kernel

-- At corner 0 only 8a retains the third triple. The 8b and 8c directions
-- each determine a binary quadratic, also in characteristic five.
def dirRow (i j : Int) : V := (i*i,i*j,j*j)
theorem cubicCorners :
    eight.map (fun m => ((triple m).filter fun r => r.testBit 0).length) = [3,2,2] ∧
    dot (dirRow 1 1) (cross (dirRow 1 2) (dirRow 2 1)) = 3 ∧
    dot (dirRow 1 2) (cross (dirRow 2 1) (dirRow 2 2)) = 12 := by decide +kernel

-- The two columns of the restricted symmetry action on A and the leading
-- coefficient of cell zero are (0,1) and (16,-8) mod 5.
theorem sliceTransverse (u v : Int) (a : (16*v)%5=0) (b : (u-8*v)%5=0) :
    u%5=0 ∧ v%5=0 := by omega

namespace SecondOrder
-- Four lifts modulo 25 in the jet table order. After A,B each group of eight
-- is in the basis x^4, x^2*y, x^3, x*y, x^2, y, x, 1.
def lifts : List (List Nat) := [
  [4,5,1,0,10,0,24,0,5,16,11,23,12,9,20,22,22,14,21,11,10,15,4,6,5,11,11,2,12,16,20,3,22,14,21,0,23,0,7,0,2,1,6,13,10,20,19,23,5,21,21,14,10,10,4,19,5,11,6,12,10,5,19,2,5,21],
  [4,20,1,0,15,0,24,0,20,16,11,11,13,12,20,4,3,14,21,2,15,20,4,17,20,11,11,14,13,13,20,21,3,14,21,0,2,0,7,0,23,1,6,16,15,10,19,11,20,21,21,23,15,5,4,8,20,11,6,9,15,15,19,14,20,21],
  [4,20,1,0,15,0,24,0,20,16,11,14,13,13,20,21,3,14,21,23,15,5,4,8,20,11,11,11,13,12,20,4,3,14,21,0,2,0,7,0,23,1,6,9,15,15,19,14,20,21,21,2,15,20,4,17,20,11,6,16,15,10,19,11,20,21],
  [4,5,1,0,10,0,24,0,5,16,11,2,12,16,20,3,22,14,21,14,10,10,4,19,5,11,11,23,12,9,20,22,22,14,21,0,23,0,7,0,2,1,6,12,10,5,19,2,5,21,21,11,10,15,4,6,5,11,6,13,10,20,19,23,5,21]]

-- Pack positive polynomial coefficients in base 2^40. A section is a + b*y.
def baseX : Nat := 1 <<< 40
def sectionSq (p : List Nat) (k : Nat) : Nat :=
  let c := fun j => p[2+8*k+j]!
  let x := baseX
  let a := c 7 + x*(c 6 + x*(c 4 + x*(c 2 + x*c 0)))
  let b := c 5 + x*(c 3 + x*c 1)
  a*a + b*b*(x^3+p[0]!*x+p[1]!) + (2*a*b <<< 360)

-- 16 coefficients per grid relation, pure powers first. Negative multipliers
-- have 125 added. Only residues mod 125 will be used.
def evaluateGrid (p : List Nat) : Nat :=
  let q := sectionSq p
  let row := fun k =>
    let i := k/3
    let j := k%3
    q k + (i+j-1)*q 0 + (125-i)*q 3 + (125-j)*q 1
  [2,4,5,6,7].foldr (fun k a => row k + (a <<< 640)) 0

def coord (p i : Nat) := (p >>> (40*i)) % baseX
def column (p : Nat) := (List.range 80).foldr
    (fun i a => (coord p i / 25) % 5 + (a <<< 6)) 0

-- Lane entries after a scaled addition are at most 20. Add 27 per lane
-- to detect entries >= 5 via bit five; the guard never overflows a lane.
def lanes : Nat := ((1 <<< 480)-1)/63
def subFive (v : Nat) := v - 5 * (((v + 27*lanes) &&& (32*lanes)) >>> 5)
def small (v : Nat) := subFive (subFive (subFive (subFive v)))
def digit (v i : Nat) := (v >>> (6*i)) % 64
def eliminate (v : Nat) (entry : Nat × Nat) :=
  let c := digit v entry.1
  if c == 0 then v else small (v+(5-c)*entry.2)
def insertCol (piv : List (Nat × Nat)) (w : Nat) :=
  let v := piv.foldl eliminate w
  match (List.range 80).find? (fun i => digit v i != 0) with
  | none => piv
  | some i => piv ++ [(i,small (v * [0,1,3,2,4][digit v i]!))]
def cert (p : List Nat) : Bool :=
  let ids := (List.range 66).filter (fun i => i != 0 && i != 2)
  let fs := (p :: ids.map (fun i => p.set i (p[i]!+25))).map evaluateGrid
  p.length == 66 && p.all (· < 25) && p[0]! == 4 && p[2]! == 1 &&
    fs.all (fun v => (List.range 80).all (fun i => coord v i % 25 == 0)) &&
    ((fs.map column).foldl insertCol []).length == 65

theorem obstructionI : cert lifts[0]! = true := by decide +kernel
theorem obstructionII : cert lifts[1]! = true := by decide +kernel
theorem obstructionIII : cert lifts[2]! = true := by decide +kernel
theorem obstructionIV : cert lifts[3]! = true := by decide +kernel
end SecondOrder

#print axioms burnside
#print axioms nodes
#print axioms completeSix
#print axioms ranksA
#print axioms ranksB
#print axioms ranksC
#print axioms ranksNine
#print axioms numbers
#print axioms ap
#print axioms norm
#print axioms gridId
#print axioms jet
#print axioms liftProduct
#print axioms shiftTen
#print axioms splitFour
#print axioms octic
#print axioms centre
#print axioms Qone
#print axioms Qtwo
#print axioms firstParam
#print axioms secondParam
#print axioms conicCovers
#print axioms charFive
#print axioms switchClass
#print axioms degLower
#print axioms limitAtTen
#print axioms pairConflict
#print axioms noMultiple
#print axioms noMixed
#print axioms smallGenusTwo
#print axioms linesFive
#print axioms poles
#print axioms slope
#print axioms threeDirections
#print axioms cancellation
#print axioms constantStep
#print axioms pairAtTwelve
#print axioms liftCases
#print axioms apertures
#print axioms twoPencils
#print axioms veronese
#print axioms ellBasis
#print axioms ellFrame
#print axioms normPair
#print axioms poleSquare
#print axioms exceptionalCorrection
#print axioms jetSizes
#print axioms tangentCheck
#print axioms cubicCorners
#print axioms sliceTransverse
#print axioms SecondOrder.obstructionI
#print axioms SecondOrder.obstructionII
#print axioms SecondOrder.obstructionIII
#print axioms SecondOrder.obstructionIV
end StrategicE
