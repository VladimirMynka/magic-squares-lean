import Std

/-! Exact algebra and finite certificates for Strategic F. Geometry, local
field interpretation and valuation trees are in the paper. -/
namespace StrategicF
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def grid : List (Int × Int) :=
  [(1,0),(-1,-1),(0,1),(-1,1),(0,0),(1,-1),(0,-1),(1,1),(-1,0)]
def area (i j k : Nat) : Int :=
  let (a,b) := grid[i]!
  let (c,d) := grid[j]!
  let (e,f) := grid[k]!
  (c-a)*(f-b)-(d-b)*(e-a)
def cells := List.range 9
def pairs := cells.flatMap fun i => (cells.filter (i < ·)).map (i, ·)
def lines := pairs.flatMap fun (i,j) =>
  (cells.filter fun k => j < k && area i j k == 0).map fun k => [i,j,k]
def sameClass (a b : Int) := [1,4,9,16].contains (a*b)

theorem slopes :
    (pairs.all fun (i,j) =>
      let vals := cells.map (area i j)
      vals.all (fun a => a.natAbs ≤ 4) &&
      (vals.eraseDups.all fun a => vals.eraseDups.all fun b =>
        !sameClass a b || a == b || ((vals.count a == 1) && (vals.count b == 1) && (vals.count 0 == 2)))) = true := by decide

def quads := pairs.flatMap fun (i,j) =>
  (pairs.filter fun (k,l) => j < k && l < lines.length).map fun (k,l) =>
    [lines[i]!,lines[j]!,lines[k]!,lines[l]!]
theorem noK4 :
    lines.length = 8 ∧ quads.length = 70 ∧
    (quads.all fun q => !(q.flatten.eraseDups.length == 6 &&
        q.flatten.eraseDups.all fun i => q.flatten.count i == 2 &&
        q.all fun a => q.all fun b => a == b || a.any b.contains)) = true := by decide

theorem branches (g m n : Nat) (hg : g ≤ 1) (hm : m = 4 ∨ m = 8)
    (rh : 4*g + 4*m = 4 + m*n) :
    (m = 8 ∧ g = 1 ∧ n = 4) ∨ (m = 4 ∧ n = 3+g) := by
  rcases hm with h | h <;> subst m <;> omega

theorem conicCount (e t : Nat) (n : e+t=7) (cap : e ≤ 6)
    (inc : 2*e ≤ 4 + t) (tang : t ≤ 3) : False := by omega

theorem quarticCount (a b c r : Nat) (n : a+b+c+r=7)
    (ab : a+b ≤ 3) (ac : a+c ≤ 3) (bc : b+c ≤ 3)
    (ord : c ≤ b ∧ b ≤ a) (connected : b ≥ 1)
    (atVertex : a+b+r ≤ 6) :
    (a = 2 ∧ b = 1 ∧ c = 1 ∧ r = 3) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ r = 4) := by omega

theorem mixed (m n d e k : Nat) (a : m+2*d=8) (b : n+2*e=8)
    (c : 2 ≤ d) (f : 2 ≤ e) (h : m+n+4*k=8) :
    (m=2 ↔ n=2) ∧ (m=0 ∨ m=2 ∨ m=4) := by omega

theorem adjacent (m n r d : Nat) (h : m+2*d=8) (q : 2 ≤ d)
    (k : m+n=8 ∨ m+n=0)
    (other : r+n=8 ∨ r+n=0) (bound : n ≤ 4 ∧ r ≤ 4) (op : r>0 → m=0) : m=0 ∧ n=0 ∧ r=0 := by omega
variable {R : Type} [Lean.Grind.CommRing R]
theorem corner (e g d b l : R) (lin : b=2*e+l*(d-g))
    (net : b^2=d^2+2*g^2-2*e^2) :
    let x := d-g
    3*(2*e^2-g^2)=x*(2*g-4*l*e+(1-l^2)*x) ∧
    3*(2*e^2-d^2)=x*(-4*d-4*l*e+(2-l^2)*x) ∧
    2*(2*e^2-g^2)+2*g^2-d^2=4*e^2-d^2 := by
  dsimp
  grind

theorem cornerNetDet (l : R) :
    6*((-3)*(l^2-1)-1)+12*l^2=6*(2-l^2) := by grind
theorem contactBudget (j degree apertureDegree : Nat)
    (hj : j > 0) (hd : degree ≥ 2) (ha : apertureDegree ≤ 4)
    (h : 2*j*degree ≤ apertureDegree) :
    j=1 ∧ degree=2 ∧ apertureDegree=4 := by
  have h1 := Nat.mul_le_mul_left (2*j) hd
  have h2 := Nat.mul_le_mul_right degree (show 2 ≤ 2*j by omega)
  omega

theorem bdDegree (m n : Nat) (hm : m ≤ 4) (hn : n ≤ 4)
    (h : m+n=8 ∨ m+n=0) :
    (m=0 ∧ n=0) ∨ (m=4 ∧ n=4) := by omega

theorem exceptionalContact (d b h f l : R)
    (r : d-b=l*(h-f)) (s : d^2-b^2=h^2-f^2) :
    (h-f)*(l*(d+b)-(h+f))=0 := by grind

end StrategicF
namespace StrategicF.Octic
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {R : Type} [Lean.Grind.CommRing R]

theorem missed (a b k d : Nat) (degrees : a+b ≤ 8)
    (cancel : d+4 ≤ a+b) (ram : 4+2 ≤ 2*k)
    (cases : a+b ≤ 6 ∧ k=d ∨ 2*k=d) : False := by omega

theorem threeBlocks (a b c : Nat) (h : a+b+c=4)
    (ord : 1 ≤ a ∧ a ≤ b ∧ b ≤ c) : a=1 ∧ b=1 ∧ c=2 := by omega

theorem contact (q b c : R) :
    5*(1-c*q)*(q-b)-3*c*q*(q-b)-5*q*(1-c*q) =
      -(5*b-8*b*c*q+3*c*q^2) := by grind

theorem contactOrders (m n : Nat) (h : m+n=2) (p : 0<m) :
    2 < 4*m-2 + (4*n-2) := by omega

theorem signBalance (a b c d : Int)
    (x : a+b-c-d=0) (y : a-b+c-d=0) (z : a-b-c+d=0) :
    a=b ∧ b=c ∧ c=d := by omega

theorem signColumns (a b c d : Int) :
    let x := a+b-c-d
    let y := a-b+c-d
    let z := a-b-c+d
    x+y=2*(a-d) ∧ x-y=2*(b-c) ∧ x+z=2*(a-c) ∧
    x-z=2*(b-d) ∧ y+z=2*(a-b) ∧ y-z=2*(c-d) := by dsimp; omega

theorem sixTerms (p q r s : R) :
    let m := (p*q*r*s)^2
    let g := fun a b => (a*b)^4
    m*(p*q)^2=g p q*(r*s)^2 ∧ m*(r*s)^2=g r s*(p*q)^2 ∧
    m*(p*r)^2=g p r*(q*s)^2 ∧ m*(q*s)^2=g q s*(p*r)^2 ∧
    m*(p*s)^2=g p s*(q*r)^2 ∧ m*(q*r)^2=g q r*(p*s)^2 := by
  dsimp
  grind

theorem gapIdentity (a b c u v w i j k : R)
    (hu : u*i=1)
    (h : a*(u^2-i^2)+b*(v^2-j^2)+c*(w^2-k^2)=0) :
    a+b*(u*j)^2=a*u^4+b*u^2*v^2+c*u^2*(w^2-k^2) := by
  have hh := congrArg (fun t => u^2*t) h
  grind

theorem splitFour (u r j : R) (hj : j^2= -1) :
    u^4-r^4=(u-r)*(u+r)*(u-j*r)*(u+j*r) := by grind

theorem gapSlope (a b k : Int) (parity : a-b=2*k)
    (bound : -2 ≤ 2*(a-b) ∧ 2*(a-b) ≤ 2) : a=b := by omega

theorem unitOrder (a k n : Int) (h : a=2*k)
    (z : n ≥ 0) (b : 2*a+n ≤ 2) : a ≤ 0 := by omega

theorem separableZeros (d poles distinct zeros : Nat)
    (degree : d > 0) (evenPoles : 2*poles ≤ 2*d)
    (rh : 4*d + 2 ≤ distinct + 2*d)
    (loss : distinct ≤ zeros+poles) (bound : zeros ≤ 2) : False := by omega

theorem inseparableZeros (poles : Nat) (evenPoles : 2*poles ≤ 6)
    (fibres : 4 ≤ poles) : False := by omega

theorem directions (pairs : Nat) (fixed : 4+2*pairs ≤ 10) : pairs ≤ 3 := by omega

def vand (a b c d e f g h i : R) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem jets (x y z : R) :
    vand 1 1 1 (-4*x) (-4*y) (-4*z) (10*x^2) (10*y^2) (10*z^2) =
      -40*(y-x)*(z-x)*(z-y) ∧
    vand (-x^2) (-y^2) (-z^2) (x^3) (y^3) (z^3) (-x^4) (-y^4) (-z^4) =
      (x*y*z)^2*(y-x)*(z-x)*(z-y) ∧
    (-x^2)*y^3-(-y^2)*x^3=x^2*y^2*(x-y) := by
  unfold vand
  grind

theorem expansion (x t : R) :
    (1+x)^4=1+4*x+x^2*(6+4*x+x^2) ∧
    (1+t)^4*(1-4*t+10*t^2)=1+t^3*(20+45*t+36*t^2+10*t^3) ∧
    (1+t)*(1-t+t^2-t^3)=1-t^4 := by grind

theorem units : (40%3=1) ∧ (5%3=2) ∧ (4%3=1) ∧ ((1+1)%3=2) := by decide

theorem distance (a b c d e : Nat) (h : a ≤ b ∧ a ≤ c ∧ a ≤ d)
    (different : 0 < a+b) (edge : e > 0) :
    b>0 ∧ e+c>a ∧ e+d>a := by omega

end StrategicF.Octic


namespace StrategicF.Octic
variable {R : Type} [Lean.Grind.CommRing R]

theorem correctedFibre (d g e : R) (hd : d^2=2*e^2) :
    2*(2*e^2-g^2)-d^2=2*(e^2-g^2) ∧
    d^2+2*g^2-2*e^2=2*g^2 := by grind

theorem cornerComparison (l g : R) (hl : l^2=1) (hg : g^2=1) (h : l*g=2) :
    (4:R)=1 := by
  have hh : (l*g)^2=2^2 := congrArg (·^2) h
  grind

theorem deficit (m k l : Nat) (p : 0 < m) (q : 0 < k)
    (bound : 4*k ≤ 2*l) (deg : 2*l+2*m ≤ 8) :
    k=1 ∧ l ≤ 3 ∧ ¬(2+2 ≤ l) := by omega

theorem bothOrientations (a b : Nat) (h : a+b=8) (l : 4 ≤ a) (r : 4 ≤ b) :
    a=4 ∧ b=4 := by omega

theorem antipodal (z a : R) :
    (z-a)*(-1-a*z)= -(z-a)*(1+a*z) := by grind

end StrategicF.Octic

namespace StrategicF.Endpoint
variable {R : Type} [Lean.Grind.CommRing R]

theorem gap (a b c u v w i j k : R) (hu : u*i=1)
    (h : a*(u^2+i^2)+b*(v^2+j^2)+c*(w^2+k^2)=6) :
    a+b*(u*j)^2=6*u^2-a*u^4-b*u^2*v^2-c*u^2*(w^2+k^2) := by
  have hh := congrArg (fun t => u^2*t) h
  grind

theorem signs (a b c : Int) :
    let x := -a+b+c
    let y := a-b+c
    let z := a+b-c
    x+y=2*c ∧ y+z=2*a ∧ x+z=2*b ∧
    (x=0 ∧ y=0 ∧ z=0 → a=0 ∧ b=0 ∧ c=0) := by dsimp; omega

theorem slope (a b k : Int) (h : a-b=2*k)
    (bound : -3 ≤ 2*(a-b) ∧ 2*(a-b) ≤ 3) : a=b := by omega

theorem complementary (r s d : Nat) (degree : r+s=4)
    (large : 3 ≤ r) (positive : 0<d) (ord : 2*d ≤ s) : False := by omega

theorem pole (m : Int) (h : 0<m) : 1-2*m<0 := by omega

theorem firstOrder (a b : R) :
    (1+3*a)*(1+3*b)=1+3*(a+b)+9*a*b ∧
    (1+3*a)*(1-3*a)=1-9*a^2 := by grind

theorem terminal (t : R) :
    (1-t)^2*(t^2+2*t^3) = t^2+t^4*(2*t-3) := by grind

theorem cubicObstruction (c : Int) (unit : c%3 ≠ 0) : (3*c*2)%9 ≠ 0 := by omega

end StrategicF.Endpoint

namespace StrategicF.Endpoint
theorem centralMiss (a b k : Nat) (cap : a ≤ 4 ∧ b ≤ 4)
    (contact : 4 ≤ k) (cancel : k+4 ≤ a+b) :
    a=4 ∧ b=4 ∧ k=4 := by omega
theorem outerRelation {R : Type} [Lean.Grind.CommRing R]
    (b d e f g h : R) (h1 : d+f=2*e) (h2 : b+h=2*e) (h3 : b+f=2*g) :
    h-f=d-b ∧ h-f=2*(e-g) := by grind
end StrategicF.Endpoint
