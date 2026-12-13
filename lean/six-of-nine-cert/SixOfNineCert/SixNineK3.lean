/-!
# Algebra for the nonparallel six-of-nine atlas
All identities are polynomial, after clearing denominators. In the paper
the birational maps are used on their stated open sets in characteristic zero.
The group and cohomology arguments are separate from these ring certificates.
-/
namespace SixOfNineCert.Atlas
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {R : Type} [Lean.Grind.CommRing R]

def L (t : R) := t^2-2*t-1
def C (t : R) := t^2+1
def Rr (t : R) := t^2+2*t-1
def K (t : R) := 4*t*(t^2-1)

theorem conic (t : R) :
    L t ^ 2 = C t ^ 2 - K t ∧ Rr t ^ 2 = C t ^ 2 + K t ∧
    4*t = t*(2*C t - L t - Rr t) ∧ Rr t - L t = 4*t := by
  unfold L C Rr K
  grind

theorem conicInv (l c r : R) (h : l^2+r^2=2*c^2) :
    let a := r-l
    let b := 2*c-l-r
    a^2-2*a*b-b^2=4*b*l ∧ a^2+b^2=4*b*c ∧ a^2+2*a*b-b^2=4*b*r := by
  dsimp
  grind

def quart (a b c d e z : R) := a*z^4+b*z^3+c*z^2+d*z+e
def iv (a b c d e : R) := 12*a*e-3*b*d+c^2
def jv (a b c d e : R) := 72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3
def cub (A B x : R) := x*(x-A)*(x-B)

theorem shift (a b c d e r z : R) :
    let f := b+4*a*r
    let g := c+3*b*r+6*a*r^2
    let k := d+2*c*r+3*b*r^2+4*a*r^3
    let m := quart a b c d e r
    quart a b c d e (z+r) = quart a f g k m z ∧
    iv a b c d e = iv a f g k m ∧ jv a b c d e = jv a f g k m := by
  dsimp [iv,jv,quart]
  grind

def aux (a b c d e x z : R) :=
  (x^2-4*a*e^2)*z^2-2*(d*x+2*b*e^2)*z+d^2-4*e^2*(x+c)
def rhs (a b c d e x : R) :=
  x^3+c*x^2+(b*d-4*a*e^2)*x+e^2*b^2+a*d^2-4*a*c*e^2

-- Both ways, by cancellation on the dense open.
theorem pointed (a b c d e x z : R) :
    (x*z^2-d*z-2*e^2)^2-4*e^2*quart a b c d (e^2) z =
      z^2*aux a b c d e x z ∧
    ((x^2-4*a*e^2)*z-d*x-2*b*e^2)^2-4*e^2*rhs a b c d e x =
      (x^2-4*a*e^2)*aux a b c d e x z ∧
    (9*x+3*c)^3-27*iv a b c d (e^2)*(9*x+3*c)-27*jv a b c d (e^2) =
      27^2*rhs a b c d e x := by
  unfold quart aux rhs iv jv
  grind

theorem invariants (A B x : R) :
    let s := A+B
    let p := A*B
    16*(s^2-3*p) = (4*s)^2-24*(2*p) ∧
    (16*(s^2-3*p))^3 - (64*s^3-288*s*p)^2 = 1728*(16*(A*B*(A-B))^2) ∧
    cub A B 0 = 0 ∧ cub A B A = 0 ∧ cub A B B = 0 ∧
    cub A B x = x^3-s*x^2+p*x := by
  dsimp [cub]
  grind

theorem twist (A B x y r : R) (h : y^2=cub A B x) :
    (r^3*y)^2=cub (r^2*A) (r^2*B) (r^2*x) := by
  unfold cub at *
  grind

-- Taking a half from three square roots. The tangent line meets -P at x.
theorem halve (r s t w : R) :
    let b := r*s+r*t+s*t
    let m := r+s+t
    let f := (w+r^2)*(w+s^2)*(w+t^2)
    f-(r*s*t-m*w)^2=w*(w-b)^2 ∧
    b+r^2=(r+s)*(r+t) ∧ b+s^2=(s+r)*(s+t) ∧ b+t^2=(t+r)*(t+s) ∧
    r*s*t-m*b = -(r+s)*(r+t)*(s+t) := by
  dsimp
  grind

theorem kummer (a b c m n u v w : R)
    (h : ∀ x : R, (x-a)*(x-b)*(x-c)-(m*x+n)^2=(x-u)*(x-v)*(x-w)) :
    (u-a)*(v-a)*(w-a)=(m*a+n)^2 := by
  have ha := h a
  grind

theorem twoTorsionAdd (A B x : R) :
    (A*B)*(A*B-A*x)*(A*B-B*x)=(A*B)^2*(x-A)*(x-B) := by grind

theorem collision (x A B : R) :
    (x-A)-(x-B)=B-A ∧ cub A A x = x*(x-A)^2 ∧
    cub 0 B x=x^2*(x-B) := by
  unfold cub
  grind

theorem modelH (U T X : R) :
    let m := 24*(U-T)
    let A := 36*((-4)*U+(0)*T)
    let B := 36*((2)*U+(2)*T)
    X^3-27*iv (4*U+2*T) (8*U) (8*U+4*T) (-8*U) (4*U+2*T)*X-27*jv (4*U+2*T) (8*U) (8*U+4*T) (-8*U) (4*U+2*T) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelJ (U T X : R) :
    let m := 12*(5*U-T)
    let A := 36*((-4)*U+(0)*T)
    let B := 36*((-1)*U+(1)*T)
    X^3-27*iv (U+T) (8*U) (2*(U+T)) (-8*U) (U+T)*X-27*jv (U+T) (8*U) (2*(U+T)) (-8*U) (U+T) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelDEH (U T X : R) :
    let m := 24*U
    let A := 36*((1)*U+(1)*T)
    let B := 36*((-3)*U+(-1)*T)
    X^3-27*iv (U) (8*U+4*T) (2*U) (-8*U-4*T) (U)*X-27*jv (U) (8*U+4*T) (2*U) (-8*U-4*T) (U) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelDEJ (U T X : R) :
    let m := 24*U
    let A := 36*((0)*U+(1)*T)
    let B := 36*((-2)*U+(-1)*T)
    X^3-27*iv (U) (4*(U+T)) (2*U) (-4*(U+T)) (U)*X-27*jv (U) (4*(U+T)) (2*U) (-4*(U+T)) (U) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelDFH (U T X : R) :
    let m := 24*(U-T)
    let A := 36*((0)*U+(4)*T)
    let B := 36*((-2)*U+(-2)*T)
    X^3-27*iv (U-T) (-4*(U+3*T)) (2*(U-T)) (4*(U+3*T)) (U-T)*X-27*jv (U-T) (-4*(U+3*T)) (2*(U-T)) (4*(U+3*T)) (U-T) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelDHJ (U T X : R) :
    let m := 24*U
    let A := 36*((0)*U+(2)*T)
    let B := 36*((-2)*U+(-2)*T)
    X^3-27*iv (U) (-4*(U+2*T)) (2*U) (4*(U+2*T)) (U)*X-27*jv (U) (-4*(U+2*T)) (2*U) (4*(U+2*T)) (U) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelCE (U T X : R) :
    let m := 24*(U+T)
    let A := 36*((0)*U+(-1)*T)
    let B := 36*((-2)*U+(-1)*T)
    X^3-27*iv (U+T) (4*U) (2*(U+T)) (-4*U) (U+T)*X-27*jv (U+T) (4*U) (2*(U+T)) (-4*U) (U+T) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelDEF (U T X : R) :
    let m := -72*U
    let A := 36*((3)*U+(1)*T)
    let B := 36*((3)*U+(-1)*T)
    X^3-27*iv (-2) (0) (12*U) (0) (-2*T^2)*X-27*jv (-2) (0) (12*U) (0) (-2*T^2) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelDEG (U T X : R) :
    let m := -48*U
    let A := 36*((2)*U+(1)*T)
    let B := 36*((2)*U+(-1)*T)
    X^3-27*iv (-1) (0) (8*U) (0) (-4*T^2)*X-27*jv (-1) (0) (8*U) (0) (-4*T^2) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelDFG (U T X : R) :
    let m := -24*(2*U+5*T)
    let A := 36*((2)*U+(6)*T)
    let B := 36*((2)*U+(4)*T)
    X^3-27*iv (2) (0) (8*U+20*T) (0) (2*T^2)*X-27*jv (2) (0) (8*U+20*T) (0) (2*T^2) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelDGJ (U T X : R) :
    let m := 24*U
    let A := 36*((-1)*U+(2)*T)
    let B := 36*((-1)*U+(-2)*T)
    X^3-27*iv (2) (0) (-4*U) (0) (8*T^2)*X-27*jv (2) (0) (-4*U) (0) (8*T^2) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub]
  grind

theorem modelE (t X : R) :
    let m := -48*C t ^ 2
    let A := 144*(t^2-1)^2
    let B := 576*t^2
    X^3-27*iv (C t ^ 2) (4*K t) (8*C t ^ 2) (16*K t) (16*C t ^ 2)*X-27*jv (C t ^ 2) (4*K t) (8*C t ^ 2) (16*K t) (16*C t ^ 2) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub,C,K]
  grind

theorem modelG (t X : R) :
    let m := 24*(t^4+18*t^2+1)
    let A := -36*(C t + 4*t)^2
    let B := -36*(C t - 4*t)^2
    X^3-27*iv (C t ^ 2) (32*t*(1-t^2)) (2*(t^4+66*t^2+1)) (32*t*(t^2-1)) (C t ^ 2)*X-27*jv (C t ^ 2) (32*t*(1-t^2)) (2*(t^4+66*t^2+1)) (32*t*(t^2-1)) (C t ^ 2) =
      cub A B (X-m) := by
  dsimp [iv,jv,cub,C]
  grind

-- The first two quadrics follow from conic. Each residual is the required
-- square before asserting that it equals the last root squared.
theorem redCharts (t s : R) :
    let U := C t ^ 2
    let T := K t
    let V := C s ^ 2
    let W := K s
    2*((Rr t*C s)^2+(C t*Rr s)^2)=(4*U+2*T)*V+2*U*W ∧
    2*(C t*Rr s)^2-(L t*C s)^2=(U+T)*V+2*U*W ∧
    (C t*Rr s)^2+(Rr t*Rr s)^2-(Rr t*C s)^2=U*V+(U+T)*W+U*W ∧
    (L t*C s)^2+(Rr t*Rr s)^2-(C t*C s)^2=U*V+(U+T)*W ∧
    (Rr t*L s)^2+(L t*Rr s)^2-(Rr t*Rr s)^2=(U-T)*V-(U+3*T)*W ∧
    (L t*Rr s)^2+(Rr t*L s)^2-(C t*Rr s)^2=U*V-(U+2*T)*W ∧
    (C t*C s)^2+(C t*Rr s)^2-(L t*C s)^2=(U+T)*V+U*W ∧
    (Rr t*C s)^2+(C t*Rr s)^2-(C t*C s)^2=(U+T)*V+U*W ∧
    (L t*L s)^2+(Rr t*Rr s)^2=2*(U*V+T*W) := by
  dsimp [C,K,L,Rr]
  grind

theorem pal (a b s : R) :
    a*C s ^ 2+b*K s=quart a (4*b) (2*a) (-4*b) a s := by
  unfold C K quart
  grind

-- The two square roots over s for ABEFGH and their product.
theorem productE (t z : R) :
    (z^2-1)^2+4*z^2=C z ^ 2 ∧
    C t ^ 2*(z^2-1)^2+4*K t*(z^2-1)*z+4*C t ^ 2*z^2 =
      C t ^ 2*C z ^ 2+K t*K z ∧
    (z^2+4)*(C t ^ 2*z^2+4*K t*z+4*C t ^ 2) =
      quart (C t ^ 2) (4*K t) (8*C t ^ 2) (16*K t) (16*C t ^ 2) z := by
  unfold C K quart
  grind

theorem inverseE (s w : R) (hw : w^2=s^2+4) :
    (w+s)^2-4=2*s*(w+s) ∧ (w+s)^2+4=2*w*(w+s) := by grind

theorem evenCharts (v U T : R) :
    (v^2+T)^2-(v^2-T)^2=4*T*v^2 ∧
    4*v^2*(3*U-T)-2*(v^2-T)^2=quart (-2) 0 (12*U) 0 (-2*T^2) v ∧
    4*v^2*(2*U+T)-(v^2+2*T)^2=quart (-1) 0 (8*U) 0 (-4*T^2) v ∧
    2*((v^2+T)^2+4*v^2*(U+2*T))=quart 2 0 (8*U+20*T) 0 (2*T^2) v ∧
    (v^2+2*T)^2+(v^2-2*T)^2-4*U*v^2=quart 2 0 (-4*U) 0 (8*T^2) v := by
  unfold quart
  grind

theorem evenInv (a b : R) :
    (a+b)^2+(a^2-b^2)=2*(a+b)*a ∧ (a+b)^2-(a^2-b^2)=2*(a+b)*b := by grind

theorem gaussian (p q r : R) :
    let a := 1-p*q-p*r-q*r
    let j := p+q+r-p*q*r
    let c := 1-p*q+p*r+q*r
    let g := p+q-r+p*q*r
    let h := 1+p*q-p*r+q*r
    let b := p-q+r+p*q*r
    let A := p^2+q^2+12*p*q-p^2*q^2-1
    let B := p^2*q-p*q^2+p-q
    a^2+j^2=c^2+g^2 ∧ a^2+j^2=b^2+h^2 ∧
    a^2+2*c^2-2*h^2-j^2=A*(r^2-1)+4*B*r ∧
    j*c-a*g=r*(a^2+j^2+a*c+j*g) ∧ j*h-a*b=q*(a^2+j^2+a*h+j*b) ∧
    j*(1-q*r)-a*(q+r)=p*(a*(1-q*r)+j*(q+r)) ∧
    (A*r+2*B)^2-(A^2+4*B^2)=A*(A*(r^2-1)+4*B*r) ∧
    A^2+4*B^2=quart (C q ^ 2) (32*q*(1-q^2)) (2*(q^4+66*q^2+1))
      (32*q*(q^2-1)) (C q ^ 2) p := by
  dsimp [C,quart]
  grind

theorem sectionsH (h : R) :
    let A := (-4)+(0)*h
    let B := (2)+(2)*h
    cub A B (4) = 64*(1-h) ∧
    cub A B (2*h-2) = 16*(1-h^2) ∧
    cub A B (2) = -24*h := by
  dsimp [cub]
  grind

theorem sectionsJ (h : R) :
    let A := (-4)+(0)*h
    let B := (-1)+(1)*h
    cub A B (-2) = 4*(1+h) ∧
    cub A B (2) = 12*(3-h) := by
  dsimp [cub]
  grind

theorem sectionsE (h : R) :
    let A := (1)+(0)*h
    let B := (0)+(1)*h
    cub A B (-1) = -2*(1+h) ∧
    cub A B (1+h) = h*(1+h) ∧
    cub A B (2) = 2*(2-h) := by
  dsimp [cub]
  grind

theorem sectionsDEH (h : R) :
    let A := (1)+(1)*h
    let B := (-3)+(-1)*h
    cub A B (-1-h) = 4*(1+h)^2 ∧
    cub A B (-2-2*h) = 6*(1+h)^2*(1-h) ∧
    cub A B (h-1) = 4*(1-h^2) ∧
    cub A B (2+2*h) = 2*(1+h)^2*(5+3*h) := by
  dsimp [cub]
  grind

theorem sectionsDEJ (h : R) :
    let A := (0)+(1)*h
    let B := (-2)+(-1)*h
    cub A B (-1) = (1+h)^2 ∧
    cub (2*A) (2*B) (-1+h) = 3*(1+h)^2*(1-h) ∧
    cub A B (2*h) = 2*h^2*(2+3*h) := by
  dsimp [cub]
  grind

theorem sectionsDFH (h : R) :
    let A := (0)+(4)*h
    let B := (-2)+(-2)*h
    cub A B (4+4*h) = 96*(1+h)^2 ∧
    cub A B (2+2*h) = 16*(1+h)^2*(1-h) ∧
    cub A B (-4) = -32*(1-h^2) ∧
    cub A B (h) = -3*h^2*(2+3*h) := by
  dsimp [cub]
  grind

theorem sectionsDHJ (h : R) :
    let A := (0)+(2)*h
    let B := (-2)+(-2)*h
    cub A B (2+2*h) = 16*(1+h)^2 ∧
    cub A B (1+h) = 3*(1+h)^2*(1-h) ∧
    cub A B (h) = -h^2*(2+3*h) := by
  dsimp [cub]
  grind

theorem sectionsCE (h : R) :
    let A := (0)+(-1)*h
    let B := (-2)+(-1)*h
    cub A B (-1-h) = 1+h ∧
    cub A B (1-h) = 3*(1-h) ∧
    cub A B (-1) = 1-h^2 ∧
    cub A B (2*h) = 6*h^2*(2+3*h) := by
  dsimp [cub]
  grind

theorem sectionsDEF (h : R) :
    let A := (3)+(1)*h
    let B := (3)+(-1)*h
    cub A B (3) = -3*h^2 ∧
    cub A B (3+3*h) = 24*h^2*(1+h) ∧
    cub A B (3-3*h) = 24*h^2*(1-h) ∧
    cub A B (4) = 4*(1-h^2) ∧
    cub A B (2) = 2*(1-h^2) ∧
    cub A B (1+h) = 4*(1-h^2) ∧
    cub A B (1-h) = 4*(1-h^2) ∧
    cub A B (3+2*h) = 3*h^2*(3+2*h) := by
  dsimp [cub]
  grind

theorem sectionsDEG (h : R) :
    let A := (2)+(1)*h
    let B := (2)+(-1)*h
    cub A B (2) = -2*h^2 ∧
    cub A B (2+2*h) = 6*h^2*(1+h) ∧
    cub A B (2-2*h) = 6*h^2*(1-h) ∧
    cub A B (1) = 1-h^2 ∧
    cub A B (3) = 3*(1-h^2) ∧
    cub A B (2+3*h) = 8*h^2*(2+3*h) := by
  dsimp [cub]
  grind

theorem sectionsDFG (h : R) :
    let A := (2)+(6)*h
    let B := (2)+(4)*h
    cub A B (2) = 48*h^2 ∧
    cub A B (2+2*h) = 16*h^2*(1+h) ∧
    cub A B (2-2*h) = 96*h^2*(1-h) ∧
    cub A B (4+4*h) = 16*(1-h^2) ∧
    cub A B (2+h) = 15*h^2*(2+h) := by
  dsimp [cub]
  grind

theorem sectionsDGJ (h : R) :
    let A := (-1)+(2)*h
    let B := (-1)+(-2)*h
    cub A B (-1) = 4*h^2 ∧
    cub A B (-1-h) = 3*h^2*(1+h) ∧
    cub A B (-1+h) = 3*h^2*(1-h) ∧
    cub A B (1) = 4*(1-h^2) ∧
    cub A B (-3) = -12*(1-h^2) ∧
    cub A B (-1+3*h) = 5*h^2*(-1+3*h) := by
  dsimp [cub]
  grind

theorem sectionsG (z : R) :
    let A := -(1+z)^2
    let B := -(1-z)^2
    cub A B (-1)=z^2*(4-z^2) ∧
    cub (4*A) (4*B) (3*(4-z^2))=3*(4-z^2)*(z^2-16)^2 ∧
    cub A B ((1+z)^2)=4*(1+z)^4*(1+z^2) ∧
    3*(4-z^2)-4*A=(z+4)^2 ∧ 3*(4-z^2)-4*B=(z-4)^2 := by
  dsimp [cub]
  grind

theorem covers (t : R) :
    L t ^ 2*Rr t ^ 2=C t ^ 4-K t ^ 2 ∧
    (t^2-1)^2+(2*t)^2=C t ^ 2 ∧
    4*C t ^ 2-(4*t)^2=(2*(t^2-1))^2 ∧
    2*C t+4*t=2*(t+1)^2 ∧ 2*C t-4*t=2*(t-1)^2 := by
  unfold L C Rr K
  grind

theorem chordDEF (h x : R) :
    cub (3+h) (3-h) x-4*(1-h^2)=(x-4)*(x-(1+h))*(x-(1-h)) := by
  unfold cub
  grind

def fq (a b m n : R) := a*(m^2+n^2)^2+4*b*m*n*(m^2-n^2)
def evenQ (a b c m n : R) := a*m^4+b*m^2*n^2+c*n^4

theorem palMarks (a b : R) :
    fq (a^2) b 0 1=a^2 ∧ fq (a^2) b 1 1=(2*a)^2 ∧
    fq (a^2) b (-2*a^2) b=(a*(4*a^4-3*b^2))^2 ∧
    fq (a^2) (2*b) (-a^2) b=(a*(a^4-3*b^2))^2 := by
  unfold fq
  grind

theorem palSpecial (t : R) :
    let U := C t ^ 2
    let T := K t
    let m := 4*t^5+t^4-12*t^3+2*t^2-8*t+1
    let n := t^5+8*t^4+2*t^3+12*t^2+t-4
    let k := 13*t^8-8*t^7+132*t^6-8*t^5-82*t^4+8*t^3+132*t^2+8*t+13
    fq (4*U+2*T) (2*U) t 1=(2*C t*Rr t)^2 ∧
    fq (4*U+2*T) (2*U) (-1) t=(2*C t*Rr t)^2 ∧
    fq (4*U+2*T) (2*U) (-m) n=(2*C t*Rr t*k)^2 ∧
    fq U (2*U+T) (-1) t=(Rr t ^ 2)^2 ∧
    fq U (2*U+T) (-(t^4+t^3-t+1)) (t*L t)=
      (C t*(t^8-2*t^7-10*t^6-10*t^5+10*t^4+10*t^3-10*t^2+2*t+1))^2 ∧
    fq (U+T) U (-t) 1=(C t ^ 2)^2 := by
  dsimp [fq,C,K,Rr,L]
  grind

theorem familyE (t : R) :
    let m := t^4-2*t^3+2*t^2+2*t+1
    let n := t^4+2*t^3+2*t^2-2*t+1
    let u := (t+1)*(t^4-2*t^3-2*t^2-2*t+1)
    let v := (t-1)*(t^4+2*t^3-2*t^2+2*t+1)
    L t*(m^2-2*m*n-n^2)*(u^2+2*u*v-v^2)=
      Rr t*(m^2+2*m*n-n^2)*(u^2-2*u*v-v^2) := by
  dsimp [L,Rr]
  grind

theorem marksG (t : R) :
    let m := -2*t*L t*Rr t
    let n := (t^2-1)*C t ^ 2
    let w := C t*(t^12-26*t^10+207*t^8-300*t^6+207*t^4-26*t^2+1)
    let a := (t-1)*(t^6-13*t^4-16*t^3-13*t^2+1)
    let b := (t+1)*(t^6-13*t^4+16*t^3-13*t^2+1)
    let A := m^2+n^2*t^2+12*m*n*t-m^2*t^2-n^2
    let B := m^2*t-m*n*t^2+m*n-n^2*t
    w^2=A^2+4*B^2 ∧ A*(a^2-b^2)+4*B*a*b=0 := by
  dsimp [L,Rr,C]
  grind

theorem evenMarks (t : R) :
    let U := C t ^ 2
    let T := K t
    let a := C t+L t
    let b := C t-L t
    let c := Rr t+L t
    let d := Rr t-L t
    evenQ (-2) (12*U) (-2*T^2) a 1=(2*a*Rr t)^2 ∧
    evenQ (-1) (8*U) (-4*T^2) c 1=(2*c*C t)^2 ∧
    evenQ (-1) (8*U) (-4*T^2) (-d) 1=(2*d*C t)^2 ∧
    evenQ 2 (8*U+20*T) (2*T^2) a 1=(4*a*Rr t)^2 ∧
    evenQ 2 (8*U+20*T) (2*T^2) b 1=(4*b*Rr t)^2 ∧
    evenQ 2 (-4*U) (8*T^2) c 1=(2*c*C t)^2 ∧
    evenQ 2 (-4*U) (8*T^2) d 1=(2*d*C t)^2 := by
  dsimp [evenQ,L,C,K,Rr]
  grind

theorem siteDEF (t : R) :
    let U := C t ^ 2
    let T := K t
    (-432*C t*(t^4-6*t^2+1))^2 =
      cub (36*(3*U+T)) (36*(3*U-T)) (-36*L t ^ 2+72*U) := by
  dsimp [cub,L,C,K]
  grind

theorem siteDEG (t : R) :
    let U := C t ^ 2
    let T := K t
    let n := t^8-2*t^6+18*t^4-2*t^2+1
    (864*L t*Rr t*(U-2*t^3+2*t)*(U+2*t^3-2*t))^2 =
      cub (36*(2*U+T)*U) (36*(2*U-T)*U) (96*n+48*U^2) := by
  dsimp [cub,L,Rr,C,K]
  grind

theorem siteDFG (t : R) :
    let U := C t ^ 2
    let T := K t
    let d := (L t*C t*Rr t)^2
    let n := 11*t^16+56*t^15+200*t^14+536*t^13+3604*t^12+248*t^11-11784*t^10-232*t^9+
      18754*t^8+232*t^7-11784*t^6-248*t^5+3604*t^4-536*t^3+200*t^2-56*t+11
    let a := t^8-12*t^7-28*t^6-12*t^5+70*t^4+12*t^3-28*t^2+12*t+1
    let b := 3*t^8+12*t^7-20*t^6+12*t^5+82*t^4-12*t^3-20*t^2-12*t+3
    let c := t^8+4*t^7+36*t^6+4*t^5-58*t^4-4*t^3+36*t^2-4*t+1
    (-27*a*b*c)^2 =
      cub (36*(2*U+6*T)*d) (36*(2*U+4*T)*d) (3*n+24*(2*U+5*T)*d) := by
  dsimp [cub,L,Rr,C,K]
  grind

theorem siteDGJ (t : R) :
    let U := C t ^ 2
    let T := K t
    let d := (L t*C t*Rr t)^2
    let n := t^16-8*t^14+380*t^12-1464*t^10+2438*t^8-1464*t^6+380*t^4-8*t^2+1
    let a := t^4-6*t^3+2*t-1
    let b := t^4-2*t^3+6*t-1
    let c := t^4+2*t^3-6*t-1
    let e := t^4+6*t^3-2*t-1
    (3456*t^2*(t^2-1)^2*a*b*c*e)^2 =
      cub (36*(-U+2*T)*d) (36*(-U-2*T)*d) (24*n-24*U*d) := by
  dsimp [cub,L,Rr,C,K]
  grind

-- The input quartic before taking the degree two quotient.
theorem modelOriginalE (U T X : R) :
    X^3-27*iv U (4*T) (2*U) (-4*T) U*X-27*jv U (4*T) (2*U) (-4*T) U =
      cub (36*(T-U)) (-36*(T+U)) (X-24*U) := by
  dsimp [iv,jv,cub]
  grind

theorem originalE (h : R) :
    cub (h-1) (-1-h) (1-h)=4*(1-h)^2 ∧
    cub (h-1) (-1-h) (-2)= -2*(1-h^2) := by
  unfold cub
  grind

theorem quotientE (x h : R) :
    let b := 1-h^2
    let m := x^2+2*x+b
    m*(m^2-4*m*x+4*h^2*x^2)=m*(x^2-b)^2 ∧
    x*m=cub (h-1) (-1-h) x := by
  dsimp [cub]
  grind

theorem splitE (t x : R) :
    (C t ^ 2*x-4*(t^2-1)^2)*(C t ^ 2*x-16*t^2)=
      C t ^ 4*(x^2-4*x)+4*K t ^ 2 := by
  unfold C K
  grind

theorem reparameterize (m : R) :
    (-4)*(-m)=4*m ∧
    4*(2*m-(m-1))= -2*(-2*(1+m)) ∧ -4*m= -2*(2*m) := by grind

theorem fourTorsion (u v : R) :
    cub (-(u^2)) (-(v^2)) (u*v)=(u*v*(u+v))^2 ∧
    cub (-(u^2)) (-(v^2)) (-(u*v))=(u*v*(u-v))^2 := by
  unfold cub
  grind

theorem bridge (t : R) :
    let U := C t ^ 2
    let T := K t
    let m := 4*t^5+t^4-12*t^3+2*t^2-8*t+1
    let n := t^5+8*t^4+2*t^3+12*t^2+t-4
    let k := 13*t^8-8*t^7+132*t^6-8*t^5-82*t^4+8*t^3+132*t^2+8*t+13
    let D := 17*U^2+6*U*T-7*T^2
    let F := 409*U^5+580*U^4*T-282*U^3*T^2-484*U^2*T^3+9*U*T^4+24*T^5
    k=13*U^2-2*U*T+5*T^2 ∧ m^2+n^2=C t*D ∧
    (2*U+T)*D^2-(U+T)*k^2=F ∧
    fq (4*U+2*T) (2*U) m n=4*U*F ∧
    fq (4*U+2*T) (2*U) (-m) n=4*U*(U+T)*k^2 ∧
    (Rr t*(m^2+n^2))^2+(C t*(m^2-2*m*n-n^2))^2=2*U*(U+T)*k^2 := by
  dsimp [C,K,Rr,fq]
  grind

theorem bridgeAperture (h k : R) :
    (h+k)+(h-k)=2*h ∧ (h+k)-(h-k)=2*k ∧
    (2+h+k)+(2+h-k)=2*(2+h) := by grind

-- Minors of the height matrices. A scalar multiplier is allowed on each block.
def d2 (a b c : R) := a*c-b^2
def d3 (a b c d e f : R) := a*(d*f-e^2)-b*(b*f-c*e)+c*(b*e-c*d)
theorem heightBlocks (r s t : R) :
    d2 r 0 s=r*s ∧ d3 r 0 0 s 0 t=r*s*t ∧
    d2 (4*r) (-2*r) (4*r)=12*r^2 ∧
    d2 (2*r) r (2*r)=3*r^2 ∧
    d3 (4*r) (2*r) (2*r) (2*r) r (2*r)=4*r^3 ∧
    d2 (2*r) r (3*r)=5*r^2 ∧
    d2 (4*r) (2*r) (3*r)=8*r^2 ∧
    d2 r (-r) (4*r)=3*r^2 := by
  unfold d2 d3
  grind

-- With w the sum of a reciprocal pair of roots.
theorem reciprocal (p w x a b : R) :
    (x^2-w*x+p^2)*(x^2-(a-w)*x+p^2) =
      x^4-a*x^3+(w*(a-w)+2*p^2)*x^2-a*p^2*x+p^4 ∧
    (x^2-p^2)*(x^2-b*x+p^2)=x^4-b*x^3+b*p^2*x-p^4 ∧
    (2*p^2-b^2+2*p^2)=4*p^2-b^2 := by grind

theorem familyDEF (t : R) :
    let d := (t^8-4*t^7+6*t^6+8*t^5+28*t^4+12*t^3-6*t^2+3)*
      (3*t^8-6*t^6-12*t^5+28*t^4-8*t^3+6*t^2+4*t+1)
    let a := C t*(t^16+44*t^14-96*t^13-92*t^12+96*t^11+788*t^10+192*t^9-
      1226*t^8-192*t^7+788*t^6-96*t^5-92*t^4+96*t^3+44*t^2+1)
    let b := Rr t*(5*t^16-28*t^15+52*t^14-108*t^13+100*t^12-284*t^11+524*t^10-
      204*t^9-82*t^8+204*t^7+524*t^6+284*t^5+100*t^4+108*t^3+52*t^2+28*t+5)
    let c := L t*(t^16-16*t^15-4*t^14-48*t^13+68*t^12-176*t^11-188*t^10-
      144*t^9+502*t^8+144*t^7-188*t^6+176*t^5+68*t^4+48*t^3-4*t^2+16*t+1)
    a^2-c^2=K t*d^2 ∧ b^2+2*c^2=(3*C t ^ 2-K t)*d^2 := by
  dsimp [C,Rr,L,K]
  grind

def polyDEG (t : R) := t^16+48*t^15-88*t^14-16*t^13+92*t^12+688*t^11-
  872*t^10+752*t^9+1990*t^8-752*t^7-872*t^6-688*t^5+92*t^4+16*t^3-88*t^2-48*t+1

theorem familyDEG (t : R) :
    let p := (t^4-4*t^3+10*t^2-4*t+1)*(t^4+4*t^3+10*t^2+4*t+1)
    let q := (t^4-2*t^2+5)*(5*t^4-2*t^2+1)
    let a := C t*(7*t^16-168*t^14+516*t^12-2456*t^10+5994*t^8-
      2456*t^6+516*t^4-168*t^2+7)
    let b := -Rr t*polyDEG t
    let d := L t*polyDEG (-t)
    a^2+b^2=(2*C t ^ 2+K t)*(p*q)^2 ∧
    a^2+d^2=(2*C t ^ 2-K t)*(p*q)^2 ∧ b+d= -4*t*q^2 := by
  dsimp [C,Rr,L,K,polyDEG]
  grind

theorem familyDFG (t : R) :
    let m := -2*(t+1)*(7*t^8+20*t^7-44*t^6-28*t^5+82*t^4-52*t^3+4*t^2-4*t-1)
    let n := t^8-4*t^7-4*t^6-52*t^5-82*t^4-28*t^3+44*t^2+20*t-7
    let w := -8*(t+1)*Rr t*(5*t^16+8*t^15-72*t^14+808*t^13+940*t^12-696*t^11-
      3704*t^10-1496*t^9+6942*t^8+1496*t^7-3704*t^6+696*t^5+940*t^4-
      808*t^3-72*t^2-8*t+5)
    evenQ 2 (8*C t ^ 2+20*K t) (2*K t ^ 2) m n=w^2 := by
  dsimp [C,Rr,K,evenQ]
  grind

theorem familyDGJ (t : R) :
    let m := -4*t*(t^8+12*t^6-42*t^4+12*t^2+1)
    let n := t^8-20*t^6+22*t^4-20*t^2+1
    let w := 8*t*C t*(t^16-72*t^14+636*t^12-2936*t^10+4998*t^8-
      2936*t^6+636*t^4-72*t^2+1)
    evenQ 2 (-4*C t ^ 2) (8*K t ^ 2) m n=w^2 := by
  dsimp [C,K,evenQ]
  grind


-- Cleared differences in root order used in the Kummer tables.
def slots (a b x u v w : R) : Prop := x=u ∧ x-a=v ∧ x-b=w

theorem slotsH (h : R) :
    let A : R := -4
    let B : R := 2*(1+h)
    slots A B (4+0*h) (4) (8) (2*(1-h)) ∧
    slots A B (-2+2*h) (-2*(1-h)) (2*(1+h)) (-4) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsJ (h : R) :
    let A : R := -4
    let B : R := -1*(1-h)
    slots A B (-2+0*h) (-2) (2) (-1*(1+h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsE (h : R) :
    let A : R := 1
    let B : R := 1*h
    slots A B (-1+0*h) (-1) (-2) (-1*(1+h)) ∧
    slots A B (1+1*h) (1*(1+h)) (1*h) (1) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsDEH (h : R) :
    let A : R := 1*(1+h)
    let B : R := -3-1*h
    slots A B (-1-1*h) (-1*(1+h)) (-2*(1+h)) (2) ∧
    slots A B (-2-2*h) (-2*(1+h)) (-3*(1+h)) (1*(1-h)) ∧
    slots A B (-1+1*h) (-1*(1-h)) (-2) (2*(1+h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsDEJ (h : R) :
    let A : R := 1*h
    let B : R := -2-1*h
    slots A B (-1+0*h) (-1) (-1*(1+h)) (1*(1+h)) ∧
    slots (2*A) (2*B) (-1+1*h) (-1*(1-h)) (-1*(1+h)) (3*(1+h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsDFH (h : R) :
    let A : R := 4*h
    let B : R := -2*(1+h)
    slots A B (4+4*h) (4*(1+h)) (4) (6*(1+h)) ∧
    slots A B (2+2*h) (2*(1+h)) (2*(1-h)) (4*(1+h)) ∧
    slots A B (-4+0*h) (-4) (-4*(1+h)) (-2*(1-h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsDHJ (h : R) :
    let A : R := 2*h
    let B : R := -2*(1+h)
    slots A B (2+2*h) (2*(1+h)) (2) (4*(1+h)) ∧
    slots A B (1+1*h) (1*(1+h)) (1*(1-h)) (3*(1+h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsCE (h : R) :
    let A : R := -1*h
    let B : R := -2-1*h
    slots A B (-1-1*h) (-1*(1+h)) (-1) (1) ∧
    slots A B (1-1*h) (1*(1-h)) (1) (3) ∧
    slots A B (-1+0*h) (-1) (-1*(1-h)) (1*(1+h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsDEF (h : R) :
    let A : R := 3+1*h
    let B : R := 3-1*h
    slots A B (3+0*h) (3) (-1*h) (1*h) ∧
    slots A B (3+3*h) (3*(1+h)) (2*h) (4*h) ∧
    slots A B (3-3*h) (3*(1-h)) (-4*h) (-2*h) ∧
    slots A B (4+0*h) (4) (1*(1-h)) (1*(1+h)) ∧
    slots A B (2+0*h) (2) (-1*(1+h)) (-1*(1-h)) ∧
    slots A B (1+1*h) (1*(1+h)) (-2) (-2*(1-h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsDEG (h : R) :
    let A : R := 2+1*h
    let B : R := 2-1*h
    slots A B (2+0*h) (2) (-1*h) (1*h) ∧
    slots A B (2+2*h) (2*(1+h)) (1*h) (3*h) ∧
    slots A B (2-2*h) (2*(1-h)) (-3*h) (-1*h) ∧
    slots A B (1+0*h) (1) (-1*(1+h)) (-1*(1-h)) ∧
    slots A B (3+0*h) (3) (1*(1-h)) (1*(1+h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsDFG (h : R) :
    let A : R := 2+6*h
    let B : R := 2+4*h
    slots A B (2+0*h) (2) (-6*h) (-4*h) ∧
    slots A B (2+2*h) (2*(1+h)) (-4*h) (-2*h) ∧
    slots A B (2-2*h) (2*(1-h)) (-8*h) (-6*h) ∧
    slots A B (4+4*h) (4*(1+h)) (2*(1-h)) (2) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsDGJ (h : R) :
    let A : R := -1+2*h
    let B : R := -1-2*h
    slots A B (-1+0*h) (-1) (-2*h) (2*h) ∧
    slots A B (-1-1*h) (-1*(1+h)) (-3*h) (1*h) ∧
    slots A B (-1+1*h) (-1*(1-h)) (-1*h) (3*h) ∧
    slots A B (1+0*h) (1) (2*(1-h)) (2*(1+h)) ∧
    slots A B (-3+0*h) (-3) (-2*(1+h)) (-2*(1-h)) := by
  dsimp [slots]
  grind (splits := 24)

theorem slotsG (z r : R) (hr : 4*r^2=3*(4-z^2)) :
    let A := -(1+z)^2
    let B := -(1-z)^2
    slots A B (-1) (-1) (z*(z+2)) (z*(z-2)) ∧
    3*(4-z^2)+2*r*(z+4+z-4)+(z+4)*(z-4)= -4-2*z^2+4*r*z ∧
    (2*r-z)*(2*r+z)=4*(3-z^2) := by
  dsimp [slots]
  grind (splits := 24)

theorem nodeResolution (x y r a b : R) :
    (2*x-a-b-2*y)*(2*x-a-b+2*y)=(a-b)^2+4*((x-a)*(x-b)-y^2) ∧
    cub (r*a) (r*b) (r*x)-(r*y)^2=r^2*(r*cub a b x-y^2) ∧
    (r*y)^2-r*(r*x)*(r*x-r*a)=r^2*(y^2-r*x*(x-a)) ∧
    (x*y)^2-(x*r)*x*(x-x*r*a)=x^2*(y^2-x*r*(1-r*a)) := by
  unfold cub
  grind

theorem simpleEdge (r s t : R) :
    (r+s)*(r-s)=r^2-s^2 ∧
    (r+s)*(r+t)-(s+r)*(s+t)=r^2-s^2 ∧
    (r+s)*(r+t)*(s+r)*(s+t)*(t+r)*(t+s)=((r+s)*(r+t)*(s+t))^2 := by grind

theorem normalization (A B d x : R) :
    cub (d^2*A) (d^2*B) (d^2*x)=d^6*cub A B x ∧
    16*((d^2*A)^2-(d^2*A)*(d^2*B)+(d^2*B)^2)=16*d^4*(A^2-A*B+B^2) ∧
    16*((d^2*A)*(d^2*B)*(d^2*A-d^2*B))^2=16*d^12*(A*B*(A-B))^2 := by
  unfold cub
  grind

theorem homogeneousDifferences (t : R) :
    let U := C t ^ 2
    let T := K t
    3*U+T=(t^2+2*t+3)*(3*t^2-2*t+1) ∧
    3*U-T=(t^2-2*t+3)*(3*t^2+2*t+1) ∧
    (t^2-1)^2-4*t^2=L t*Rr t ∧
    (C t+4*t)^2-(C t-4*t)^2=16*t*C t ∧
    (4*t)^4*(t^2-1)^4*L t ^ 2*Rr t ^ 2*3^12 =
      16*(36*t^2*9*(t^2-1)^2*(36*t^2-9*(t^2-1)^2))^2 := by
  dsimp [C,K,L,Rr]
  grind

theorem halfTorsionTranslation (a b x : R) :
    x*(a+b)+((x-a)*(x-b))-x^2=a*b ∧
    (a*b-a*x)*(a*b-b*x)=a*b*(x-a)*(x-b) := by grind

theorem degreeTwoGain (a b c d e f : R) :
    4*d2 (2*a) (2*b) (2*c)=16*d2 a b c ∧
    4*d3 (2*a) (2*b) (2*c) (2*d) (2*e) (2*f)=32*d3 a b c d e f ∧
    4*(2*a)*(2*b)*(2*c)*(2*d)*(2*e)*(2*f)=256*(a*b*c*d*e*f) := by
  unfold d2 d3
  grind

theorem fixedBridge (h : R) :
    fq (4+2*h) 2 2 1=2*(74+25*h) ∧
    fq (4+2*h) 2 (-2) 1=2*(26+25*h) := by
  unfold fq
  grind

-- Encodings of triples of characters modulo the diagonal.
-- Bits 0,1 record the first edge, 2,3 the second, U before V.
def variation (a b c : BitVec 2) : BitVec 4 := (a ^^^ c) ++ (a ^^^ b)
def takeCol (b : Bool) (x : BitVec 4) := if b then x else 0
def indep3 (a b c : BitVec 4) : Prop :=
  ∀ i j k : Bool, (takeCol i a ^^^ takeCol j b ^^^ takeCol k c) = 0 →
    i = false ∧ j = false ∧ k = false
theorem middleVariation :
    indep3 (variation 1 1 0) (variation 1 1 2) (variation 2 0 1) ∧
    indep3 (variation 1 0 1) (variation 1 2 1) (variation 0 1 2) ∧
    indep3 (variation 1 0 0) (variation 2 0 0) (variation 0 2 1) ∧
    indep3 (variation 0 1 1) (variation 2 1 1) (variation 0 1 0) ∧
    indep3 (variation 1 0 0) (variation 2 0 0) (variation 1 2 0) := by
  unfold indep3
  decide

theorem finalVariation :
    ∀ a b c d e : Bool,
    (takeCol a (variation 1 0 0) ^^^ takeCol b (variation 2 0 0) ^^^
     takeCol c (variation 0 1 2) ^^^ takeCol d (variation 0 2 1) ^^^
     takeCol e (variation 1 0 2)) = 0 ↔
    a = b ∧ b = c ∧ c = d ∧ e = false := by decide

end SixOfNineCert.Atlas

