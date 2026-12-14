import Std

namespace Wave6R
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def part (n j t : Int) : Int :=
  let b := t - 2*j
  (n+1)*(32 + 16*(b*b+2*b*(1-n))) +
    (n+1)*n*((n-1)*128-(n+2)*256)/6

def euler (m t k h : Nat) : Int :=
  ((List.range (h+1)).map fun c =>
    ((List.range (min k ((m-5*c)/3)+1)).map fun b =>
      part (m-3*b-4*c : Nat) (b+c : Nat) t).sum).sum

def upper (m k w B c : Nat) :=
  min (min k ((m-5*c)/3)) (min (w-c) (min (B-c) ((m-3*c-B)/2)))

theorem interval (m k w B c b : Nat) :
    (b ≤ k ∧ 3*b+5*c ≤ m ∧ b+c ≤ w ∧ b+c ≤ B ∧
     B+2*b+3*c ≤ m ∧ m ≤ w+B+b+2*c) ↔
    (5*c ≤ m ∧ c ≤ w ∧ c ≤ B ∧ B+3*c ≤ m ∧
     m-(w+B+2*c) ≤ b ∧ b ≤ upper m k w B c) := by
  unfold upper
  omega
#print axioms interval

def mult (m k h w B : Nat) :=
  ((List.range (h+1)).map fun c =>
    if c ≤ w && c ≤ B && B+3*c ≤ m then
      upper m k w B c + 1 - (m-(w+B+2*c))
    else 0).sum

def gain (m k h : Nat) :=
  ((List.range m).map fun w =>
    ((List.range (m-w)).map fun i =>
      (2*i+1)*(mult m k h w (w+i+1) -
        (if i ≤ w then mult m k h w (w-i) else 0))).sum).sum

def check (p m t k h : Nat) (x : Int) (d n : Nat) :=
  5*h ≤ m && m > m/3+h+t+2 && euler m t k h == x &&
  gain m k h == d && x + (p:Int)*d == (n:Int) && n > 0

theorem transfer (N d e B A : Int) (he : 0 < e) (hd : e*d = 2*N)
    (h : 8*d ≤ 612*B) (ha : e*B ≤ A) : 4*N ≤ 153*A := by
  have hp := Int.mul_nonneg (show 0 ≤ e by omega) (show 0 ≤ 612*B - 8*d by omega)
  grind
#print axioms transfer

theorem exceptionBound (N d e s : Nat) (hd : e*d = 2*N)
    (h : 8*d ≤ 664*s) (hs : e*s ≤ 32) : N ≤ 1328 := by
  have hp := Nat.mul_le_mul_left e h
  grind
#print axioms exceptionBound

theorem twistDrop (r j t : Int) (ht : t+2 < r-1+2*j) :
    (t+1-2*j)^2+2*(t+1-2*j)*(2-r) <
    (t-2*j)^2+2*(t-2*j)*(2-r) := by grind
#print axioms twistDrop

theorem cubic (r l : Int) :
    (r-l)^2-(r-2*l)^2 = l*(2*r-3*l) := by grind
#print axioms cubic

theorem envelope (r a : Int) (ha : 0 ≤ a) (h : 3*a ≤ 2*r) (hu : 2*r < 3*a+3) :
    27*a*(a+1)*(2*r-2*a-1) ≤ 8*r^3 := by
  have : 2*r = 3*a ∨ 2*r = 3*a+1 ∨ 2*r = 3*a+2 := by omega
  rw [show 8*r^3 = (2*r)^3 by grind]
  rcases this with e|e|e <;> rw [e] <;> grind
#print axioms envelope

theorem earlyA : check 96 40 1 13 8 (-8945520) 94015 79920 = true := by decide +kernel
#print axioms earlyA
theorem earlyB : check 80 56 1 18 11 (-34886176) 439461 270704 = true := by decide +kernel
#print axioms earlyB
def block (j : Nat) :=
  ((List.range 8).map fun l =>
    let w := 8*j+l
    ((List.range (87-w)).map fun i =>
      (2*i+1)*(mult 87 29 17 w (w+i+1) -
        (if i ≤ w then mult 87 29 17 w (w-i) else 0))).sum).sum

theorem chunk0 : block 0 = 47850 := by decide +kernel
#print axioms chunk0
theorem chunk1 : block 1 = 390138 := by decide +kernel
#print axioms chunk1
theorem chunk2 : block 2 = 980122 := by decide +kernel
#print axioms chunk2
theorem chunk3 : block 3 = 1230186 := by decide +kernel
#print axioms chunk3
theorem chunk4 : block 4 = 730505 := by decide +kernel
#print axioms chunk4
theorem chunk5 : block 5 = 112123 := by decide +kernel
#print axioms chunk5
theorem chunk6 : block 6 = 515 := by decide +kernel
#print axioms chunk6
theorem chunk7 : block 7 = 0 := by decide +kernel
#print axioms chunk7
theorem chunk8 : block 8 = 0 := by decide +kernel
#print axioms chunk8
theorem chunk9 : block 9 = 0 := by decide +kernel
#print axioms chunk9
theorem chunk10 : block 10 = 0 := by decide +kernel
#print axioms chunk10

theorem earlyC : euler 87 1 29 17 + 64 * ((block 0 + block 1 + block 2 + block 3 + block 4 + block 5 + block 6 + block 7 + block 8 + block 9 + block 10 : Nat) : Int) = 390576 := by
  rw [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10]
  decide +kernel
#print axioms earlyC
theorem second : check 96 175 1 55 0 (-1087683520) 11330637 57632 = true := by decide +kernel
#print axioms second

end Wave6R
