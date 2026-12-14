import Std
set_option Elab.async false
namespace Wave5O

theorem hurwitz (e h b : Nat) (he : e = 1 ∨ e = 2 ∨ e = 4)
    (hu : 4 + 4*e = e*(4*h+b)) (triv : e = 1 → b = 0) (monodromy : b ≠ 1) :
    (e = 1 ∧ h = 2 ∧ b = 0) ∨ (e = 2 ∧ h = 0 ∧ b = 6) ∨
    (e = 2 ∧ h = 1 ∧ b = 2) ∨ (e = 4 ∧ h = 0 ∧ b = 5) := by
  rcases he with rfl|rfl|rfl <;> simp_all <;> omega
#print axioms hurwitz

theorem inertia (a b c : Nat) (hab : a ≥ b) (hbc : b ≥ c)
    (sum : a+b+c = 5) (par : a%2 = b%2 ∧ b%2 = c%2) :
    a = 3 ∧ b = 1 ∧ c = 1 := by omega
#print axioms inertia

theorem evenSupport (ab ac : Nat)
    (ha : ab+ac ≤ 3)
    (largeB : ac ≥ 3) (largeC : ab ≥ 3) : False := by omega
#print axioms evenSupport

theorem parallelRows (d a b c x y z : Nat)
    (ha : a ≥ 3) (hb : b ≥ 1) (hc : c ≥ 1)
    (sum : a+b+c ≤ d) (ea : d = a+4*x) (eb : d = b+4*y)
    (ec : d = c+4*z) (pos : x > 0) : d ≥ 9 := by omega
#print axioms parallelRows

theorem rowFive (k base pencil : Nat) (h : 2*k+1 = base + 2*pencil)
    (evenBase : base % 2 = 0) : False := by omega
#print axioms rowFive

theorem ellipticRows (base pencil antiBase antiPencil : Nat)
    (h : 5 = base + 2*pencil) (ha : 4 = antiBase + 2*antiPencil)
    (p : pencil ≥ 2) (q : antiPencil ≥ 2) :
    base = 1 ∧ pencil = 2 ∧ antiBase = 0 ∧ antiPencil = 2 := by omega
#print axioms ellipticRows

theorem polygon (c : Nat) (hc : c < 5) :
    (8-c)*(20-2*c) + 4*(12-c) = 2*(10-c)^2+8 ∧
    212 ≤ 48*c + 2*(10-c)^2+8 + (2-c)^2 := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
#print axioms polygon

theorem content (c : Nat) :
    128 ≤ 48*c + 2*(8-c)^2 ∧ 200 ≤ 48*c + 2*(10-c)^2 ∧
    288 ≤ 48*c + 2*(12-c)^2 ∧ 324 ≤ 48*c + (18-c)^2 ∧
    36 ≤ 48*c + (6-c)^2 ∧ (5 ≤ c → 212 ≤ 48*c) := by
  by_cases h : c < 7
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
#print axioms content

theorem costs :
    2*52*24 = 4*128+4*200+212+324+36+612 ∧
    2*62*24 = 4*128+5*288+324+36+664 := by decide
#print axioms costs

theorem orbit (N d e s r b H : Nat) (he : e ≤ 2*H) (hs : s ≤ 8)
    (hd : 2*N = e*d)
    (cases : d ≤ 310 ∨ 8*d ≤ 664*s ∨ (8*d ≤ 612*r*b ∧ e*(r*b) ≤ 24*H)) :
    N ≤ 918*H := by
  rcases cases with h|h|⟨h,hb⟩
  · have := Nat.mul_le_mul he h
    omega
  · have := Nat.mul_le_mul he (show d ≤ 664 by omega)
    omega
  · have := Nat.mul_le_mul_left e h
    have w : e*(612*r*b) = 612*(e*(r*b)) := by grind
    have y : e*(8*d) = 8*(e*d) := by grind
    omega
#print axioms orbit

def term (m t h j : Nat) : Int :=
  let n : Int := (m-3*j : Nat)
  let b : Int := (t : Int)-3*j
  let chi := (n+1)*(112+32*(b*b+3*b*(1-n))+n*((n-1)*96-(n+2)*128))
  let gain := ((List.range (min (m-3*j+1) (h-j))).map fun (r : Nat) =>
    ((h : Int)-j-r)*(2*n+j-h-3*r)).sum
  chi + 256*gain

def jets (m t h k : Nat) : Int :=
  ((List.range (k+1)).map (term m t h)).sum

set_option maxHeartbeats 4000000 in
theorem truncations :
    jets 16 1 9 4 = 7120 ∧ jets 26 2 16 3 = 11040 ∧
    jets 43 9 24 12 = 18592 ∧ jets 44 9 24 11 = 52704 ∧
    jets 87 22 48 25 = 234032 := by decide +kernel
#print axioms truncations

theorem kill (N : Nat) :
    (N ≥ 33 → 2*16 < N) ∧ (N ≥ 27 → 2*26 < 2*N) ∧
    (N ≥ 10 → 2*43 < 9*N ∧ 2*44 < 9*N) ∧
    (N ≥ 8 → 2*87 < 22*N) := by omega
#print axioms kill
end Wave5O
