module
public import MagicSquaresMathlib.ProjectiveReduction
import MagicSquaresMathlib.IntegerDescent

public section
namespace MagicSquaresMathlib

/-- `H_hom(u, v) = v¹⁶ · H(u / v)`. -/
def genus7H (u v : ℚ) : ℚ :=
  409*u^16 + 2800*u^15*v + 6696*u^14*v^2 + 9648*u^13*v^3 + 24700*u^12*v^4
  + 29552*u^11*v^5 - 6120*u^10*v^6 + 22704*u^9*v^7 + 53334*u^8*v^8 - 22704*u^7*v^9
  - 6120*u^6*v^10 - 29552*u^5*v^11 + 24700*u^4*v^12 - 9648*u^3*v^13 + 6696*u^2*v^14
  - 2800*u*v^15 + 409*v^16

/-- The projective base is nonzero. The ordinate has weight eight. -/
theorem genus7_empty (u v w : ℚ) (h : u ≠ 0 ∨ v ≠ 0) (hw : w^2 = genus7H u v) : False := by
  have hn : ∃ i, (![u,v] : Fin 2 → ℚ) i ≠ 0 :=
    h.elim (fun hu => ⟨0,hu⟩) (fun hv => ⟨1,hv⟩)
  obtain ⟨z,_,c,hc,hz⟩ := projective_clear ![u,v] hn
  have h0 : (z 0 : ℚ) = c * u := hz 0
  have h1 : (z 1 : ℚ) = c * v := hz 1
  have nz : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    rcases h with hu | hv
    · left; exact Int.cast_ne_zero.mp (show (z 0 : ℚ) ≠ 0 by rw [h0]; exact mul_ne_zero hc hu)
    · right; exact Int.cast_ne_zero.mp (show (z 1 : ℚ) ≠ 0 by rw [h1]; exact mul_ne_zero hc hv)
  have he : IsSquare (Descent.Hhom (z 0) (z 1) : ℚ) := by
    refine ⟨c^8 * w, ?_⟩
    rw [← sq, mul_pow, hw]
    unfold Descent.Hhom genus7H
    push_cast
    rw [h0,h1]
    ring
  obtain ⟨r,hr⟩ := Rat.isSquare_intCast_iff.mp he
  exact Descent.empty _ _ r nz hr.symm

end MagicSquaresMathlib
