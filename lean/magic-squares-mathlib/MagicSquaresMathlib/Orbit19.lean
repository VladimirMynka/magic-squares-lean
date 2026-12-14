module
public import MagicSquaresMathlib.OrbitTools

/- Figure 19, ABEHJ. Signed minors from MagicSquaresCert.RationalMaps.
The inverse of the first three cell rows recovers the grid coordinates. -/
public section
namespace MagicSquaresMathlib.Orbit19

@[expose] def r0 (t h : ℚ) : ℚ := 4*h^2*t^2 + 4*h^2*t + 2*h^2 - 2*t^2 - 2*t - 1
@[expose] def r1 (t h : ℚ) : ℚ := 4*h^2*t^2 - 2*h^2 + 4*h*t^2 - 2*h + 2*t^2 - 1
@[expose] def r2 (t h : ℚ) : ℚ := 4*h^2*t^2 + 4*h^2*t + 2*h^2 + 4*h*t^2 + 4*h*t + 2*h + 2*t^2 + 2*t + 1
@[expose] def r3 (t h : ℚ) : ℚ := 4*h^2*t^2 + 8*h^2*t + 2*h^2 + 4*h*t^2 + 8*h*t + 2*h + 2*t^2 + 4*t + 1
@[expose] def r4 (t h : ℚ) : ℚ := 4*h^2*t^2 + 4*h^2*t + 2*h^2 + 8*h*t^2 + 8*h*t + 4*h + 2*t^2 + 2*t + 1

@[expose] def family (t h : ℚ) := grid
  ((0 + 0 + (-1) * (r2 t h)^2) / (-1))
  (((-1) * (r0 t h)^2 + 0 + (1) * (r2 t h)^2) / (-1))
  (((1) * (r0 t h)^2 + (1) * (r1 t h)^2 + (-2) * (r2 t h)^2) / (-1))

@[expose] def mask : Set (Fin 9) := {0, 1, 4, 7, 8}

set_option maxHeartbeats 3000000 in
theorem marked (t h : ℚ) :
    family t h 0 = r0 t h * r0 t h ∧
    family t h 1 = r1 t h * r1 t h ∧
    family t h 4 = r2 t h * r2 t h ∧
    family t h 7 = r3 t h * r3 t h ∧
    family t h 8 = r4 t h * r4 t h := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [family,grid]; ring
  · norm_num [family,grid]; ring
  · norm_num [family,grid]; ring
  · norm_num [family,grid,r0,r1,r2,r3]; ring
  · norm_num [family,grid,r0,r1,r2,r4]; ring

theorem valid (t h : ℚ) : OnGrid mask (family t h) := by
  refine ⟨⟨_,grid_magic _ _ _⟩,?_⟩
  obtain ⟨a,b,c,d,e⟩ := marked t h
  intro i hi
  simp only [mask, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact ⟨r0 t h,a⟩
  · exact ⟨r1 t h,b⟩
  · exact ⟨r2 t h,c⟩
  · exact ⟨r3 t h,d⟩
  · exact ⟨r4 t h,e⟩

set_option maxHeartbeats 3000000 in
theorem positive : Point mask (family 14 4) ∧ PositiveDistinct (family 14 4) := by
  have he : family 14 4 = ![170328601,256992961,466504801,594118321,297942121,1765921,129379441,338891281,425555641] := by
    funext i
    revert i
    decide +kernel
  have hp : PositiveDistinct (family 14 4) := by
    rw [he]; unfold PositiveDistinct; decide +kernel
  exact ⟨(valid _ _).point ⟨0,(hp.1 0).ne'⟩,hp⟩

set_option maxHeartbeats 3000000 in
theorem infinite : Many mask family := by
  apply ray valid 1 (1) 0 7 2 6 5 10 40 35
  · decide +kernel
  all_goals
    intro t
    norm_num [family,grid,r0,r1,r2]; ring

/- Recover the pencil parameters from the signed roots on the open chart. -/
@[expose] def L1 (t h : ℚ) := (1) * r1 t h + (-2) * r2 t h + (1) * r3 t h
@[expose] def H1 (t h : ℚ) := (1) * r2 t h + (-1) * r3 t h
@[expose] def L2 (t h : ℚ) := (1) * r0 t h + (-2) * r2 t h + (1) * r4 t h
@[expose] def H2 (t h : ℚ) := (1) * r2 t h + (-1) * r4 t h

theorem chart : L1 (-3) (-3) ≠ 0 ∧ L2 (-3) (-3) ≠ 0 := by decide +kernel

theorem recover (t h : ℚ) (u : L1 t h ≠ 0) (v : L2 t h ≠ 0) :
    H1 t h / L1 t h = t ∧ H2 t h / L2 t h = h := by
  refine ⟨(div_eq_iff u).mpr ?_, (div_eq_iff v).mpr ?_⟩
  · unfold H1 L1
    simp only [r1,r2,r3]
    ring
  · unfold H2 L2
    simp only [r0,r2,r4]
    ring

theorem chart_point (t h : ℚ) (u : L1 t h ≠ 0) : Point mask (family t h) := by
  apply (valid t h).point
  by_contra! hz
  obtain ⟨_,e1,e2,e3,_⟩ := marked t h
  have z1 : r1 t h = 0 := by
    apply sq_eq_zero_iff.mp
    rw [sq,← e1,hz]
  have z2 : r2 t h = 0 := by
    apply sq_eq_zero_iff.mp
    rw [sq,← e2,hz]
  have z3 : r3 t h = 0 := by
    apply sq_eq_zero_iff.mp
    rw [sq,← e3,hz]
  exact u (by simp [L1,z1,z2,z3])

end MagicSquaresMathlib.Orbit19
