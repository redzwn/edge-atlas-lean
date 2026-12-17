module

public import Atlas.Regge

/-! # The two fixed dihedral angles of a Regge pair

In a perpendicular slice through the common edge, the incident faces
give two rays. We compute their actual Mathlib angle without dividing
by the squared edge length when constructing the rays.
-/

@[expose] public section
noncomputable section
namespace Atlas
open Affine
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Remove the axial component, keeping a positive factor of squared axis length. -/
def ray (a b : V) := ‖a‖^2 • b - ⟪a,b⟫ • a

theorem ray_normal (a b : V) : ⟪a,ray a b⟫ = 0 := by
  rw [ray, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- Interior dihedral angle at the edge AB, in radians. -/
def dihedral (a b c d : P) :=
  InnerProductGeometry.angle (ray (b -ᵥ a) (c -ᵥ a)) (ray (b -ᵥ a) (d -ᵥ a))

private theorem ray_dot (a b c : V) :
    ⟪ray a b, ray a c⟫ = ‖a‖^2 * (‖a‖^2 * ⟪b,c⟫ - ⟪a,b⟫ * ⟪a,c⟫) := by
  simp only [ray, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm a b]
  ring

private theorem ray_sq (a b : V) :
    ‖ray a b‖^2 = ‖a‖^2 * (‖a‖^2 * ‖b‖^2 - ⟪a,b⟫^2) := by
  rw [← real_inner_self_eq_norm_sq, ray_dot, real_inner_self_eq_norm_sq, sq ⟪a,b⟫]

/-- Edge-only formula in which the invariant quantities are visible. -/
def Edges.angle (e : Edges) := Real.arccos ((e.form.x * e.hinge) /
  Real.sqrt (e.form.x^2 * (e.hinge^2 + e.form.x*e.form.det)))

def lengths (a b c d : P) : Edges :=
  ⟨dist a b, dist c d, dist a c, dist b c, dist b d, dist a d⟩

theorem dihedral_lengths (a b c d : P) :
    dihedral a b c d = (lengths a b c d).angle := by
  have E : (lengths a b c d).form = vectors (b -ᵥ a) (c -ᵥ a) (d -ᵥ a) := by
    simp only [lengths, Edges.form, vectors]
    rw [polar, polar, polar, dist_comm a b, dist_comm a c, dist_comm a d,
      dist_eq_norm_vsub V, dist_eq_norm_vsub V, dist_eq_norm_vsub V]
  rw [dihedral, InnerProductGeometry.angle, Edges.angle, Edges.hinge, E, ray_dot]
  congr 2
  · simp only [vectors]; ring
  · rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow, ray_sq, ray_sq]
    congr 1
    simp only [vectors, Form.det]
    ring

theorem Edges.turn_angle (e : Edges) : e.turn.angle = e.angle := by
  rw [angle, angle, turn_hinge, turn_det]
  rfl

def Edges.flip (e : Edges) : Edges := ⟨e.y,e.x,e.a,e.d,e.c,e.b⟩

theorem Edges.flip_turn (e : Edges) : e.turn.flip = e.flip.turn := by
  ext <;> simp [turn, flip, semi] <;> ring

theorem flip_lengths (s : Simplex ℝ P 3) :
    lengths (s.points 2) (s.points 3) (s.points 0) (s.points 1) = (edges s).flip := by
  simp only [lengths, Edges.flip, edges]
  rw [dist_comm (s.points 2) (s.points 0), dist_comm (s.points 3) (s.points 0),
    dist_comm (s.points 3) (s.points 1), dist_comm (s.points 2) (s.points 1)]

def hingeX (s : Simplex ℝ P 3) := dihedral (s.points 0) (s.points 1) (s.points 2) (s.points 3)
def hingeY (s : Simplex ℝ P 3) := dihedral (s.points 2) (s.points 3) (s.points 0) (s.points 1)

/-- Euclidean Regge symmetry, including both fixed dihedral angles
(Akopyan–Izmestiev, Theorem 1.1, existence and parts 1 and 3). -/
theorem regge_with_angles (s : Simplex ℝ P 3) :
    ∃ t : Solid, edges t = (edges s).turn ∧ t.volume = s.volume ∧
      hingeX t = hingeX s ∧ hingeY t = hingeY s := by
  obtain ⟨t,ht,hv⟩ := regge s
  refine ⟨t,ht,hv,?_,?_⟩
  · rw [hingeX, hingeX, dihedral_lengths, dihedral_lengths]
    change (edges t).angle = (edges s).angle
    rw [ht, Edges.turn_angle]
  · rw [hingeY, hingeY, dihedral_lengths, dihedral_lengths, flip_lengths, flip_lengths,
      ht, Edges.flip_turn, Edges.turn_angle]

end Atlas
