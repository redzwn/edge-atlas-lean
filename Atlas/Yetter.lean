module

public import Atlas.Geometry
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Medial sections and Yetter's identity

The cut parallel to AB and CD goes through the midpoints of AC, BC,
BD and AD, in that order. The area is the square root of the Gram
determinant of the two adjacent side vectors.
-/

@[expose] public section
noncomputable section
namespace Atlas
open Affine
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The fourth midpoint completes the parallelogram. -/
theorem medial_parallel (a b c d : P) :
    midpoint ℝ b d -ᵥ midpoint ℝ a d = midpoint ℝ b c -ᵥ midpoint ℝ a c := by
  rw [midpoint_vsub_midpoint_same_right, midpoint_vsub_midpoint_same_right]

def wedgeArea (u v : V) : ℝ := Real.sqrt (‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2)

def medial (a b c d : P) : ℝ :=
  wedgeArea (midpoint ℝ b c -ᵥ midpoint ℝ a c) (midpoint ℝ a d -ᵥ midpoint ℝ a c)

theorem wedgeArea_sq (u v : V) : wedgeArea u v ^ 2 = ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2 := by
  apply Real.sq_sqrt
  have H := real_inner_mul_inner_self_le u v
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq,
    ← sub_nonneg] at H

theorem medial_sq (a b c d : P) :
    16 * medial a b c d ^ 2 =
      ‖b -ᵥ a‖^2 * ‖d -ᵥ c‖^2 - ⟪b -ᵥ a,d -ᵥ c⟫^2 := by
  rw [medial, midpoint_vsub_midpoint_same_right, midpoint_vsub_midpoint_same_left,
    wedgeArea_sq, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    invOf_eq_inv, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  ring

/-- Yetter's edge formula, also valid for flat configurations. -/
theorem medial_edges (a b c d : P) :
    64 * medial a b c d ^ 2 = 4 * dist a b ^ 2 * dist c d ^ 2 -
      (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2)^2 := by
  have h := medial_sq a b c d
  rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, dist_comm b a, dist_comm d c,
    ← vsub_sub_vsub_cancel_right d c a, inner_sub_right] at h
  rw [← polar a b d, ← polar a b c] at h
  linear_combination 4 * h

def cutX (s : Simplex ℝ P 3) := medial (s.points 0) (s.points 1) (s.points 2) (s.points 3)
def cutY (s : Simplex ℝ P 3) := medial (s.points 0) (s.points 2) (s.points 1) (s.points 3)
def cutZ (s : Simplex ℝ P 3) := medial (s.points 0) (s.points 3) (s.points 1) (s.points 2)

theorem cut_dual (s : Simplex ℝ P 3) :
    let d := (gram s).adj
    16 * cutX s ^ 2 = d.y + d.z + 2*d.p ∧
    16 * cutY s ^ 2 = d.x + d.z + 2*d.q ∧
    16 * cutZ s ^ 2 = d.x + d.y + 2*d.r := by
  dsimp only [cutX, cutY, cutZ]
  rw [medial_sq, medial_sq, medial_sq,
    ← vsub_sub_vsub_cancel_right (s.points 3) (s.points 2) (s.points 0),
    ← vsub_sub_vsub_cancel_right (s.points 3) (s.points 1) (s.points 0),
    ← vsub_sub_vsub_cancel_right (s.points 2) (s.points 1) (s.points 0)]
  simp only [gram, vectors, Form.adj, norm_sub_sq_real, inner_sub_right,
    real_inner_comm (s.points 1 -ᵥ s.points 0) (s.points 2 -ᵥ s.points 0),
    real_inner_comm (s.points 1 -ᵥ s.points 0) (s.points 3 -ᵥ s.points 0),
    real_inner_comm (s.points 2 -ᵥ s.points 0) (s.points 3 -ᵥ s.points 0)]
  exact ⟨by ring, by ring, by ring⟩

/-- **Yetter's identity** (Crane and Yetter, Theorem 0.1). -/
theorem yetter (s : Simplex ℝ P 3) :
    face s 0 ^ 2 + face s 1 ^ 2 + face s 2 ^ 2 + face s 3 ^ 2 =
      4 * (cutX s ^ 2 + cutY s ^ 2 + cutZ s ^ 2) := by
  obtain ⟨a,b,c,d⟩ := face_dual s
  obtain ⟨x,y,z⟩ := cut_dual s
  unfold Form.total at a
  linear_combination (a+b+c+d-x-y-z)/4

end Atlas
