module

public import Atlas.Geometry

/-! # Squared volume from a Gram determinant, via the altitude to face 012 -/

@[expose] public section
noncomputable section
namespace Atlas
open Affine
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem foot_coords (s : Simplex ℝ P 3) :
    ∃ u v : ℝ, u • (s.points 1 -ᵥ s.points 0) + v • (s.points 2 -ᵥ s.points 0) =
      s.altitudeFoot 3 -ᵥ s.points 0 := by
  have he : ({3}ᶜ : Set (Fin 4)) = {0, 1, 2} := by ext i; fin_cases i <;> decide
  have hf := s.altitudeFoot_mem_affineSpan_image_compl 3
  rw [he, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at hf
  have h0 : s.points 0 ∈ ({s.points 0, s.points 1, s.points 2} : Set P) := by simp
  have H := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hf
    (mem_affineSpan ℝ h0)
  rw [vectorSpan_eq_span_vsub_set_right ℝ h0, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, vsub_self, Submodule.span_insert_zero, Submodule.mem_span_pair] at H
  exact H

private theorem det_height_aux (a b c n : V) (u v h : ℝ)
    (hn : n = c - (u • a + v • b))
    (ha : ⟪a,n⟫ = 0) (hb : ⟪b,n⟫ = 0) (hc : ⟪c,n⟫ = h^2) :
    (vectors a b c).det = (vectors a b c).adj.z * h^2 := by
  subst n
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm a b, real_inner_comm a c,
    real_inner_comm b c] at ha hb hc
  simp only [vectors, Form.det, Form.adj]
  linear_combination
    (⟪a,b⟫ * ⟪b,c⟫ - ‖b‖^2 * ⟪a,c⟫) * ha +
    (⟪a,b⟫ * ⟪a,c⟫ - ‖a‖^2 * ⟪b,c⟫) * hb +
    (‖a‖^2 * ‖b‖^2 - ⟪a,b⟫^2) * hc

theorem det_height (s : Simplex ℝ P 3) :
    (gram s).det = (gram s).adj.z * s.height 3 ^ 2 := by
  obtain ⟨u,v,h⟩ := foot_coords s
  have h0 := s.inner_vsub_vsub_altitudeFoot_eq_height_sq (i := 3) (j := 0) (by decide)
  apply det_height_aux _ _ _ (s.points 3 -ᵥ s.altitudeFoot 3) u v _ _ _ _ h0
  · rw [h, vsub_sub_vsub_cancel_right]
  · have h1 := s.inner_vsub_vsub_altitudeFoot_eq_height_sq (i := 3) (j := 1) (by decide)
    rw [← vsub_sub_vsub_cancel_right (s.points 3) (s.points 1) (s.points 0),
      inner_sub_left, h0] at h1
    exact sub_eq_self.mp h1
  · have h2 := s.inner_vsub_vsub_altitudeFoot_eq_height_sq (i := 3) (j := 2) (by decide)
    rw [← vsub_sub_vsub_cancel_right (s.points 3) (s.points 2) (s.points 0),
      inner_sub_left, h0] at h2
    exact sub_eq_self.mp h2

/-- The factor 36 is the square of 3 factorial. -/
theorem det_gram (s : Simplex ℝ P 3) : (gram s).det = 36 * s.volume ^ 2 := by
  rw [det_height, ← (face_dual s).2.2.2, face, s.volume_eq 3]
  norm_num
  ring

theorem gram_good (s : Simplex ℝ P 3) : (gram s).Good := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← form_edges]
    exact pow_pos (edges_pos s).1 2
  · rw [← (face_dual s).2.2.2]
    exact mul_pos (by norm_num) (pow_pos (face_pos s 3) _)
  · rw [det_gram]
    positivity

theorem dual_det (s : Simplex ℝ P 3) :
    (gram s).adj.det = 1296 * s.volume ^ 4 := by
  rw [Form.det_adj, det_gram]
  ring

end Atlas
