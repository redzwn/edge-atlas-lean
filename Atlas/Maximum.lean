module

public import Atlas.Orthocentric

/-!
# Sharp volume bound from the positive root

With fixed face areas, the positive root is an upper bound on 81 V⁴.
The equality condition is Gerber's orthocentricity criterion. Here both
directions come from the collision of the two middle roots.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue
open Affine Set Topology
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

theorem between {Y Z : ℝ} (d : Form) (hg : d.Good)
    (hy : 4*Y^2 = d.y) (hz : 4*Z^2 = d.z) (hY : 0 < Y) (hZ : 0 < Z) :
    (Y-Z)^2 < diag d ∧ diag d < (Y+Z)^2 := by
  have hp := hg.adj_x_pos
  change 0 < d.y*d.z - d.p^2 at hp
  rw [← hy, ← hz] at hp
  unfold diag
  rw [← hy, ← hz]
  have h : d.p^2 < (4*Y*Z)^2 := by linarith only [hp]
  constructor <;> nlinarith [mul_pos hY hZ, sq_nonneg (d.p-4*Y*Z), sq_nonneg (d.p+4*Y*Z)]

theorem diag_between (s : Simplex ℝ P 3) :
    (face s 2 - face s 3)^2 < diag (gram s).adj ∧
      diag (gram s).adj < (face s 2 + face s 3)^2 :=
  between _ (gram_good s).adj_good (face_dual s).2.2.1 (face_dual s).2.2.2
    (face_pos s 2) (face_pos s 3)

/-- Every actual tetrahedron supplies strict overlap, including a
regular tetrahedron where both lower endpoints vanish. -/
theorem overlap (s : Simplex ℝ P 3) :
    max ((face s 0-face s 1)^2) ((face s 2-face s 3)^2) <
      min ((face s 0+face s 1)^2) ((face s 2+face s 3)^2) := by
  let t := diag (gram s).adj
  obtain ⟨hl,hr⟩ := diag_between s
  have h0 : 0 < t := (sq_nonneg _).trans_lt hl
  have H := square_residual (gram s).adj
  rw [fromDual_eq, section_eval] at H
  have E : 0 < ((t-(face s 0-face s 1)^2)*(t-(face s 2-face s 3)^2)*
      (t-(face s 0+face s 1)^2)*(t-(face s 2+face s 3)^2)) := by
    have hu : 0 < 4*(81*s.volume^4)*t := by positivity
    linarith only [H,hu,sq_nonneg ((gram s).adj.adj.r - (gram s).adj.adj.q)]
  have F : (t-(face s 0-face s 1)^2)*(t-(face s 0+face s 1)^2) < 0 := by
    have g : (t-(face s 2-face s 3)^2)*(t-(face s 2+face s 3)^2) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hr)
    by_contra! h
    linarith only [E, mul_nonpos_of_nonneg_of_nonpos h g.le]
  rcases mul_neg_iff.mp F with ⟨a,b⟩|⟨a,b⟩
  · exact lt_trans (max_lt (sub_pos.mp a) hl) (lt_min (sub_neg.mp b) hr)
  · linarith only [a,b,mul_pos (face_pos s 0) (face_pos s 1)]

theorem cross_of_contact (d : Form) (ht : 0 < diag d)
    (h : (fromDual d).eval (diag d) = 0) (k : (fromDual d).slope (diag d) = 0) :
    EqualCross d.adj := by
  rw [square_residual] at h
  have E : d.adj.q = d.adj.r := by
    apply Eq.symm
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num)))
  have F := slope_residual d
  rw [k, ← E] at F
  refine ⟨mul_left_cancel₀ ht.ne' ?_, E⟩
  unfold diag
  linear_combination -F/4

/-- The selected root bounds the volume of every simplex with those
areas. Equality holds precisely for perpendicular opposite edge pairs. -/
theorem sharp_bound (s : Simplex ℝ P 3) {U : ℝ} (hu : 0 < U)
    (h : heronQuartic (face s 0) (face s 1) (face s 2) (face s 3) U = 0) :
    81*s.volume^4 ≤ U ∧ (81*s.volume^4 = U ↔ OrthogonalPairs s) := by
  let a := (face s 0-face s 1)^2
  let b := (face s 2-face s 3)^2
  let c := (face s 0+face s 1)^2
  let d := (face s 2+face s 3)^2
  let t := diag (gram s).adj
  have e := discriminant (face s 0) (face s 1) (face s 2) (face s 3) U
  rw [section_tilt,h,mul_zero] at e
  have hl : lo a b c d < t := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (diag_between s).1
  have hr : t < hi a b c d := lt_of_lt_of_le (diag_between s).2
    ((le_max_right _ _).trans (le_max_right _ _))
  have ht : 0 < t := (sq_nonneg _).trans_lt (diag_between s).1
  have C := (contact (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (ht.trans hr) (by positivity) e).1
  have N := C t hl.le hr.le
  have E := square_residual (gram s).adj
  rw [fromDual_eq, section_tilt] at E
  have R : 0 ≤ (tilt a b c d (4*(81*s.volume^4))).eval t :=
    E.symm ▸ (by positivity : 0 ≤ ((gram s).adj.adj.r - (gram s).adj.adj.q)^2 / 16)
  constructor
  · rw [tilt_eval] at N R
    apply le_of_mul_le_mul_right _ ht
    linarith only [R,N]
  constructor
  · intro eq
    rw [eq] at R
    have H := le_antisymm N R
    have hm : IsLocalMax (tilt a b c d (4*U)).eval t := by
      apply IsMaxOn.isLocalMax (s := Ioo (lo a b c d) (hi a b c d)) _ (Ioo_mem_nhds hl hr)
      intro z hz
      exact (C z hz.1.le hz.2.le).trans H.ge
    rw [orthogonal_iff]
    apply cross_of_contact _ ht
    · rw [fromDual_eq, eq, section_tilt]; exact H
    · rw [fromDual_eq, eq, section_tilt]; exact hm.hasDerivAt_eq_zero (Monic.deriv _ _)
  · intro hp
    exact ((volume_iff s hp U).mp ⟨hu,h⟩).symm

end Atlas.Blue
