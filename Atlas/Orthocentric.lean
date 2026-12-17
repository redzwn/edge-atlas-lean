module

public import Atlas.Root
public import Atlas.Reconstruction

/-!
# Why the quartic measures a volume

The same dual Gram matrix as in the six-area problem yields two
identities at t = four times the square of a medial area. For perpendicular
opposite edges both the quartic in t and its derivative vanish. This
proves the input relation itself, not just a uniqueness statement about
an assumed polynomial.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue
open Affine
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Opposite-edge characterization of orthocentric tetrahedra. -/
def OrthogonalPairs (s : Simplex ℝ P 3) : Prop :=
  ⟪s.points 1 -ᵥ s.points 0, s.points 3 -ᵥ s.points 2⟫ = 0 ∧
  ⟪s.points 2 -ᵥ s.points 0, s.points 3 -ᵥ s.points 1⟫ = 0 ∧
  ⟪s.points 3 -ᵥ s.points 0, s.points 2 -ᵥ s.points 1⟫ = 0

def EqualCross (g : Form) := g.p = g.q ∧ g.q = g.r

theorem orthogonal_iff (s : Simplex ℝ P 3) : OrthogonalPairs s ↔ EqualCross (gram s).adj.adj := by
  rw [OrthogonalPairs, Form.adj_adj, EqualCross]
  simp only [Form.scale, mul_left_inj' (gram_good s).2.2.ne']
  rw [← vsub_sub_vsub_cancel_right (s.points 3) (s.points 2) (s.points 0),
    ← vsub_sub_vsub_cancel_right (s.points 3) (s.points 1) (s.points 0),
    ← vsub_sub_vsub_cancel_right (s.points 2) (s.points 1) (s.points 0)]
  simp only [gram, vectors, inner_sub_right, sub_eq_zero,
    real_inner_comm (s.points 1 -ᵥ s.points 0) (s.points 2 -ᵥ s.points 0),
    real_inner_comm (s.points 1 -ᵥ s.points 0) (s.points 3 -ᵥ s.points 0),
    real_inner_comm (s.points 2 -ᵥ s.points 0) (s.points 3 -ᵥ s.points 0)]
  exact ⟨fun h ↦ ⟨h.2.2,h.1⟩,fun h ↦ ⟨h.2,h.1.trans h.2,h.1⟩⟩

def diag (d : Form) := (d.y+d.z+2*d.p)/4

def fromDual (d : Form) :=
  sectionPoly (d.total/4) (d.x/4) (d.y/4) (d.z/4) (d.det/16)

theorem fromDual_eq (s : Simplex ℝ P 3) : fromDual (gram s).adj =
    sectionPoly (face s 0 ^ 2) (face s 1 ^ 2) (face s 2 ^ 2) (face s 3 ^ 2)
      (81 * s.volume ^ 4) := by
  obtain ⟨h0,h1,h2,h3⟩ := face_dual s
  rw [fromDual, ← h0, ← h1, ← h2, ← h3, dual_det]
  congr 1 <;> ring

theorem diag_eq (s : Simplex ℝ P 3) : diag (gram s).adj = 4 * cutX s ^ 2 := by
  rw [diag, ← (cut_dual s).1]; ring

/-- At the measured diagonal, the residual is a square. -/
theorem square_residual (d : Form) :
    (fromDual d).eval (diag d) = (d.adj.r - d.adj.q)^2 / 16 := by
  simp only [fromDual, Monic.eval, sectionPoly, Form.det, Form.adj, Form.total, diag]
  ring

theorem slope_residual (d : Form) :
    4 * (fromDual d).slope (diag d) =
      (2*d.p + d.y + d.z) * d.adj.p - (d.p + d.z) * d.adj.q -
      (d.p + d.y) * d.adj.r + (d.q - d.r) * (d.adj.r - d.adj.q) := by
  simp only [fromDual, Monic.slope, sectionPoly, Form.det, Form.adj, Form.total, diag]
  ring

theorem vanishes (d : Form) (h : EqualCross d.adj) :
    (fromDual d).eval (diag d) = 0 ∧ (fromDual d).slope (diag d) = 0 := by
  constructor
  · rw [square_residual, h.2]; ring
  · have H := slope_residual d
    rw [h.1,h.2] at H
    linarith only [H]

/-- Blue, equation (3.1), proved from opposite-edge orthogonality. -/
theorem heron_volume (s : Simplex ℝ P 3) (h : OrthogonalPairs s) :
    heronQuartic (face s 0) (face s 1) (face s 2) (face s 3) (81 * s.volume ^ 4) = 0 := by
  obtain ⟨e,f⟩ := vanishes _ ((orthogonal_iff s).mp h)
  have D := Monic.disc_zero e f
  rw [fromDual_eq, discriminant] at D
  linarith only [D]

/-- The positive root picks out exactly 81 times the fourth power of the
actual Mathlib volume. This includes equal-area and right-corner cases. -/
theorem volume_iff (s : Simplex ℝ P 3) (h : OrthogonalPairs s) (U : ℝ) :
    (0 < U ∧ heronQuartic (face s 0) (face s 1) (face s 2) (face s 3) U = 0) ↔
      U = 81 * s.volume ^ 4 := by
  have H := heron_volume s h
  have hv : 0 < 81 * s.volume ^ 4 := by positivity
  exact ⟨fun p ↦ positive_root_unique (add_pos (face_pos s 0) (face_pos s 1)) p.1 hv p.2 H,
    fun e ↦ e.symm ▸ (show 0 < 81*s.volume^4 ∧
      heronQuartic (face s 0) (face s 1) (face s 2) (face s 3) (81*s.volume^4) = 0 from ⟨hv,H⟩)⟩

end Atlas.Blue
