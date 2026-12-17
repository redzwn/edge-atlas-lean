module

public import Atlas.Volume

/-!
# Klain's reversible tetrahedra

The faces opposite 0 and 1 form one pair, those opposite 2 and 3 the other.
We give an algebraic proof in arbitrary ambient dimension. The defect identity
also applies with *unequal* face areas. See D. Klain, arXiv:2112.14918, §§2–3.
-/

@[expose] public section
noncomputable section
namespace Atlas
open Affine
open scoped Congruent
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Difference of two opposite squared lengths, multiplied by the Gram determinant.
The two inputs to the linear combination are the two *squared area* defects,
in units of four times squared area. -/
def Form.defect (d : Form) (u v : ℝ) : ℝ :=
  (d.x-d.y) * v + (d.p+d.r-d.q-d.y) * (u-v) / 2

def Form.swapLast (d : Form) : Form := ⟨d.x,d.z,d.y,d.p,d.r,d.q⟩

private theorem cofactor_defects (d : Form) :
    d.adj.y - (d.adj.x + d.adj.z - 2*d.adj.q) = d.defect (d.total-d.x) (d.z-d.y) ∧
    d.adj.z - (d.adj.x + d.adj.y - 2*d.adj.r) = d.swapLast.defect (d.total-d.x) (d.y-d.z) := by
  simp only [Form.adj, Form.swapLast, Form.total, Form.defect]
  constructor <;> ring

theorem klain_defects (s : Simplex ℝ P 3) :
    let d := (gram s).adj
    let e := edges s
    let u := 4 * (face s 0 ^ 2 - face s 1 ^ 2)
    let v := 4 * (face s 3 ^ 2 - face s 2 ^ 2)
    36 * s.volume ^ 2 * (e.a^2 - e.c^2) = d.defect u v ∧
    36 * s.volume ^ 2 * (e.d^2 - e.b^2) = d.swapLast.defect u (-v) := by
  obtain ⟨h0,h1,h2,h3⟩ := face_dual s
  obtain ⟨h,k⟩ := cofactor_defects (gram s).adj
  rw [Form.adj_adj, det_gram, ← h0, ← h1, ← h2, ← h3] at h k
  dsimp only
  rw [mul_sub 4, mul_sub 4, neg_sub]
  rw [← h, ← k, ← form_edges]
  simp only [Form.scale, Edges.form]
  constructor <;> ring

/-- Two pairs of equal face areas force two pairs of opposite edges to match. -/
theorem klain_edges (s : Simplex ℝ P 3)
    (h : face s 0 = face s 1) (k : face s 2 = face s 3) :
    (edges s).a = (edges s).c ∧ (edges s).b = (edges s).d := by
  have H := klain_defects s
  simp only [h, k, sub_self, mul_zero, neg_zero, Form.defect, zero_div, add_zero] at H
  have hv : 36 * s.volume ^ 2 ≠ 0 := by positivity
  obtain ⟨_,_,a,b,c,d⟩ := edges_pos s
  exact ⟨(pow_left_inj₀ a.le c.le two_ne_zero).mp (sub_eq_zero.mp
      ((mul_eq_zero.mp H.1).resolve_left hv)),
    ((pow_left_inj₀ d.le b.le two_ne_zero).mp (sub_eq_zero.mp
      ((mul_eq_zero.mp H.2).resolve_left hv))).symm⟩

/-- **Klain's theorem**, with explicit vertex correspondences. The matches
are the restrictions of the same double transposition (01)(23). -/
theorem klain (s : Simplex ℝ P 3)
    (h : (s.faceOpposite 0).volume = (s.faceOpposite 1).volume)
    (k : (s.faceOpposite 2).volume = (s.faceOpposite 3).volume) :
    (![s.points 1, s.points 2, s.points 3] ≅ ![s.points 0, s.points 3, s.points 2]) ∧
    (![s.points 0, s.points 1, s.points 3] ≅ ![s.points 1, s.points 0, s.points 2]) := by
  obtain ⟨a,b⟩ := klain_edges s h k
  simp only [edges] at a b
  exact ⟨EuclideanGeometry.side_side_side b (dist_comm _ _)
    (by rw [dist_comm, dist_comm (s.points 2), a]),
    EuclideanGeometry.side_side_side (dist_comm _ _) a.symm
    (by rw [dist_comm, dist_comm (s.points 2), b])⟩

theorem klain_iff (s : Simplex ℝ P 3) :
    (face s 0 = face s 1 ∧ face s 2 = face s 3) ↔
    ((edges s).a = (edges s).c ∧ (edges s).b = (edges s).d) := by
  refine ⟨fun h ↦ klain_edges s h.1 h.2, ?_⟩
  rintro ⟨a,b⟩
  obtain ⟨h0,h1,h2,h3⟩ := face_heron s
  simp only [a,b,heron] at h0 h1 h2 h3
  constructor
  · apply (pow_left_inj₀ (face_pos s 0).le (face_pos s 1).le two_ne_zero).mp
    linear_combination (h0 - h1) / 4
  · apply (pow_left_inj₀ (face_pos s 2).le (face_pos s 3).le two_ne_zero).mp
    linear_combination (h2 - h3) / 4

/-- Klain's factorization (6). The unswapped lengths are x and y. -/
theorem klain_volume (s : Simplex ℝ P 3) (h : face s 0 = face s 1) (k : face s 2 = face s 3) :
    let e := edges s
    72 * s.volume ^ 2 = (e.x^2 * e.y^2 - (e.a^2 - e.b^2)^2) *
      (e.a^2 + e.b^2 - (e.x^2 + e.y^2)/2) := by
  obtain ⟨ha,hb⟩ := klain_edges s h k
  have E := det_gram s
  rw [← form_edges] at E
  simp only [Edges.form, Form.det, ← ha, ← hb] at E
  dsimp only
  linear_combination -2 * E

end Atlas
