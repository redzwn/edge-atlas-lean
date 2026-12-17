module

public import Atlas.Realization

/-!
# The Euclidean Regge transformation

Keep 01 and 23. Subtract each of the other lengths from half their sum.
Two strict triangles guarantee a strict base in the new figure. Invariance
of the Gram determinant then certifies the remaining pivot and the volume.
See Akopyan and Izmestiev, arXiv:1903.04929, Theorem 1.1.
-/

@[expose] public section
noncomputable section
namespace Atlas
open Affine
open scoped Congruent
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

namespace Edges

def semi (e : Edges) : ℝ := (e.a + e.b + e.c + e.d) / 2

def turn (e : Edges) : Edges :=
  ⟨e.x, e.y, e.semi-e.a, e.semi-e.b, e.semi-e.c, e.semi-e.d⟩

theorem turn_semi (e : Edges) : e.turn.semi = e.semi := by
  simp only [turn, semi]
  ring

theorem turn_twice (e : Edges) : e.turn.turn = e := by
  ext <;> simp [turn, semi] <;> ring

set_option maxHeartbeats 1500000 in
/-- The transformation preserves the sextic, even on formal length tuples. -/
theorem turn_det (e : Edges) : e.turn.form.det = e.form.det := by
  simp only [Form.det, form, turn, semi]
  ring

/-- At the fixed edge x this numerator is proportional to the cosine of
the dihedral angle. -/
def hinge (e : Edges) := e.form.x*e.form.p - e.form.q*e.form.r

theorem turn_hinge (e : Edges) : e.turn.hinge = e.hinge := by
  simp only [hinge, form, turn, semi]
  ring

private theorem triangle {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (h : 0 < heron x a b) : x < a+b ∧ a-b < x ∧ b-a < x := by
  have E : 0 < ((a+b)^2-x^2)*(x^2-(a-b)^2) := by
    unfold heron at h
    linarith only [h]
  have F : 0 < ((a+b)^2-x^2)+(x^2-(a-b)^2) := by linarith only [mul_pos ha hb]
  rcases mul_pos_iff.mp E with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · linarith

theorem turn_valid {e : Edges} (he : e.Positive) (hg : e.form.Good) :
    e.turn.Positive ∧ e.turn.form.Good := by
  obtain ⟨x,y,a,b,c,d⟩ := he
  obtain ⟨x1,ab,ba⟩ := triangle x a b hg.2.1
  obtain ⟨x2,dc,cd⟩ := triangle x d c hg.adj_good.y_pos
  have x3 : e.x < e.turn.a + e.turn.b := by simp only [turn, semi]; linarith
  have ab' : e.turn.a-e.turn.b < e.x := by simp only [turn]; linarith
  have ba' : e.turn.b-e.turn.a < e.x := by simp only [turn]; linarith
  refine ⟨⟨x,y,?_,?_,?_,?_⟩,hg.1,?_,?_⟩
  · linarith
  · linarith
  · simp only [turn, semi]; linarith
  · simp only [turn, semi]; linarith
  · change 0 < heron e.x e.turn.a e.turn.b
    have H := mul_pos (mul_pos (sub_pos.mpr x3) (show 0 < e.turn.a + e.turn.b + e.x by linarith))
      (mul_pos (sub_pos.mpr ab') (sub_pos.mpr ba'))
    unfold heron
    linarith only [H]
  · rw [turn_det]; exact hg.2.2

end Edges

theorem regge_volume (s : Simplex ℝ P 3) (t : Solid) (h : edges t = (edges s).turn) :
    t.volume = s.volume := by
  have E := (edges s).turn_det
  rw [← h, form_edges, form_edges, det_gram, det_gram] at E
  exact (pow_left_inj₀ t.volume_pos.le s.volume_pos.le two_ne_zero).mp (by linarith)

theorem regge (s : Simplex ℝ P 3) :
    ∃ t : Solid, edges t = (edges s).turn ∧ t.volume = s.volume := by
  obtain ⟨t,ht⟩ := (realizable_iff _).mpr
    (Edges.turn_valid (edges_pos s) (by rw [form_edges]; exact gram_good s))
  exact ⟨t,ht,regge_volume s t ht⟩

/-- A labelled fixed point occurs exactly when the four belt lengths coincide. -/
theorem regge_fixed (s : Simplex ℝ P 3) (t : Solid) (h : edges t = (edges s).turn) :
    (t.points ≅ s.points) ↔
      (edges s).a = (edges s).b ∧ (edges s).b = (edges s).c ∧ (edges s).c = (edges s).d := by
  rw [congruent_iff_edges, h]
  generalize edges s = e
  cases e
  simp only [Edges.turn, Edges.semi, Edges.mk.injEq, true_and]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a,b,c⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end Atlas
