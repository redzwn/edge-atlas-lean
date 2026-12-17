module

public import Atlas.Realization
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp

/-!
# Lines in the space of area matrices

Along the lines used below the determinant is strictly concave quadratic.
We need the *whole* positive interval to consist of positive definite
matrices. An intermediate value argument prevents a pivot changing sign.
-/

@[expose] public section
noncomputable section
namespace Atlas.Form

def step (d b : Form) (t : ℝ) : Form :=
  ⟨d.x+t*b.x, d.y+t*b.y, d.z+t*b.z, d.p+t*b.p, d.q+t*b.q, d.r+t*b.r⟩

def pair (d b : Form) : ℝ :=
  d.x*b.x + d.y*b.y + d.z*b.z + 2*(d.p*b.p + d.q*b.q + d.r*b.r)

theorem det_step (d b : Form) (t : ℝ) :
    (d.step b t).det = d.det + t * d.adj.pair b + t^2 * d.pair b.adj + t^3 * b.det := by
  simp only [det, step, adj, pair]
  ring

def quad (d : Form) (u v w : ℝ) : ℝ :=
  d.x*u^2 + d.y*v^2 + d.z*w^2 + 2*(d.p*v*w + d.q*u*w + d.r*u*v)

theorem Good.quad_pos {d : Form} (h : d.Good) (u v w : ℝ)
    (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) : 0 < d.quad u v w := by
  obtain ⟨a,b,c,r,q,p,ha,hb,hc,rfl⟩ := pivots d h
  have E : quad ⟨a^2, r^2+b^2, q^2+p^2+c^2, r*q+b*p, a*q, a*r⟩ u v w =
      (a*u+r*v+q*w)^2 + (b*v+p*w)^2 + (c*w)^2 := by unfold quad; ring
  rw [E]
  by_cases hw : w = 0
  · subst w
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    simp only [ne_eq, not_true_eq_false, or_false] at hne
    by_cases hv : v = 0
    · have hu := hne.resolve_right (not_not.mpr hv)
      simpa [hv] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hu)
    · have hp := sq_pos_of_ne_zero (mul_ne_zero hb.ne' hv)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hp
  · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_pos_of_ne_zero (mul_ne_zero hc.ne' hw))

private def margin (g : Form) : ℝ := min g.x (min g.y g.adj.z)

private theorem margin_pos {g : Form} (h : g.Good) : 0 < g.margin :=
  lt_min h.1 (lt_min h.y_pos h.2.1)

private theorem margin_ne {g : Form} (hd : 0 < g.det) : g.margin ≠ 0 := by
  intro h
  have hh : 0 ≤ g.margin := h.ge
  simp only [margin, le_min_iff] at hh
  obtain ⟨hx,hy,hz⟩ := hh
  have hzero : g.adj.z = 0 := by
    by_contra hn
    have H := hz.lt_of_ne (Ne.symm hn)
    have hxy : 0 < g.x * g.y := by
      change 0 < g.x*g.y - g.r^2 at H
      linarith [sq_nonneg g.r]
    exact (lt_min (pos_of_mul_pos_left hxy hy)
      (lt_min (pos_of_mul_pos_right hxy hx) H)).ne h.symm
  rcases hx.eq_or_lt with h0 | hp
  · have hr : g.r = 0 := by
      simp only [adj, ← h0, zero_mul] at hzero
      nlinarith
    simp only [det, ← h0, hr, zero_mul, mul_zero] at hd
    linarith only [hd, mul_nonneg hy (sq_nonneg g.q)]
  · have H := congrArg Form.x g.adj_adj
    change g.adj.y * g.adj.z - g.adj.p^2 = g.x * g.det at H
    rw [hzero, mul_zero] at H
    linarith only [H, mul_pos hp hd, sq_nonneg g.adj.p]

/-- Start inside the positive cone. A line with concave determinant stays
inside it for as long as that determinant stays positive. -/
theorem Good.step_of_det_pos {d b : Form} (h : d.Good) (hz : b.det = 0)
    (hc : d.pair b.adj < 0) {t : ℝ} (ht : 0 < (d.step b t).det) : (d.step b t).Good := by
  let f := fun u : ℝ ↦ (d.step b (u*t)).margin
  have h0 : 0 < f 0 := by simpa [f, step] using margin_pos h
  have h1 : 0 < f 1 := by
    by_contra! h1
    have hf : Continuous f := by unfold f margin step adj; fun_prop
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf.continuousOn ⟨h1,h0.le⟩
    have hu' : 0 < (1-u)*d.det + u*(d.step b t).det := by
      rcases hu.1.eq_or_lt with he|hp
      · simpa [← he] using h.2.2
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) h.2.2.le) (mul_pos hp ht)
    apply margin_ne (g := d.step b (u*t)) _ eq
    have J := mul_nonneg (mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
      (sq_nonneg t)) (neg_nonneg.mpr hc.le)
    rw [det_step, hz] at hu' ⊢
    linarith only [J, hu']
  simp only [f, one_mul, margin, lt_min_iff] at h1
  exact ⟨h1.1,h1.2.2,ht⟩

end Atlas.Form
