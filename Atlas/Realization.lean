module

public import Atlas.Volume
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Constructing genuine tetrahedra from admissible data

A triangular square root of the Gram matrix builds four points, then we
check affine independence directly. The same three pivots drive the website.
-/

@[expose] public section
noncomputable section
namespace Atlas
open Affine
open scoped RealInnerProductSpace
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Solid := Simplex ℝ Space 3

/-- A triangular basis with positive diagonal entries. -/
theorem pivots (g : Form) (h : g.Good) :
    ∃ a b c r q p : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      g = ⟨a^2, r^2+b^2, q^2+p^2+c^2, r*q+b*p, a*q, a*r⟩ := by
  let a := Real.sqrt g.x
  have ha : 0 < a := Real.sqrt_pos.mpr h.1
  have ax : a^2 = g.x := Real.sq_sqrt h.1.le
  let r := g.r/a
  have ar : a*r = g.r := mul_div_cancel₀ _ ha.ne'
  let q := g.q/a
  have aq : a*q = g.q := mul_div_cancel₀ _ ha.ne'
  have hy : 0 < g.y-r^2 := by
    apply pos_of_mul_pos_right _ (sq_nonneg a)
    have H := h.2.1
    change 0 < g.x*g.y - g.r^2 at H
    rw [← ax, ← ar] at H
    linarith only [H]
  let b := Real.sqrt (g.y-r^2)
  have hb : 0 < b := Real.sqrt_pos.mpr hy
  have by' : r^2+b^2 = g.y := by rw [Real.sq_sqrt hy.le]; ring
  let p := (g.p-r*q)/b
  have bp : r*q+b*p = g.p := by rw [show b*p = g.p-r*q from mul_div_cancel₀ _ hb.ne']; ring
  have hz : 0 < g.z - (q^2+p^2) := by
    have H := h.2.2
    unfold Form.det at H
    rw [← ax, ← ar, ← by', ← aq, ← bp] at H
    apply pos_of_mul_pos_right _ (mul_nonneg (sq_nonneg a) (sq_nonneg b))
    linarith only [H]
  refine ⟨a,b,Real.sqrt (g.z-(q^2+p^2)),r,q,p,ha,hb,Real.sqrt_pos.mpr hz, ?_⟩
  rw [ax, by', Real.sq_sqrt hz.le, add_sub_cancel, bp, aq, ar]

def corners (a b c r q p : ℝ) : Fin 4 → Space :=
  ![0, !₂[a,0,0], !₂[r,b,0], !₂[q,p,c]]

theorem corners_independent {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (r q p : ℝ) : AffineIndependent ℝ (corners a b c r q p) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at h
  have h0 := congrArg (fun v : Space ↦ v 0) h
  have h1 := congrArg (fun v : Space ↦ v 1) h
  have h2 := congrArg (fun v : Space ↦ v 2) h
  simp [Fin.sum_univ_four, corners, hc.ne'] at h2
  simp [Fin.sum_univ_four, corners, h2, hb.ne'] at h1
  simp [Fin.sum_univ_four, corners, h2, h1, ha.ne'] at h0
  fin_cases i <;> simp_all [Fin.sum_univ_four]

theorem realize_gram (g : Form) (h : g.Good) : ∃ t : Solid, gram t = g := by
  obtain ⟨a,b,c,r,q,p,ha,hb,hc,rfl⟩ := pivots g h
  refine ⟨⟨_, corners_independent ha hb hc r q p⟩, ?_⟩
  simp only [gram, vectors, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  ext <;> simp [corners, Fin.sum_univ_three] <;> ring

/-- A test for six *lengths*, including the reverse implication. -/
theorem realizable_iff (e : Edges) :
    (∃ t : Solid, edges t = e) ↔ e.Positive ∧ e.form.Good := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨edges_pos t, by rw [form_edges]; exact gram_good t⟩
  · rintro ⟨hp,hg⟩
    obtain ⟨t,ht⟩ := realize_gram e.form hg
    exact ⟨t, Edges.eq_of_form_eq (edges_pos t) hp ((form_edges t).trans ht)⟩

theorem realize_dual (d : Form) (h : d.Good) : ∃ t : Solid, (gram t).adj = d := by
  obtain ⟨t,ht⟩ := realize_gram d.recover h.recover
  exact ⟨t, by rw [ht, Form.adj_recover h.2.2]⟩

end Atlas
