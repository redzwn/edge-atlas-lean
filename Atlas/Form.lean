module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation

/-!
# The two Gram matrices

Write a symmetric matrix by rows as (x,r,q), (r,y,p), (q,p,z).
For three edge vectors from one vertex, its adjugate records the inner
products of *double* area normals. We only need the six real entries.
-/

@[expose] public section
noncomputable section
namespace Atlas

@[ext] structure Form where
  x : ℝ
  y : ℝ
  z : ℝ
  p : ℝ
  q : ℝ
  r : ℝ

namespace Form

def det (g : Form) : ℝ :=
  g.x * g.y * g.z + 2 * g.p * g.q * g.r -
    g.x * g.p ^ 2 - g.y * g.q ^ 2 - g.z * g.r ^ 2

def adj (g : Form) : Form :=
  ⟨g.y*g.z - g.p^2, g.x*g.z - g.q^2, g.x*g.y - g.r^2,
   g.q*g.r - g.x*g.p, g.p*g.r - g.y*g.q, g.p*g.q - g.z*g.r⟩

def scale (g : Form) (c : ℝ) : Form :=
  ⟨g.x*c, g.y*c, g.z*c, g.p*c, g.q*c, g.r*c⟩

theorem det_adj (g : Form) : g.adj.det = g.det ^ 2 := by
  simp only [det, adj]
  ring

theorem adj_adj (g : Form) : g.adj.adj = g.scale g.det := by
  ext <;> simp only [adj, det, scale] <;> ring

theorem adj_scale (g : Form) (c : ℝ) : (g.scale c).adj = g.adj.scale (c^2) := by
  ext <;> simp only [scale, adj] <;> ring

theorem det_scale (g : Form) (c : ℝ) : (g.scale c).det = g.det * c^3 := by
  simp only [det, scale]
  ring

theorem scale_scale (g : Form) (a b : ℝ) : (g.scale a).scale b = g.scale (a*b) := by
  simp [scale, mul_assoc]

theorem scale_one (g : Form) : g.scale 1 = g := by simp [scale]

/-- Recover the Gram matrix from its adjugate. The positive square root
selects the branch for genuine tetrahedra. -/
def recover (d : Form) : Form := d.adj.scale (Real.sqrt d.det)⁻¹

theorem recover_adj {g : Form} (h : 0 < g.det) : g.adj.recover = g := by
  rw [recover, det_adj, Real.sqrt_sq h.le, adj_adj, scale_scale, mul_inv_cancel₀ h.ne', scale_one]

theorem adj_recover {d : Form} (h : 0 < d.det) : d.recover.adj = d := by
  rw [recover, adj_scale, adj_adj, scale_scale, inv_pow, Real.sq_sqrt h.le,
    mul_inv_cancel₀ h.ne', scale_one]

/-- Sylvester's criterion in this order of the coordinates. -/
def Good (g : Form) : Prop := 0 < g.x ∧ 0 < g.adj.z ∧ 0 < g.det

theorem Good.y_pos {g : Form} (h : g.Good) : 0 < g.y :=
  pos_of_mul_pos_right (show 0 < g.x * g.y by
    have H := h.2.1
    simp only [adj] at H
    linarith [sq_nonneg g.r]) h.1.le

theorem Good.adj_x_pos {g : Form} (h : g.Good) : 0 < g.adj.x := by
  apply pos_of_mul_pos_left (b := g.adj.z) _ h.2.1.le
  have H := congrArg Form.y g.adj_adj
  change g.adj.x * g.adj.z - g.adj.q ^ 2 = g.y * g.det at H
  linarith only [H, mul_pos h.y_pos h.2.2, sq_nonneg g.adj.q]

theorem Good.z_pos {g : Form} (h : g.Good) : 0 < g.z :=
  pos_of_mul_pos_right (show 0 < g.y * g.z by
    have H := h.adj_x_pos
    simp only [adj] at H
    linarith [sq_nonneg g.p]) h.y_pos.le

theorem Good.adj_good {g : Form} (h : g.Good) : g.adj.Good := by
  refine ⟨h.adj_x_pos, ?_, ?_⟩
  · rw [adj_adj]
    exact mul_pos h.z_pos h.2.2
  · rw [det_adj]
    exact pow_pos h.2.2 _

theorem Good.scale {g : Form} (h : g.Good) {c : ℝ} (hc : 0 < c) : (g.scale c).Good := by
  refine ⟨mul_pos h.1 hc, ?_, ?_⟩
  · rw [adj_scale]
    exact mul_pos h.2.1 (pow_pos hc _)
  · rw [det_scale]
    exact mul_pos h.2.2 (pow_pos hc _)

theorem Good.recover {g : Form} (h : g.Good) : g.recover.Good :=
  h.adj_good.scale (inv_pos.mpr (Real.sqrt_pos.mpr h.2.2))

end Form
end Atlas
