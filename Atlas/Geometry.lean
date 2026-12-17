module

public import Atlas.Form
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Geometry.Euclidean.Congruence
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# From a Mathlib simplex to its Gram matrix

Edges x = 01 and y = 23 are opposite. The belt goes 02, 21, 13, 30.
All statements about points use the original ambient metric. The reference
vertex 0 only appears in the coordinate calculation.
-/

@[expose] public section
noncomputable section
namespace Atlas
open Affine
open scoped RealInnerProductSpace Congruent

@[ext] structure Edges where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Recover scalar products from the six lengths using polarization. -/
def Edges.form (e : Edges) : Form :=
  ⟨e.x^2, e.a^2, e.d^2, (e.a^2 + e.d^2 - e.y^2)/2,
    (e.x^2 + e.d^2 - e.c^2)/2, (e.x^2 + e.a^2 - e.b^2)/2⟩

def Edges.Positive (e : Edges) : Prop :=
  0 < e.x ∧ 0 < e.y ∧ 0 < e.a ∧ 0 < e.b ∧ 0 < e.c ∧ 0 < e.d

theorem Edges.eq_of_form_eq {e f : Edges} (he : e.Positive) (hf : f.Positive)
    (h : e.form = f.form) : e = f := by
  obtain ⟨x,y,a,b,c,d⟩ := he
  obtain ⟨x',y',a',b',c',d'⟩ := hf
  simp only [form, Form.mk.injEq] at h
  obtain ⟨hx,ha,hd,hy,hc,hb⟩ := h
  ext <;> apply (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp <;> linarith

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]
variable {W Q : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MetricSpace Q]
  [NormedAddTorsor W Q]

def edges (s : Simplex ℝ P 3) : Edges :=
  ⟨dist (s.points 0) (s.points 1), dist (s.points 2) (s.points 3),
   dist (s.points 0) (s.points 2), dist (s.points 1) (s.points 2),
   dist (s.points 1) (s.points 3), dist (s.points 0) (s.points 3)⟩

theorem edges_pos (s : Simplex ℝ P 3) : (edges s).Positive := by
  unfold Edges.Positive edges
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact dist_pos.mpr (s.independent.injective.ne (by decide))

theorem congruent_iff_edges (s : Simplex ℝ P 3) (t : Simplex ℝ Q 3) :
    s.points ≅ t.points ↔ edges s = edges t := by
  constructor
  · intro h
    ext <;> exact h.dist_eq _ _
  · intro h
    simp only [edges, Edges.mk.injEq] at h
    obtain ⟨hx,hy,ha,hb,hc,hd⟩ := h
    rw [congruent_iff_dist_eq]
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact hx | exact hy | exact ha | exact hb | exact hc | exact hd
            | (rw [dist_self, dist_self]) | (rwa [dist_comm, dist_comm (t.points _)])

def vectors (a b c : V) : Form :=
  ⟨‖a‖^2, ‖b‖^2, ‖c‖^2, ⟪b,c⟫, ⟪a,c⟫, ⟪a,b⟫⟩

def gram (s : Simplex ℝ P 3) : Form :=
  vectors (s.points 1 -ᵥ s.points 0) (s.points 2 -ᵥ s.points 0) (s.points 3 -ᵥ s.points 0)

theorem polar (o a b : P) :
    (dist o a ^ 2 + dist o b ^ 2 - dist a b ^ 2) / 2 = ⟪a -ᵥ o, b -ᵥ o⟫ := by
  rw [dist_comm o a, dist_comm o b, dist_eq_norm_vsub V a o, dist_eq_norm_vsub V b o,
    dist_eq_norm_vsub V a b, ← vsub_sub_vsub_cancel_right a b o, norm_sub_sq_real]
  ring

theorem form_edges (s : Simplex ℝ P 3) : (edges s).form = gram s := by
  simp only [Edges.form, edges, gram, vectors]
  rw [polar, polar, polar]
  rw [dist_comm (s.points 0) (s.points 1), dist_comm (s.points 0) (s.points 2),
    dist_comm (s.points 0) (s.points 3), dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    dist_eq_norm_vsub V]

theorem congruent_of_gram_eq {s : Simplex ℝ P 3} {t : Simplex ℝ Q 3}
    (h : gram s = gram t) : s.points ≅ t.points :=
  (congruent_iff_edges s t).mpr <| Edges.eq_of_form_eq (edges_pos s) (edges_pos t)
    (by rwa [form_edges, form_edges])

/-- Four times the square of a triangle's area, from three lengths. -/
def heron (a b c : ℝ) : ℝ := a^2 * b^2 - ((a^2 + b^2 - c^2)/2)^2

theorem area_triangle (t : Triangle ℝ P) :
    4 * t.volume ^ 2 = heron (dist (t.points 0) (t.points 1))
      (dist (t.points 0) (t.points 2)) (dist (t.points 1) (t.points 2)) := by
  have H := t.volume_sq_eq_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  unfold heron
  linear_combination 4 * H

def face (s : Simplex ℝ P 3) (i : Fin 4) : ℝ := (s.faceOpposite i).volume

theorem face_pos (s : Simplex ℝ P 3) (i : Fin 4) : 0 < face s i :=
  (s.faceOpposite i).volume_pos

theorem face_heron (s : Simplex ℝ P 3) :
    let e := edges s
    4 * face s 0 ^ 2 = heron e.b e.c e.y ∧
    4 * face s 1 ^ 2 = heron e.a e.d e.y ∧
    4 * face s 2 ^ 2 = heron e.x e.d e.c ∧
    4 * face s 3 ^ 2 = heron e.x e.a e.b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [face, area_triangle, Simplex.faceOpposite_point_eq_point_succAbove,
      Fin.succAbove, edges]
    rfl

/-- The area normal opposite 0 is minus the sum of the other three. -/
def Form.total (g : Form) := g.x + g.y + g.z + 2 * (g.p + g.q + g.r)

theorem face_dual (s : Simplex ℝ P 3) :
    let d := (gram s).adj
    4 * face s 0 ^ 2 = d.total ∧ 4 * face s 1 ^ 2 = d.x ∧
    4 * face s 2 ^ 2 = d.y ∧ 4 * face s 3 ^ 2 = d.z := by
  obtain ⟨h0,h1,h2,h3⟩ := face_heron s
  rw [← form_edges]
  simp only [h0, h1, h2, h3, heron, Edges.form, Form.adj, Form.total]
  exact ⟨by ring, trivial, trivial, trivial⟩

end Atlas
