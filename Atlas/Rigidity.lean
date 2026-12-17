module

public import Atlas.Attainment

/-!
# Uniqueness of the maximizing shape

A negative value rules out two distinct double roots of a monic quartic.
Thus the contact parameter, and then the whole dual Gram matrix, is forced
by the four areas for any orthocentric tetrahedron. This also applies
when some or all of the face areas agree.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue
open Affine
open scoped Congruent

private theorem contact_unique {f : Monic} {x y w : ℝ} (hn : f.eval w < 0)
    (hx : f.eval x = 0 ∧ f.slope x = 0) (hy : f.eval y = 0 ∧ f.slope y = 0) : x = y := by
  by_contra h
  let g := f.shift x
  let a := y-x
  have ha : a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have gd : g.d = 0 := hx.2
  have ge : g.e = 0 := hx.1
  have h1 : g.eval a = 0 := by simp [g,a,Monic.shift_eval,hy.1]
  have h2 : g.slope a = 0 := by simp [g,a,Monic.shift_slope,hy.2]
  simp only [Monic.eval,Monic.slope,gd,ge] at h1 h2
  have q : a^2+g.b*a+g.c = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination h1
  have q' : 4*a^2+3*g.b*a+2*g.c = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination h2
  have gb : g.b = -2*a := by
    apply mul_left_cancel₀ ha
    linarith only [q,q']
  have gc : g.c = a^2 := by rw [gb] at q; linarith only [q]
  have sq : g.eval (w-x) = (w-x)^2*(w-x-a)^2 := by
    rw [Monic.eval,gb,gc,gd,ge]
    ring
  simp only [g,Monic.shift_eval,add_sub_cancel] at sq
  rw [sq] at hn
  exact (not_lt.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hn

private theorem dual_unique {d e : Form} (ht : d.total = e.total)
    (hx : d.x = e.x) (hy : d.y = e.y) (hz : d.z = e.z)
    (hp : 0 < diag d) (he : diag d = diag e)
    (hd : EqualCross d.adj) (hf : EqualCross e.adj) : d = e := by
  have p : d.p = e.p := by unfold diag at he; linarith only [hy,hz,he]
  have s : d.q + d.r = e.q + e.r := by
    unfold Form.total at ht
    linarith only [hx,hy,hz,p,ht]
  have pair (m : Form) (h : EqualCross m.adj) :
      4 * diag m * m.q = (m.p + m.z) * (m.q + m.r) := by
    have H := h.2
    simp only [Form.adj] at H
    unfold diag
    linear_combination -H
  have q : d.q = e.q := by
    apply mul_left_cancel₀ (by positivity : 4*diag d ≠ 0)
    rw [pair d hd,he,p,hz,s,pair e hf]
  exact Form.ext hx hy hz p q (by linarith only [s,q])

/-- Orthocentric tetrahedra with the same four labelled face areas are
congruent, even if they are given in different ambient inner product spaces. -/
theorem orthogonal_rigidity {V P W Q : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MetricSpace Q] [NormedAddTorsor W Q]
    (s : Simplex ℝ P 3) (t : Simplex ℝ Q 3) (hs : OrthogonalPairs s)
    (ht : OrthogonalPairs t) (h : ∀ i, face s i = face t i) : s.points ≅ t.points := by
  have hvol : 81*s.volume^4 = 81*t.volume^4 := by
    apply (volume_iff t ht _).mp
    rw [← h 0,← h 1,← h 2,← h 3]
    exact (volume_iff s hs _).mpr rfl
  have eq : fromDual (gram s).adj = fromDual (gram t).adj := by
    rw [fromDual_eq,fromDual_eq,h 0,h 1,h 2,h 3,hvol]
  have hn : (fromDual (gram t).adj).eval ((face t 0 + face t 1)^2) < 0 := by
    rw [fromDual_eq,section_eval,sub_self,mul_zero,zero_mul,zero_sub]
    have hpos := add_pos (face_pos t 0) (face_pos t 1)
    exact neg_neg_of_pos (by positivity)
  have f := (orthogonal_iff s).mp hs
  have g := (orthogonal_iff t).mp ht
  have e := vanishes _ f
  rw [eq] at e
  have a := contact_unique hn e (vanishes _ g)
  have pos := (sq_nonneg _).trans_lt (diag_between s).1
  obtain ⟨dw,dx,dy,dz⟩ := face_dual s
  obtain ⟨ew,ex,ey,ez⟩ := face_dual t
  apply congruent_of_gram_eq
  rw [← Form.recover_adj (gram_good s).2.2,← Form.recover_adj (gram_good t).2.2]
  exact congrArg Form.recover (dual_unique (by rw [← dw,← ew,h]) (by rw [← dx,← ex,h])
    (by rw [← dy,← ey,h]) (by rw [← dz,← ez,h]) pos a f g)

/-- Existence and uniqueness of the global maximum up to labelled congruence. -/
theorem unique_maximum (s : Solid) :
    ∃ p : Solid, (∀ i, face p i = face s i) ∧ OrthogonalPairs p ∧
      ∀ t : Solid, (∀ i, face t i = face s i) →
        t.volume ≤ p.volume ∧ (t.volume = p.volume → t.points ≅ p.points) := by
  obtain ⟨p,hp,ho,_,hm⟩ := maximum_volume s
  refine ⟨p,hp,ho,fun t ht ↦ ⟨(hm t ht).1,fun e ↦ ?_⟩⟩
  exact orthogonal_rigidity t p ((hm t ht).2.mp e) ho fun i ↦ (ht i).trans (hp i).symm

end Atlas.Blue
