module

public import Atlas.Attainment
public import Atlas.Five
public import Atlas.Klain
public import Atlas.Hinges

/-! # Exact witnesses for the interactive figures -/
@[expose] public section
noncomputable section
namespace Atlas.Examples
open scoped Congruent

/-- Two distinct face areas, so the four-equal case would not suffice. -/
theorem paired : ∃ s : Solid, edges s = ⟨4,6,5,4,5,4⟩ ∧
    face s 0 = face s 1 ∧ face s 2 = face s 3 ∧ face s 0 ≠ face s 2 := by
  obtain ⟨s,e⟩ := (realizable_iff ⟨4,6,5,4,5,4⟩).mpr
    (by norm_num [Edges.Positive, Edges.form, Form.Good, Form.adj, Form.det])
  have h := (klain_iff s).mpr (by rw [e]; exact ⟨rfl,rfl⟩)
  refine ⟨s,e,h.1,h.2,?_⟩
  intro H
  obtain ⟨a,_,b,_⟩ := face_heron s
  rw [H] at a
  norm_num [e,heron] at a b
  linarith

/-- An integral belt becomes four half-integers. -/
theorem half_integral : ∃ s t : Solid, edges s = ⟨6,7,4,5,6,8⟩ ∧
    edges t = ⟨6,7,15/2,13/2,11/2,7/2⟩ ∧ s.volume = t.volume ∧
    hingeX s = hingeX t ∧ hingeY s = hingeY t := by
  obtain ⟨s,e⟩ := (realizable_iff ⟨6,7,4,5,6,8⟩).mpr
    (by norm_num [Edges.Positive, Edges.form, Form.Good, Form.adj, Form.det])
  obtain ⟨t,et,v,x,y⟩ := regge_with_angles s
  exact ⟨s,t,e,by rw [et,e]; norm_num [Edges.turn, Edges.semi],v.symm,x.symm,y.symm⟩

/-- Four unit face areas. Even with repeated input, the zero root is
excluded and the positive root is unambiguous. -/
theorem unit_faces (U : ℝ) :
    (0 < U ∧ Blue.heronQuartic 1 1 1 1 U = 0) ↔ U = 64/27 := by
  have E : Blue.heronQuartic 1 1 1 1 (64/27) = 0 := by norm_num [Blue.heronQuartic, Blue.poly]
  exact ⟨fun h ↦ Blue.positive_root_unique (by norm_num) h.1 (by norm_num) h.2 E,
    by rintro rfl; exact ⟨by norm_num,E⟩⟩

private def dual (p : ℝ) : Form := ⟨2,3,4,p,0,0⟩
private def scaled (e : Edges) (k : ℝ) : Edges :=
  ⟨e.x^2*k,e.y^2*k,e.a^2*k,e.b^2*k,e.c^2*k,e.d^2*k⟩
private def reconstruct (d : Form) : Edges :=
  ⟨d.x,d.y+d.z-2*d.p,d.y,d.x+d.y-2*d.r,d.x+d.z-2*d.q,d.z⟩

private theorem scale_identity (s : Solid) :
    scaled (edges s) (gram s).det = reconstruct (gram s).adj.adj := by
  rw [Form.adj_adj, ← form_edges]
  ext <;> simp only [reconstruct, Form.scale, Edges.form, scaled] <;> ring

/-- Noncongruence persists even if all vertex labels may be changed.
The exceptional squared edge on the first solid, multiplied by √22,
is 18. The six values on the second are 11, 10, 8, 19, 17, 6. -/
theorem twins : ∃ s t : Solid, Five.Fits s 0 4 t ∧ s.volume = t.volume ∧
    1296 * s.volume ^ 4 = 22 ∧
    ∀ σ : Equiv.Perm (Fin 4), ¬ (s.points ≅ (t.points ∘ σ)) := by
  obtain ⟨s,hs⟩ := realize_dual (dual 1) (by norm_num [dual, Form.Good, Form.adj, Form.det])
  obtain ⟨t,ht⟩ := realize_dual (dual (-1)) (by norm_num [dual, Form.Good, Form.adj, Form.det])
  have vs := dual_det s
  have vt := dual_det t
  norm_num [hs,ht,dual,Form.det] at vs vt
  have hv : s.volume = t.volume :=
    (pow_left_inj₀ s.volume_pos.le t.volume_pos.le (by decide : 4 ≠ 0)).mp (by linarith)
  refine ⟨s,t,?_,hv,vs.symm,?_⟩
  · intro i hi hj
    apply (signed_inj (areas_nonneg t i) (areas_nonneg s i)).mp
    rw [signed_areas, signed_areas, hs, ht]
    fin_cases i <;> norm_num [Form.code, dual] at *
  intro σ H
  have A := congrArg Edges.y (scale_identity s)
  have B := scale_identity t
  rw [hs, det_gram, hv] at A
  rw [ht, det_gram] at B
  norm_num [scaled, reconstruct, dual, Form.adj, Edges.mk.injEq, edges] at A B
  obtain ⟨bx,by',ba,bb,bc,bd⟩ := B
  rw [H.dist_eq 2 3, Function.comp_apply, Function.comp_apply] at A
  generalize σ 2 = i at A
  generalize σ 3 = j at A
  fin_cases i <;> fin_cases j <;> norm_num at A <;>
    first | linarith only [A,bx,by',ba,bb,bc,bd]
          | (rw [dist_comm] at A; linarith only [A,bx,by',ba,bb,bc,bd])

/-- The entire one-parameter family in the boundary experiment.
One distinguished root and a triple root, including the flat input. -/
theorem three_unit_faces (W U : ℝ) :
    Blue.heronQuartic W 1 1 1 U =
      (27*U-W^2*(W^2-9)^2) * (U+(W^2-1)^2)^3 := by
  simp only [Blue.heronQuartic,Blue.poly]
  ring

/-- In the same experiment a solid exists exactly to the left of W = 3. -/
theorem three_unit_range {W : ℝ} (hw : 0 < W) :
    (∃ s : Solid, face s 0 = W ∧ face s 1 = 1 ∧ face s 2 = 1 ∧ face s 3 = 1) ↔ W < 3 := by
  constructor
  · rintro ⟨s,h0,h1,h2,h3⟩
    have h := Blue.overlap s
    rw [h0,h1,h2,h3] at h
    have e : (W-1)^2 < (1+1)^2 := (max_lt_iff.mp (lt_min_iff.mp h).2).1
    nlinarith [sq_nonneg (W-3)]
  intro h
  have overlap : max ((W-1)^2) ((1-1)^2) < min ((W+1)^2) ((1+1)^2) := by
    apply max_lt <;> apply lt_min <;> nlinarith [mul_pos (sub_pos.mpr h) (add_pos hw zero_lt_one)]
  obtain ⟨s,a,b,c,d,_⟩ := Blue.realize_orthogonal hw zero_lt_one zero_lt_one zero_lt_one overlap
  exact ⟨s,a,b,c,d⟩

/-- A positive algebraic root outside the geometric range, matching
Blue's footnote 5. No tetrahedron can have these face areas. -/
theorem extraneous :
    (0 < (784:ℝ)/27 ∧ Blue.heronQuartic 4 1 1 1 (784/27) = 0) ∧
    ¬ ∃ s : Solid, face s 0 = 4 ∧ face s 1 = 1 ∧ face s 2 = 1 ∧ face s 3 = 1 := by
  refine ⟨by norm_num [Blue.heronQuartic,Blue.poly],?_⟩
  rintro ⟨s,h0,h1,h2,h3⟩
  have H := Blue.overlap s
  rw [h0,h1,h2,h3] at H
  norm_num at H

end Atlas.Examples
