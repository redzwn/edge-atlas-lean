module

public import Atlas.Maximum

/-!
# Attaining the bound

At the contact point t of the tilted quartic, solve two linear equations
for the missing entries of the dual matrix. The strict interval constraints
make this matrix positive definite, so the abstract maximum is attained.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue

private theorem good_of_y {d : Form} (hy : 0 < d.y) (hx : 0 < d.adj.x)
    (hd : 0 < d.det) : d.Good := by
  have H := congrArg Form.y d.adj_adj
  change d.adj.x*d.adj.z - d.adj.q^2 = d.y*d.det at H
  have hz : 0 < d.adj.z := by
    apply pos_of_mul_pos_right _ hx.le
    linarith only [H, sq_nonneg d.adj.q, mul_pos hy hd]
  refine ⟨?_,hz,hd⟩
  apply pos_of_mul_pos_left _ hy.le
  change 0 < d.x*d.y - d.r^2 at hz
  linarith only [hz,sq_nonneg d.r]

private theorem matrix_at_contact {W X Y Z U t : ℝ} (hy : 0 < Y) (hu : 0 < U)
    (hl : (Y-Z)^2 < t) (hr : t < (Y+Z)^2)
    (he : (sectionPoly (W^2) (X^2) (Y^2) (Z^2) U).eval t = 0)
    (hs : (sectionPoly (W^2) (X^2) (Y^2) (Z^2) U).slope t = 0) :
    ∃ d : Form, d.Good ∧ d.total = 4*W^2 ∧ d.x = 4*X^2 ∧ d.y = 4*Y^2 ∧
        d.z = 4*Z^2 ∧ EqualCross d.adj := by
  have ht := (sq_nonneg _).trans_lt hl
  let p := 2*(t-Y^2-Z^2)
  let m := (W^2-X^2-t)/(2*t)
  let d : Form := ⟨4*X^2, 4*Y^2, 4*Z^2, p, (p+4*Z^2)*m, (p+4*Y^2)*m⟩
  have dt : diag d = t := by simp only [diag,d,p]; ring
  have dw : d.total = 4*W^2 := by
    simp only [Form.total,d,m,p]
    field_simp
    ring
  have eq : d.adj.r = d.adj.q := by simp only [d,Form.adj]; ring
  have hform : fromDual d = sectionPoly (W^2) (X^2) (Y^2) (Z^2) (d.det/16) := by
    rw [fromDual, dw]
    congr 1 <;> (try simp only [d]) <;> ring
  have h := square_residual d
  rw [hform,eq,dt,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div] at h
  have hd : d.det = 16*U := by
    simp only [sectionPoly, Monic.eval] at he h
    apply mul_right_cancel₀ ht.ne'
    linear_combination 4 * (he-h)
  have dx : 0 < d.adj.x := by
    simp only [d,Form.adj,p]
    linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)]
  have hg := good_of_y (d := d) (show 0 < 4*Y^2 by positivity) dx
    (by rw [hd]; positivity)
  refine ⟨d,hg,dw,rfl,rfl,rfl,cross_of_contact _ (dt.symm ▸ ht) ?_ ?_⟩
  · rw [hform,dt]; exact h
  · rw [hform,dt,hd,show 16*U/16 = U by ring]; exact hs

/-- Existence with prescribed areas, without assuming a starting simplex. -/
theorem realize_orthogonal {W X Y Z : ℝ} (hw : 0 < W) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (h : max ((W-X)^2) ((Y-Z)^2) < min ((W+X)^2) ((Y+Z)^2)) :
    ∃ s : Solid, face s 0 = W ∧ face s 1 = X ∧ face s 2 = Y ∧ face s 3 = Z ∧
      OrthogonalPairs s := by
  obtain ⟨k,t,hk,hl,hr,he,hs⟩ := peak (sq_nonneg _) (sq_nonneg _) h
  have E := section_tilt W X Y Z (k/4)
  rw [show 4*(k/4) = k by ring] at E
  obtain ⟨d,hg,dw,dx,dy,dz,hc⟩ := matrix_at_contact (W := W) (X := X) hy
    (show 0 < k/4 by positivity) (max_lt_iff.mp hl).2 (lt_min_iff.mp hr).2
    (by rw [E]; exact he) (by rw [E]; exact hs)
  obtain ⟨s,e⟩ := realize_dual d hg
  obtain ⟨a,b,c,f⟩ := face_dual s
  rw [e] at a b c f
  refine ⟨s,?_,?_,?_,?_,(orthogonal_iff s).mpr (by rw [e]; exact hc)⟩
  · exact (pow_left_inj₀ (face_pos s 0).le hw.le two_ne_zero).mp (by linarith only [a,dw])
  · exact (pow_left_inj₀ (face_pos s 1).le hx.le two_ne_zero).mp (by linarith only [b,dx])
  · exact (pow_left_inj₀ (face_pos s 2).le hy.le two_ne_zero).mp (by linarith only [c,dy])
  · exact (pow_left_inj₀ (face_pos s 3).le hz.le two_ne_zero).mp (by linarith only [f,dz])

/-- The largest possible volume for prescribed face areas is attained
and its fourth power times 81 is the sole positive root. -/
theorem maximum_volume (s : Solid) :
    ∃ p : Solid, (∀ i, face p i = face s i) ∧ OrthogonalPairs p ∧
      (∀ U, (0 < U ∧ heronQuartic (face s 0) (face s 1) (face s 2) (face s 3) U = 0) ↔
        U = 81*p.volume^4) ∧
      ∀ t : Solid, (∀ i, face t i = face s i) →
        t.volume ≤ p.volume ∧ (t.volume = p.volume ↔ OrthogonalPairs t) := by
  obtain ⟨p,h0,h1,h2,h3,hp⟩ := realize_orthogonal (face_pos s 0) (face_pos s 1)
    (face_pos s 2) (face_pos s 3) (overlap s)
  have E (U : ℝ) := volume_iff p hp U
  simp only [h0,h1,h2,h3] at E
  refine ⟨p,?_,hp,E,?_⟩
  · intro i
    fin_cases i <;> assumption
  intro t ht
  have H := (E _).mpr rfl
  rw [← ht 0, ← ht 1, ← ht 2, ← ht 3] at H
  obtain ⟨le,eq⟩ := sharp_bound t H.1 H.2
  constructor
  · by_contra! h
    linarith only [le, pow_lt_pow_left₀ h p.volume_pos.le (by decide : 4 ≠ 0)]
  · rw [← eq, mul_right_inj' (by norm_num : (81:ℝ) ≠ 0),
      pow_left_inj₀ t.volume_pos.le p.volume_pos.le (by decide : 4 ≠ 0)]

end Atlas.Blue
