module

public import Atlas.Pencil
public import Atlas.Reconstruction

/-!
# Five of seven measurements

Move one signed reading by t and the other by -t. Every possible change
has this form. In all 21 cases the change of matrix B has rank two:
adj B = -wwᵀ/4, with a different small integer vector w in each case.
-/

@[expose] public section
noncomputable section
namespace Atlas.Five
open Affine
open scoped Congruent

def impulse (i : Fin 7) : Readings := fun k ↦ if k = i then 1 else 0
def direction (i j : Fin 7) : Form := decode (impulse i - impulse j)

theorem direction_code (i j : Fin 7) :
    (direction i j).code = impulse i - impulse j := by
  apply code_decode
  simp [Pi.sub_apply, Finset.sum_sub_distrib, impulse]

theorem step_code (d : Form) (i j k : Fin 7) (t : ℝ) :
    (d.step (direction i j) t).code k = d.code k + t * (impulse i k - impulse j k) := by
  rw [← Pi.sub_apply, ← direction_code]
  generalize direction i j = b
  fin_cases k <;> simp [Form.code, Form.step, Form.total] <;> ring

private def negOuter (u v w : ℝ) : Form :=
  ⟨-u^2/4, -v^2/4, -w^2/4, -v*w/4, -u*w/4, -u*v/4⟩

-- There are three kinds of omitted pair: two faces, two cuts, or one of each.
-- The witnesses below are listed in lexicographic order (i,j), i < j.
set_option maxHeartbeats 1600000 in
private theorem certificate (i j : Fin 7) (h : i < j) :
    (direction i j).det = 0 ∧ ∃ u v w : ℝ,
      (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ (direction i j).adj = negOuter u v w := by
  fin_cases i <;> fin_cases j <;> try exact absurd h (by decide)
  · refine ⟨?_,0,-1,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,-1,0,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,-1,1,0,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,0,0,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,0,1,0,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,0,0,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,1,2,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,2,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,1,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,0,0,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,0,1,0,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,2,1,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,0,0,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,1,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,0,0,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,0,1,0,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,0,0,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,1,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,1,0,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,1,0,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]
  · refine ⟨?_,0,1,1,?_,?_⟩
    all_goals norm_num [direction, decode, impulse, Form.det, Form.adj, negOuter]

theorem curvature {d : Form} (hd : d.Good) {i j : Fin 7} (h : i < j) :
    (direction i j).det = 0 ∧ d.pair (direction i j).adj < 0 := by
  obtain ⟨hz,u,v,w,hn,hw⟩ := certificate i j h
  refine ⟨hz, ?_⟩
  rw [hw]
  have E : d.pair (negOuter u v w) = -d.quad u v w / 4 := by
    simp only [Form.pair, Form.quad, negOuter]
    ring
  rw [E]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (hd.quad_pos _ _ _ hn)) (by norm_num)

/-- Five *ordinary* areas agree. -/
def Fits (s : Solid) (i j : Fin 7) (t : Solid) : Prop :=
  ∀ k, k ≠ i → k ≠ j → areas t k = areas s k

def pos (s : Solid) (i : Fin 7) (t : Solid) : ℝ :=
  signed (areas t) i - signed (areas s) i

theorem on_line {s t : Solid} {i j : Fin 7} (h : i < j) (ht : Fits s i j t) :
    (gram t).adj = (gram s).adj.step (direction i j) (pos s i t) := by
  suffices H : (gram t).adj.code = ((gram s).adj.step (direction i j) (pos s i t)).code by
    simpa only [decode_code] using congrArg decode H
  apply last_reading (sum_code _) (sum_code _) j
  intro k hk
  rw [step_code, ← signed_areas, ← signed_areas]
  by_cases e : k = i
  · subst k
    simp [impulse, h.ne, pos]
  · have H := (signed_inj (areas_nonneg t k) (areas_nonneg s k)).mpr (ht k e hk)
    simp [impulse, e, hk, H]

theorem realize_pos {s : Solid} {i j : Fin 7} (h : i < j) (r : ℝ)
    (hr : 0 < ((gram s).adj.step (direction i j) r).det) :
    ∃ t : Solid, Fits s i j t ∧ pos s i t = r := by
  have hd := (gram_good s).adj_good
  obtain ⟨hz,hc⟩ := curvature hd h
  obtain ⟨t,ht⟩ := realize_dual _ (hd.step_of_det_pos hz hc hr)
  refine ⟨t, ?_, ?_⟩
  · intro k e f
    apply (signed_inj (areas_nonneg t k) (areas_nonneg s k)).mp
    rw [signed_areas, signed_areas, ht, step_code]
    simp [impulse, e, f]
  · rw [pos, signed_areas, signed_areas, ht, step_code]
    simp [impulse, h.ne]

theorem same_pos_iff {s t u : Solid} {i j : Fin 7} (h : i < j) (ht : Fits s i j t)
    (hu : Fits s i j u) : pos s i t = pos s i u ↔ (t.points ≅ u.points) := by
  constructor
  · intro eq
    apply congruent_of_signed_eq
    rw [signed_areas, signed_areas, on_line h ht, on_line h hu, eq]
  · intro H
    have e := (congruent_iff_edges t u).mp H
    rw [pos, pos, signed_areas t, signed_areas u, ← form_edges t, ← form_edges u, e]

end Atlas.Five
