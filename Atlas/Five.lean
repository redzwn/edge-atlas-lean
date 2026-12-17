module

public import Atlas.Directions

/-!
# Five areas and the volume

For any realizable five readings, there is a largest volume. At the
maximum there is one labelled congruence class. At *each* smaller
positive volume there are exactly two. This includes all 21 choices of
which two areas are missing. Congruence permits a reflection.
-/

@[expose] public section
noncomputable section
namespace Atlas.Five
open scoped Congruent

def bend (s : Solid) (i j : Fin 7) := -(gram s).adj.pair (direction i j).adj

def center (s : Solid) (i j : Fin 7) :=
  (gram s).adj.adj.pair (direction i j) / (2 * bend s i j)

theorem bend_pos (s : Solid) {i j : Fin 7} (h : i < j) : 0 < bend s i j :=
  neg_pos.mpr (curvature (gram_good s).adj_good h).2

/-- Complete the square in the determinant. -/
theorem parabola (s : Solid) {i j : Fin 7} (h : i < j) (r : ℝ) :
    ((gram s).adj.step (direction i j) r).det =
      (gram s).adj.det + bend s i j * center s i j ^ 2 -
        bend s i j * (r - center s i j)^2 := by
  obtain ⟨hz,hc⟩ := curvature (gram_good s).adj_good h
  have E : 2 * bend s i j * center s i j = (gram s).adj.adj.pair (direction i j) :=
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (bend_pos s h).ne')
  rw [Form.det_step, hz, ← E]
  unfold bend
  ring

theorem profile {s t : Solid} {i j : Fin 7} (h : i < j) (ht : Fits s i j t) :
    1296 * t.volume ^ 4 = (gram s).adj.det + bend s i j * center s i j ^ 2 -
      bend s i j * (pos s i t - center s i j)^2 := by
  rw [← dual_det, on_line h ht, parabola s h]

private theorem at_level {s : Solid} {i j : Fin 7} (h : i < j) {v : ℝ} (hv : 0 < v)
    (r : ℝ) (hr : (gram s).adj.det + bend s i j * center s i j ^ 2 -
      bend s i j * (r - center s i j)^2 = 1296 * v^4) :
    ∃ t : Solid, Fits s i j t ∧ t.volume = v ∧ pos s i t = r := by
  obtain ⟨t,ht,eq⟩ := realize_pos (s := s) h r (by rw [parabola s h, hr]; positivity)
  have H := profile h ht
  rw [eq, hr] at H
  exact ⟨t, ht, (pow_left_inj₀ t.volume_pos.le hv.le (by decide : 4 ≠ 0)).mp
    (by linarith only [H]), eq⟩

/-- Two distinct labelled classes, jointly exhaustive. -/
def ExactlyTwo (s : Solid) (i j : Fin 7) (v : ℝ) : Prop :=
  ∃ t u : Solid, Fits s i j t ∧ Fits s i j u ∧ t.volume = v ∧ u.volume = v ∧
    ¬ (t.points ≅ u.points) ∧ ∀ w : Solid, Fits s i j w → w.volume = v →
      (w.points ≅ t.points) ∨ (w.points ≅ u.points)

private theorem two_below {s : Solid} {i j : Fin 7} (h : i < j) {v : ℝ} (hv : 0 < v)
    (hlt : 1296 * v^4 < (gram s).adj.det + bend s i j * center s i j ^ 2) :
    ExactlyTwo s i j v := by
  let k := bend s i j
  let c := center s i j
  let m := (gram s).adj.det + k*c^2
  have hk : 0 < k := bend_pos s h
  have hd : 0 < (m - 1296*v^4)/k := div_pos (sub_pos.mpr hlt) hk
  let a := Real.sqrt ((m - 1296*v^4)/k)
  have ha : 0 < a := Real.sqrt_pos.mpr hd
  have E : k*a^2 = m - 1296*v^4 := by
    rw [show a^2 = _ from Real.sq_sqrt hd.le, mul_div_cancel₀ _ hk.ne']
  obtain ⟨t,ht,Et,pt⟩ := at_level (s := s) h hv (c+a) (by
    change m - k*((c+a)-c)^2 = _
    rw [add_sub_cancel_left, E, sub_sub_cancel])
  obtain ⟨u,hu,Eu,pu⟩ := at_level (s := s) h hv (c-a) (by
    change m - k*((c-a)-c)^2 = _
    rw [sub_right_comm, sub_self, zero_sub, neg_sq, E, sub_sub_cancel])
  refine ⟨t,u,ht,hu,Et,Eu,?_,?_⟩
  · rw [← same_pos_iff h ht hu, pt, pu]
    linarith only [ha]
  intro w hw ew
  rw [← same_pos_iff h hw ht, ← same_pos_iff h hw hu, pt, pu]
  have H := profile h hw
  rw [ew] at H
  change 1296*v^4 = m - k*(pos s i w - c)^2 at H
  have e : (pos s i w - c)^2 = a^2 := by
    apply mul_left_cancel₀ hk.ne'
    linarith only [H,E]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
  · left; linarith only [e]
  · right; linarith only [e]

/-- **Five areas plus volume.** Any two distinct indices may be omitted
(write the smaller one first). The maximizer is itself an actual tetrahedron.
Every lower positive volume occurs exactly twice up to labelled congruence. -/
theorem five_areas (s : Solid) (i j : Fin 7) (h : i < j) :
    ∃ peak : Solid, Fits s i j peak ∧
      (∀ t : Solid, Fits s i j t → t.volume ≤ peak.volume) ∧
      (∀ t : Solid, Fits s i j t → t.volume = peak.volume → (t.points ≅ peak.points)) ∧
      ∀ v : ℝ, 0 < v → v < peak.volume → ExactlyTwo s i j v := by
  have hk := bend_pos s h
  obtain ⟨p,hp,ep⟩ := realize_pos (s := s) h (center s i j) (by
    rw [parabola s h, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact add_pos_of_pos_of_nonneg (gram_good s).adj_good.2.2 (mul_nonneg hk.le (sq_nonneg _)))
  have P := profile h hp
  rw [ep, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at P
  refine ⟨p,hp,?_,?_,?_⟩
  · intro t ht
    by_contra! H
    have H' := pow_lt_pow_left₀ H p.volume_pos.le (by decide : 4 ≠ 0)
    linarith only [P, profile h ht, H', mul_nonneg hk.le (sq_nonneg (pos s i t - center s i j))]
  · intro t ht e
    rw [← same_pos_iff h ht hp, ep]
    have H := profile h ht
    rw [e, P] at H
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (sub_eq_self.mp H.symm)).resolve_left hk.ne'))
  · intro v hv H
    apply two_below h hv
    rw [← P]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ H hv.le (by decide)) (by norm_num)

end Atlas.Five
