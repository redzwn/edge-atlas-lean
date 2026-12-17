module

public import Atlas.Signature

/-!
# Multiplicities in Blue's quartic

The possible causes of a repeated level are read directly from the
quadratic remaining after a collision. A weighted sum of four squares
rules out a triple contact when both pairs of areas differ. A second
factorization detects when the remaining quadratic is itself a square.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue

private theorem lin_level (a b c d U z : ℝ)
    (he : (tilt a b c d (4*U)).eval z = 0)
    (hs : (tilt a b c d (4*U)).slope z = 0) (v : ℝ) :
    let f := (tilt a b c d (4*U)).shift z
    ((tilt a b c d (4*v)).shift z) =
      (⟨f.b,f.c,-4*(v-U),-4*z*(v-U)⟩ : Monic) := by
  simp only [Monic.shift,Monic.mk.injEq,tilt,Monic.slope,Monic.eval] at *
  exact ⟨trivial,trivial,by linear_combination hs,by linear_combination he⟩

private def remainderAt (b c z v : ℝ) :=
  27*v^3 + (-2*b^3-3*b^2*z+9*b*c-96*b*z^2+72*c*z+128*z^3)/2 * v^2 +
  (27*b^4*z^2-18*b^3*c*z-b^2*c^2-144*b^2*c*z^2+80*b*c^2*z+
    4*c^3+128*c^2*z^2)/16 * v - c^3*z*(b^2-4*c)/16

private theorem contact_divide (b c z v : ℝ) :
    (⟨b,c,-4*v,-4*z*v⟩ : Monic).disc = 6912 * (v * remainderAt b c z v) := by
  simp only [Monic.disc,Monic.I,Monic.J,remainderAt]
  ring

private theorem deriv_contact {W X Y Z U z : ℝ}
    (he : (tilt ((W-X)^2) ((Y-Z)^2) ((W+X)^2) ((Y+Z)^2) (4*U)).eval z = 0)
    (hs : (tilt ((W-X)^2) ((Y-Z)^2) ((W+X)^2) ((Y+Z)^2) (4*U)).slope z = 0) :
    let f := (tilt ((W-X)^2) ((Y-Z)^2) ((W+X)^2) ((Y+Z)^2) (4*U)).shift z
    deriv (heronQuartic W X Y Z) U = -(f.c^3)*z*(f.b^2-4*f.c)/16 := by
  let f := (tilt ((W-X)^2) ((Y-Z)^2) ((W+X)^2) ((Y+Z)^2) (4*U)).shift z
  have E : heronQuartic W X Y Z = fun v ↦ (v-U)*remainderAt f.b f.c z (v-U) := by
    funext v
    have H := discriminant W X Y Z v
    rw [section_tilt,← Monic.shift_disc _ z,lin_level _ _ _ _ _ _ he hs,contact_divide] at H
    exact (mul_left_cancel₀ (by norm_num : (6912:ℝ) ≠ 0) H.symm)
  rw [E,deriv_fun_mul (by fun_prop) (by unfold remainderAt; fun_prop)]
  simp only [deriv_sub_const,deriv_id'',sub_self,zero_mul,add_zero,one_mul]
  change remainderAt f.b f.c z 0 = -(f.c^3)*z*(f.b^2-4*f.c)/16
  unfold remainderAt
  ring

/-- At a zero of F(t) − kt and its first two derivatives, each of these
four weighted squares has to vanish. -/
private theorem four_squares (a b c d k t : ℝ) (h : (tilt a b c d k).eval t = 0)
    (hs : (tilt a b c d k).slope t = 0) (h2 : ((tilt a b c d k).shift t).c = 0) :
    a*((t-b)*(t-c)*(t-d))^2 + b*((t-a)*(t-c)*(t-d))^2 +
      c*((t-a)*(t-b)*(t-d))^2 + d*((t-a)*(t-b)*(t-c))^2 = 0 := by
  rw [tilt_slope] at hs
  simp only [Monic.shift,tilt] at h2
  rw [tilt_eval] at h
  linear_combination ((t-b)*(t-c)*(t-d) + (t-a)*(t-c)*(t-d) +
    (t-a)*(t-b)*(t-d) + (t-a)*(t-b)*(t-c)) * (t*hs - h) -
    2*t*(t-a)*(t-b)*(t-c)*(t-d)*h2

private theorem no_triple {a b c d k t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a < c) (hbd : b < d) (he : (tilt a b c d k).eval t = 0)
    (hs : (tilt a b c d k).slope t = 0) : ((tilt a b c d k).shift t).c ≠ 0 := by
  intro h
  have hc := ha.trans hac
  have hd := hb.trans hbd
  have H := four_squares a b c d k t he hs h
  have pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ y*x^2 := by positivity
  have h1 := pos ((t-b)*(t-c)*(t-d)) ha
  have h2 := pos ((t-a)*(t-c)*(t-d)) hb
  have h3 := pos ((t-a)*(t-b)*(t-d)) hc
  have h4 := pos ((t-a)*(t-b)*(t-c)) hd
  have zero {x y : ℝ} (hy : 0 < y) (hz : y*x^2 ≤ 0) : x = 0 :=
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hz hy) (sq_nonneg _)))
  have e1 : (t-b)*(t-c)*(t-d) = 0 := zero ha (by linarith only [H,h2,h3,h4])
  have e2 : (t-a)*(t-c)*(t-d) = 0 := zero hb (by linarith only [H,h1,h3,h4])
  have e3 : (t-a)*(t-b)*(t-d) = 0 := zero hc (by linarith only [H,h1,h2,h4])
  have e4 : (t-a)*(t-b)*(t-c) = 0 := zero hd (by linarith only [H,h1,h2,h3])
  have ac : (t-a)*(t-c) = 0 := by
    have H' : (t-a)*(t-c)*(b-d) = 0 := by linear_combination e2 - e4
    exact (mul_eq_zero.mp H').resolve_right (sub_ne_zero.mpr hbd.ne)
  have bd : (t-b)*(t-d) = 0 := by
    have H' : (t-b)*(t-d)*(a-c) = 0 := by linear_combination e1 - e3
    exact (mul_eq_zero.mp H').resolve_right (sub_ne_zero.mpr hac.ne)
  simp only [Monic.shift,tilt] at h
  have last : (2*t-a-c)*(2*t-b-d) = 0 := by linear_combination h - ac - bd
  rcases mul_eq_zero.mp last with h'|h'
  · rcases mul_eq_zero.mp ac with h''|h'' <;> linarith only [h',h'',hac]
  · rcases mul_eq_zero.mp bd with h''|h'' <;> linarith only [h',h'',hbd]

private theorem two_doubles {f : Monic} {t : ℝ}
    (h : f.eval t = 0) (hs : f.slope t = 0)
    (e : (f.shift t).b^2-4*(f.shift t).c = 0) :
    (f.c-f.b^2/4)^2 - 4*f.e = 0 := by
  simp only [Monic.shift,Monic.eval,Monic.slope] at *
  linear_combination ((f.b^2+4*f.b*t-4*f.c+24*t^2)/16)*e - 4*h + 4*t*hs

private theorem match_factor (w x y z u : ℝ) :
    let f := sectionPoly w x y z u
    (f.c-f.b^2/4)^2 - 4*f.e = 16*(w-y)*(w-z)*(x-y)*(x-z) := by
  simp only [sectionPoly]
  ring

/-- Distinct positive areas imply simple roots, including any root at zero.
We do not require the areas to be feasible. -/
theorem simple_of_distinct {W X Y Z U : ℝ}
    (hw : 0 < W) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (h1 : W ≠ X) (h2 : Y ≠ Z) (h3 : W ≠ Y) (h4 : W ≠ Z) (h5 : X ≠ Y) (h6 : X ≠ Z)
    (he : heronQuartic W X Y Z U = 0) : deriv (heronQuartic W X Y Z) U ≠ 0 := by
  have h := discriminant W X Y Z U
  rw [section_tilt,he,mul_zero] at h
  have ha := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
  have hb := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
  have hac : (W-X)^2 < (W+X)^2 := by nlinarith
  have hbd : (Y-Z)^2 < (Y+Z)^2 := by nlinarith
  obtain ⟨t,ht,hs⟩ := Spectrum.real_repeated ha.le hb.le (ha.trans hac)
    (hb.trans hbd).le h
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0,tilt_eval] at ht
    have hc := ha.trans hac
    have hd := hb.trans hbd
    have hn : 0 < (W-X)^2*(Y-Z)^2*(W+X)^2*(Y+Z)^2 := by positivity
    linarith only [ht,hn]
  have hc := no_triple ha hb hac hbd ht hs
  rw [deriv_contact ht hs]
  apply div_ne_zero _ (by norm_num)
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hc)) ht0) (fun hd ↦ ?_)
  have key := two_doubles ht hs hd
  rw [← section_tilt,match_factor] at key
  have sq {x y : ℝ} (p : 0 < x) (q : 0 < y) (n : x ≠ y) : x^2-y^2 ≠ 0 :=
    sub_ne_zero.mpr (fun k ↦ n ((pow_left_inj₀ p.le q.le two_ne_zero).mp k))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0)
    (sq hw hy h3)) (sq hw hz h4)) (sq hx hy h5)) (sq hx hz h6) key

private theorem equal_pair (X Y Z : ℝ) :
    ∃ U : ℝ, heronQuartic X X Y Z U = 0 ∧ deriv (heronQuartic X X Y Z) U = 0 := by
  let U := -(X^2)*(Y^2-Z^2)^2
  let f := tilt ((X-X)^2) ((Y-Z)^2) ((X+X)^2) ((Y+Z)^2) (4*U)
  have he : f.eval 0 = 0 := by simp [f,tilt_eval]
  have hs : f.slope 0 = 0 := by simp only [f,tilt_slope,U]; ring
  refine ⟨U,?_,?_⟩
  · have H := discriminant X X Y Z U
    rw [section_tilt,Monic.disc_zero he hs] at H
    linarith
  · rw [deriv_contact he hs]
    simp

/-- Exact multiple-root criterion. This proves the reverse implication
suggested by the numerical discriminant observations in §3.1. -/
theorem repeated_iff {W X Y Z : ℝ} (hw : 0 < W) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) :
    (∃ U : ℝ, heronQuartic W X Y Z U = 0 ∧ deriv (heronQuartic W X Y Z) U = 0) ↔
      W = X ∨ Y = Z ∨ W = Y ∨ W = Z ∨ X = Y ∨ X = Z := by
  constructor
  · rintro ⟨U,he,hd⟩
    by_contra! h
    obtain ⟨a,b,c,d,e,f⟩ := h
    exact simple_of_distinct hw hx hy hz a b c d e f he hd
  · have pair (x y z : ℝ) (e : heronQuartic W X Y Z = heronQuartic x x y z) :
        ∃ U : ℝ, heronQuartic W X Y Z U = 0 ∧ deriv (heronQuartic W X Y Z) U = 0 := by
      rw [e]
      exact equal_pair x y z
    rintro (e|e|e|e|e|e)
    · apply pair X Y Z
      rw [e]
    · apply pair Z W X
      rw [e]
      funext U
      simp only [heronQuartic]
      congr 1 <;> ring
    · apply pair Y X Z
      rw [e]
      funext U
      simp only [heronQuartic]
      congr 1 <;> ring
    · apply pair Z X Y
      rw [e]
      funext U
      simp only [heronQuartic]
      congr 1 <;> ring
    · apply pair Y W Z
      rw [e]
      funext U
      simp only [heronQuartic]
      congr 1 <;> ring
    · apply pair Z W Y
      rw [e]
      funext U
      simp only [heronQuartic]
      congr 1 <;> ring

end Atlas.Blue
