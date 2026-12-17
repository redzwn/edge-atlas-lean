module

public import Atlas.ComplexRoots

/-!
# One positive root and three nonpositive roots, with multiplicity

The stronger numerical observation in Blue §3.1 also holds. Translate the
tilted quartic to its double root. The remaining discriminant in the
level displacement has a simple zero there, and its cubic quotient splits
over the reals by the imaginary-part argument.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue.Spectrum

private theorem translate (f : Monic) (z : ℝ) (hz : f.eval z = 0)
    (hs : f.slope z = 0) (u : ℂ) :
    disc f.b f.c (f.d-4*u) f.e =
      disc (f.shift z).b (f.shift z).c (-4*u) (-4*z*u) := by
  rw [← shift _ _ _ _ (z : ℂ)]
  have he : (↑(f.eval z) : ℂ) = 0 := by rw [hz]; simp
  have hd : (↑(f.slope z) : ℂ) = 0 := by rw [hs]; simp
  unfold Monic.eval at he
  unfold Monic.slope at hd
  push_cast at he hd
  simp only [Monic.shift]
  push_cast
  congr 1
  · linear_combination hd
  · linear_combination he

private theorem expansion (b c z : ℝ) (hc : c < 0) (hz : 0 < z) :
    ∃ B C D : ℂ, D ≠ 0 ∧ ∀ u : ℂ,
      disc b c (-4*u) (-4*z*u) = 6912 * 27 * u * (u^3+B*u^2+C*u+D) := by
  let B := (-2*b^3-3*b^2*z+9*b*c-96*b*z^2+72*c*z+128*z^3)/54
  let C := (27*b^4*z^2-18*b^3*c*z-b^2*c^2-144*b^2*c*z^2+80*b*c^2*z+
    4*c^3+128*c^2*z^2)/432
  let D := -(c^3)*z*(b^2-4*c)/432
  refine ⟨B,C,D,?_,?_⟩
  · have hm : 0 < b^2-4*c := by linarith [sq_nonneg b]
    have hn : 0 < -(c^3) := by nlinarith [mul_neg_of_neg_of_pos hc (sq_pos_of_ne_zero hc.ne)]
    have H : 0 < D := by unfold D; positivity
    exact_mod_cast H.ne'
  · intro u
    unfold B C D disc
    push_cast
    ring

private theorem around (a b c d U z : ℝ) (hz : 0 < z)
    (he : (tilt a b c d (4*U)).eval z = 0) (hs : (tilt a b c d (4*U)).slope z = 0)
    (hc : ((tilt a b c d (4*U)).shift z).c < 0) :
    ∃ B C D : ℂ, D ≠ 0 ∧ ∀ u : ℂ,
      level a b c d (U+u) = 6912 * 27 * u * (u^3+B*u^2+C*u+D) := by
  let f := tilt a b c d (4*U)
  obtain ⟨B,C,D,hD,E⟩ := expansion (f.shift z).b (f.shift z).c z hc hz
  refine ⟨B,C,D,hD,fun u ↦ ?_⟩
  rw [← E, ← translate f z he hs u]
  simp only [level,tilt,f,sub_zero]
  push_cast
  congr 1
  ring

/-- A nonnegative contact with strictly negative second derivative.
The distinguished root may be zero on the flat boundary. -/
theorem factor_contact {a b c d U z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 ≤ d) (hz' : 0 < z)
    (he : (tilt a b c d (4*U)).eval z = 0) (hs : (tilt a b c d (4*U)).slope z = 0)
    (hc' : ((tilt a b c d (4*U)).shift z).c < 0)
    (only : ∀ t : ℝ, 0 < t → (tilt a b c d (4*t)).disc = 0 → U = t) :
    ∃ P Q R : ℝ, P ≤ 0 ∧ Q ≤ 0 ∧ R ≤ 0 ∧ P ≠ U ∧ Q ≠ U ∧ R ≠ U ∧ ∀ t : ℝ,
      (tilt a b c d (4*t)).disc = 6912*27*(t-U)*(t-P)*(t-Q)*(t-R) := by
  obtain ⟨B,C,D,hD,E⟩ := around a b c d U z hz' he hs hc'
  obtain ⟨p,q,r,F⟩ := split_third B C D
  have bound (x : ℂ) (hx : x^3+B*x^2+C*x+D = 0) :
      U+x.re ≤ 0 ∧ U+x.re ≠ U ∧ x = (x.re : ℂ) := by
    have H : level a b c d (U+x) = 0 := by rw [E,hx,mul_zero]
    have h0 := level_real ha hb hc hd H
    simp only [Complex.add_im,Complex.ofReal_im,zero_add] at h0
    have ex : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have ne : U+x.re ≠ U := by
      intro hx'
      have ez : x = 0 := ex.trans (by rw [show x.re = 0 by linarith]; simp)
      exact hD (by simpa [ez] using hx)
    rw [ex,← Complex.ofReal_add,level_real_input,Complex.ofReal_eq_zero] at H
    exact ⟨le_of_not_gt (fun h ↦ ne (only _ h H).symm), ne, ex⟩
  obtain ⟨hp,np,ep⟩ := bound p (by rw [F]; simp)
  obtain ⟨hq,nq,eq⟩ := bound q (by rw [F]; simp)
  obtain ⟨hr,nr,er⟩ := bound r (by rw [F]; simp)
  refine ⟨U+p.re,U+q.re,U+r.re,hp,hq,hr,np,nq,nr,fun t ↦ ?_⟩
  have key := E (t-U)
  rw [F,ep,eq,er,add_sub_cancel,level_real_input] at key
  apply Complex.ofReal_injective
  push_cast
  rw [key]
  ring

theorem factor_level {a b c d U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 ≤ d) (hu : 0 < U) (hu' : (tilt a b c d (4*U)).disc = 0) :
    ∃ P Q R : ℝ, P ≤ 0 ∧ Q ≤ 0 ∧ R ≤ 0 ∧ ∀ t : ℝ,
      (tilt a b c d (4*t)).disc = 6912*27*(t-U)*(t-P)*(t-Q)*(t-R) := by
  have hm : 0 < hi a b c d :=
    hc.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨_,z,hz,_,he,hs,hc'⟩ :=
    strong_contact ha hb hc.le hd hm (by positivity : 0 < 4*U) hu'
  have hz' : 0 < z := (le_min (le_min ha hb) (le_min hc.le hd)).trans_lt hz
  obtain ⟨P,Q,R,hp,hq,hr,_,_,_,F⟩ :=
    factor_contact ha hb hc hd hz' he hs hc'
      (fun _ ht et ↦ mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
        (tilt_unique ha hb hc.le hd hm (by positivity) (by positivity) hu' et))
  exact ⟨P,Q,R,hp,hq,hr,F⟩

end Atlas.Blue.Spectrum

namespace Atlas.Blue

/-- Blue §3.1, with multiplicity. For feasible positive face areas,
the Heron quartic splits as one positive and three nonpositive roots.
The latter may coincide and may include zero. -/
theorem root_signature {W X Y Z : ℝ} (hp : 0 < W+X)
    (h : max ((W-X)^2) ((Y-Z)^2) < min ((W+X)^2) ((Y+Z)^2)) :
    ∃ U P Q R : ℝ, 0 < U ∧ P ≤ 0 ∧ Q ≤ 0 ∧ R ≤ 0 ∧ ∀ t : ℝ,
      heronQuartic W X Y Z t = 27*(t-U)*(t-P)*(t-Q)*(t-R) := by
  obtain ⟨U,⟨hu,he⟩,_⟩ := unique_positive hp h
  have hd := discriminant W X Y Z U
  rw [section_tilt,he,mul_zero] at hd
  obtain ⟨P,Q,R,hp,hq,hr,F⟩ := Spectrum.factor_level (sq_nonneg _) (sq_nonneg _)
    (sq_pos_of_pos hp) (sq_nonneg _) hu hd
  refine ⟨U,P,Q,R,hu,hp,hq,hr,fun t ↦ ?_⟩
  have e := discriminant W X Y Z t
  rw [section_tilt,F] at e
  linear_combination -e/6912

end Atlas.Blue
