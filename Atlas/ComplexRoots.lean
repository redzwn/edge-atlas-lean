module

public import Atlas.Root
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.ComputeDegree

/-!
# Complex collisions occur only at real levels

For four nonnegative real nodes, a multiple zero of the tilted quartic
has to be real. Indeed, away from the real axis the imaginary parts of
z/(z-a) for nonnegative a all have the same weak sign. One has strict
sign as soon as one node is positive. We also prove explicitly over ℂ
that vanishing of the normalized discriminant produces a collision.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue.Spectrum
open Polynomial

def disc (b c d e : ℂ) : ℂ :=
  (72*c*e + 9*b*c*d - 27*d^2 - 27*b^2*e - 2*c^3)^2 -
    4*(12*e - 3*b*d + c^2)^3

private theorem fourth (b c d e : ℂ) : ∃ t : ℂ, t^4+b*t^3+c*t^2+d*t+e = 0 := by
  let f : ℂ[X] := X^4+C b*X^3+C c*X^2+C d*X+C e
  have hf : degree f = 4 := by unfold f; compute_degree!
  obtain ⟨t,ht⟩ := Complex.exists_root (f := f) (by rw [hf]; norm_num)
  exact ⟨t, by simpa [f, Polynomial.IsRoot] using ht⟩

theorem third (b c d : ℂ) : ∃ t : ℂ, t^3+b*t^2+c*t+d = 0 := by
  let f : ℂ[X] := X^3+C b*X^2+C c*X+C d
  have hf : degree f = 3 := by unfold f; compute_degree!
  obtain ⟨t,ht⟩ := Complex.exists_root (f := f) (by rw [hf]; norm_num)
  exact ⟨t, by simpa [f, Polynomial.IsRoot] using ht⟩

theorem second (b c : ℂ) : ∃ t : ℂ, t^2+b*t+c = 0 := by
  let f : ℂ[X] := X^2+C b*X+C c
  have hf : degree f = 2 := by unfold f; compute_degree!
  obtain ⟨t,ht⟩ := Complex.exists_root (f := f) (by rw [hf]; norm_num)
  exact ⟨t, by simpa [f, Polynomial.IsRoot] using ht⟩

theorem shift (b c d e l : ℂ) :
    disc (b+4*l) (c+3*b*l+6*l^2) (4*l^3+3*b*l^2+2*c*l+d)
      (l^4+b*l^3+c*l^2+d*l+e) = disc b c d e := by
  unfold disc
  congr 1 <;> ring

private theorem zero_const (b c d : ℂ) (h : disc b c d 0 = 0) :
    ∃ t : ℂ, t^4+b*t^3+c*t^2+d*t = 0 ∧ 4*t^3+3*b*t^2+2*c*t+d = 0 := by
  obtain ⟨r,hr⟩ := third b c d
  let p := b+r
  let q := c+r*p
  have a : b = p-r := by unfold p; ring
  have f : c = q-r*p := by unfold q; ring
  have g : d = -r*q := by unfold q p; linear_combination hr
  rw [a,f,g] at h ⊢
  have fact : disc (p-r) (q-r*p) (-r*q) 0 =
      -27*r^2*q^2*(r^2+p*r+q)^2*(p^2-4*q) := by unfold disc; ring
  rw [fact] at h
  simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)] at h
  rcases h with (((hn|hz)|hq)|hs)|he
  · norm_num at hn
  · exact ⟨0, by simp, by simp [hz]⟩
  · exact ⟨0, by simp, by simp [hq]⟩
  · refine ⟨r, by ring, ?_⟩
    linear_combination r*hs
  · refine ⟨-p/2, ?_, ?_⟩
    · linear_combination -(p*(p+2*r)/16)*he
    · linear_combination ((p+r)/4)*he

theorem repeated {b c d e : ℂ} (h : disc b c d e = 0) :
    ∃ t : ℂ, t^4+b*t^3+c*t^2+d*t+e = 0 ∧ 4*t^3+3*b*t^2+2*c*t+d = 0 := by
  obtain ⟨l,hl⟩ := fourth b c d e
  rw [← shift b c d e l,hl] at h
  obtain ⟨u,hu,hs⟩ := zero_const _ _ _ h
  refine ⟨u+l,?_,?_⟩
  · linear_combination hu + hl
  · linear_combination hs

private theorem div_im (t : ℂ) (a : ℝ) :
    (t/(t-a)).im = -t.im * (a / Complex.normSq (t-a)) := by
  rw [Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem real_critical {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 ≤ d) {t k : ℂ}
    (h : (t-a)*(t-b)*(t-c)*(t-d) - k*t = 0)
    (hs : (t-b)*(t-c)*(t-d) + (t-a)*(t-c)*(t-d) +
      (t-a)*(t-b)*(t-d) + (t-a)*(t-b)*(t-c) - k = 0) : t.im = 0 := by
  by_contra ht
  have hn (r : ℝ) : t-r ≠ 0 := sub_ne_zero.mpr (fun e ↦ ht (by rw [e]; simp))
  have key : t/(t-a)+t/(t-b)+t/(t-c)+t/(t-d) = 1 := by
    have a1 := hn a
    have a2 := hn b
    have a3 := hn c
    have a4 := hn d
    field_simp
    linear_combination t*hs - h
  have hp (r : ℝ) : 0 < Complex.normSq (t-r) := Complex.normSq_pos.mpr (hn r)
  have he := congrArg Complex.im key
  simp only [Complex.add_im,div_im,Complex.one_im,← mul_add] at he
  exact (mul_ne_zero (neg_ne_zero.mpr ht)
    (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos
        (add_nonneg (div_nonneg ha (hp a).le) (div_nonneg hb (hp b).le))
        (div_pos hc (hp c))) (div_nonneg hd (hp d).le)).ne') he

/-- Normalized discriminant as a function of the level, extended to ℂ. -/
def level (a b c d : ℝ) (u : ℂ) :=
  let f := tilt a b c d 0
  disc f.b f.c (f.d - 4*u) f.e

theorem level_real {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 ≤ d) {u : ℂ} (h : level a b c d u = 0) : u.im = 0 := by
  obtain ⟨t,ht,hs⟩ := repeated h
  simp only [tilt, sub_zero] at ht hs
  push_cast at ht hs
  have H := real_critical ha hb hc hd (t := t) (k := 4*u)
    (by linear_combination ht) (by linear_combination hs)
  have e : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [H])
  rw [e] at hs
  have r := congrArg Complex.im hs
  simp [← Complex.ofReal_pow] at r
  linarith

theorem level_real_input (a b c d u : ℝ) :
    level a b c d u = ((tilt a b c d (4*u)).disc : ℂ) := by
  simp only [level,tilt,disc,Monic.disc,Monic.I,Monic.J,sub_zero]
  push_cast
  rfl

/-- Factor a monic cubic, with multiplicity. -/
theorem split_third (b c d : ℂ) :
    ∃ p q r : ℂ, ∀ t : ℂ, t^3+b*t^2+c*t+d = (t-p)*(t-q)*(t-r) := by
  obtain ⟨p,hp⟩ := third b c d
  obtain ⟨q,hq⟩ := second (b+p) (c+p*(b+p))
  refine ⟨p,q,-(b+p+q),fun t ↦ ?_⟩
  linear_combination hp + (t-p)*hq

/-- For a real level a vanishing discriminant supplies a real double root,
even when the level is zero or negative. -/
theorem real_repeated {a b c d u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 ≤ d) (h : (tilt a b c d (4*u)).disc = 0) :
    ∃ t : ℝ, (tilt a b c d (4*u)).eval t = 0 ∧ (tilt a b c d (4*u)).slope t = 0 := by
  have E := level_real_input a b c d u
  rw [h,Complex.ofReal_zero] at E
  obtain ⟨t,ht,hs⟩ := repeated E
  simp only [tilt, sub_zero] at ht hs
  push_cast at ht hs
  have H := real_critical ha hb hc hd (t := t) (k := 4*u)
    (by linear_combination ht) (by linear_combination hs)
  have e : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [H])
  rw [e] at ht hs
  refine ⟨t.re,?_,?_⟩
  · apply Complex.ofReal_injective
    simp only [Monic.eval,tilt]
    push_cast
    exact ht
  · apply Complex.ofReal_injective
    simp only [Monic.slope,tilt]
    push_cast
    exact hs

end Atlas.Blue.Spectrum
