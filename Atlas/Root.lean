module

public import Atlas.Collision
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Resolving the positive-root ambiguity in Blue §3.1

The two pair intervals are the squared ranges of the common diagonal
of triangles with side pairs (W,X) and (Y,Z). A strict overlap is the
usual non-flat quadrilateral condition. No genericity assumptions.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue
open Set Filter Topology

theorem section_tilt (W X Y Z U : ℝ) :
    sectionPoly (W^2) (X^2) (Y^2) (Z^2) U =
      tilt ((W-X)^2) ((Y-Z)^2) ((W+X)^2) ((Y+Z)^2) (4*U) := by
  simp only [sectionPoly, tilt, Monic.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem tilt_unique {a b c d k l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 < hi a b c d) (hk : 0 < k) (hl : 0 < l)
    (h : (tilt a b c d k).disc = 0) (g : (tilt a b c d l).disc = 0) : k = l := by
  have H (i j : ℝ) (hi' : 0 < i) (hj : 0 < j) (fi : (tilt a b c d i).disc = 0)
      (fj : (tilt a b c d j).disc = 0) : j ≤ i := by
    obtain ⟨t,ht,ht',e⟩ := (contact ha hb hc hd hm hj fj).2
    have H := (contact ha hb hc hd hm hi' fi).1 t ht.le ht'
    rw [tilt_eval] at e H
    exact le_of_mul_le_mul_right (by linarith only [e,H] : j*t ≤ i*t)
      ((le_min (le_min ha hb) (le_min hc hd)).trans_lt ht)
  exact le_antisymm (H l k hl hk g h) (H k l hk hl h g)

/-- **At most one positive root.** This does not even require the four
positive inputs to be realizable as the face areas of a tetrahedron. -/
theorem positive_root_unique {W X Y Z U V : ℝ} (hp : 0 < W+X)
    (hu : 0 < U) (hv : 0 < V) (eu : heronQuartic W X Y Z U = 0)
    (ev : heronQuartic W X Y Z V = 0) : U = V := by
  have H (k : ℝ) (e : heronQuartic W X Y Z k = 0) :
      (tilt ((W-X)^2) ((Y-Z)^2) ((W+X)^2) ((Y+Z)^2) (4*k)).disc = 0 := by
    rw [← section_tilt, discriminant, e, mul_zero]
  have hm : 0 < hi ((W-X)^2) ((Y-Z)^2) ((W+X)^2) ((Y+Z)^2) :=
    (pow_pos hp 2).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have eq := tilt_unique (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    hm (by positivity) (by positivity) (H U eu) (H V ev)
  linarith only [eq]

theorem Monic.deriv (f : Monic) (t : ℝ) : HasDerivAt f.eval (f.slope t) t := by
  have D := hasDerivAt_id' t
  convert (((((D.pow 4).add ((D.pow 3).const_mul f.b)).add
    ((D.pow 2).const_mul f.c)).add (D.const_mul f.d)).add_const f.e) using 1
  · rfl
  unfold Monic.slope
  ring

/-- Ratio of the untilted quartic to t, extended across a zero endpoint
when the constant term vanishes. -/
def ratio (f : Monic) (t : ℝ) := t^3 + f.b*t^2 + f.c*t + f.d + f.e/t

theorem ratio_eq (f : Monic) {t : ℝ} (ht : 0 < t) : ratio f t = f.eval t / t := by
  unfold ratio Monic.eval
  field_simp

theorem peak {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : max a b < min c d) :
    ∃ k t : ℝ, 0 < k ∧ max a b < t ∧ t < min c d ∧
      (tilt a b c d k).eval t = 0 ∧ (tilt a b c d k).slope t = 0 := by
  let f := tilt a b c d 0
  let u := max a b
  let v := min c d
  have hu : 0 ≤ u := ha.trans (le_max_left _ _)
  have hv : 0 < v := hu.trans_lt h
  have hc : 0 < c := hv.trans_le (min_le_left _ _)
  have hd : 0 < d := hv.trans_le (min_le_right _ _)
  have eu : f.eval u = 0 := by
    rw [show f = tilt a b c d 0 from rfl, tilt_eval]
    rcases max_choice a b with e|e <;> simp [u,e]
  have ev : f.eval v = 0 := by
    unfold f
    rw [tilt_eval]
    rcases min_choice c d with e|e <;> simp [v,e]
  have cont : ContinuousOn (ratio f) (Icc u v) := by
    rcases hu.eq_or_lt with he|he
    · have h0 : f.e = 0 := by simpa [← he, Monic.eval] using eu
      unfold ratio
      simp only [h0, zero_div]
      fun_prop
    · exact (show Continuous (fun t ↦ t^3 + f.b*t^2 + f.c*t + f.d) from by fun_prop).continuousOn.add
        (continuousOn_const.div continuousOn_id (fun _ hx ↦ (he.trans_le hx.1).ne'))
  obtain ⟨t,ht,H⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.le) cont
  have ht' : 0 < ratio f t := by
    obtain ⟨m,hm,hm'⟩ := exists_between (show u < v from h)
    have h0 := hu.trans_lt hm
    apply lt_of_lt_of_le _ (H (show m ∈ Icc u v from ⟨hm.le,hm'.le⟩))
    rw [ratio_eq f h0, show f = tilt a b c d 0 from rfl, tilt_eval, zero_mul, sub_zero]
    obtain ⟨am,bm⟩ := max_lt_iff.mp hm
    obtain ⟨cm,dm⟩ := lt_min_iff.mp hm'
    exact div_pos (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr am) (sub_pos.mpr bm))
      (sub_neg.mpr cm)) (sub_neg.mpr dm)) h0
  have ut : u < t := by
    apply ht.1.lt_of_ne
    intro e
    rw [← e] at ht'
    rcases hu.eq_or_lt with h0|h0
    · change 0 < ratio f u at ht'
      simp [← h0, ratio, f, tilt] at ht'
      exact (by positivity : 0 ≤ a*b*c+a*b*d+a*c*d+b*c*d).not_gt (by linarith)
    · rw [ratio_eq f h0, eu, zero_div] at ht'
      exact lt_irrefl _ ht'
  have tv : t < v := by
    apply ht.2.lt_of_ne
    intro e
    rw [e, ratio_eq f hv, ev, zero_div] at ht'
    exact lt_irrefl _ ht'
  let k := ratio f t
  have rel (z : ℝ) (hz : 0 < z) :
      (tilt a b c d k).eval z = (ratio f z-k)*z := by
    rw [ratio_eq f hz, sub_mul, div_mul_cancel₀ _ hz.ne']
    unfold f
    rw [tilt_eval, tilt_eval]; ring
  have eq : (tilt a b c d k).eval t = 0 := by
    rw [rel t (hu.trans_lt ut), show ratio f t = k from rfl, sub_self, zero_mul]
  have localMax : IsLocalMax (tilt a b c d k).eval t := by
    apply IsMaxOn.isLocalMax (s := Ioo u v) _ (Ioo_mem_nhds ut tv)
    intro z hz
    change (tilt a b c d k).eval z ≤ (tilt a b c d k).eval t
    rw [eq, rel z (hu.trans_lt hz.1)]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (H (Ioo_subset_Icc_self hz))) (hu.trans hz.1.le)
  exact ⟨k,t,ht',ut,tv,eq,localMax.hasDerivAt_eq_zero (Monic.deriv _ _)⟩

/-- **There is exactly one positive root** whenever the two open intervals
of feasible squared diagonals overlap. -/
theorem unique_positive {W X Y Z : ℝ} (hp : 0 < W+X)
    (h : max ((W-X)^2) ((Y-Z)^2) < min ((W+X)^2) ((Y+Z)^2)) :
    ∃! U : ℝ, 0 < U ∧ heronQuartic W X Y Z U = 0 := by
  obtain ⟨k,_,hk,_,_,e1,e2⟩ := peak (sq_nonneg _) (sq_nonneg _) h
  have e := Monic.disc_zero e1 e2
  have E := discriminant W X Y Z (k/4)
  rw [section_tilt, show 4*(k/4) = k by ring, e] at E
  have Hu : 0 < k/4 := by positivity
  have Eu : heronQuartic W X Y Z (k/4) = 0 := by linarith only [E]
  exact ⟨k/4,⟨Hu,Eu⟩,fun _ H ↦ positive_root_unique hp H.1 Hu H.2 Eu⟩

end Atlas.Blue
