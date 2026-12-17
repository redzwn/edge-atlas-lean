module

public import Atlas.Signature

/-!
# Feasible inputs, infeasible inputs, and the flat boundary

Blue's footnote 5 asks implicitly about numerical data outside the
tetrahedral inequalities. A positive root also exists there, so finding
the root alone cannot test realizability. Exactly on the boundary where
the two open diagonal intervals touch, it disappears.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue

private theorem peak_disc {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : max a b < min c d) :
    ∃ k : ℝ, 0 < k ∧ (tilt a b c d k).disc = 0 := by
  obtain ⟨k,t,hk,_,_,e,f⟩ := peak ha hb h
  exact ⟨k,hk,Monic.disc_zero e f⟩

private theorem touch {a b c k : ℝ} (hb : 0 ≤ b) (h1 : b < a) (h2 : a < c)
    (hk : 0 < k) : (tilt a b c a k).disc ≠ 0 := by
  intro h
  have ha := hb.trans h1.le
  have hm : 0 < hi a b c a :=
    (hb.trans_lt h1).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨t,hl,hr,e⟩ := (contact ha hb (ha.trans h2.le) ha hm hk h).2
  simp only [lo, min_eq_right h1.le, min_eq_right h2.le, min_eq_left h1.le] at hl
  simp only [hi, max_eq_left h1.le, max_eq_left h2.le, max_eq_right h2.le] at hr
  rw [tilt_eval] at e
  have n := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg (t-a)) (sub_nonneg.mpr hl.le)) (sub_nonpos.mpr hr)
  have p := mul_pos hk (hb.trans_lt hl)
  linarith only [e,n,p]

private theorem tilt_exists {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a < c) (hbd : b < d) :
    (∃ k : ℝ, 0 < k ∧ (tilt a b c d k).disc = 0) ↔ a ≠ d ∧ b ≠ c := by
  constructor
  · rintro ⟨k,hk,e⟩
    constructor
    · rintro rfl
      exact touch hb hbd hac hk e
    · rintro rfl
      have H : tilt a b b d k = tilt b a d b k := by
        simp only [tilt,Monic.mk.injEq]
        exact ⟨by ring,by ring,by ring,by ring⟩
      rw [H] at e
      exact touch ha hac hbd hk e
  · rintro ⟨h1,h2⟩
    rcases lt_or_gt_of_ne h1 with ad|da
    · rcases lt_or_gt_of_ne h2 with bc|cb
      · exact peak_disc ha hb (max_lt (lt_min hac ad) (lt_min bc hbd))
      · obtain ⟨k,hk,e⟩ := peak_disc ha (ha.trans hac.le)
          (max_lt (lt_min (hac.trans cb) ad) (lt_min cb (cb.trans hbd)))
        have H : tilt a b c d k = tilt a c b d k := by
          simp only [tilt,Monic.mk.injEq]
          exact ⟨by ring,by ring,by ring,by ring⟩
        exact ⟨k,hk,by rw [H,e]⟩
    · obtain ⟨k,hk,e⟩ := peak_disc hb (hb.trans hbd.le)
        (max_lt (lt_min (hbd.trans da) (hbd.trans (da.trans hac))) (lt_min da (da.trans hac)))
      have H : tilt a b c d k = tilt b d a c k := by
        simp only [tilt,Monic.mk.injEq]
        exact ⟨by ring,by ring,by ring,by ring⟩
      exact ⟨k,hk,by rw [H,e]⟩

/-- At positive inputs there is a positive root unless one area is the
sum of the other three. This includes strictly infeasible inputs. -/
theorem positive_iff {W X Y Z : ℝ} (hw : 0 < W) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) :
    (∃ U : ℝ, 0 < U ∧ heronQuartic W X Y Z U = 0) ↔
      W ≠ X+Y+Z ∧ X ≠ W+Y+Z ∧ Y ≠ W+X+Z ∧ Z ≠ W+X+Y := by
  have E := tilt_exists (sq_nonneg (W-X)) (sq_nonneg (Y-Z))
    (by nlinarith : (W-X)^2 < (W+X)^2) (by nlinarith : (Y-Z)^2 < (Y+Z)^2)
  have iff1 : (W-X)^2 ≠ (Y+Z)^2 ↔ W ≠ X+Y+Z ∧ X ≠ W+Y+Z := by
    rw [Ne,sq_eq_sq_iff_eq_or_eq_neg,not_or]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> intro H
    · exact a (by linarith)
    · exact b (by linarith)
    · exact a (by linarith)
    · exact b (by linarith)
  have iff2 : (Y-Z)^2 ≠ (W+X)^2 ↔ Y ≠ W+X+Z ∧ Z ≠ W+X+Y := by
    rw [Ne,sq_eq_sq_iff_eq_or_eq_neg,not_or]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> intro H
    · exact a (by linarith)
    · exact b (by linarith)
    · exact a (by linarith)
    · exact b (by linarith)
  rw [iff1,iff2,and_assoc] at E
  rw [← E]
  constructor
  · rintro ⟨U,hu,h⟩
    exact ⟨4*U,by positivity,by rw [← section_tilt,discriminant,h,mul_zero]⟩
  · rintro ⟨k,hk,h⟩
    have H := discriminant W X Y Z (k/4)
    rw [section_tilt,show 4*(k/4) = k by ring,h] at H
    exact ⟨k/4,by positivity,by linarith⟩

/-- The two diagonal intervals just touch. The shared endpoint is a
double root of the untilted polynomial, with a negative quadratic term. -/
private theorem flat_contact {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a < c) (hbd : b < d) (h : ¬ (a ≠ d ∧ b ≠ c)) :
    ∃ z, 0 < z ∧ (tilt a b c d (4*0)).eval z = 0 ∧
        (tilt a b c d (4*0)).slope z = 0 ∧ ((tilt a b c d (4*0)).shift z).c < 0 := by
  by_cases e : a = d
  · subst d
    refine ⟨a,hb.trans_lt hbd,by simp [tilt_eval],by simp [tilt_slope],?_⟩
    simp only [Monic.shift,tilt]
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hbd) (sub_neg.mpr hac)]
  · have eq : b = c := Classical.byContradiction fun ne ↦ h ⟨e,ne⟩
    subst c
    refine ⟨b,ha.trans_lt hac,by simp [tilt_eval],by simp [tilt_slope],?_⟩
    simp only [Monic.shift,tilt]
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hac) (sub_neg.mpr hbd)]

/-- **Complete real factorization for every positive quadruple.**
The largest root is always simple. It is zero on the four flat boundaries
and positive everywhere else, including strictly infeasible inputs.
The other three roots are nonpositive and strictly below the largest. -/
theorem full_signature {W X Y Z : ℝ} (hw : 0 < W) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) :
    ∃ U P Q R : ℝ, 0 ≤ U ∧
      (0 < U ↔ W ≠ X+Y+Z ∧ X ≠ W+Y+Z ∧ Y ≠ W+X+Z ∧ Z ≠ W+X+Y) ∧
      P ≤ 0 ∧ Q ≤ 0 ∧ R ≤ 0 ∧ P < U ∧ Q < U ∧ R < U ∧
      ∀ t : ℝ, heronQuartic W X Y Z t = 27*(t-U)*(t-P)*(t-Q)*(t-R) := by
  let a := (W-X)^2
  let b := (Y-Z)^2
  let c := (W+X)^2
  let d := (Y+Z)^2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hac : a < c := by unfold a c; nlinarith
  have hbd : b < d := by unfold b d; nlinarith
  have hc := ha.trans_lt hac
  have hd := hb.trans hbd.le
  have D (u : ℝ) : (tilt a b c d (4*u)).disc = 6912 * heronQuartic W X Y Z u := by
    rw [← discriminant,section_tilt]
  rw [← positive_iff hw hx hy hz]
  by_cases h : ∃ U, 0 < U ∧ heronQuartic W X Y Z U = 0
  · obtain ⟨U,hu,he⟩ := h
    obtain ⟨P,Q,R,hp,hq,hr,F⟩ :=
      Spectrum.factor_level ha hb hc hd hu (by rw [D,he,mul_zero])
    refine ⟨U,P,Q,R,hu.le,iff_of_true hu ⟨U,hu,he⟩,hp,hq,hr,
      hp.trans_lt hu,hq.trans_lt hu,hr.trans_lt hu,fun t ↦ ?_⟩
    have e := D t
    rw [F] at e
    linear_combination -e/6912
  · have none : ¬ (∃ k : ℝ, 0 < k ∧ (tilt a b c d k).disc = 0) := by
      rintro ⟨k,hk,hk'⟩
      have e := D (k/4)
      rw [show 4*(k/4) = k by ring,hk'] at e
      exact h ⟨k/4,by positivity,by linarith only [e]⟩
    obtain ⟨z,hz',he,hs,hc'⟩ := flat_contact ha hb hac hbd
      (mt (tilt_exists ha hb hac hbd).mpr none)
    obtain ⟨P,Q,R,hp,hq,hr,np,nq,nr,F⟩ :=
      Spectrum.factor_contact ha hb hc hd hz' he hs hc'
        (fun t ht et ↦ (none ⟨4*t,by positivity,et⟩).elim)
    refine ⟨0,P,Q,R,le_rfl,iff_of_false (lt_irrefl _) h,hp,hq,hr,
      hp.lt_of_ne np,hq.lt_of_ne nq,hr.lt_of_ne nr,fun t ↦ ?_⟩
    have e := D t
    rw [F] at e
    linear_combination -e/6912

end Atlas.Blue
