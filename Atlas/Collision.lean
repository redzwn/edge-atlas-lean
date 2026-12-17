module

public import Atlas.Quartic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp

/-!
# Tilting a real-rooted quartic

Subtract k·t from a monic quartic with four nonnegative roots. For k > 0
there is one simple root on the left and another on the right. If the
discriminant vanishes, the other two meet between the extremes. This
forces a single possible positive tilt. Zero and repeated starting
roots are explicitly allowed.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue

def tilt (a b c d k : ℝ) : Monic :=
  ⟨-(a+b+c+d), a*b+a*c+a*d+b*c+b*d+c*d, -(a*b*c+a*b*d+a*c*d+b*c*d)-k, a*b*c*d⟩

theorem tilt_eval (a b c d k t : ℝ) : (tilt a b c d k).eval t =
    (t-a)*(t-b)*(t-c)*(t-d)-k*t := by simp only [Monic.eval, tilt]; ring

theorem tilt_slope (a b c d k t : ℝ) : (tilt a b c d k).slope t =
    (t-b)*(t-c)*(t-d) + (t-a)*(t-c)*(t-d) +
    (t-a)*(t-b)*(t-d) + (t-a)*(t-b)*(t-c) - k := by simp only [Monic.slope, tilt]; ring

def lo (a b c d : ℝ) := min (min a b) (min c d)
def hi (a b c d : ℝ) := max (max a b) (max c d)

private theorem endpoint_eval (a b c d k : ℝ) :
    (tilt a b c d k).eval (lo a b c d) = -k * lo a b c d ∧
    (tilt a b c d k).eval (hi a b c d) = -k * hi a b c d := by
  rw [tilt_eval, tilt_eval]
  constructor
  · rcases min_choice (min a b) (min c d) with e|e <;> unfold lo <;> rw [e]
    · rcases min_choice a b with h|h <;> simp [h]
    · rcases min_choice c d with h|h <;> simp [h]
  · rcases max_choice (max a b) (max c d) with e|e <;> unfold hi <;> rw [e]
    · rcases max_choice a b with h|h <;> simp [h]
    · rcases max_choice c d with h|h <;> simp [h]

private theorem left_slope {a b c d k t : ℝ} (hk : 0 < k) (ht : t ≤ lo a b c d) :
    (tilt a b c d k).slope t < 0 := by
  simp only [lo, le_min_iff] at ht
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := ht
  have H (x y z : ℝ) (hx : t ≤ x) (hy : t ≤ y) (hz : t ≤ z) :
      (t-x)*(t-y)*(t-z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx)
      (sub_nonpos.mpr hy)) (sub_nonpos.mpr hz)
  rw [tilt_slope]
  linarith only [hk, H b c d hb hc hd, H a c d ha hc hd, H a b d ha hb hd, H a b c ha hb hc]

private theorem right_slope {a b c d k t : ℝ} (ha : 0 ≤ a)
    (ht : hi a b c d < t) (he : (tilt a b c d k).eval t = 0) :
    0 < (tilt a b c d k).slope t := by
  simp only [hi, max_lt_iff] at ht
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := ht
  have h0 := ha.trans_lt h1
  have hb : 0 < t-b := sub_pos.mpr h2
  have hc : 0 < t-c := sub_pos.mpr h3
  have hd : 0 < t-d := sub_pos.mpr h4
  have hn : 0 < t-a := sub_pos.mpr h1
  have e : k ≤ (t-b)*(t-c)*(t-d) := by
    rw [tilt_eval] at he
    apply le_of_mul_le_mul_left _ h0
    linarith only [he, mul_nonneg ha (mul_pos (mul_pos hb hc) hd).le]
  rw [tilt_slope]
  linarith only [e, mul_pos (mul_pos hn hc) hd, mul_pos (mul_pos hn hb) hd,
    mul_pos (mul_pos hn hb) hc]

private theorem far_right {a b c d k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) :
    ∃ r : ℝ, hi a b c d < r ∧ 0 < (tilt a b c d k).eval r := by
  let m := hi a b c d
  have H : a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m := by
    have e : hi a b c d ≤ m := le_rfl
    simp only [hi, max_le_iff] at e
    exact ⟨e.1.1,e.1.2,e.2⟩
  obtain ⟨h1,h2,h3,h4⟩ := H
  let r := 2*m+2*k+2
  have h : m < r/2 := by unfold r; linarith
  have hr : 0 < r := by linarith
  have e1 : r/2 < r-a := by linarith
  have e2 : 2*k < r-b := by unfold r; linarith
  have e3 : 1 < r-c := by unfold r; linarith
  have e4 : 1 < r-d := by unfold r; linarith
  refine ⟨r, show m < r by linarith, ?_⟩
  rw [tilt_eval, sub_pos]
  calc
    k*r = r/2*(2*k)*1*1 := by ring
    _ < (r-a)*(r-b)*(r-c)*(r-d) := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (mul_lt_mul e1 e2.le (by positivity) (by linarith)) one_pos) one_pos |>.trans_le
          (mul_le_mul (mul_le_mul_of_nonneg_left e3.le
            (mul_pos (by linarith) (by linarith)).le) e4.le zero_le_one
            (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).le)

theorem strong_contact {a b c d k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 < hi a b c d) (hk : 0 < k) (hz : (tilt a b c d k).disc = 0) :
    (∀ t, lo a b c d ≤ t → t ≤ hi a b c d → (tilt a b c d k).eval t ≤ 0) ∧
    ∃ t, lo a b c d < t ∧ t ≤ hi a b c d ∧ (tilt a b c d k).eval t = 0 ∧
      (tilt a b c d k).slope t = 0 ∧ ((tilt a b c d k).shift t).c < 0 := by
  let f := tilt a b c d k
  have L : 0 ≤ lo a b c d := le_min (le_min ha hb) (le_min hc hd)
  have LH : lo a b c d ≤ hi a b c d :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have C : Continuous f.eval := by unfold Monic.eval; fun_prop
  have f0 : 0 ≤ f.eval 0 := by simp [Monic.eval, f, tilt]; positivity
  obtain ⟨e1,e2⟩ := endpoint_eval a b c d k
  have fl : f.eval (lo a b c d) ≤ 0 := e1.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hk.le) L)
  have fr : f.eval (hi a b c d) ≤ 0 := e2.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hk.le) (L.trans LH))
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc' L C.continuousOn ⟨fl,f0⟩
  obtain ⟨R,hR,hr⟩ := far_right (b := b) (c := c) (d := d) ha hk
  obtain ⟨r,hr',er⟩ := intermediate_value_Icc hR.le C.continuousOn ⟨fr,hr.le⟩
  have ht : hi a b c d < r := by
    apply hr'.1.lt_of_ne
    intro e
    rw [← e] at er
    exact (e2.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) hm)).ne er
  obtain ⟨z,fac,ez,sz⟩ := f.collision l r el er (lt_of_le_of_lt (hl.2.trans LH) ht)
    (left_slope hk hl.2).ne (right_slope ha ht er).ne' hz
  constructor
  · intro t h1 h2
    rw [fac]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hl.2.trans h1)) (sub_nonpos.mpr (h2.trans ht.le))) (sq_nonneg _)
  · have lz : lo a b c d < z := lt_of_not_ge (fun e ↦ (left_slope hk e).ne sz)
    have zr : z ≤ hi a b c d := le_of_not_gt (fun e ↦ (right_slope ha e ez).ne' sz)
    refine ⟨z,lz,zr,ez,sz,?_⟩
    have coeff : (f.shift z).c = (z-l)*(z-r) := by
      simp only [Monic.shift]
      have h1 := fac (z+1)
      have h2 := fac (z-1)
      unfold Monic.eval at h1 h2 ez
      linear_combination (h1+h2)/2 - ez
    rw [coeff]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hl.2.trans_lt lz)) (sub_neg.mpr (zr.trans_lt ht))

theorem contact {a b c d k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 < hi a b c d) (hk : 0 < k) (hz : (tilt a b c d k).disc = 0) :
    (∀ t, lo a b c d ≤ t → t ≤ hi a b c d → (tilt a b c d k).eval t ≤ 0) ∧
    ∃ t, lo a b c d < t ∧ t ≤ hi a b c d ∧ (tilt a b c d k).eval t = 0 := by
  obtain ⟨n,t,hl,hr,e,_,_⟩ := strong_contact ha hb hc hd hm hk hz
  exact ⟨n,t,hl,hr,e⟩

end Atlas.Blue
