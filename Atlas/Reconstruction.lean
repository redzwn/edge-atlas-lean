module

public import Atlas.Realization
public import Atlas.Yetter

/-!
# Seven areas, one constraint, six degrees of freedom

Crane–Yetter reconstruction by a dual Gram matrix, cf. Havel, Part I.
The four face readings are followed by the cuts parallel to 01, 02, 03.
A minus sign on the three cut entries turns Yetter's identity into zero sum.
-/

@[expose] public section
noncomputable section
namespace Atlas
open Affine
open scoped Congruent
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]
variable {W Q : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MetricSpace Q]
  [NormedAddTorsor W Q]

abbrev Readings := Fin 7 → ℝ

def areas (s : Simplex ℝ P 3) : Readings :=
  ![face s 0, face s 1, face s 2, face s 3, cutX s, cutY s, cutZ s]

theorem areas_nonneg (s : Simplex ℝ P 3) (i : Fin 7) : 0 ≤ areas s i := by
  fin_cases i
  · exact (face_pos s 0).le
  · exact (face_pos s 1).le
  · exact (face_pos s 2).le
  · exact (face_pos s 3).le
  all_goals exact Real.sqrt_nonneg _

def signed (a : Readings) : Readings :=
  fun i ↦ (if i.val < 4 then 4 else -16) * a i ^ 2

theorem signed_inj {a b : Readings} {i : Fin 7} (ha : 0 ≤ a i) (hb : 0 ≤ b i) :
    signed a i = signed b i ↔ a i = b i := by
  have hn : (if i.val < 4 then 4 else -16 : ℝ) ≠ 0 := by split <;> norm_num
  rw [signed, signed, mul_right_inj' hn, pow_left_inj₀ ha hb two_ne_zero]

def Form.code (d : Form) : Readings :=
  ![d.total, d.x, d.y, d.z, -(d.y+d.z+2*d.p), -(d.x+d.z+2*d.q), -(d.x+d.y+2*d.r)]

def decode (m : Readings) : Form :=
  ⟨m 1, m 2, m 3, -(m 4+m 2+m 3)/2, -(m 5+m 1+m 3)/2, -(m 6+m 1+m 2)/2⟩

theorem decode_code (d : Form) : decode d.code = d := by
  ext <;> simp [decode, Form.code] <;> ring

theorem sum_code (d : Form) : ∑ i, d.code i = 0 := by
  simp [Fin.sum_univ_succ, Form.code, Form.total]
  ring

theorem code_decode (m : Readings) (h : ∑ i, m i = 0) : (decode m).code = m := by
  simp [Fin.sum_univ_succ] at h
  funext i
  fin_cases i <;> simp [decode, Form.code, Form.total] <;> linarith

theorem signed_areas (s : Simplex ℝ P 3) : signed (areas s) = (gram s).adj.code := by
  obtain ⟨a,b,c,d⟩ := face_dual s
  obtain ⟨x,y,z⟩ := cut_dual s
  funext i
  fin_cases i <;> norm_num [signed, areas, Form.code, a, b, c, d, x, y, z, neg_mul]

theorem decode_areas (s : Simplex ℝ P 3) :
    (decode (signed (areas s))).recover = gram s := by
  rw [signed_areas, decode_code, Form.recover_adj (gram_good s).2.2]

theorem sum_signed (s : Simplex ℝ P 3) : ∑ i, signed (areas s) i = 0 := by
  rw [signed_areas, sum_code]

theorem congruent_of_signed_eq {s : Simplex ℝ P 3} {t : Simplex ℝ Q 3}
    (h : signed (areas s) = signed (areas t)) : s.points ≅ t.points := by
  apply congruent_of_gram_eq
  rw [← decode_areas s, ← decode_areas t, h]

theorem last_reading {m n : Readings} (hm : ∑ i, m i = 0) (hn : ∑ i, n i = 0)
    (k : Fin 7) (h : ∀ i, i ≠ k → m i = n i) : m = n := by
  have H : ∑ i, (m i - n i) = m k - n k := by
    refine Finset.sum_eq_single k (fun i _ hik ↦ sub_eq_zero.mpr (h i hik)) ?_
    simp
  rw [Finset.sum_sub_distrib, hm, hn, sub_self] at H
  funext i
  by_cases hi : i = k
  · exact hi ▸ sub_eq_zero.mp H.symm
  · exact h i hi

/-- **Any six of seven ordinary areas suffice**, even across ambient spaces.
The same reading must be omitted in both labelled configurations. -/
theorem six_areas (s : Simplex ℝ P 3) (t : Simplex ℝ Q 3) (k : Fin 7)
    (h : ∀ i, i ≠ k → areas s i = areas t i) : s.points ≅ t.points := by
  apply congruent_of_signed_eq
  apply last_reading (sum_signed s) (sum_signed t) k
  exact fun i hi ↦ (signed_inj (areas_nonneg s i) (areas_nonneg t i)).mpr (h i hi)

/-- **Existence test.** Nonnegative data come from an actual tetrahedron
exactly when the balance holds and the decoded matrix passes three strict
pivot tests. -/
theorem areas_iff (a : Readings) :
    (∃ t : Solid, areas t = a) ↔
      (∀ i, 0 ≤ a i) ∧ (∑ i, signed a i = 0) ∧ (decode (signed a)).Good := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨areas_nonneg t, sum_signed t, ?_⟩
    rw [signed_areas, decode_code]
    exact (gram_good t).adj_good
  · rintro ⟨ha,hb,hg⟩
    obtain ⟨t,ht⟩ := realize_dual _ hg
    refine ⟨t, ?_⟩
    have H : signed (areas t) = signed a := by rw [signed_areas, ht, code_decode _ hb]
    exact funext fun i ↦ (signed_inj (areas_nonneg t i) (ha i)).mp (congrFun H i)

end Atlas
