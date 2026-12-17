module

public import Atlas.Form

/-!
# A discriminant hidden in Blue's Heron quartic

The quartic in *U* from §3, equation (3.1), of Blue's “Heron-like
Hedronometric Results for Tetrahedral Volume” is a scaled discriminant
of a different quartic in *t*. We normalize the discriminant as J²−4I³,
i.e. −27 times the usual one. The argument needs no division by a
difference of areas.
-/

@[expose] public section
noncomputable section
namespace Atlas.Blue

/-- Coefficients of t⁴ + b t³ + c t² + d t + e. -/
structure Monic where
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Monic

def eval (f : Monic) (t : ℝ) := t^4 + f.b*t^3 + f.c*t^2 + f.d*t + f.e
def slope (f : Monic) (t : ℝ) := 4*t^3 + 3*f.b*t^2 + 2*f.c*t + f.d

def I (f : Monic) := 12*f.e - 3*f.b*f.d + f.c^2
def J (f : Monic) := 72*f.c*f.e + 9*f.b*f.c*f.d - 27*f.d^2 - 27*f.b^2*f.e - 2*f.c^3
def disc (f : Monic) := f.J^2 - 4*f.I^3

def shift (f : Monic) (l : ℝ) : Monic :=
  ⟨f.b+4*l, f.c+3*f.b*l+6*l^2, f.slope l, f.eval l⟩

theorem shift_eval (f : Monic) (l t : ℝ) : (f.shift l).eval t = f.eval (l+t) := by
  simp only [shift, eval, slope]; ring

theorem shift_slope (f : Monic) (l t : ℝ) : (f.shift l).slope t = f.slope (l+t) := by
  simp only [shift, slope]; ring

theorem shift_disc (f : Monic) (l : ℝ) : (f.shift l).disc = f.disc := by
  have i : (f.shift l).I = f.I := by simp only [I, shift, slope, eval]; ring
  have j : (f.shift l).J = f.J := by simp only [J, shift, slope, eval]; ring
  rw [disc, i, j, disc]

theorem disc_zero {f : Monic} {t : ℝ} (ht : f.eval t = 0) (hs : f.slope t = 0) :
    f.disc = 0 := by
  rw [← shift_disc f t]
  simp only [disc, I, J, shift, ht, hs]
  ring

private def splitForm (h p q : ℝ) : Monic := ⟨p-h, q-h*p, -h*q, 0⟩

private theorem split_disc (h p q : ℝ) : (splitForm h p q).disc =
    -27*h^2*q^2*(h^2+p*h+q)^2*(p^2-4*q) := by
  simp only [disc, I, J, splitForm]
  ring

/-- With two simple exterior roots the only possible collision is the
remaining quadratic collapsing to a square. -/
theorem collision (f : Monic) (l r : ℝ) (hl : f.eval l = 0) (hr : f.eval r = 0)
    (hlt : l < r) (sl : f.slope l ≠ 0) (sr : f.slope r ≠ 0) (hd : f.disc = 0) :
    ∃ z : ℝ, (∀ t, f.eval t = (t-l)*(t-r)*(t-z)^2) ∧ f.eval z = 0 ∧ f.slope z = 0 := by
  let g := f.shift l
  let h := r-l
  have hh : h ≠ 0 := (sub_pos.mpr hlt).ne'
  let p := g.b+h
  let q := g.c+h*p
  have ge : g.e = 0 := hl
  have gh : g.eval h = 0 := by
    rw [show g = f.shift l from rfl, shift_eval, show l+h = r by unfold h; ring, hr]
  have gd : g.d = -h*q := by
    apply mul_left_cancel₀ hh
    simp only [eval, ge] at gh
    unfold q p
    linear_combination gh
  have eq : g = splitForm h p q := by
    unfold splitForm q p
    rw [add_sub_cancel_right, add_sub_cancel_right]
    change g = ⟨g.b, g.c, -h*q, 0⟩
    rw [← gd, ← ge]
  have hq : q ≠ 0 := by
    intro e
    apply sl
    change g.d = 0
    rw [gd, e, mul_zero]
  have hr' : h^2+p*h+q ≠ 0 := by
    intro e
    apply sr
    rw [← show l+h = r by unfold h; ring, ← shift_slope]
    change g.slope h = 0
    rw [eq]
    simp only [slope, splitForm]
    linear_combination h * e
  rw [← shift_disc f l] at hd
  change g.disc = 0 at hd
  rw [eq, split_disc] at hd
  have H := (mul_eq_zero.mp hd).resolve_left (by positivity)
  have he (t : ℝ) : f.eval t = (t-l)*(t-r)*(t-(l-p/2))^2 := by
    have e : f.eval t = g.eval (t-l) := by simp [g, shift_eval]
    rw [e, eq]
    simp only [eval, splitForm]
    dsimp only [h]
    linear_combination -((t-l)*(t-r)/4) * H
  refine ⟨l-p/2,he,by rw [he]; ring,?_⟩
  rw [sub_eq_add_neg, ← shift_slope]
  change g.slope (-(p/2)) = 0
  rw [eq]
  simp only [slope, splitForm]
  linear_combination ((p+h)/4) * H

end Monic

/-- Exactly the coefficients in equation (3.1), grouped by elementary
symmetric functions of the squared face areas. -/
def poly (a b c d U : ℝ) : ℝ :=
  let f := 4*b-a^2
  27*U^4 + U^3*(f*a + 8*(4*a*b-27*c)) -
    U^2*(f^2*b + 12*f*(3*a*c-28*d) - 48*(9*c^2-16*b*d)) +
    U*(f^3*c + 40*f^2*a*d - 576*f*c*d + 1536*a*d^2) - d*(f^2-64*d)^2

def heronQuartic (W X Y Z U : ℝ) :=
  let w := W^2
  let x := X^2
  let y := Y^2
  let z := Z^2
  poly (w+x+y+z) (w*x+w*y+w*z+x*y+x*z+y*z) (w*x*y+w*x*z+w*y*z+x*y*z) (w*x*y*z) U

def sectionPoly (w x y z U : ℝ) : Monic :=
  ⟨-2*(w+x+y+z), (w-x)^2+(y-z)^2+4*(w+x)*(y+z),
    -2*((w+x)*(y-z)^2+(y+z)*(w-x)^2) - 4*U, (w-x)^2*(y-z)^2⟩

theorem section_eval (W X Y Z U t : ℝ) :
    (sectionPoly (W^2) (X^2) (Y^2) (Z^2) U).eval t =
      (t-(W-X)^2)*(t-(Y-Z)^2)*(t-(W+X)^2)*(t-(Y+Z)^2) - 4*U*t := by
  simp only [Monic.eval, sectionPoly]; ring

private def invI (a b d U : ℝ) := (4*b-a^2)^2 + 192*d - 24*a*U
private def invJ (a b c d U : ℝ) :=
  let f := 4*b-a^2
  2*f^3 - 1152*f*d - 72*U*a*f + 1728*U*c - 432*U^2

private theorem factor (a b c d U : ℝ) :
    (invJ a b c d U)^2 - 4*(invI a b d U)^3 = 6912 * poly a b c d U := by
  unfold invJ invI poly; ring

set_option maxHeartbeats 600000 in
theorem discriminant (W X Y Z U : ℝ) :
    (sectionPoly (W^2) (X^2) (Y^2) (Z^2) U).disc = 6912 * heronQuartic W X Y Z U := by
  unfold heronQuartic
  dsimp only
  rw [← factor, Monic.disc]
  congr 2
  · simp only [Monic.J, sectionPoly, invJ]; ring
  · congr 1
    simp only [Monic.I, sectionPoly, invI]; ring

end Atlas.Blue
