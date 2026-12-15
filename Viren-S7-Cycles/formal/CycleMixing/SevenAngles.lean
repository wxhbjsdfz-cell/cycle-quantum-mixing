import CycleMixing.SevenInt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Isolate the three eigenvalues algebraically. Enclose six one-step
cosines by a Taylor bound for the complex exponential. -/

noncomputable section
namespace CycleMixing.Seven
open Finset Real ComplexConjugate

def X := mode (1 : ZMod 7)
def Y := mode (2 : ZMod 7)
def Z := mode (3 : ZMod 7)
def θ := 2*π/7

theorem sum7 (f : ZMod 7 → ℝ) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  rw [← (ZMod.finEquiv 7).toEquiv.sum_comp]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

theorem z0 : mode (0 : ZMod 7) = 2 := by simp [mode]
theorem z4 : mode (4 : ZMod 7) = Z := by rw [show (4 : ZMod 7) = -3 by decide, mode_neg]; rfl
theorem z5 : mode (5 : ZMod 7) = Y := by rw [show (5 : ZMod 7) = -2 by decide, mode_neg]; rfl
theorem z6 : mode (6 : ZMod 7) = X := by rw [show (6 : ZMod 7) = -1 by decide, mode_neg]; rfl

theorem trace : X + Y + Z = -1 := by
  have h : ∑ j : ZMod 7, omega j = 0 := by
    simpa [show (1 : ZMod 7) ≠ 0 by decide] using orthogonality (1 : ZMod 7)
  have r : ∑ j : ZMod 7, mode j = 0 := by
    have k : ∑ j : ZMod 7, (mode j : ℂ) = 0 := by
      simp_rw [← omega_mode]
      rw [sum_add_distrib, ← map_sum, h, map_zero, zero_add]
    exact_mod_cast k
  rw [sum7, z0, z4, z5, z6] at r
  change 2 + (X + (Y + (Z + (Z + (Y + X))))) = 0 at r
  linarith

theorem alg : 1 < X ∧ Y = X^2-2 ∧ X^3 + X^2 - 2*X - 1 = 0 := by
  have u : X = 2 * cos θ := by rw [X, mode, show (1 : ZMod 7).val = 1 by decide]; norm_num [θ]
  have h : cos (π/3) < cos θ := by
    unfold θ
    apply Real.strictAntiOn_cos
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have v : Y = X^2-2 := by
    rw [Y, mode, show (2:ZMod 7).val = 2 by decide, u]
    norm_num [show 2*π*2/7 = 2*θ by unfold θ; ring, cos_two_mul]
    ring
  have w : Z = X^3-3*X := by
    rw [Z, mode, show (3:ZMod 7).val = 3 by decide, u]
    norm_num [show 2*π*3/7 = 3*θ by unfold θ; ring, cos_three_mul]
    ring
  rw [cos_pi_div_three] at h
  exact ⟨by linarith, v, by linarith [trace]⟩

theorem bounds :
    1.2469796037174670 < X ∧ X < 1.2469796037174671 ∧
    -0.445041867912630 < Y ∧ Y < -0.445041867912628 ∧
    -1.801937735804840 < Z ∧ Z < -1.801937735804837 := by
  obtain ⟨p,y,h⟩ := alg
  let f (x : ℝ) := x^3 + x^2 - 2*x - 1
  have m (u v : ℝ) (hu : 1 ≤ u) (hv : u ≤ v) : f u ≤ f v := by
    have b : 0 ≤ v^2+u*v+u^2+v+u-2 := by nlinarith
    unfold f
    linarith [mul_nonneg (sub_nonneg.mpr hv) b]
  have a : 1.2469796037174670 < X := by
    by_contra! e
    have k := m _ _ p.le e
    unfold f at k
    norm_num at k
    linarith
  have b : X < 1.2469796037174671 := by
    by_contra! e
    have k := m _ _ (by norm_num) e
    unfold f at k
    norm_num at k
    linarith
  have c : -0.445041867912630 < Y := by nlinarith
  have d : Y < -0.445041867912628 := by nlinarith
  exact ⟨a,b,c,d, by linarith [trace], by linarith [trace]⟩

def taylor (x : ℝ) := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320

theorem taylor_bound (x : ℝ) (hp : |x| ≤ 1/10) :
    |cos x - taylor x| ≤ 1/10^16 := by
  have H := Complex.exp_bound' (x := (x:ℂ)*Complex.I) (n:=10)
    (by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs]
        norm_num
        linarith)
  have E : (∑ i ∈ range 10, ((x:ℂ)*Complex.I)^i / i.factorial).re = taylor x := by
    simp only [sum_range_succ, sum_range_zero, mul_pow, Nat.factorial_succ, Nat.factorial_zero]
    have i5 : Complex.I^5 = Complex.I := by rw [pow_succ]; norm_num
    have i6 : Complex.I^6 = -1 := by rw [pow_succ, i5]; norm_num
    have i7 : Complex.I^7 = -Complex.I := by rw [pow_succ, i6]; norm_num
    have i8 : Complex.I^8 = 1 := by rw [pow_succ, i7]; norm_num
    have i9 : Complex.I^9 = Complex.I := by rw [pow_succ, i8]; norm_num
    norm_num [i5, i6, i7, i8, i9, Complex.div_re, Complex.mul_re, Complex.mul_im,
      Complex.normSq_apply, ← Complex.ofReal_pow, taylor]
    ring
  have h := le_trans (Complex.abs_re_le_norm _) H
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, E, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, norm_eq_abs] at h
  refine h.trans ?_
  have he : |x|^10 ≤ (1/10:ℝ)^10 := by gcongr
  norm_num [Nat.factorial] at he ⊢
  linarith

def Close (v : ℝ) (p : ℤ) : Prop := |cos (v/42) - (p:ℝ)/D| ≤ 1/10^14

theorem enclose (v : ℝ) (p : ℤ) (r : ℝ)
    (h : |v/42-r| ≤ 1/10^15) (hr : |r| ≤ 1/10)
    (hp : |taylor r - (p:ℝ)/D| ≤ 1/10^15) : Close v p := by
  have a := (abs_cos_sub_cos_le (v/42) r).trans h
  have b := taylor_bound r hr
  unfold Close
  rw [abs_le] at a b hp ⊢
  constructor <;> linarith

theorem six :
    Close (2-X) p01 ∧ Close (2-Y) p02 ∧ Close (2-Z) p03 ∧
    Close (X-Y) p12 ∧ Close (X-Z) p13 ∧ Close (Y-Z) p23 := by
  obtain ⟨a,b,c,d,e,f⟩ := bounds
  refine ⟨enclose _ _ 0.0179290570543460 ?_ ?_ ?_,
    enclose _ _ 0.0582152825693483 ?_ ?_ ?_,
    enclose _ _ 0.0905223270429723 ?_ ?_ ?_,
    enclose _ _ 0.0402862255150023 ?_ ?_ ?_,
    enclose _ _ 0.0725932699886263 ?_ ?_ ?_,
    enclose _ _ 0.0323070444736240 ?_ ?_ ?_⟩ <;>
    norm_num [abs_le, taylor, D, p01,p02,p03,p12,p13,p23] <;>
    constructor <;> linarith

#print axioms bounds
#print axioms taylor_bound
#print axioms six
end CycleMixing.Seven
