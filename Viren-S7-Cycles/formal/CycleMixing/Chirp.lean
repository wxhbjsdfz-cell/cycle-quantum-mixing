import CycleMixing.Even
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
Paper V. An even quadratic phase and its autocorrelation on the actual finite group.
The Fourier sum and autocorrelation are unnormalized. Perturbations of the spectral
angles are real. We include the derivative before imposing evenness.
-/

noncomputable section
namespace CycleMixing
open Finset Real ComplexConjugate
variable {n : ℕ} [NeZero n]

def chirp (a j : ZMod n) : ℂ := omega (a*j^2)
def tilt (a : ZMod n) (v : ZMod n → ℝ) (t : ℝ) (j : ZMod n) : ℂ :=
  chirp a j * wave (t * v j)
def realFourier (v : ZMod n → ℝ) (k : ZMod n) : ℂ :=
  ∑ j, (v j : ℂ) * omega (j*k)
def chirpFactor (a r : ZMod n) : ℂ :=
  (omega (-(a*r^2)) - omega (a*r^2)) * Complex.I

theorem chirp_ratio (a j r : ZMod n) :
    chirp a (j+r) * conj (chirp a j) = omega (a*r^2) * omega (j*(2*a*r)) := by
  rw [chirp, chirp, ← omega_sub, ← omega_add]
  congr 1
  ring

theorem chirp_corr (a r : ZMod n) :
    corr (chirp a) r = omega (a*r^2) * (if 2*a*r=0 then (n:ℂ) else 0) := by
  unfold corr
  simp_rw [chirp_ratio, ← mul_sum, orthogonality]

theorem shift_chirp (a r : ZMod n) (v : ZMod n → ℝ) :
    (∑ j, chirp a (j+r) * conj (chirp a j) * (v (j+r):ℂ)) =
      omega (-(a*r^2)) * realFourier v (2*a*r) := by
  unfold realFourier
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight r)
  intro j
  rw [chirp_ratio, Equiv.coe_addRight, ← omega_add]
  rw [show a*r^2+j*(2*a*r) = -(a*r^2)+(j+r)*(2*a*r) by ring, omega_add]
  ring

theorem chirp_derivative (a r : ZMod n) (v : ZMod n → ℝ) :
    HasDerivAt (fun t => corr (tilt a v t) r)
      (chirpFactor a r * realFourier v (2*a*r)) 0 := by
  have hd (j : ZMod n) :
      HasDerivAt (fun t => tilt a v t (j+r) * conj (tilt a v t j))
        ((chirp a (j+r) * conj (chirp a j) * (v (j+r):ℂ) -
          chirp a (j+r) * conj (chirp a j) * (v j:ℂ)) * Complex.I) (0:ℝ) := by
    have hm (t : ℝ) : tilt a v t (j+r) * conj (tilt a v t j) =
        chirp a (j+r) * conj (chirp a j) * wave (t*(v (j+r)-v j)) := by
      unfold tilt
      rw [map_mul, mul_sub, wave_sub]
      ring
    simp_rw [hm]
    have du := (((hasDerivAt_id' (0:ℝ)).mul_const (v (j+r)-v j)).ofReal_comp.mul_const
      Complex.I).cexp.const_mul (chirp a (j+r) * conj (chirp a j))
    simp only [zero_mul, one_mul, Complex.ofReal_zero, Complex.exp_zero, Complex.ofReal_sub] at du
    unfold wave
    convert! du using 1
    ring
  have hb : (∑ j, chirp a (j+r) * conj (chirp a j) * (v j:ℂ)) =
      omega (a*r^2) * realFourier v (2*a*r) := by
    unfold realFourier
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [chirp_ratio]
    ring
  unfold corr
  have main := HasDerivAt.fun_sum (u := univ) (fun j _ => hd j)
  rw [← sum_mul, sum_sub_distrib, shift_chirp, hb] at main
  convert! main using 1
  unfold chirpFactor
  ring

theorem mode_fourier (l k : ZMod n) :
    realFourier (fun j => mode (l*j)) k =
      (if k+l=0 then (n:ℂ) else 0) + (if k-l=0 then (n:ℂ) else 0) := by
  have hm (z : ZMod n) : (mode z : ℂ) = omega z + omega (-z) := by
    have e : omega (-z) = conj (omega z) := by simpa using omega_sub (0:ZMod n) z
    rw [e]
    have w : (omega z).re = Real.cos (2*π*z.val/n) := wave_re _
    unfold mode
    apply Complex.ext
    · rw [Complex.ofReal_re, Complex.add_re, Complex.conj_re, w, two_mul]
    · rw [Complex.ofReal_im, Complex.add_im, Complex.conj_im, add_neg_cancel]
  unfold realFourier
  simp_rw [hm, add_mul, ← omega_add,
    show ∀ j : ZMod n, l*j+j*k=j*(k+l) by intro; ring,
    show ∀ j : ZMod n, -(l*j)+j*k=j*(k-l) by intro; ring]
  rw [sum_add_distrib, orthogonality, orthogonality]

theorem mode_derivative (a r l : ZMod n) :
    HasDerivAt (fun t => corr (tilt a (fun j => mode (l*j)) t) r)
      (chirpFactor a r *
        ((if 2*a*r+l=0 then (n:ℂ) else 0) + (if 2*a*r-l=0 then (n:ℂ) else 0))) 0 := by
  rw [← mode_fourier]
  exact chirp_derivative _ _ _

variable [Fact (Nat.Prime n)]

theorem prime_chirp (hn : 3 ≤ n) {a r : ZMod n} (ha : a ≠ 0) (hr : r ≠ 0) :
    corr (chirp a) r = 0 ∧ chirpFactor a r ≠ 0 := by
  have ht : (2 : ZMod n) ≠ 0 := by
    have h := ZMod.natCast_eq_zero_iff 2 n
    rw [Nat.cast_ofNat] at h
    exact fun h0 => (not_le.mpr hn) (Nat.le_of_dvd (by decide) (h.mp h0))
  constructor
  · rw [chirp_corr, if_neg (mul_ne_zero (mul_ne_zero ht ha) hr), mul_zero]
  apply mul_ne_zero _ Complex.I_ne_zero
  intro eq
  have h : a*r^2 - -(a*r^2) ≠ 0 := by
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero ht (mul_ne_zero ha (pow_ne_zero _ hr))
  apply omega_ne h
  have ex := sub_eq_zero.mp eq
  rw [omega_sub, ex]
  rw [← omega_sub, sub_self, omega_zero]

#print axioms chirp_corr
#print axioms chirp_derivative
#print axioms mode_derivative
#print axioms prime_chirp
end CycleMixing
