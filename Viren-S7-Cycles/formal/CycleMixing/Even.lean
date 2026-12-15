import CycleMixing.Odd

/-!
Paper IV. Two angular grids, the quantitative total variation estimate from the
actual evolution, and finite algebraic steps of the angular test. All statements
on the responses below hold for any n ≥ 3. Even parity is used in the analysis
of the two grids, outside this file.
-/

noncomputable section
namespace CycleMixing
open Finset Real MeasureTheory ComplexConjugate
variable {n : ℕ} [NeZero n]

def parityAngular (n : ℕ) [NeZero n] (l : ℕ) (t z : ℝ) : ℝ :=
  ∑ j : ZMod n, cos (4*t*z*sin (angle j + π*l/n))

def parityGrid (n : ℕ) [NeZero n] (μ : Measure ℝ) (l : ℕ) (z : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ t, parityAngular n l t z ∂μ

theorem grid_response (r : ZMod n) (t : ℝ) :
    response t r = parityAngular n (r.val % 2) t (node n r.val) := by
  let k : ZMod n := ↑(r.val / 2)
  have hval : k.val = r.val / 2 := ZMod.val_natCast_of_lt (by have := r.val_lt; omega)
  have ha : angle k + π*(r.val % 2 : ℕ)/n = π*r.val/n := by
    have e : (r.val:ℝ) = 2*(↑(r.val / 2):ℝ) + (↑(r.val % 2):ℝ) := by
      exact_mod_cast (show r.val = 2*(r.val/2) + r.val%2 by omega)
    unfold angle
    rw [hval]
    conv_rhs => rw [e]
    ring
  have add (i j : ZMod n) : wave (angle (i+j)) = wave (angle i + angle j) := by
    rw [wave_add]
    exact omega_add i j
  unfold response parityAngular
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  have hc : cos (angle (j+r)) = cos (angle j + angle r) := by
    simpa only [wave_re] using congrArg Complex.re (add j r)
  have hs : sin (angle (j+k)+π*(r.val % 2 : ℕ)/n) = sin (angle j + π*r.val/n) := by
    have h : wave (angle (j+k)+π*(r.val % 2 : ℕ)/n) = wave (angle j + π*r.val/n) := by
      rw [wave_add, add, ← wave_add, add_assoc, ha]
    simpa only [wave, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h
  change cos (t*(2*cos (angle (j+r))-2*cos (angle j))) =
    cos (4*t*node n r.val*sin (angle (j+k)+π*(r.val % 2 : ℕ)/n))
  rw [hc, hs, ← mul_sub, cos_sub_cos,
    show ((angle j+angle r)+angle j)/2 = angle j+π*r.val/n by unfold angle; ring,
    show ((angle j+angle r)-angle j)/2 = π*r.val/n by unfold angle; ring]
  unfold node
  rw [← cos_neg (4*t*sin (π*r.val/n)*sin (angle j+π*r.val/n))]
  congr 1
  ring

theorem parity_criterion (h : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    UAM n μ ↔ ∀ j : ℕ, 1 ≤ j → j < n → parityGrid n μ (j%2) (node n j) = 0 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [matrix_test h μ]
  simp_rw [grid_response, parityGrid, mul_eq_zero_iff_left (inv_ne_zero hn)]
  constructor
  · intro he j hj ht
    have ev := ZMod.val_natCast_of_lt ht
    have hne : (j:ZMod n) ≠ 0 := ZMod.val_pos.mp (by rw [ev]; omega)
    simpa only [ev] using he j hne
  · intro he r hr
    exact he r.val (ZMod.val_pos.mpr hr) r.val_lt

/-- A localized input at 0 and a Borel probability law on the observation time. -/
def siteLaw (μ : Measure ℝ) (a : ZMod n) : ℝ :=
  ∫ t : ℝ, Complex.normSq
    (NormedSpace.exp (((t:ℂ)*Complex.I) • adjacency n) a 0) ∂μ

def totalVariation (n : ℕ) [NeZero n] (μ : Measure ℝ) : ℝ :=
  (∑ a : ZMod n, |siteLaw μ a - 1/(n:ℝ)|) / 2

private theorem site_series (h : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ZMod n) :
    (siteLaw μ a:ℂ) = (∑ r, lawCorr μ r * omega (a*r)) / ((n:ℂ)*n) := by
  unfold siteLaw
  simp_rw [evolution h, sub_zero, Complex.normSq_div, Complex.normSq_natCast, integral_div]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, ← integral_complex_ofReal]
  simp_rw [expand_power, corr_real]
  rw [integral_finsetSum]
  · simp only [lawCorr, integral_mul_const, integral_complex_ofReal]
  · intro r _
    exact ((integrable_response μ r).ofReal).mul_const _

theorem grid_coefficient (h : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ZMod n) (hr : r ≠ 0) :
    (parityGrid n μ (r.val%2) (node n r.val) : ℂ) =
    ∑ a, (↑(siteLaw μ a - 1/(n:ℝ)) : ℂ) * conj (omega (a*r)) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : (∑ a : ZMod n, (∑ k, lawCorr μ k * omega (a*k)) * conj (omega (a*r))) =
      lawCorr μ r * n := by
    simp_rw [sum_mul, mul_assoc, ← omega_sub, ← mul_sub]
    rw [sum_comm]
    simp_rw [← mul_sum, orthogonality, sub_eq_zero]
    simp [mul_ite]
  have hr' : (∑ a, conj (omega (a*r))) = 0 := by
    rw [← map_sum, orthogonality, if_neg hr, map_zero]
  simp_rw [Complex.ofReal_sub, site_series h, sub_mul, div_mul_eq_mul_div]
  rw [sum_sub_distrib, ← sum_div, he, ← mul_sum, hr', mul_zero, sub_zero]
  unfold parityGrid lawCorr
  simp_rw [← grid_response]
  push_cast
  field_simp

theorem grid_small (h : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (j : ℕ) (hj : 1 ≤ j) (ht : j < n) :
    |parityGrid n μ (j%2) (node n j)| ≤ 2 * totalVariation n μ := by
  have ev := ZMod.val_natCast_of_lt ht
  have hne : (j:ZMod n) ≠ 0 := ZMod.val_pos.mp (by rw [ev]; omega)
  have step := grid_coefficient h μ (j:ZMod n) hne
  rw [ev] at step
  rw [← Real.norm_eq_abs, ← Complex.norm_real, step]
  refine le_trans (norm_sum_le _ _) ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, omega, wave,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold totalVariation
  linarith


theorem site_mass (h : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∑ a : ZMod n, siteLaw μ a = 1 := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hz : lawCorr μ (0:ZMod n) = (n:ℂ) := by simp [lawCorr, response, ZMod.card]
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum, Complex.ofReal_one, site_series h μ]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, orthogonality]
  simp [mul_ite, hz, hn]

theorem site_small (h : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ZMod n) :
    |siteLaw μ a - 1/(n:ℝ)| ≤ totalVariation n μ := by
  let f (j : ZMod n) := siteLaw μ j - 1/(n:ℝ)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hz : ∑ j, f j = 0 := by
    simp only [f, sum_sub_distrib, site_mass h μ, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have he : ∑ j ∈ univ.erase a, f j = -f a := by
    have hh := sum_erase_add univ f (mem_univ a)
    rw [hz] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hbound := abs_sum_le_sum_abs f (univ.erase a)
  rw [he, abs_neg] at hbound
  change |f a| ≤ (∑ j, |f j|) / 2
  rw [← add_sum_erase univ (fun j => |f j|) (mem_univ a)]
  linarith

private theorem pair_wave (x : ℝ) : wave x + wave (-x) = ↑(2*cos x) := by
  apply Complex.ext
  · simp only [Complex.add_re, wave_re, cos_neg, Complex.ofReal_re, two_mul]
  · simp only [wave, Complex.add_im, Complex.exp_ofReal_mul_I_im, sin_neg, add_neg_cancel,
      Complex.ofReal_im]

/-- One Fourier frequency of the kernel coupling the two displacements. -/
theorem displacement_kernel (k : ℕ) (u v : ℝ) :
    (wave (k*u) + (-1:ℂ)^k * wave (-(k*u))) *
    (wave (-(k*v)) + (-1:ℂ)^k * wave (k*v)) =
    ((2 * (cos (k*(u-v)) + cos (k*(π+u+v))) : ℝ) : ℂ) := by
  have hsign : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; simp
  have hcos : cos (k*(π+u+v)) = (-1:ℝ)^k * cos (k*(u+v)) := by
    rw [show (k:ℝ)*(π+u+v) = k*(u+v)+k*π by ring, cos_add_nat_mul_pi]
  calc
    _ = (wave (k*u) * wave (-(k*v)) + wave (-(k*u)) * wave (k*v)) +
        (-1:ℂ)^k * (wave (k*u) * wave (k*v) + wave (-(k*u)) * wave (-(k*v))) := by
          linear_combination (wave (-(k*u)) * wave (k*v)) * hsign
    _ = _ := by
      rw [← wave_add, ← wave_add, ← wave_add, ← wave_add,
        show (k:ℝ)*u + -(k*v) = k*(u-v) by ring,
        show -((k:ℝ)*u) + k*v = -(k*(u-v)) by ring,
        show (k:ℝ)*u + k*v = k*(u+v) by ring,
        show -((k:ℝ)*u) + -(k*v) = -(k*(u+v)) by ring, pair_wave, pair_wave, hcos]
      push_cast
      ring

theorem phase_inequality (x : ℝ) :
    cos (2*x+π/4) ≤ -1/√2+1/4+4*(cos x)^2 := by
  have ha := cos_add_cos (2*x+π/4) (π/4)
  rw [show (2*x+π/4+π/4)/2=x+π/4 by ring, show (2*x+π/4-π/4)/2=x by ring] at ha
  have he : cos (π/4) = 1/√2 := by
    rw [cos_pi_div_four]
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [he] at ha
  rw [neg_div]
  nlinarith [sq_nonneg (2*cos x - cos (x+π/4)/2), cos_sq_le_one (x+π/4)]

theorem diagonal_split (L h₀ h₁ R S x : ℝ) :
    h₀+L*h₁+R+L*S+(h₁+L*h₀+S+L*R)*cos (2*x) =
    2*(h₁+L*h₀+S+L*R)*cos x^2+(L-1)*(h₁-h₀+S-R) := by
  rw [cos_two_mul]
  ring

#print axioms site_mass
#print axioms site_small
#print axioms displacement_kernel
#print axioms phase_inequality
#print axioms diagonal_split
#print axioms grid_response
#print axioms parity_criterion
#print axioms grid_coefficient
#print axioms grid_small
end CycleMixing
