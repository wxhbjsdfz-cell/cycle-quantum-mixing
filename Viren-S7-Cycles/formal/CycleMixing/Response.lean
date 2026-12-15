import CycleMixing.Fourier
import CycleMixing.Moments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The real autocorrelation of a cycle and the explicit tests for C4 and C6. -/
noncomputable section
namespace CycleMixing
open Finset Real ComplexConjugate

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

omit [NeZero n] in
theorem wave_re (t : ℝ) : (wave t).re = cos t := Complex.exp_ofReal_mul_I_re _

theorem mode_neg (j : ZMod n) : mode (-j) = mode j := by
  have eq : omega (-j) = conj (omega j) := by
    simpa using omega_sub (0:ZMod n) j
  have re := congrArg Complex.re eq
  rw [Complex.conj_re] at re
  unfold omega at re
  rw [wave_re, wave_re] at re
  unfold mode
  rw [re]

def response (t : ℝ) (r : ZMod n) : ℝ :=
  ∑ j, cos (t * (mode (j+r)-mode j))

theorem corr_real (t : ℝ) (r : ZMod n) :
    corr (cyclePhase t) r = (response t r : ℂ) := by
  have eq : conj (corr (cyclePhase t) r) = corr (cyclePhase t) r := by
    unfold corr
    rw [map_sum]
    apply Fintype.sum_equiv ((Equiv.addRight r).trans (Equiv.neg _))
    intro j
    change conj (cyclePhase t (j+r) * conj (cyclePhase t j)) =
      cyclePhase t (-(j+r)+r) * conj (cyclePhase t (-(j+r)))
    rw [show -(j+r) + r = -j by abel]
    simp only [cyclePhase, mode_neg, map_mul, starRingEnd_self_apply, mul_comm]
  have re : (corr (cyclePhase t) r).re = response t r := by
    unfold corr response cyclePhase
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [← wave_sub, wave_re, mul_sub]
  apply Complex.ext
  · exact re
  · have im := congrArg Complex.im eq
    rw [Complex.conj_im] at im
    rw [Complex.ofReal_im]
    linarith

def Mixed (n : ℕ) [NeZero n] (w t : ι → ℝ) : Prop :=
  Flat w (fun i => @cyclePhase n (t i))

theorem mixed_iff (w t : ι → ℝ) (hw : ∑ i, w i = 1) :
    Mixed n w t ↔ ∀ r : ZMod n, r ≠ 0 → avg w (fun i => response (t i) r) = 0 := by
  have eq (r : ZMod n) :
      spectrum w (fun i => @cyclePhase n (t i)) r =
      ((avg w (fun i => response (t i) r) : ℝ):ℂ) := by
    simp only [avg, spectrum, corr_real, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Mixed, flat_iff]
  constructor
  · intro h r hr
    have e := h r
    rw [if_neg hr, eq] at e
    exact_mod_cast e
  · intro h r
    by_cases hr : r=0
    · rw [hr, if_pos rfl, spectrum_zero w t hw]
    · rw [if_neg hr, eq, h r hr]
      simp

omit [NeZero n] in
theorem sum6 (f : ZMod 6 → ℝ) :
    (∑ j, f j) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  rw [← (ZMod.finEquiv 6).toEquiv.sum_comp]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

def q₁ (x : ℝ) := 2*x^2 + 2*x - 1
def q₂ (x : ℝ) := 8*x^3 - 6*x + 1
def q₃ (x : ℝ) := 8*x^4 - 4*x^2 - 1

theorem mode6 :
    (mode (0:ZMod 6) = 2) ∧ (mode (1:ZMod 6) = 1) ∧
    (mode (2:ZMod 6) = -1) ∧ (mode (3:ZMod 6) = -2) ∧
    (mode (4:ZMod 6) = -1) ∧ (mode (5:ZMod 6) = 1) := by
  have h₁ : mode (1:ZMod 6) = 1 := by
    unfold mode
    rw [show ZMod.val (1:ZMod 6) = 1 by decide]
    norm_num [show (2:ℝ)*π/6 = π/3 by ring, cos_pi_div_three]
  have h₂ : mode (2:ZMod 6) = -1 := by
    unfold mode
    rw [show ZMod.val (2:ZMod 6) = 2 by decide]
    norm_num [show (2:ℝ)*π*2/6 = 2*(π/3) by ring,cos_two_mul,cos_pi_div_three]
  have h₃ : mode (3:ZMod 6) = -2 := by
    unfold mode
    rw [show ZMod.val (3:ZMod 6) = 3 by decide]
    norm_num [show (2:ℝ)*π*3/6 = π by ring]
  exact ⟨by simp [mode], h₁,h₂,h₃,
    by rw [show (4:ZMod 6) = -2 by decide, mode_neg, h₂],
    by rw [show (5:ZMod 6) = -1 by decide, mode_neg, h₁]⟩

theorem response_neg (t : ℝ) (r : ZMod n) : response t (-r) = response t r := by
  unfold response
  apply Fintype.sum_equiv (Equiv.addRight (-r))
  intro j
  simp only [Equiv.coe_addRight, neg_add_cancel_right]
  rw [← cos_neg (t * (mode j - _)), ← mul_neg, neg_sub]

theorem response6_1 (t : ℝ) : response t (1:ZMod 6) = 2 * q₁ (cos t) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := mode6
  rw [response, sum6]
  simp only [zero_add, show (1:ZMod 6) + 1 = 2 by decide,
    show (2:ZMod 6) + 1 = 3 by decide,
    show (3:ZMod 6) + 1 = 4 by decide,
    show (4:ZMod 6) + 1 = 5 by decide,
    show (5:ZMod 6) + 1 = 0 by decide,
    h0,h1,h2,h3,h4,h5]
  norm_num
  rw [show (t:ℝ)*2=2*t by ring, cos_two_mul]
  unfold q₁
  ring

theorem response6_2 (t : ℝ) : response t (2:ZMod 6) = 2 * q₂ (cos t) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := mode6
  rw [response, sum6]
  simp only [zero_add, show (1:ZMod 6) + 2 = 3 by decide,
    show (2:ZMod 6) + 2 = 4 by decide,
    show (3:ZMod 6) + 2 = 5 by decide,
    show (4:ZMod 6) + 2 = 0 by decide,
    show (5:ZMod 6) + 2 = 1 by decide,
    h0,h1,h2,h3,h4,h5]
  norm_num
  rw [show (t:ℝ)*3=3*t by ring, cos_three_mul]
  unfold q₂
  ring

theorem response6_3 (t : ℝ) : response t (3:ZMod 6) = 2 * q₃ (cos t) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := mode6
  rw [response, sum6]
  simp only [zero_add, show (1:ZMod 6) + 3 = 4 by decide,
    show (2:ZMod 6) + 3 = 5 by decide,
    show (3:ZMod 6) + 3 = 0 by decide,
    show (4:ZMod 6) + 3 = 1 by decide,
    show (5:ZMod 6) + 3 = 2 by decide,
    h0,h1,h2,h3,h4,h5]
  norm_num
  simp only [show (t:ℝ)*2=2*t by ring, show (t:ℝ)*4=4*t by ring,
    show (4:ℝ)*t=2*(2*t) by ring, cos_two_mul]
  unfold q₃
  ring

theorem six_iff (w t : ι → ℝ) (hw : ∑ i, w i = 1) :
    Mixed 6 w t ↔
      avg w (fun i => q₁ (cos (t i))) = 0 ∧
      avg w (fun i => q₂ (cos (t i))) = 0 ∧
      avg w (fun i => q₃ (cos (t i))) = 0 := by
  have a (f : ι → ℝ) : (avg w (fun i => 2 * f i) = 0) ↔ avg w f = 0 := by
    simp only [avg, mul_left_comm (w _) (2:ℝ), ← mul_sum]
    simp
  rw [mixed_iff w t hw]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · simpa only [response6_1, a] using h 1 (by decide)
    · simpa only [response6_2, a] using h 2 (by decide)
    · simpa only [response6_3, a] using h 3 (by decide)
  · rintro ⟨h1,h2,h3⟩ r hr
    have cases : ∀ u : ZMod 6, u ≠ 0 → u=1 ∨ u=2 ∨ u=3 ∨ u= -2 ∨ u= -1 := by decide
    rcases cases r hr with rfl|rfl|rfl|rfl|rfl <;>
      simp only [response_neg, response6_1, response6_2, response6_3, a] <;> assumption

theorem sum4 (f : ZMod 4 → ℝ) :
    (∑ j, f j) = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [← (ZMod.finEquiv 4).toEquiv.sum_comp]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

theorem mode4 :
    mode (0:ZMod 4) = 2 ∧ mode (1:ZMod 4) = 0 ∧
    mode (2:ZMod 4) = -2 ∧ mode (3:ZMod 4) = 0 := by
  have h₁ : mode (1:ZMod 4) = 0 := by
    unfold mode
    rw [show ZMod.val (1:ZMod 4) = 1 by decide]
    norm_num [show (2:ℝ)*π/4 = π/2 by ring, cos_pi_div_two]
  have h₂ : mode (2:ZMod 4) = -2 := by
    unfold mode
    rw [show ZMod.val (2:ZMod 4) = 2 by decide]
    norm_num [show (2:ℝ)*π*2/4 = π by ring]
  exact ⟨by simp [mode], h₁,h₂,by rw [show (3:ZMod 4) = -1 by decide, mode_neg, h₁]⟩

theorem response4_1 (t : ℝ) : response t (1:ZMod 4) = 4*cos (2*t) := by
  obtain ⟨h0,h1,h2,h3⟩ := mode4
  rw [response,sum4]
  simp only [zero_add, show (1:ZMod 4)+1=2 by decide,
    show (2:ZMod 4)+1=3 by decide, show (3:ZMod 4)+1=0 by decide,h0,h1,h2,h3]
  norm_num [show (t:ℝ)*2=2*t by ring]
  ring

theorem response4_2 (t : ℝ) : response t (2:ZMod 4) = 4*cos (2*t)^2 := by
  obtain ⟨h0,h1,h2,h3⟩ := mode4
  rw [response,sum4]
  simp only [zero_add, show (1:ZMod 4)+2=3 by decide,
    show (2:ZMod 4)+2=0 by decide, show (3:ZMod 4)+2=1 by decide,h0,h1,h2,h3]
  norm_num
  rw [show (t:ℝ)*4=2*(2*t) by ring, cos_two_mul]
  ring

theorem four_iff (w t : ι → ℝ) (hw : ∑ i, w i = 1) (hp : ∀ i, 0 < w i) :
    Mixed 4 w t ↔ ∀ i, cos (2*t i) = 0 := by
  rw [mixed_iff w t hw]
  constructor
  · intro h i
    have e := h 2 (by decide)
    simp only [response4_2, avg] at e
    have nn (j : ι) (_ : j ∈ (univ:Finset ι)) : 0 ≤ w j * (4*cos (2*t j)^2) :=
      mul_nonneg (hp j).le (by positivity)
    have hi := (sum_eq_zero_iff_of_nonneg nn).mp e i (mem_univ _)
    have nz := (mul_eq_zero.mp hi).resolve_left (hp i).ne'
    simpa using nz
  · intro h r hr
    have cases : ∀ u : ZMod 4, u ≠ 0 → u=1 ∨ u=2 ∨ u= -1 := by decide
    rcases cases r hr with rfl|rfl|rfl <;> simp [avg, response_neg, response4_1, response4_2, h]

#print axioms four_iff
#print axioms mixed_iff
#print axioms six_iff
end CycleMixing
