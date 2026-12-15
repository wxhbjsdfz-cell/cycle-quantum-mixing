import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourier test on a cyclic group. All amplitudes start with the
normalized spectral sum, so the test is independent of any matrix library. -/

noncomputable section
namespace CycleMixing
open Finset Real ComplexConjugate
variable {n : ℕ} [NeZero n]

def wave (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
def omega (j : ZMod n) : ℂ := wave (2 * π * j.val / n)
def mode (j : ZMod n) : ℝ := 2 * Real.cos (2 * π * j.val / n)
def cyclePhase (t : ℝ) (j : ZMod n) : ℂ := wave (t * mode j)

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_sub (t s : ℝ) : wave (t-s) = wave t * conj (wave s) := by
  simp [wave, ← Complex.exp_conj, ← Complex.exp_add, sub_eq_add_neg, add_mul]

theorem wave_add (t s : ℝ) : wave (t+s) = wave t * wave s := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_period (t : ℝ) (k : ℕ) : wave (t + k * (2 * π)) = wave t := by
  rw [wave_add]
  have hh : wave (↑k * (2 * π)) = 1 := by
    unfold wave
    push_cast
    rw [show (↑k : ℂ) * (2 * ↑π) * Complex.I = ↑k * (2 * ↑π * Complex.I) by ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  simp [hh]

omit [NeZero n] in
@[simp] theorem omega_zero : omega (0 : ZMod n) = 1 := by simp [omega]

theorem omega_add (j k : ZMod n) : omega (j+k) = omega j * omega k := by
  unfold omega
  rw [← wave_add]
  let m := (j.val+k.val)/n
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hr : ((j+k).val : ℝ) + n * (m:ℝ) = j.val + (k.val:ℝ) := by
    rw [ZMod.val_add]
    exact_mod_cast Nat.mod_add_div (j.val+k.val) n
  rw [← wave_period (2 * π * ((j+k).val:ℝ) / n) m]
  congr 1
  field_simp
  exact hr

theorem omega_sub (j k : ZMod n) : omega (j-k) = omega j * conj (omega k) := by
  have one : omega k * conj (omega k) = 1 := by
    unfold omega
    rw [← wave_sub, sub_self, wave_zero]
  conv_rhs => lhs; rw [← sub_add_cancel j k, omega_add]
  rw [mul_assoc, one, mul_one]

theorem omega_ne {r : ZMod n} (hr : r ≠ 0) : omega r ≠ 1 := by
  intro h
  have eq : Real.cos (2 * π * r.val / n) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re]
    exact congrArg Complex.re h
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp eq
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : (r.val:ℝ) < n := by exact_mod_cast r.val_lt
  have hz : 0 < (r.val:ℝ) := by exact_mod_cast ZMod.val_pos.mpr hr
  have hp : 0 < 2 * π * r.val / n := by positivity
  have hb : 2 * π * r.val / n < 2 * π := by
    rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left ht (by positivity)
  have kp : 0 < k := by
    by_contra! kk
    have kk' : (k:ℝ) ≤ 0 := by exact_mod_cast kk
    nlinarith [mul_nonpos_of_nonpos_of_nonneg kk' (show 0 ≤ 2*π by positivity)]
  have ko : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith [mul_le_mul_of_nonneg_right ko (show 0 ≤ 2*π by positivity)]

theorem orthogonality (r : ZMod n) :
    ∑ a : ZMod n, omega (a*r) = if r=0 then (n:ℂ) else 0 := by
  by_cases hr : r = 0
  · simp [hr, ZMod.card]
  rw [if_neg hr]
  have he := Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
    (fun a => omega (a*r) * omega r) (fun a => omega (a*r)) (by
      intro a
      simp [add_mul, omega_add])
  rw [← sum_mul] at he
  apply (mul_eq_zero.mp (show (∑ a : ZMod n, omega (a*r)) * (omega r - 1) = 0 by
    rw [mul_sub, he, mul_one, sub_self])).resolve_right
  exact sub_ne_zero.mpr (omega_ne hr)

def field (z : ZMod n → ℂ) (a : ZMod n) := ∑ j, z j * omega (a*j)
def corr (z : ZMod n → ℂ) (r : ZMod n) := ∑ j, z (j+r) * conj (z j)

theorem expand_power (z : ZMod n → ℂ) (a : ZMod n) :
    (Complex.normSq (field z a) : ℂ) = ∑ r, corr z r * omega (a*r) := by
  rw [← Complex.mul_conj]
  unfold field corr
  rw [map_sum, mul_sum]
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft j)
  intro r
  simp only [Equiv.coe_addLeft, map_mul]
  rw [show a*r = a*(j+r)-a*j by ring, omega_sub]
  ring

variable {I : Type} [Fintype I]
def spectrum (w : I → ℝ) (z : I → ZMod n → ℂ) (r : ZMod n) : ℂ :=
  ∑ i, (w i:ℂ)*corr (z i) r

def Flat (w : I → ℝ) (z : I → ZMod n → ℂ) : Prop :=
  ∀ a, ∑ i, w i * Complex.normSq (field (z i) a / n) = 1 / (n:ℝ)

theorem flat_at_iff (w : I → ℝ) (z : I → ZMod n → ℂ) (a : ZMod n) :
    (∑ i, w i * Complex.normSq (field (z i) a / n) = 1 / (n:ℝ)) ↔
    (∑ r, spectrum w z r * omega (a*r) = (n:ℂ)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hx : (∑ r, spectrum w z r * omega (a*r)) =
      ((∑ i, w i * Complex.normSq (field (z i) a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    unfold spectrum
    simp_rw [sum_mul, Complex.ofReal_mul, expand_power, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [mul_assoc]
  rw [hx]
  have hy : ((∑ i, w i * Complex.normSq (field (z i) a) : ℝ) : ℂ) = (n:ℂ) ↔
      ∑ i, w i * Complex.normSq (field (z i) a) = (n:ℝ) := by exact_mod_cast Iff.rfl
  rw [hy]
  simp_rw [Complex.normSq_div, Complex.normSq_natCast, ← mul_div_assoc, div_eq_mul_inv]
  rw [← sum_mul]
  field_simp

theorem flat_iff (w : I → ℝ) (z : I → ZMod n → ℂ) :
    Flat w z ↔ ∀ r, spectrum w z r = if r=0 then (n:ℂ) else 0 := by
  unfold Flat
  simp_rw [flat_at_iff]
  constructor
  · intro h r
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have he : (∑ a : ZMod n, (∑ k, spectrum w z k * omega (a*k)) * conj (omega (a*r))) =
        spectrum w z r * n := by
      simp_rw [sum_mul, mul_assoc, ← omega_sub, ← mul_sub]
      rw [sum_comm]
      simp_rw [← mul_sum, orthogonality, sub_eq_zero]
      simp [mul_ite]
    simp_rw [h, ← mul_sum, ← map_sum, orthogonality] at he
    apply mul_right_cancel₀ hn
    rw [← he]
    split <;> simp
  · intro h a
    simp [h, ite_mul]

theorem spectrum_zero (w : I → ℝ) (t : I → ℝ) (hw : ∑ i, w i = 1) :
    spectrum w (fun i => @cyclePhase n (t i)) 0 = (n:ℂ) := by
  simp [spectrum, corr, cyclePhase, ← wave_sub, ZMod.card, ← sum_mul, ← Complex.ofReal_sum, hw]

#print axioms expand_power
#print axioms flat_iff
#print axioms spectrum_zero
end CycleMixing
