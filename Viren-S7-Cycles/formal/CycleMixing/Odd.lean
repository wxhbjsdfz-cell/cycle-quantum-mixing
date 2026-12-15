import CycleMixing.Evolution

/-!
The prescribed nodes of Paper III concern the same position probabilities as
the original matrix definition. We also check three finite implications used
in the estimates. The analytic and quadrature hypotheses of those implications
remain explicit.
-/

noncomputable section
namespace CycleMixing
open Finset Real MeasureTheory
variable {n : ℕ} [NeZero n]

def angle (k : ZMod n) : ℝ := 2 * π * k.val / n

def node (n j : ℕ) : ℝ := sin (π * j / n)

def angular (n : ℕ) [NeZero n] (t z : ℝ) : ℝ :=
  ∑ j : ZMod n, cos (4 * t * z * sin (angle j))

def readout (n : ℕ) [NeZero n] (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ t, angular n t z ∂μ

private theorem shift_cos (j k : ZMod n) :
    cos (angle (j+k)) = cos (angle j + angle k) ∧
    cos (angle (j-k)) = cos (angle j - angle k) := by
  have h₁ : wave (angle (j+k)) = wave (angle j + angle k) := by
    rw [wave_add]
    exact omega_add j k
  have h₂ : wave (angle (j-k)) = wave (angle j - angle k) := by
    rw [wave_sub]
    exact omega_sub j k
  exact ⟨by simpa only [wave_re] using congrArg Complex.re h₁,
         by simpa only [wave_re] using congrArg Complex.re h₂⟩

omit [NeZero n] in
private theorem half_shift (hn : Odd n) (r : ZMod n) : ∃ k : ZMod n, k+k=r := by
  obtain ⟨m, hm⟩ := hn
  have hm' : (2:ZMod n)*m+1=0 := by
    calc
      (2:ZMod n)*m+1 = ↑(2*m+1 : ℕ) := by push_cast; rfl
      _ = ↑n := by rw [← hm]
      _ = 0 := ZMod.natCast_self n
  refine ⟨((m:ZMod n)+1)*r, ?_⟩
  linear_combination r * hm'

theorem odd_response (hn : Odd n) (r : ZMod n) (t : ℝ) :
    response t r = angular n t (node n r.val) := by
  obtain ⟨k, hk⟩ := half_shift hn r
  have c : cos (2 * (π * r.val / n)) = cos (2 * angle k) := by
    rw [two_mul (angle k), ← (shift_cos k k).1, hk]
    unfold angle
    congr 1
    ring
  rw [cos_two_mul', cos_two_mul'] at c
  have hs : sin (angle k)^2 = node n r.val ^ 2 := by
    unfold node
    linarith [sin_sq_add_cos_sq (angle k), sin_sq_add_cos_sq (π * r.val / n)]
  unfold response angular
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change cos (t * (2*cos (angle (j+r))-2*cos (angle j))) =
    cos (4*t*node n r.val*sin (angle (j+k)))
  have hc : 2*cos (angle (j+r))-2*cos (angle j) = -4*sin (angle (j+k))*sin (angle k) := by
    have h₁ := (shift_cos (j+k) k).1
    have h₂ := (shift_cos (j+k) k).2
    rw [add_assoc,hk,cos_add] at h₁
    rw [add_sub_cancel_right,cos_sub] at h₂
    rw [h₁,h₂]
    ring
  rw [hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · rw [h, show t * (-4 * sin (angle (j+k)) * node n r.val) =
        -(4*t*node n r.val*sin (angle (j+k))) by ring, cos_neg]
  · rw [h]
    congr 1
    ring

theorem odd_readout (hn : Odd n) (h : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    UAM n μ ↔ ∀ j : ℕ, 1 ≤ j → j ≤ (n-1)/2 → readout n μ (node n j)=0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [matrix_test h μ]
  simp_rw [odd_response hn, readout, mul_eq_zero_iff_left (inv_ne_zero hn')]
  constructor
  · intro hall j hj ht
    have he : (j : ZMod n).val = j := ZMod.val_natCast_of_lt (by omega)
    have hne : (j:ZMod n) ≠ 0 := ZMod.val_pos.mp (by rw [he]; omega)
    simpa only [he] using hall j hne
  · intro hall r hr
    have hpos := ZMod.val_pos.mpr hr
    have hlt := r.val_lt
    by_cases hlow : r.val ≤ (n-1)/2
    · exact hall r.val hpos hlow
    · have he : node n (n-r.val) = node n r.val := by
        unfold node
        rw [Nat.cast_sub hlt.le, show π * ((n:ℝ)-r.val) / n =
              π - π * r.val / n by field_simp, sin_pi_sub]
      rw [← he]
      obtain ⟨m, hm⟩ := hn
      exact hall (n-r.val) (by omega) (by omega)

section
variable {I J : Type} [Fintype I] [Fintype J]

/-- The positive combination removes all auxiliary variables. -/
theorem positive_combination (a : ℝ) (z : J → ℝ) (b l w : I → ℝ) (M : I → J → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hscale : ∑ i, w i * b i = 1)
    (haux : ∀ j, ∑ i, w i * M i j = 0)
    (hrow : ∀ i, l i ≤ b i*a + ∑ j, M i j*z j) :
    ∑ i, w i*l i ≤ a := by
  calc
    ∑ i, w i*l i ≤ ∑ i, w i * (b i*a + ∑ j, M i j*z j) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw i)
    _ = (∑ i, w i*b i)*a + ∑ j, (∑ i, w i*M i j)*z j := by
      simp only [mul_add, mul_sum, sum_mul, ← mul_assoc, sum_add_distrib]
      rw [sum_comm]
    _ = a := by simp [haux,hscale]
end

/-- Contact on a single line suffices to keep the signed interpolation
correction below the growing characteristic function on the shorter side. -/
theorem secant_margin {y h b : ℝ} (hy : 0 ≤ y)
    (hc : 1.46 < max b (1.16*(5/4)-0.11))
    (hl : b-h ≤ (5/4)*(5/4-y)) : 1.16*y-0.11 < h := by
  rcases lt_max_iff.mp hc with c | c <;> linarith

theorem correction_margin {x a b e : ℝ} (hx : 0 ≤ x)
    (hg : a-b ≤ 1.251*(5/4-x)) (he : 0.53 < e - 1.251*(5/4)) :
    (1.16*x-b)+0.514+0.015 < e-a := by
  linarith

#print axioms odd_response
#print axioms odd_readout
#print axioms positive_combination
#print axioms secant_margin
#print axioms correction_margin
end CycleMixing
