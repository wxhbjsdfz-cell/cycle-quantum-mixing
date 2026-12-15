import CycleMixing.Hexagon
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Borel probability measures on time. The law-level definition uses the squared
modulus of the normalized spectral sum, with no finite-support hypothesis.
-/
noncomputable section
namespace CycleMixing
open Finset Real ComplexConjugate MeasureTheory Filter

def FlatLaw (n : ℕ) [NeZero n] (μ : Measure ℝ) : Prop :=
  ∀ a : ZMod n, (∫ t, Complex.normSq (field (cyclePhase t) a / n) ∂μ) = 1 / (n:ℝ)

variable {n : ℕ} [NeZero n] {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem integrable_response (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ZMod n) :
    Integrable (fun t => response t r) μ := by
  unfold response
  refine integrable_finsetSum _ (fun i _ => ?_)
  apply (integrable_const (μ := μ) (1:ℝ)).mono'
  · exact (continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  exact ae_of_all _ (fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

def lawCorr (μ : Measure ℝ) (r : ZMod n) : ℂ := ((∫ t, response t r ∂μ : ℝ) : ℂ)

theorem law_at_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ZMod n) :
    ((∫ t, Complex.normSq (field (cyclePhase t) a / n) ∂μ) = 1 / (n:ℝ)) ↔
    (∑ r, lawCorr μ r * omega (a*r) = (n:ℂ)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have eq : (∑ r, lawCorr μ r * omega (a*r)) =
      ((∫ t, Complex.normSq (field (cyclePhase t) a) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [expand_power, corr_real]
    rw [integral_finsetSum]
    · simp only [lawCorr, integral_mul_const, integral_complex_ofReal]
    · intro r _
      exact ((integrable_response μ r).ofReal).mul_const _
  rw [eq]
  have he : ((∫ t, Complex.normSq (field (cyclePhase t) a) ∂μ : ℝ) : ℂ) = (n:ℂ) ↔
      (∫ t, Complex.normSq (field (cyclePhase t) a) ∂μ : ℝ) = (n:ℝ) := by
    exact_mod_cast Iff.rfl
  rw [he]
  simp_rw [Complex.normSq_div, Complex.normSq_natCast, integral_div]
  field_simp

theorem flatLaw_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    FlatLaw n μ ↔ ∀ r : ZMod n, r ≠ 0 → (∫ t, response t r ∂μ) = 0 := by
  unfold FlatLaw
  simp_rw [law_at_iff μ]
  have zero : lawCorr μ (0 : ZMod n) = (n:ℂ) := by
    simp [lawCorr, response, ZMod.card]
  constructor
  · intro h r hr
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have he : (∑ a : ZMod n, (∑ k, lawCorr μ k * omega (a*k)) * conj (omega (a*r))) =
        lawCorr μ r * n := by
      simp_rw [sum_mul, mul_assoc, ← omega_sub, ← mul_sub]
      rw [sum_comm]
      simp_rw [← mul_sum, orthogonality, sub_eq_zero]
      simp [mul_ite]
    simp_rw [h, ← mul_sum, ← map_sum, orthogonality, if_neg hr] at he
    have he' : lawCorr μ r = 0 := by
      apply mul_right_cancel₀ hn
      rw [← he]
      simp
    simpa [lawCorr] using he'
  · intro h a
    have e (r : ZMod n) : lawCorr μ r = if r=0 then (n:ℂ) else 0 := by
      split
      · subst r; exact zero
      · rename_i hr; simp [lawCorr, h r hr]
    simp [e, ite_mul]

theorem sixLaw_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    FlatLaw 6 μ ↔
      (∫ t, q₁ (cos t) ∂μ) = 0 ∧
      (∫ t, q₂ (cos t) ∂μ) = 0 ∧
      (∫ t, q₃ (cos t) ∂μ) = 0 := by
  rw [flatLaw_iff]
  constructor
  · intro h
    exact ⟨by simpa [response6_1,integral_const_mul] using h 1 (by decide),
      by simpa [response6_2,integral_const_mul] using h 2 (by decide),
      by simpa [response6_3,integral_const_mul] using h 3 (by decide)⟩
  · rintro ⟨h1,h2,h3⟩ r hr
    have cases : ∀ u : ZMod 6, u ≠ 0 → u=1 ∨ u=2 ∨ u=3 ∨ u= -2 ∨ u= -1 := by decide
    rcases cases r hr with rfl|rfl|rfl|rfl|rfl <;>
      simp [response_neg, response6_1, response6_2, response6_3, integral_const_mul, h1, h2, h3]

theorem fourLaw_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    FlatLaw 4 μ ↔ ∀ᵐ t ∂μ, cos (2*t) = 0 := by
  rw [flatLaw_iff]
  constructor
  · intro h
    have e := h 2 (by decide)
    have fi := integrable_response μ (2 : ZMod 4)
    have nn : 0 ≤ᵐ[μ] (fun t => response t (2:ZMod 4)) :=
      ae_of_all _ fun t => by simp only [Pi.zero_apply, response4_2]; positivity
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn fi).mp e] with t ht
    simpa [response4_2] using ht
  · intro h r hr
    have cases : ∀ u : ZMod 4, u ≠ 0 → u=1 ∨ u=2 ∨ u= -1 := by decide
    have e : (fun t => response t r) =ᵐ[μ] (fun _ => (0:ℝ)) := by
      filter_upwards [h] with t ht
      rcases cases r hr with rfl|rfl|rfl <;> simp [response_neg, response4_1, response4_2, ht]
    rw [integral_congr_ae e,integral_zero]

variable {ι : Type} [Fintype ι]
def atomLaw (w t : ι → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (t i)

theorem atomLaw_prob {w t : ι → ℝ} (hw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i) :
    IsProbabilityMeasure (atomLaw w t) := by
  constructor
  simp only [atomLaw, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hw, ENNReal.ofReal_one]

theorem atomLaw_integral {w t : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (g : ℝ → ℝ) :
    (∫ x, g x ∂atomLaw w t) = ∑ i, w i * g (t i) := by
  unfold atomLaw
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure, ENNReal.toReal_ofReal (hp _)]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem atomLaw_flat {w t : ι → ℝ} (hp : ∀ i, 0 ≤ w i) :
    FlatLaw n (atomLaw w t) ↔ Mixed n w t := by
  unfold FlatLaw Mixed Flat
  simp_rw [atomLaw_integral hp]

theorem atomLaw_supported {w t : ι → ℝ} (s : Set ℝ) (ht : ∀ i, t i ∈ s) :
    ∀ᵐ x ∂atomLaw w t, x ∈ s := by
  rw [ae_iff]
  simp only [atomLaw, Measure.finsetSum_apply, Measure.smul_apply]
  apply sum_eq_zero
  intro i _
  have h : t i ∉ {x | ¬ x ∈ s} := fun h' => h' (ht i)
  rw [Measure.dirac_apply, Set.indicator_of_notMem h, smul_zero]

#print axioms flatLaw_iff
#print axioms sixLaw_iff
#print axioms fourLaw_iff
#print axioms atomLaw_flat
end CycleMixing
