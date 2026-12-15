import CycleMixing.Chirp

/-!
Paper V. A dual certificate for the first deadline, with no discreteness
restriction on competing measures. The sign, the contact set and interpolation
by the restricted columns are hypotheses. The proof starts from the matrix law.
-/

noncomputable section
namespace CycleMixing
open Finset MeasureTheory Filter
variable {n : ℕ} [NeZero n] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {T : ℝ} {S : Set ℝ} {R : Finset (ZMod n)} {c : ZMod n → ℝ}

def testCurve (R : Finset (ZMod n)) (c : ZMod n → ℝ) (t : ℝ) : ℝ :=
  ∑ r ∈ R, c r * response t r

theorem test_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R : Finset (ZMod n)) (c : ZMod n → ℝ) : Integrable (testCurve R c) μ := by
  unfold testCurve
  exact integrable_finsetSum _ fun r _ => (integrable_response μ r).const_mul _

theorem test_vanishes (hn : 3 ≤ n) (hm : UAM n μ) (hr : ∀ r ∈ R, r ≠ 0)
    (c : ZMod n → ℝ) : ∫ t, testCurve R c t ∂μ = 0 := by
  unfold testCurve
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro r h
    rw [integral_const_mul, (matrix_test hn μ).mp hm r (hr r h), mul_zero]
  · intro r _
    exact (integrable_response μ r).const_mul _

theorem forced_contacts (hn : 3 ≤ n) (hm : UAM n μ) (hr : ∀ r ∈ R, r ≠ 0)
    (ht : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 T)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 ≤ testCurve R c t)
    (hzero : ∀ t ∈ Set.Icc 0 T, testCurve R c t = 0 → t ∈ S) :
    ∀ᵐ t ∂μ, t ∈ S := by
  have hi : 0 ≤ᵐ[μ] testCurve R c := by
    filter_upwards [ht] with t h
    exact hpos t h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hi (test_integrable μ R c)).mp
    (test_vanishes hn hm hr c)
  filter_upwards [ht,hz] with t h e
  exact hzero t h e

/-- Affine interpolation on the set of contact times. -/
def SeparatesContacts (R : Finset (ZMod n)) (S : Set ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ∃ (b : ℝ) (d : ZMod n → ℝ), ∀ t ∈ S, f t = b + testCurve R d t

theorem contact_uniqueness (hn : 3 ≤ n) (hr : ∀ r ∈ R, r ≠ 0)
    (hp : SeparatesContacts R S)
    (hu : UAM n μ) (hv : UAM n ν)
    (hm : ∀ᵐ t ∂μ, t ∈ S) (hn' : ∀ᵐ t ∂ν, t ∈ S) :
    μ = ν := by
  apply Measure.ext
  intro s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp
  change μ.real s = ν.real s
  rw [← integral_indicator_one hs, ← integral_indicator_one hs]
  obtain ⟨b,d,hd⟩ := hp (s.indicator (fun _ => 1))
  have eval (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : UAM n ρ)
      (hg : ∀ᵐ t ∂ρ, t ∈ S) : (∫ t, s.indicator (fun _ => (1:ℝ)) t ∂ρ) = b := by
    have e : s.indicator (fun _ => (1:ℝ)) =ᵐ[ρ] (fun t => b + testCurve R d t) := by
      filter_upwards [hg] with t ht
      exact hd t ht
    rw [integral_congr_ae e, integral_add (integrable_const b) (test_integrable ρ R d),
      test_vanishes hn hρ hr d]
    simp
  exact (eval μ hu hm).trans (eval ν hv hn').symm

theorem certified_horizon (hn : 3 ≤ n) (hr : ∀ r ∈ R, r ≠ 0)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 ≤ testCurve R c t)
    (hzero : ∀ t ∈ Set.Icc 0 T, testCurve R c t = 0 → t ∈ S)
    (hp : SeparatesContacts R S)
    (hu : UAM n μ) (ht : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 T) (hl : μ {T} ≠ 0)
    (hv : UAM n ν) {L : ℝ} (he : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 L) :
    T ≤ L ∧ (L ≤ T → ν = μ) := by
  have unique (e : L ≤ T) : ν = μ := by
    have hn' : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 T := by
      filter_upwards [he] with t h
      exact ⟨h.1,h.2.trans e⟩
    exact contact_uniqueness hn hr hp hv hu
      (forced_contacts hn hv hr hn' hpos hzero)
      (forced_contacts hn hu hr ht hpos hzero)
  refine ⟨?_, unique⟩
  by_contra! h
  apply hl
  rw [← unique h.le]
  rw [ae_iff] at he
  refine measure_mono_null ?_ he
  intro x hx
  have ex : x = T := hx
  subst x
  exact fun hT => h.not_ge hT.2

#print axioms test_vanishes
#print axioms forced_contacts
#print axioms contact_uniqueness
#print axioms certified_horizon
end CycleMixing
