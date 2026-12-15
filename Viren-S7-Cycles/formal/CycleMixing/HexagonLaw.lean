import CycleMixing.Laws

/-!
Existence, uniqueness and lower bound for all Borel probability laws.
All integrals are of the squared normalized spectral amplitudes in FlatLaw.
-/
noncomputable section
namespace CycleMixing.Hexagon
open Finset Real MeasureTheory Filter

variable {c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def optimal (c : ℝ) := atomLaw (weights c) (times c)

theorem optimal_prob (hc : Root c) : IsProbabilityMeasure (optimal c) :=
  atomLaw_prob (sum_weights c) (fun i => ((feasible hc).1 i).le)

theorem optimal_mixes (hc : Root c) : FlatLaw 6 (optimal c) :=
  (atomLaw_flat (fun i => ((feasible hc).1 i).le)).mpr (feasible hc).2.2

theorem optimal_supported (hc : Root c) : ∀ᵐ t ∂optimal c, t ∈ Set.Icc 0 (arccos c) :=
  atomLaw_supported _ (feasible hc).2.1

theorem integrable_cos_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t => f (cos t)) μ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact (integrable_const (μ := μ) K).mono' (hf.comp continuous_cos).aestronglyMeasurable
    (ae_of_all _ (fun t => hK (cos t) ⟨neg_one_le_cos t, cos_le_one t⟩))

theorem iq1 : Integrable (fun t => q₁ (cos t)) μ :=
  integrable_cos_comp (by unfold q₁; fun_prop)
theorem iq2 : Integrable (fun t => q₂ (cos t)) μ :=
  integrable_cos_comp (by unfold q₂; fun_prop)
theorem iq3 : Integrable (fun t => q₃ (cos t)) μ :=
  integrable_cos_comp (by unfold q₃; fun_prop)

theorem forced_law (hc : Root c) (ht : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 (arccos c))
    (hm : FlatLaw 6 μ) :
    ∀ᵐ t ∂μ, t = 0 ∨ t = arccos (z c) ∨ t = arccos c := by
  obtain ⟨h0,h1,h2,_⟩ := ranges hc
  obtain ⟨e1,e2,e3⟩ := (sixLaw_iff μ).mp hm
  have m : (∫ t, test c (cos t) ∂μ) = 0 := by
    simp_rw [dual hc]
    erw [integral_add (((iq1 (μ := μ)).const_mul (A c)).add (iq2.const_mul (B c)))
           (iq3.const_mul (-1/8)),
      integral_add (iq1.const_mul (A c)) (iq2.const_mul (B c)),
      integral_const_mul,integral_const_mul,integral_const_mul,e1,e2,e3]
    ring
  have nn : 0 ≤ᵐ[μ] (fun t => test c (cos t)) := by
    filter_upwards [ht] with t h
    have e := cos_le_cos_of_nonneg_of_le_pi h.1 (arccos_le_pi _) h.2
    rw [cos_arccos h0.le (h1.trans h2).le] at e
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr e))
      (sq_nonneg _)
  have hi : Integrable (fun t => test c (cos t)) μ :=
    integrable_cos_comp (by unfold test; fun_prop)
  filter_upwards [ht,(integral_eq_zero_iff_of_nonneg_ae nn hi).mp m] with t h e
  have u := arccos_cos h.1 (h.2.trans (arccos_le_pi _))
  simp only [Pi.zero_apply, test, mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at e
  rcases e with (e|e)|e
  · rw [← e, arccos_one] at u
    exact .inl u.symm
  · rw [e] at u
    exact .inr (.inr u.symm)
  · rw [e] at u
    exact .inr (.inl u.symm)

theorem det_integral (hm : FlatLaw 6 μ) (y u : ℝ) :
    (∫ t, det (cos t) y u ∂μ) = area y u := by
  obtain ⟨e1,e2,_⟩ := (sixLaw_iff μ).mp hm
  unfold det area
  erw [integral_add (((iq1 (μ := μ)).const_mul _).add (iq2.const_mul _))
          (integrable_const _),
    integral_add (iq1.const_mul _) (iq2.const_mul _),
    integral_const_mul,integral_const_mul,e1,e2]
  simp

theorem law_interpolate (hc : Root c) (ht : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 (arccos c))
    (hm : FlatLaw 6 μ) (f : ℝ → ℝ) :
    det 1 (z c) c * (∫ t, f t ∂μ) =
    f 0 * area (z c) c + f (arccos (z c)) * area c 1 + f (arccos c) * area 1 (z c) := by
  obtain ⟨h0,h1,h2,_⟩ := ranges hc
  have hi (y v : ℝ) : Integrable (fun t => det (cos t) y v) μ :=
    integrable_cos_comp (f := fun t => det t y v) (by unfold det q₁ q₂; fun_prop)
  have e : (fun t => det 1 (z c) c * f t) =ᵐ[μ]
      (fun t => f 0 * det (cos t) (z c) c + f (arccos (z c)) * det (cos t) c 1 +
      f (arccos c) * det (cos t) 1 (z c)) := by
    filter_upwards [forced_law hc ht hm] with t eq
    rcases eq with rfl|rfl|rfl
    · rw [cos_zero]
      unfold det
      ring
    · rw [cos_arccos (h0.trans h1).le h2.le]
      unfold det
      ring
    · rw [cos_arccos h0.le (h1.trans h2).le]
      unfold det
      ring
  erw [← integral_const_mul, integral_congr_ae e,
    integral_add (((hi (z c) c).const_mul _).add ((hi c 1).const_mul _))
      ((hi 1 (z c)).const_mul _),
    integral_add ((hi (z c) c).const_mul _) ((hi c 1).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    det_integral hm,det_integral hm,det_integral hm]

/-- Equality of measures, not just of a few cosine moments. -/
theorem law_unique (hc : Root c) (ht : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 (arccos c))
    (hm : FlatLaw 6 μ) : μ = optimal c := by
  have := optimal_prob hc
  apply Measure.ext
  intro s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top _ s)).mp
  change μ.real s = (optimal c).real s
  rw [← integral_indicator_one hs,← integral_indicator_one hs]
  apply mul_left_cancel₀ (det_ne hc)
  exact (law_interpolate hc ht hm _).trans
    (law_interpolate hc (optimal_supported hc) (optimal_mixes hc) _).symm

theorem law_horizon (hc : Root c) {T : ℝ}
    (ht : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 T) (hm : FlatLaw 6 μ) : arccos c ≤ T := by
  by_contra! h
  have ht' : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 (arccos c) := by
    filter_upwards [ht] with t e
    exact ⟨e.1,e.2.trans h.le⟩
  have eq := law_unique hc ht' hm
  have hi : (∫ t, (if t < arccos c then (0:ℝ) else 1) ∂μ) = 0 := by
    have hz : (fun t => if t < arccos c then (0:ℝ) else 1) =ᵐ[μ] (fun _ => (0:ℝ)) := by
      filter_upwards [ht] with t e
      exact if_pos (e.2.trans_lt h)
    rw [integral_congr_ae hz,integral_zero]
  obtain ⟨h0,h1,h2,_,_,hd⟩ := ranges hc
  have hz := arccos_lt_arccos h0.le h1 h2.le
  have hc0 := (arccos_nonneg _).trans_lt hz
  rw [eq, optimal, atomLaw_integral (fun i => ((feasible hc).1 i).le)] at hi
  simp [Fin.sum_univ_succ, weights, times, hc0, hz, hd.ne'] at hi

theorem first_horizon :
    ∃ c : ℝ, Root c ∧
      IsProbabilityMeasure (optimal c) ∧ FlatLaw 6 (optimal c) ∧
      (∀ᵐ t ∂optimal c, t ∈ Set.Icc 0 (arccos c)) ∧
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ),
        (∀ᵐ t ∂ν, t ∈ Set.Icc 0 T) → FlatLaw 6 ν → arccos c ≤ T) ∧
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        (∀ᵐ t ∂ν, t ∈ Set.Icc 0 (arccos c)) → FlatLaw 6 ν → ν = optimal c) := by
  obtain ⟨x,hx⟩ := root_exists
  exact ⟨x,hx,optimal_prob hx,optimal_mixes hx,optimal_supported hx,
    fun _ _ _ ht hm => law_horizon hx ht hm,fun _ _ ht hm => law_unique hx ht hm⟩

#print axioms forced_law
#print axioms law_unique
#print axioms law_horizon
#print axioms first_horizon
end CycleMixing.Hexagon
