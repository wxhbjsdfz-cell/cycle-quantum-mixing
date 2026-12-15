import CycleMixing.Contact

/-!
The two closed-form examples of Paper V. No numerical input is assumed.
Both statements start from the adjacency matrix exponential on the cycle
and quantify over arbitrary Borel laws on bounded nonnegative times.
-/

noncomputable section
namespace CycleMixing
open Finset Real MeasureTheory Filter

def UniqueFirst (n : ℕ) [NeZero n] (T : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ UAM n μ ∧ (∀ᵐ t ∂μ, t ∈ Set.Icc 0 T) ∧ μ {T} ≠ 0 ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℝ), UAM n ν →
      (∀ᵐ t ∂ν, t ∈ Set.Icc 0 L) → T ≤ L ∧ (L ≤ T → ν = μ)

namespace Triangle
def T : ℝ := 2 * π / 9

theorem formula (t : ℝ) : response t (1 : ZMod 3) = 1 + 2 * cos (3*t) := by
  have E : mode (1 : ZMod 3) = -1 := by
    rw [mode, show ZMod.val (1 : ZMod 3) = 1 by decide]
    norm_num [show (2:ℝ)*π/3 = 2*(π/3) by ring, cos_two_mul, cos_pi_div_three]
  have sum3 (f : ZMod 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
    rw [← (ZMod.finEquiv 3).toEquiv.sum_comp]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  rw [response, sum3]
  simp only [zero_add, show (1 : ZMod 3) + 1 = 2 by decide,
    show (2 : ZMod 3) + 1 = 0 by decide,
    show mode (2 : ZMod 3) = -1 by rw [show (2 : ZMod 3) = -1 by decide, mode_neg, E],
    E, show mode (0 : ZMod 3) = 2 by simp [mode]]
  rw [show t * (-1 - 2) = -(3*t) by ring, show t * (2 - -1) = 3*t by ring]
  simp [cos_neg]
  ring

theorem at_T : response T (1 : ZMod 3) = 0 := by
  rw [formula, show 3*T = 2*(π/3) by unfold T; ring, cos_two_mul, cos_pi_div_three]
  norm_num

theorem before {t : ℝ} (h0 : 0 ≤ t) (ht : t < T) : 0 < response t (1 : ZMod 3) := by
  have h : cos (3*T) < cos (3*t) := by
    unfold T at *
    apply Real.strictAntiOn_cos
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith
  have e := at_T
  rw [formula] at e ⊢
  linarith

theorem first : UniqueFirst 3 T (Measure.dirac T) := by
  have p : 0 < T := by unfold T; positivity
  have m : UAM 3 (Measure.dirac T) := by
    rw [matrix_test (by decide)]
    intro r hr
    have cases : ∀ u : ZMod 3, u ≠ 0 → u = 1 ∨ u = -1 := by decide
    rcases cases r hr with rfl|rfl <;> simp [response_neg, at_T]
  have w : ∀ᵐ t ∂Measure.dirac T, t ∈ Set.Icc 0 T := by simp [p.le]
  have z : Measure.dirac T {T} ≠ 0 := by simp
  refine ⟨inferInstance, m, w, z, ?_⟩
  intro ν _ L hv he
  let R : Finset (ZMod 3) := {1}
  let c : ZMod 3 → ℝ := fun _ => 1
  have e (t : ℝ) : testCurve R c t = response t (1 : ZMod 3) := by simp [R,c,testCurve]
  have hp : SeparatesContacts R {T} := by
    intro f
    exact ⟨f T, fun _ => 0, fun t ht => by
      rw [Set.mem_singleton_iff.mp ht]
      simp [testCurve]⟩
  refine certified_horizon (by decide) (R := R) (c := c) (by decide)
    ?_ ?_ hp m w z hv he
  · rintro t ⟨h0,ht⟩
    rw [e]
    rcases ht.eq_or_lt with rfl|h
    · exact at_T.ge
    · exact (before h0 h).le
  · rintro t ⟨h0,ht⟩ hz
    rw [e] at hz
    exact Set.mem_singleton_iff.mpr (ht.eq_or_lt.resolve_right fun h => (before h0 h).ne' hz)
end Triangle

namespace Pentagon
def T : ℝ := 2 * π / 5
def d : ℝ := √5
def b : ℝ := (5 - d) / 2
def g : ℝ := (5 + d) / 2
def angle : ℝ := d * π / 5

theorem modes :
    mode (0 : ZMod 5) = 2 ∧ mode (1 : ZMod 5) = 2-b ∧ mode (2 : ZMod 5) = 2-g ∧
    mode (3 : ZMod 5) = 2-g ∧ mode (4 : ZMod 5) = 2-b := by
  have u : mode (1 : ZMod 5) = 2-b := by
    rw [mode, show ZMod.val (1 : ZMod 5) = 1 by decide]
    norm_num [show (2:ℝ)*π/5 = 2*(π/5) by ring, cos_two_mul, cos_pi_div_five, b, d]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have v : mode (2 : ZMod 5) = 2-g := by
    rw [mode, show ZMod.val (2 : ZMod 5) = 2 by decide]
    norm_num [show (2:ℝ)*π*2/5 = π-π/5 by ring, cos_pi_sub, cos_pi_div_five, g, d]
    ring
  exact ⟨by simp [mode], u, v,
    by rw [show (3:ZMod 5) = -2 by decide, mode_neg, v],
    by rw [show (4:ZMod 5) = -1 by decide, mode_neg, u]⟩

theorem sum5 (f : ZMod 5 → ℝ) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [← (ZMod.finEquiv 5).toEquiv.sum_comp]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

theorem formula1 (t : ℝ) :
    response t (1:ZMod 5) = 1 + 2*cos (b*t) + 2*cos (d*t) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := modes
  rw [response, sum5]
  simp only [zero_add, show (1:ZMod 5) + 1 = 2 by decide,
    show (2:ZMod 5) + 1 = 3 by decide, show (3:ZMod 5) + 1 = 4 by decide,
    show (4:ZMod 5) + 1 = 0 by decide, h0,h1,h2,h3,h4]
  rw [show t*(2-b-2) = -(b*t) by ring, show t*(2-(2-b)) = b*t by ring,
    show t*(2-g-(2-b)) = -(d*t) by unfold g b; ring,
    show t*(2-b-(2-g)) = d*t by unfold g b; ring]
  simp [cos_neg]
  ring

theorem formula2 (t : ℝ) :
    response t (2:ZMod 5) = 1 + 2*cos (g*t) + 2*cos (d*t) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := modes
  rw [response, sum5]
  simp only [zero_add, show (1:ZMod 5) + 2 = 3 by decide,
    show (2:ZMod 5) + 2 = 4 by decide, show (3:ZMod 5) + 2 = 0 by decide,
    show (4:ZMod 5) + 2 = 1 by decide, h0,h1,h2,h3,h4]
  rw [show t*(2-g-2) = -(g*t) by ring, show t*(2-(2-g)) = g*t by ring,
    show t*(2-g-(2-b)) = -(d*t) by unfold g b; ring,
    show t*(2-b-(2-g)) = d*t by unfold g b; ring]
  simp [cos_neg]
  ring

theorem d_bounds : 2 < d ∧ d < 5/2 := by
  have e : d^2 = 5 := Real.sq_sqrt (by norm_num)
  have p : 0 < d := by unfold d; positivity
  constructor <;> nlinarith

theorem value : response T (1:ZMod 5) = response T (2:ZMod 5) ∧ response T (1:ZMod 5) < 0 := by
  have h : π/3 < angle ∧ angle < π/2 := by
    unfold angle
    constructor <;> nlinarith [d_bounds.1, d_bounds.2, Real.pi_pos]
  have h0 : 0 < cos angle := cos_pos_of_mem_Ioo ⟨by linarith [h.1,Real.pi_pos],h.2⟩
  have h1 : cos angle < 1/2 := by
    rw [← cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [h.1,Real.pi_pos], by linarith [h.2,Real.pi_pos]⟩ h.1
  rw [formula1, formula2, show b*T = π-angle by unfold b T angle; ring,
      show g*T = π+angle by unfold g T angle; ring,
      show d*T = 2*angle by unfold T angle; ring, cos_pi_sub,
      add_comm π angle, cos_add_pi, cos_two_mul]
  exact ⟨rfl, by nlinarith⟩

theorem inside {t : ℝ} (hp : 0 < t) (ht : t < T) :
    response t (2:ZMod 5) < response t (1:ZMod 5) := by
  have hsin : 0 < sin (5*t/2) := by
    apply sin_pos_of_pos_of_lt_pi
    · positivity
    · unfold T at ht; linarith
  have ds : 0 < sin (d*t/2) := by
    apply sin_pos_of_pos_of_lt_pi
    · nlinarith [d_bounds.1]
    · unfold T at ht
      nlinarith [d_bounds.2]
  rw [formula1, formula2, show b*t = 5*t/2-d*t/2 by unfold b; ring,
    show g*t = 5*t/2+d*t/2 by unfold g; ring, cos_sub, cos_add]
  linarith [mul_pos hsin ds]

theorem P : 0 < T := by unfold T; positivity

theorem initial (r : ZMod 5) : response 0 r = 5 := by
  simp [response, ZMod.card]

theorem at_T (r : ZMod 5) (hr : r ≠ 0) :
    response T r = response T (1:ZMod 5) := by
  have cases : ∀ j : ZMod 5, j ≠ 0 → j=1 ∨ j=2 ∨ j= -2 ∨ j= -1 := by decide
  rcases cases r hr with rfl|rfl|rfl|rfl <;> simp [response_neg, value.1]

def lastWeight : ℝ := 5 / (5 - response T (1:ZMod 5))
def weights (b : Bool) := if b then lastWeight else 1-lastWeight
def times (b : Bool) := if b then T else 0
def law : Measure ℝ := atomLaw weights times

theorem den : 0 < 5 - response T (1:ZMod 5) := by linarith [value.2]

theorem weights_pos : ∀ j, 0 < weights j := by
  have h : 0 < lastWeight := div_pos (by norm_num) den
  have k : lastWeight < 1 := (div_lt_iff₀ den).mpr (by linarith [value.2])
  intro j
  cases j <;> simp [weights] <;> linarith

theorem prob : IsProbabilityMeasure law := by
  apply atomLaw_prob _ (fun j => (weights_pos j).le)
  rw [Fintype.sum_bool]
  simp [weights]

theorem mixes : UAM 5 law := by
  have := prob
  rw [matrix_test (by decide)]
  intro r hr
  unfold law
  rw [atomLaw_integral (fun j => (weights_pos j).le), Fintype.sum_bool]
  simp only [times, weights, if_true, Bool.false_eq_true, if_false, at_T r hr, initial]
  have h := den.ne'
  unfold lastWeight
  field_simp
  ring

theorem supported : ∀ᵐ t ∂law, t ∈ Set.Icc 0 T := by
  apply atomLaw_supported
  intro j
  cases j <;> simp [times, P.le]

theorem terminal : law {T} ≠ 0 := by
  have h : 0 < lastWeight := div_pos (by norm_num) den
  simp [law, atomLaw, weights, times, P.ne, ENNReal.ofReal_eq_zero, h.not_ge]

def R : Finset (ZMod 5) := {1,2}
def coeff (a : ZMod 5) : ℝ := if a = 1 then 1 else -1

theorem eval (t : ℝ) :
    testCurve R coeff t = response t (1 : ZMod 5) - response t (2 : ZMod 5) := by
  simp [testCurve, R, coeff, show (1:ZMod 5) ≠ 2 by decide,
    show (2:ZMod 5) ≠ 1 by decide, sub_eq_add_neg]

theorem interpolate : SeparatesContacts R {0,T} := by
  intro f
  let x := (f 0 - f T) / (5 - response T (1:ZMod 5))
  let v : ZMod 5 → ℝ := fun i => if i = 1 then x else 0
  have ev (t : ℝ) : testCurve R v t = x * response t (1:ZMod 5) := by
    simp [testCurve, R, v, show (1:ZMod 5) ≠ 2 by decide]
  refine ⟨f 0 - 5*x, v, ?_⟩
  intro t ht
  rw [ev]
  rcases Set.mem_insert_iff.mp ht with rfl|ht
  · rw [initial]
    ring
  · rw [Set.mem_singleton_iff.mp ht]
    have eq : x * (5-response T (1:ZMod 5)) = f 0 - f T :=
      div_mul_cancel₀ _ den.ne'
    linarith

theorem first : UniqueFirst 5 T law := by
  have := prob
  refine ⟨prob, mixes, supported, terminal, ?_⟩
  intro ν _ L hv he
  refine certified_horizon (by decide) (R := R) (c := coeff) (by decide)
    ?_ ?_ interpolate mixes supported terminal hv he
  · rintro t ⟨h0,ht⟩
    rw [eval, sub_nonneg]
    rcases h0.eq_or_lt with h|h
    · rw [← h, initial, initial]
    rcases ht.eq_or_lt with hT|hT
    · rw [hT, value.1]
    exact (inside h hT).le
  · rintro t ⟨h0,ht⟩ hz
    rw [eval, sub_eq_zero] at hz
    rcases h0.eq_or_lt with h|h
    · simp [← h]
    rcases ht.eq_or_lt with hT|hT
    · simp [hT]
    exact ((inside h hT).ne' hz).elim
end Pentagon

#print axioms Triangle.first
#print axioms Pentagon.value
#print axioms Pentagon.inside
#print axioms Pentagon.first
end CycleMixing
