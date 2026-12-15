import CycleMixing.TwoTimes
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Connect the Fourier criteria with the matrix exponential for the simple
cycle. All ordered pairs of starting and target vertices are included.
-/
noncomputable section
namespace CycleMixing
open Finset MeasureTheory ComplexConjugate
variable {n : ℕ} [NeZero n]

abbrev Mat (n : ℕ) := Matrix (ZMod n) (ZMod n) ℂ

def adjacency (n : ℕ) : Mat n :=
  Matrix.of (fun a b => if b = a + 1 ∨ b = a - 1 then 1 else 0)

def basis (n : ℕ) [NeZero n] : Mat n := Matrix.of (fun a j => omega (a*j))
def dual (n : ℕ) [NeZero n] : Mat n := Matrix.of (fun j b => conj (omega (b*j)) / n)

theorem basis_dual (n : ℕ) [NeZero n] : basis n * dual n = 1 := by
  ext a b
  simp only [basis, dual, Matrix.mul_apply, Matrix.of_apply, ← mul_div_assoc, ← omega_sub,
    ← sub_mul, Matrix.one_apply, ← sum_div]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp_rw [mul_comm (a-b), orthogonality, sub_eq_zero]
  split <;> simp [hn]

theorem dual_basis (n : ℕ) [NeZero n] : dual n * basis n = 1 := by
  ext a b
  simp only [dual, basis, Matrix.mul_apply, Matrix.of_apply, div_mul_eq_mul_div,
    mul_comm (conj _), ← omega_sub, ← mul_sub, Matrix.one_apply, ← sum_div]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [orthogonality, sub_eq_zero, eq_comm (a := b) (b := a)]
  split <;> simp [hn]

def fourierUnit (n : ℕ) [NeZero n] : (Mat n)ˣ :=
  ⟨basis n, dual n, basis_dual n, dual_basis n⟩

omit [NeZero n] in
theorem neighbors (h : 3 ≤ n) (a b : ZMod n) :
    adjacency n a b = (if b = a+1 then 1 else 0) + (if b = a-1 then 1 else 0) := by
  have hn : a+1 ≠ a-1 := by
    intro he
    have hb : (↑(2:ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination he
    exact (not_le.mpr h) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hb))
  simp only [adjacency, Matrix.of_apply]
  by_cases he : b = a+1
  · simp [he,hn]
  simp [he]

omit [NeZero n] in
theorem omega_mode (j : ZMod n) : omega j + conj (omega j) = (mode j:ℂ) := by
  rw [Complex.add_conj]
  unfold omega wave mode
  rw [Complex.exp_ofReal_mul_I_re]

def energy (t : ℝ) (j : ZMod n) : ℂ := (t:ℂ) * Complex.I * mode j

theorem eigen (h : 3 ≤ n) (t : ℝ) :
    ((t:ℂ) * Complex.I) • adjacency n * basis n =
      basis n * Matrix.diagonal (energy t) := by
  ext a j
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [neighbors h, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, if_true, basis, Matrix.of_apply, sub_mul, omega_add, omega_sub,
    energy, smul_eq_mul]
  rw [← omega_mode]
  ring

theorem exponential (h : 3 ≤ n) (t : ℝ) :
    NormedSpace.exp (((t:ℂ)*Complex.I) • adjacency n) =
      basis n * Matrix.diagonal (cyclePhase t) * dual n := by
  have hd : ((t:ℂ)*Complex.I) • adjacency n =
      (↑(fourierUnit n) : Mat n) * Matrix.diagonal (energy t) * (↑((fourierUnit n)⁻¹) : Mat n) := by
    change _ = basis n * Matrix.diagonal (energy t) * dual n
    rw [← eigen h, Matrix.mul_assoc, basis_dual, Matrix.mul_one]
  have he : NormedSpace.exp (@energy n t) = @cyclePhase n t := by
    funext j
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    simp only [wave, energy, cyclePhase, Complex.ofReal_mul]
    congr 1
    ring
  rw [hd, Matrix.exp_units_conj, Matrix.exp_diagonal, he]
  rfl

theorem evolution (h : 3 ≤ n) (t : ℝ) (a b : ZMod n) :
    NormedSpace.exp (((t:ℂ)*Complex.I) • adjacency n) a b =
      field (cyclePhase t) (a-b) / n := by
  rw [exponential h, Matrix.mul_apply, field, sum_div]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal, sub_mul, omega_sub]
  simp only [basis,dual,Matrix.of_apply]
  ring

/-- Unitarity, hence column normalization, for the same sign convention. -/
theorem unitary (t : ℝ) :
    let U := NormedSpace.exp (((t:ℂ)*Complex.I) • adjacency n)
    Matrix.conjTranspose U * U = (1 : Mat n) := by
  have a : Matrix.conjTranspose (adjacency n) = adjacency n := by
    ext i j
    simp only [adjacency, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star,
      star_one, star_zero]
    have he : i = j + 1 ∨ i = j - 1 ↔ j = i + 1 ∨ j = i - 1 := by
      constructor <;> rintro (h|h) <;> subst_vars <;> simp
    simp only [he]
  dsimp only
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, a]
  simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, mul_comm Complex.I (t:ℂ), neg_smul]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (((t:ℂ)*Complex.I) • adjacency n)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

theorem conservation (t : ℝ) (b : ZMod n) :
    ∑ a, Complex.normSq (NormedSpace.exp (((t:ℂ)*Complex.I) • adjacency n) a b) = 1 := by
  have he := congrArg (fun U : Mat n => U b b) (@unitary n _ t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.one_apply_eq, mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_sum] at he
  exact_mod_cast he

def UAM (n : ℕ) [NeZero n] (μ : Measure ℝ) : Prop :=
  ∀ a b : ZMod n, (∫ t : ℝ, Complex.normSq
    (NormedSpace.exp (((t:ℂ)*Complex.I) • adjacency n) a b) ∂μ) = 1 / (n:ℝ)

theorem uam_iff (h : 3 ≤ n) (μ : Measure ℝ) : UAM n μ ↔ FlatLaw n μ := by
  unfold UAM FlatLaw
  simp_rw [evolution h]
  exact ⟨fun H a => by simpa using H a 0, fun H a b => H (a-b)⟩

theorem matrix_test (h : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    UAM n μ ↔ ∀ r : ZMod n, r ≠ 0 → (∫ t, response t r ∂μ) = 0 :=
  (uam_iff h μ).trans (flatLaw_iff μ)

theorem square_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    UAM 4 μ ↔ ∀ᵐ t ∂μ, Real.cos (2*t) = 0 :=
  (uam_iff (by decide : 3 ≤ 4) μ).trans (fourLaw_iff μ)

open Hexagon Real in
theorem hexagon_horizon :
    ∃ c : ℝ, Root c ∧
      IsProbabilityMeasure (optimal c) ∧ UAM 6 (optimal c) ∧
      (∀ᵐ t ∂optimal c, t ∈ Set.Icc 0 (arccos c)) ∧
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ),
        (∀ᵐ t ∂ν, t ∈ Set.Icc 0 T) → UAM 6 ν → arccos c ≤ T) ∧
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        (∀ᵐ t ∂ν, t ∈ Set.Icc 0 (arccos c)) → UAM 6 ν → ν = optimal c) := by
  simp_rw [uam_iff (by decide : 3 ≤ 6)]
  exact first_horizon

open Hexagon Real in
theorem hexagon_pair {s t w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (h : cos s ≤ cos t) :
    UAM 6 (atomLaw (twoWeights w) (twoTimes s t)) ↔
      cos s = left ∧ cos t = right ∧ w = mass := by
  have hp : ∀ i, 0 ≤ twoWeights w i := by
    intro i
    fin_cases i
    · exact hw
    · exact sub_nonneg.mpr hw'
  rw [uam_iff (by decide), atomLaw_flat hp, two_iff h]

#print axioms evolution
#print axioms unitary
#print axioms conservation
#print axioms hexagon_pair
#print axioms matrix_test
#print axioms square_law
#print axioms hexagon_horizon
end CycleMixing
