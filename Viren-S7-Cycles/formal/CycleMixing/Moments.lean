import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
The last separating-hyperplane contradiction, for any finite quadrature rule.
The Fourier estimates bounding the three expectations are inputs, proved in
the paper. The exact finite-orbit test is included separately below.
-/
noncomputable section
namespace CycleMixing
open Finset

variable {I : Type} [Fintype I]

def avg (w g : I → ℝ) : ℝ := ∑ i, w i * g i

theorem variance_cubic (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hf : ∀ i, 0 ≤ 1 + f i)
    (hm : avg w f = 0) :
    (avg w fun i => f i ^ 2)^2 - (avg w fun i => f i ^ 2) ≤ avg w fun i => f i ^ 3 := by
  let X := avg w fun i => f i ^ 2
  have hX : ∑ i, w i * f i ^ 2 = X := rfl
  have hp : 0 ≤ ∑ i, w i * ((1 + f i) * (f i - X)^2) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (hf i) (sq_nonneg _))
  have eq : ∀ i, w i * ((1 + f i) * (f i - X)^2) =
      w i * f i ^ 3 + (1 - 2*X) * (w i * f i ^ 2) +
      (X^2 - 2*X) * (w i * f i) + X^2 * w i := by
    intro i
    ring
  simp_rw [eq, sum_add_distrib, ← mul_sum] at hp
  unfold avg at hm
  rw [hm, h1, hX] at hp
  change X^2 - X ≤ ∑ i, w i * f i ^ 3
  linarith

theorem norm_cap {X Y D p K W : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hW : 0 < W) (hK : 0 ≤ K) (hbound : K * W + 1 < p^2 * W^2)
    (hX : p * D^2 ≤ X) (hY : Y ≤ K * D^3) (h : X^2 - X ≤ Y) : D < W := by
  by_contra! hg
  have hD : 0 < D := lt_of_lt_of_le hW hg
  have hD2 : W^2 ≤ D^2 := by nlinarith
  have hp2 : p^2 * W^2 ≤ p * D^2 :=
    mul_le_mul (by nlinarith : p^2 ≤ p) hD2 (sq_nonneg _) hp.le
  have hbase : 1 ≤ p * D^2 := by linarith [mul_nonneg hK hW.le]
  have hsq : (p*D^2)^2 - p*D^2 ≤ X^2-X := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hX)
       (show 0 ≤ X + p*D^2 - 1 by linarith)]
  have hh : p^2 * D^2 ≤ K*D + 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < D^2 by positivity)
    nlinarith only [hsq, h, hY, mul_le_mul_of_nonneg_right hp1 (sq_nonneg D)]
  have ht := mul_le_mul_of_nonneg_right hh hW.le
  have hu := mul_lt_mul_of_pos_right hbound hD
  have hx := mul_le_mul_of_nonneg_left hg (show 0 ≤ p^2 * D * W by positivity)
  nlinarith only [ht, hu, hx, hg]

def Regime (p K U V W : ℝ) : Prop :=
  (p = 949/1000 ∧ K = 11 ∧ U = -167/1000 ∧ V = 105/10000 ∧ W = 13) ∨
  (p = 978/1000 ∧ K = 15 ∧ U = -167/1000 ∧ V = 50/10000 ∧ W = 16) ∨
  (p = 1 ∧ K = 43/10 ∧ U = -166/1000 ∧ V = 18/1000 ∧ W = 5)

theorem no_separator (w f test : I → ℝ) {D p K U V W : ℝ}
    (reg : Regime p K U V W)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (ht : ∀ i, 0 ≤ test i) (hm : avg w f = 0)
    (hX : p*D^2 ≤ avg w (fun i => f i ^ 2))
    (hY : avg w (fun i => f i ^ 3) ≤ K * D^3)
    (htilt : avg w (fun i => (1 + f i) * test i) ≤ U + V * D) :
    ∃ i, 1 + f i < 0 := by
  have bounds : 0 < p ∧ p ≤ 1 ∧ 0 < W ∧ 0 ≤ K ∧ K*W+1 < p^2*W^2 ∧
      0 ≤ V ∧ U+V*W < 0 := by
    rcases reg with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
      norm_num
  obtain ⟨hp,hp1,hW,hK,hb,hV,hend⟩ := bounds
  by_contra! hn
  have low : 0 ≤ avg w (fun i => (1 + f i)*test i) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (hn i) (ht i))
  have cap := norm_cap hp hp1 hW hK hb hX hY (variance_cubic w f hw h1 hn hm)
  linarith [mul_le_mul_of_nonneg_left cap.le hV]

/-- Exact certificate: each column is a vector of orbit sums. -/
theorem orbit_certificate {J : Type} [Fintype J] (A : I → J → ℝ)
    (b : I → ℝ) (w : J → ℝ) (m : ℝ)
    (pos : ∀ j, 0 ≤ w j) (hm : 0 < m)
    (bal : ∀ i, (∑ j, w j * A i j) = -m * b i)
    (u : I → ℝ) (mean : ∑ i, u i * b i = 1) :
    ∃ j, (∑ i, u i * A i j) < 0 := by
  by_contra! h
  have t : 0 ≤ ∑ j, w j * (∑ i, u i * A i j) :=
    sum_nonneg fun j _ => mul_nonneg (pos j) (h j)
  simp_rw [mul_sum] at t
  rw [sum_comm] at t
  simp_rw [mul_left_comm (w _) (u _), ← mul_sum, bal,
           mul_left_comm (u _) (-m), ← mul_sum, mean] at t
  linarith

#print axioms variance_cubic
#print axioms norm_cap
#print axioms no_separator
#print axioms orbit_certificate
end CycleMixing
