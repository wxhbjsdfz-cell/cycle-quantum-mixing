import CycleMixing.Response

/-!
A sharp time horizon for the hexagon. All statements here are for finite
probability spaces, with the spectrum and the Fourier transform as in Fourier.lean.
-/
noncomputable section
namespace CycleMixing.Hexagon
open Finset Real

def F (c : ℝ) := 25*c^3 + 34*c^2 + 7*c - 3
def Root (c : ℝ) : Prop :=
  c ∈ Set.Icc (-902264/1000000:ℝ) (-902263/1000000:ℝ) ∧ F c = 0

theorem root_exists : ∃ c, Root c := by
  have h : Continuous F := by unfold F; fun_prop
  exact intermediate_value_Icc (show (-902264/1000000:ℝ) ≤ -902263/1000000 by norm_num)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ by norm_num [F, Set.mem_Icc])

theorem root_unique {c d : ℝ} (hc : Root c) (hd : Root d) : c = d := by
  obtain ⟨⟨hc₁,hc₂⟩,hc⟩ := hc
  obtain ⟨⟨hd₁,hd₂⟩,hd⟩ := hd
  have h : 0 < 25*(c^2+c*d+d^2)+34*(c+d)+7 := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos
      (show c + 9/10 ≤ 0 by linarith) (show d + 9/10 ≤ 0 by linarith),
      sq_nonneg (c+9/10),sq_nonneg (d+9/10)]
  have e : (c-d)*(25*(c^2+c*d+d^2)+34*(c+d)+7) = 0 := by
    unfold F at hc hd
    linear_combination hc - hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h.ne')

def z (c : ℝ) := (25*c^2 - 16*c - 24)/18
def a (c : ℝ) := -(575*c^2 + 307*c - 246)/1134
def b (c : ℝ) := -2*(16175*c^2 + 11798*c - 3061)/2313
def d (c : ℝ) := (4223875*c^2 + 3051995*c - 543156)/291438

variable {c : ℝ} {ι : Type} [Fintype ι]

theorem ranges (hc : Root c) : -1 < c ∧ c < z c ∧ z c < 1 ∧ 0 < a c ∧
    0 < b c ∧ 0 < d c := by
  obtain ⟨⟨hl,hr⟩,_⟩ := hc
  have lo : (902263/1000000:ℝ)^2 ≤ c^2 := by nlinarith
  have hi : c^2 ≤ (902264/1000000:ℝ)^2 := by nlinarith
  unfold a b d z
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

def weights (c : ℝ) : Fin 3 → ℝ := ![a c, b c, d c]
def times (c : ℝ) : Fin 3 → ℝ := ![0, arccos (z c), arccos c]

theorem sum_weights (c : ℝ) : ∑ i, weights c i = 1 := by
  simp [Fin.sum_univ_succ, weights, a, b, d]
  ring

theorem feasible (hc : Root c) :
    (∀ i, 0 < weights c i) ∧ (∀ i, times c i ∈ Set.Icc 0 (arccos c)) ∧
    Mixed 6 (weights c) (times c) := by
  obtain ⟨h0,h1,h2,ha,hb,hd⟩ := ranges hc
  have h3 := arccos_lt_arccos h0.le h1 h2.le
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [weights,ha,hb,hd]
  · intro i
    fin_cases i <;> simp [times,Set.mem_Icc,arccos_nonneg,h3.le]
  rw [six_iff _ _ (sum_weights _)]
  have he := hc.2
  unfold F at he
  simp only [avg, Fin.sum_univ_succ, weights, times, Matrix.cons_val_zero,
    Matrix.cons_val_succ, cos_zero, cos_arccos h0.le (h1.trans h2).le,
    cos_arccos (h0.trans h1).le h2.le]
  unfold a b d q₁ q₂ q₃ z
  refine ⟨?_,?_,?_⟩
  · linear_combination (-(2830625*c^3 - 5408200*c^2 - 373771*c + 970671)/1311471) * he
  · linear_combination (-(141531250*c^5 - 360990000*c^4 - 7368900*c^3 + 438947762*c^2 -
       110737290*c - 108521649)/11803239) * he
  · linear_combination (-(1769140625*c^7 - 5644625000*c^6 + 1097433750*c^5 +
       10561945975*c^4 - 5944875886*c^3 - 6439331547*c^2 + 2790697617*c + 1698505551)/
       106229151) * he

def A (c : ℝ) := -625*c^4/648 - 25*c^3/162 + 155*c^2/162 + 29*c/54 + 7/36
def B (c : ℝ) := 25*c^2/72 - 7*c/72 - 5/24
def test (c x : ℝ) := (1-x)*(x-c)*(x-z c)^2

theorem dual (hc : Root c) (x : ℝ) :
    test c x = A c * q₁ x + B c * q₂ x + (-1/8) * q₃ x := by
  have he := hc.2
  unfold F at he
  unfold test z A B q₁ q₂ q₃
  linear_combination ((50*c^2*x - 50*c^2 - 32*c*x + 107*c - 30*x - 60)/648) * he

theorem forced (hc : Root c) (w t : ι → ℝ) (hw : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i) (ht : ∀ i, t i ∈ Set.Icc 0 (arccos c))
    (hm : Mixed 6 w t) (i : ι) :
    t i = 0 ∨ t i = arccos (z c) ∨ t i = arccos c := by
  obtain ⟨h0,h1,h2,_⟩ := ranges hc
  obtain ⟨e1,e2,e3⟩ := (six_iff _ _ hw).mp hm
  have m : avg w (fun j => test c (cos (t j))) = 0 := by
    unfold avg at e1 e2 e3 ⊢
    simp_rw [dual hc, mul_add, mul_left_comm (w _) (A c), mul_left_comm (w _) (B c),
      mul_left_comm (w _) (-1/8), sum_add_distrib, ← mul_sum, e1, e2, e3]
    ring
  have nn (j : ι) (_ : j ∈ (univ:Finset ι)) : 0 ≤ w j * test c (cos (t j)) := by
    have h := cos_le_cos_of_nonneg_of_le_pi (ht j).1 (arccos_le_pi _) (ht j).2
    rw [cos_arccos h0.le (h1.trans h2).le] at h
    exact mul_nonneg (hp j).le (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr h)) (sq_nonneg _))
  have e := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp m i (mem_univ _))).resolve_left
    (hp i).ne'
  have u := arccos_cos (ht i).1 ((ht i).2.trans (arccos_le_pi _))
  simp only [test, mul_eq_zero, sub_eq_zero, sq_eq_zero_iff] at e
  rcases e with (e|e)|e
  · rw [← e, arccos_one] at u
    exact .inl u.symm
  · rw [e] at u
    exact .inr (.inr u.symm)
  · rw [e] at u
    exact .inr (.inl u.symm)
def det (x y u : ℝ) :=
  (q₂ y - q₂ u) * q₁ x + (q₁ u - q₁ y) * q₂ x + (q₁ y*q₂ u - q₁ u*q₂ y)

theorem det_ne (hc : Root c) : det 1 (z c) c ≠ 0 := by
  have e : det 1 (z c) c = -3*(674*c^2+802*c+267)/25 := by
    have he := hc.2
    unfold F at he
    unfold det q₁ q₂ z
    linear_combination (-(31250*c^5 - 93750*c^4 - 26550*c^3 + 276175*c^2 -
        165075*c - 82557)/18225) * he
  rw [e]
  have h : 0 < 674*c^2+802*c+267 := by nlinarith [sq_nonneg (674*c+401)]
  exact ne_of_lt (by linarith)

theorem det_mean (w t : ι → ℝ) (hw : ∑ i, w i = 1)
    (hm : Mixed 6 w t) (y u : ℝ) :
    avg w (fun i => det (cos (t i)) y u) = q₁ y*q₂ u - q₁ u*q₂ y := by
  obtain ⟨e1,e2,_⟩ := (six_iff _ _ hw).mp hm
  unfold avg at e1 e2 ⊢
  simp_rw [det, mul_add (w _) _ _, mul_left_comm (w _) (q₂ y - q₂ u),
    mul_left_comm (w _) (q₁ u - q₁ y), sum_add_distrib, ← mul_sum, ← sum_mul, e1, e2, hw]
  ring

def area (y u : ℝ) := q₁ y*q₂ u - q₁ u*q₂ y

theorem interpolation (hc : Root c) (w t : ι → ℝ) (hw : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i) (ht : ∀ i, t i ∈ Set.Icc 0 (arccos c))
    (hm : Mixed 6 w t) (g : ℝ → ℝ) :
    det 1 (z c) c * avg w (fun i => g (t i)) =
      g 0 * area (z c) c + g (arccos (z c)) * area c 1 + g (arccos c) * area 1 (z c) := by
  obtain ⟨h0,h1,h2,_⟩ := ranges hc
  have e (i : ι) : det 1 (z c) c * g (t i) =
      g 0 * det (cos (t i)) (z c) c + g (arccos (z c)) * det (cos (t i)) c 1 +
      g (arccos c) * det (cos (t i)) 1 (z c) := by
    rcases forced hc w t hw hp ht hm i with t0|tz|tc
    · rw [t0,cos_zero]
      unfold det
      ring
    · rw [tz, cos_arccos (h0.trans h1).le h2.le]
      unfold det
      ring
    · rw [tc, cos_arccos h0.le (h1.trans h2).le]
      unfold det
      ring
  unfold area
  rw [← det_mean w t hw hm (z c) c, ← det_mean w t hw hm c 1, ← det_mean w t hw hm 1 (z c)]
  simp only [avg, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  linear_combination w i * e i

/-- Uniqueness in distribution on the shortest possible time interval. -/
theorem unique (hc : Root c) (w t : ι → ℝ) (hw : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i) (ht : ∀ i, t i ∈ Set.Icc 0 (arccos c))
    (hm : Mixed 6 w t) (g : ℝ → ℝ) :
    avg w (fun i => g (t i)) =
      a c * g 0 + b c * g (arccos (z c)) + d c * g (arccos c) := by
  obtain ⟨hw',ht',hm'⟩ := feasible hc
  have e1 := interpolation hc w t hw hp ht hm g
  have e2 := interpolation hc _ _ (sum_weights c) hw' ht' hm' g
  have eq := mul_left_cancel₀ (det_ne hc) (e1.trans e2.symm)
  rw [eq]
  simp [avg, Fin.sum_univ_succ, weights, times, add_assoc]

/-- Every finitely supported protocol on nonnegative times has this lower bound. -/
theorem horizon (hc : Root c) (w t : ι → ℝ) (hw : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i) (ht : ∀ i, 0 ≤ t i)
    (hm : Mixed 6 w t) : ∃ i, arccos c ≤ t i := by
  by_contra! h
  have htc (i : ι) : t i ∈ Set.Icc 0 (arccos c) := ⟨ht i, (h i).le⟩
  obtain ⟨h0,h1,h2,_,_,hd⟩ := ranges hc
  have hz := arccos_lt_arccos h0.le h1 h2.le
  have hc0 := (arccos_nonneg _).trans_lt hz
  have eq := unique hc w t hw hp htc hm (fun x => if x < arccos c then 0 else 1)
  simp [avg, h, hc0, hz] at eq
  exact hd.ne eq

#print axioms root_exists
#print axioms root_unique
#print axioms feasible
#print axioms unique
#print axioms horizon
end CycleMixing.Hexagon
