import CycleMixing.SevenUpper

/-! Paper VI. On seven sites the continuous first deadline lies in (39/21,40/21].
Rounding it up misses the first feasible grid tick, which is 41.
All four assertions use the matrix exponential and arbitrary Borel laws. -/

noncomputable section
namespace CycleMixing.Seven
open Real Finset MeasureTheory

def grid (m : ℕ) : Set ℝ := {t | ∃ j : ℕ, j ≤ m ∧ t = (j:ℝ)/21}
def linear (x y z t : ℝ) := x*U t + y*V t + z*W t

theorem on_grid (j : ℕ) (hj : j ≤ 40) : 37 ≤ linear 467792 (-827077) 1000000 (j/21) := by
  have g := ticks ⟨j,by omega⟩
  have b : 38 * (D:ℝ)^(2*j) ≤ 467792 * (b1 (2*j):ℝ) - 827077 * b2 (2*j) +
      1000000 * b3 (2*j) := by
    change 38*D^(2*j) ≤ 467792 * b1 (2*j) - 827077 * b2 (2*j) + 1000000 * b3 (2*j) at g
    exact_mod_cast g
  have p := Dpos
  have s : 38 ≤ 467792 * a1 (2*j) - 827077 * a2 (2*j) + 1000000 * a3 (2*j) := by
    unfold a1 a2 a3
    field_simp
    linarith
  obtain ⟨u,v,w⟩ := control (2*j) (by omega)
  rw [abs_le] at u v w
  rw [linear, show (j:ℝ)/21 = time (2*j) by unfold time; push_cast; ring]
  linarith

theorem at_grid (j : ℕ) (hj : j ≤ 78) : 24 ≤ linear 52 (-90) 100 (time j) := by
  have g := window ⟨j,by omega⟩
  have b : 25 * (D:ℝ)^j ≤ 52 * (b1 j:ℝ) - 90 * b2 j + 100 * b3 j := by
    change 25*D^j ≤ 52 * b1 j - 90 * b2 j + 100 * b3 j at g
    exact_mod_cast g
  have p := Dpos
  have s : 25 ≤ 52 * a1 j - 90 * a2 j + 100 * a3 j := by
    unfold a1 a2 a3
    field_simp
    linarith
  obtain ⟨u,v,w⟩ := control j (by omega)
  rw [abs_le] at u v w
  unfold linear
  linarith

theorem cos_err (x d : ℝ) (hd : |d| ≤ 1) :
    |cos (x+d) - cos x + d*sin x| ≤ d^2 := by
  have e := Complex.norm_exp_sub_one_sub_id_le (x := (d:ℂ) * Complex.I)
    (by simpa using hd)
  have h := le_trans (Complex.abs_re_le_norm
    (wave x * (wave d - 1 - (d:ℂ)*Complex.I)))
    (show ‖wave x * (wave d - 1 - (d:ℂ)*Complex.I)‖ ≤ d^2 by
      rw [norm_mul, show ‖wave x‖ = 1 from Complex.norm_exp_ofReal_mul_I x, one_mul]
      simpa [wave] using e)
  rw [mul_sub, mul_sub, ← wave_add, mul_one, Complex.sub_re, Complex.sub_re,
    wave_re, wave_re, Complex.mul_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    show (wave x).im = sin x from Complex.exp_ofReal_mul_I_im x] at h
  simpa [mul_comm d (sin x)] using h

def rate (r : ZMod 7) (t : ℝ) :=
  ∑ j : ZMod 7, -(mode (j+r) - mode j)*sin (t*(mode (j+r)-mode j))

theorem response_err (r : ZMod 7) (t s : ℝ) (d : |s-t| ≤ 1/42) :
    |response s r - response t r - (s-t)*rate r t| ≤ 1/15 := by
  have m (j : ZMod 7) : |mode j| ≤ 2 := by
    rw [mode, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_cos_le_one (2*π*j.val/7)]
  unfold response rate
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine le_trans (b := ∑ _ : ZMod 7, (4/42:ℝ)^2) (sum_le_sum ?_) (by norm_num [ZMod.card])
  intro j _
  let u := mode (j+r) - mode j
  have mt : |u| ≤ 4 := (abs_sub _ _).trans (by linarith [m (j+r), m j])
  have hd : |(s-t)*u| ≤ 4/42 := by
    rw [abs_mul]
    exact (mul_le_mul d mt (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he := cos_err (t*u) ((s-t)*u) (by linarith)
  rw [show t*u+(s-t)*u = s*u by ring] at he
  change |cos (s*u)-cos (t*u)-(s-t)*(-u*sin (t*u))| ≤ _
  rw [show cos (s*u)-cos (t*u)-(s-t)*(-u*sin (t*u)) =
    cos (s*u)-cos (t*u)+(s-t)*u*sin (t*u) by ring]
  exact he.trans (sq_le_sq.mpr (hd.trans (le_abs_self _)))

theorem over_interval (t : ℝ) (a : 0 ≤ t) (b : t ≤ 39/21) : 7 ≤ linear 52 (-90) 100 t := by
  let y := 52*rate 1 t - 90*rate 2 t + 100*rate 3 t
  have small (s : ℝ) (h : |s-t| ≤ 1/42) (k : (s-t)*y ≤ 0) :
      linear 52 (-90) 100 s ≤ linear 52 (-90) 100 t + 17 := by
    have h1 := response_err 1 t s h
    have h2 := response_err 2 t s h
    have h3 := response_err 3 t s h
    rw [abs_le] at h1 h2 h3
    unfold linear U V W
    unfold y at k
    linarith
  have step (j : ℕ) (cl : |time j-t| ≤ 1/42) (sg : (time j-t)*y ≤ 0) (last : j ≤ 78) :
      7 ≤ linear 52 (-90) 100 t := by
    linarith [small (time j) cl sg, at_grid _ last]
  let j := ⌊42*t⌋₊
  have lo : (j:ℝ) ≤ 42*t := Nat.floor_le (by positivity)
  have hi : 42*t < j+1 := Nat.lt_floor_add_one _
  have cap : j ≤ 78 := by
    have h : (j:ℝ) ≤ 78 := by linarith
    exact_mod_cast h
  by_cases z : j = 78
  · have ht : time j = t := by unfold time; rw [z] at lo ⊢; norm_num at lo ⊢; linarith
    exact step j (by rw [ht]; norm_num) (by rw [ht]; simp) cap
  rcases le_total 0 y with h|h
  · exact step j (by rw [abs_le, time]; constructor <;> linarith)
      (mul_nonpos_of_nonpos_of_nonneg (by unfold time; linarith) h) cap
  · exact step (j+1) (by rw [abs_le, time]; push_cast; constructor <;> linarith)
      (mul_nonpos_of_nonneg_of_nonpos (by unfold time; push_cast; linarith) h) (by omega)

theorem impossible (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : UAM 7 μ)
    (x y z c : ℝ) (hc : 0 < c) (h : ∀ᵐ t ∂μ, c ≤ linear x y z t) : False := by
  have hu : Integrable (fun t => x * U t) μ := (integrable_response μ 1).const_mul x
  have hv : Integrable (fun t => y * V t) μ := (integrable_response μ 2).const_mul y
  have hw : Integrable (fun t => z * W t) μ := (integrable_response μ 3).const_mul z
  have he := integral_mono_ae (integrable_const c) ((hu.add hv).add hw) h
  rw [matrix_test (by decide)] at m
  simp only [Pi.add_apply] at he
  have hsum : Integrable (fun t => x * U t + y * V t) μ := hu.add hv
  rw [integral_const, probReal_univ, one_smul, integral_add hsum hw,
    integral_add hu hv, integral_const_mul, integral_const_mul, integral_const_mul] at he
  unfold U V W at he
  rw [m 1 (by decide), m 2 (by decide), m 3 (by decide)] at he
  linarith

theorem rounding :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ UAM 7 μ ∧
      (∀ᵐ t ∂μ, t ∈ Set.Icc (0:ℝ) (40/21))) ∧
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν → UAM 7 ν →
      ¬(∀ᵐ t ∂ν, t ∈ Set.Icc (0:ℝ) (39/21))) ∧
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ UAM 7 μ ∧ (∀ᵐ t ∂μ, t ∈ grid 41)) ∧
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν → UAM 7 ν →
      ∀ m : ℕ, (∀ᵐ t ∂ν, t ∈ grid m) → 41 ≤ m) := by
  refine ⟨⟨_, realizes (by decide) (by decide) (by decide) (by decide) continuous
    _ ?_ ?_ ?_ ?_⟩, ?_, ⟨_, realizes (by decide) (by decide) (by decide) (by decide) discrete
    _ ?_ ?_ ?_ ?_⟩, ?_⟩
  · norm_num [time]
  · norm_num [time]
  · norm_num [time]
  · norm_num [time]
  · intro μ _ hm h
    exact impossible μ hm 52 (-90) 100 7 (by norm_num)
      (h.mono fun t ht => over_interval t ht.1 ht.2)
  · exact ⟨18, by decide, by norm_num [time]⟩
  · exact ⟨19, by decide, by norm_num [time]⟩
  · exact ⟨40, by decide, by norm_num [time]⟩
  · exact ⟨41, by decide, by norm_num [time]⟩
  intro μ _ hm m h
  by_contra! hc
  apply impossible μ hm 467792 (-827077) 1000000 37 (by norm_num)
  apply h.mono
  rintro _ ⟨j, hj, rfl⟩
  exact on_grid _ (by omega)

#print axioms on_grid
#print axioms over_interval
#print axioms rounding
end CycleMixing.Seven
