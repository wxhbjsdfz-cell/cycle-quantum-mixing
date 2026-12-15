import CycleMixing.Chirp
import Mathlib.Algebra.Squarefree.Basic

/-!
Paper V, Section 3. The exact squarefree obstruction for quadratic phases and
injectivity of the differential on the even angular chart. Input and output
indices are actual residues. The derivative hypothesis uses the positive
representatives 1 through floor(n/2), with unnormalized responses.
-/

noncomputable section
namespace CycleMixing
open Finset
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem odd_two_unit (hn : Odd n) : IsUnit (2 : ZMod n) := by
  obtain ⟨m, hm⟩ := hn
  have hb : (2 : ZMod n) * ((m : ZMod n) + 1) = 1 := by
    have e : (2 : ZMod n) * m + 1 = 0 := by
      calc
        (2 : ZMod n) * m + 1 = ↑(2 * m + 1 : ℕ) := by push_cast; rfl
        _ = ↑n := by rw [← hm]
        _ = 0 := ZMod.natCast_self n
    linear_combination e
  exact ⟨⟨2, (m : ZMod n) + 1, hb, by rw [mul_comm, hb]⟩, rfl⟩

theorem chirp_factor_zero (hn : Odd n) {a : ZMod n} (ha : IsUnit a) (r : ZMod n) :
    chirpFactor a r = 0 ↔ r ^ 2 = 0 := by
  constructor
  · intro h
    have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right Complex.I_ne_zero)
    have d : a*r^2 - -(a*r^2) = 0 := by
      by_contra hne
      apply omega_ne hne
      rw [omega_sub, e, ← omega_sub, sub_self, omega_zero]
    rw [sub_neg_eq_add, ← two_mul, (odd_two_unit hn).mul_right_eq_zero,
      ha.mul_right_eq_zero] at d
    exact d
  · intro h
    simp [chirpFactor, h]

theorem all_factors_iff_squarefree (hn : Odd n) {a : ZMod n} (ha : IsUnit a) :
    (∀ r : ZMod n, r ≠ 0 → chirpFactor a r ≠ 0) ↔ Squarefree n := by
  constructor
  · intro h
    apply (isRadical_iff_squarefree_of_ne_zero (NeZero.ne n)).mp
    apply (isRadical_iff_pow_one_lt 2 one_lt_two).mpr
    intro m hm
    apply (ZMod.natCast_eq_zero_iff m n).mp
    by_contra hne
    apply h _ hne
    rw [chirp_factor_zero hn ha, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hm
  · intro hs r hr h
    rw [chirp_factor_zero hn ha] at h
    have e : ((r.val ^ 2 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val, h]
    rw [ZMod.natCast_eq_zero_iff, hs.dvd_pow_iff_dvd (by decide),
      ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at e
    exact hr e

theorem squarefree_chirp (hn : Odd n) (hs : Squarefree n)
    {a r : ZMod n} (ha : IsUnit a) (hr : r ≠ 0) :
    corr (chirp a) r = 0 ∧ chirpFactor a r ≠ 0 := by
  refine ⟨?_, (all_factors_iff_squarefree hn ha).mpr hs r hr⟩
  have h := (odd_two_unit hn).mul ha
  rw [chirp_corr, if_neg (mt h.mul_right_eq_zero.mp hr), mul_zero]

theorem realFourier_inv (v : ZMod n → ℝ) (j : ZMod n) :
    (∑ k : ZMod n, realFourier v k * omega (k * -j)) = (n : ℂ) * v j := by
  unfold realFourier
  simp_rw [sum_mul]
  rw [sum_comm]
  have e (x k : ZMod n) :
      (v x : ℂ) * omega (x*k) * omega (k * -j) = (v x : ℂ) * omega (k * (x-j)) := by
    rw [mul_assoc, ← omega_add]
    congr 2
    ring
  simp_rw [e, ← mul_sum, orthogonality, sub_eq_zero]
  simp [mul_comm]

theorem realFourier_even {v : ZMod n → ℝ} (hv : ∀ j, v (-j) = v j)
    (k : ZMod n) : realFourier v (-k) = realFourier v k := by
  unfold realFourier
  apply Fintype.sum_equiv (Equiv.neg (ZMod n))
  intro j
  simp [hv]

/-- A zero derivative on every independent row forces a zero angle perturbation. -/
theorem chirp_rigidity (hn : Odd n) (hs : Squarefree n)
    {a : ZMod n} (ha : IsUnit a) (v : ZMod n → ℝ) (hv : ∀ j, v (-j) = v j)
    (hv0 : v 0 = 0)
    (hd : ∀ r : ZMod n, r ≠ 0 → r.val ≤ n / 2 →
      HasDerivAt (fun t => corr (tilt a v t) r) 0 (0 : ℝ)) :
    ∀ j, v j = 0 := by
  have hz (r : ZMod n) (hr : r ≠ 0) (hl : r.val ≤ n / 2) :
      realFourier v (2*a*r) = 0 := by
    have h := (chirp_derivative a r v).unique (hd r hr hl)
    exact (mul_eq_zero.mp h).resolve_left (squarefree_chirp hn hs ha hr).2
  have hall (k : ZMod n) (hk : k ≠ 0) : realFourier v k = 0 := by
    obtain ⟨u, hu⟩ := (odd_two_unit hn).mul ha
    let r : ZMod n := ↑(u⁻¹) * k
    have he : 2*a*r = k := by rw [← hu]; simp [r, ← mul_assoc]
    have hr : r ≠ 0 := fun e => hk (by rw [← he, e, mul_zero])
    rw [← he]
    by_cases hl : r.val ≤ n / 2
    · exact hz r hr hl
    · have hneg : (-r).val ≤ n / 2 := by
        rw [ZMod.neg_val, if_neg hr]
        omega
      have d := hz (-r) (neg_ne_zero.mpr hr) hneg
      rwa [mul_neg, realFourier_even hv] at d
  have hconst (j : ZMod n) : (n : ℂ) * v j = realFourier v 0 := by
    rw [← realFourier_inv, sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [hall k hk, zero_mul]
    · simp
  have h0 := hconst 0
  rw [hv0, Complex.ofReal_zero, mul_zero] at h0
  intro j
  have h := (hconst j).trans h0.symm
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn')

/-- Conversely a vanishing factor gives an even cosine perturbation, corrected
by its value at zero, that is invisible to first order in every row. -/
theorem chirp_rigidity_iff (hn : Odd n) {a : ZMod n} (ha : IsUnit a) :
    (∀ v : ZMod n → ℝ, (∀ j, v (-j) = v j) → v 0 = 0 →
      (∀ r : ZMod n, r ≠ 0 → r.val ≤ n / 2 →
        HasDerivAt (fun t => corr (tilt a v t) r) 0 (0 : ℝ)) →
      ∀ j, v j = 0) ↔ Squarefree n := by
  refine ⟨?_, fun hs => chirp_rigidity hn hs ha⟩
  intro rig
  apply (all_factors_iff_squarefree hn ha).mp
  intro s hs hzero
  have hu := (odd_two_unit hn).mul ha
  let l := 2*a*s
  have hl : l ≠ 0 := mt hu.mul_right_eq_zero.mp hs
  let v := fun j : ZMod n => mode (l*j) - mode (0 : ZMod n)
  have hv (j : ZMod n) : v (-j) = v j := by simp [v, mode_neg]
  have ev (k : ZMod n) (hk : k ≠ 0) :
      realFourier v k =
        (if k+l=0 then (n:ℂ) else 0) + (if k-l=0 then (n:ℂ) else 0) := by
    unfold realFourier
    simp_rw [v, Complex.ofReal_sub, sub_mul]
    rw [sum_sub_distrib, ← mul_sum, orthogonality, if_neg hk, mul_zero, sub_zero]
    exact mode_fourier l k
  have flat (r : ZMod n) (hr : r ≠ 0) (_ : r.val ≤ n / 2) :
      HasDerivAt (fun t => corr (tilt a v t) r) 0 (0 : ℝ) := by
    have H := chirp_derivative a r v
    rw [ev _ (mt hu.mul_right_eq_zero.mp hr)] at H
    by_cases ep : 2*a*r+l=0
    · have e : r = -s := by
        apply hu.mul_right_inj.mp
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_left ep
      have hz : chirpFactor a r = 0 := by
        rw [chirp_factor_zero hn ha, e, neg_sq]
        exact (chirp_factor_zero hn ha _).mp hzero
      rwa [hz, zero_mul] at H
    by_cases em : 2*a*r-l=0
    · have e : r = s := hu.mul_right_inj.mp (sub_eq_zero.mp em)
      have hz : chirpFactor a r = 0 := e.symm ▸ hzero
      rwa [hz, zero_mul] at H
    rwa [if_neg ep, if_neg em, zero_add, mul_zero] at H
  have allzero := rig v hv (by simp [v]) flat
  have h := ev l hl
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : l + l ≠ 0 := by
    rw [← two_mul]
    exact mt (odd_two_unit hn).mul_right_eq_zero.mp hl
  simp [realFourier, allzero, he, hn'.symm] at h

#print axioms chirp_rigidity_iff
#print axioms all_factors_iff_squarefree
#print axioms squarefree_chirp
#print axioms realFourier_inv
#print axioms chirp_rigidity
end CycleMixing
