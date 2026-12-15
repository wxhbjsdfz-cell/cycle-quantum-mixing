import CycleMixing.SevenAngles

/-! From six enclosures to uniform bounds on all responses used in Paper VI. -/
noncomputable section
namespace CycleMixing.Seven
open Finset Real

theorem sin_mul (x : ℝ) (n : ℕ) : |sin (n*x)| ≤ n*|sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add, add_mul, one_mul]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul]
    exact add_le_add (by simpa using (mul_le_mul ih (abs_cos_le_one x)
      (abs_nonneg _) (by positivity))) (by simpa using
        (mul_le_mul_of_nonneg_right (abs_cos_le_one (n*x)) (abs_nonneg (sin x))))

theorem cos_mul (x y : ℝ) (n : ℕ) : |cos (n*x)-cos (n*y)| ≤ (n:ℝ)^2 * |cos x-cos y| := by
  rw [cos_sub_cos, cos_sub_cos, show ((n:ℝ)*x+n*y)/2 = n*((x+y)/2) by ring,
    show ((n:ℝ)*x-n*y)/2 = n*((x-y)/2) by ring]
  simp only [abs_mul, abs_neg, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have h := mul_le_mul (sin_mul ((x+y)/2) n) (sin_mul ((x-y)/2) n) (abs_nonneg _)
    (by positivity)
  linarith

theorem Dpos : 0 < (D:ℝ) := by norm_num [D]

theorem num_rec (p : ℤ) (n : ℕ) :
    num p (n+2) = 2*p*num p (n+1)-D^2*num p n := by rfl

theorem formula (p : ℤ) (y : ℝ) (hy : cos y = (p:ℝ)/D) (n : ℕ) :
    (num p n:ℝ) = (D:ℝ)^n * cos (n*y) := by
  have h : (D:ℝ) * cos y = p := by rw [hy, mul_div_cancel₀ _ Dpos.ne']
  induction n using Nat.twoStepInduction with
  | zero => change ((1:ℤ):ℝ) = _; simp
  | one => change (p:ℝ) = _; simpa only [pow_one, Nat.cast_one, one_mul] using h.symm
  | more n ih jh =>
    rw [num_rec]
    push_cast at *
    have e : cos (((n:ℝ)+2)*y) + cos ((n:ℝ)*y) = 2*cos ((n+1)*y)*cos y := by
      rw [cos_add_cos, show (((n:ℝ)+2)*y+n*y)/2 = (n+1)*y by ring,
        show (((n:ℝ)+2)*y-n*y)/2 = y by ring]
    rw [ih,jh,← h]
    linear_combination - (D:ℝ)^(n+2) * e

def approx (p : ℤ) (j : ℕ) := (num p j:ℝ)/(D:ℝ)^j

theorem step_bound {v : ℝ} {p : ℤ} (hc : Close v p) (hp : 0 ≤ p ∧ p ≤ D)
    (j : ℕ) (hj : j ≤ 82) :
    |cos ((j:ℝ)/42 * v)-approx p j| ≤ 1/10^10 := by
  have h1 : (0:ℝ) ≤ p := by exact_mod_cast hp.1
  have h2 : (p:ℝ) ≤ D := by exact_mod_cast hp.2
  let y := arccos ((p:ℝ)/D)
  have hy : cos y = (p:ℝ)/D := cos_arccos
    (by linarith [div_nonneg h1 Dpos.le]) ((div_le_one Dpos).mpr h2)
  rw [approx,formula p y hy, mul_div_cancel_left₀ _ (pow_ne_zero j Dpos.ne'),
    show (j:ℝ)/42 * v = j*(v/42) by ring]
  have h := cos_mul (v/42) y j
  rw [hy] at h
  have upper : (j:ℝ) ≤ 82 := by exact_mod_cast hj
  have hs : (j:ℝ)^2 ≤ 82^2 := by gcongr
  exact h.trans ((mul_le_mul hs hc (abs_nonneg _) (by norm_num)).trans (by norm_num))

def U (t : ℝ) := response t (1:ZMod 7)
def V (t : ℝ) := response t (2:ZMod 7)
def W (t : ℝ) := response t (3:ZMod 7)

theorem reverse (t a b : ℝ) : cos (t*(a-b)) = cos (t*(b-a)) := by
  rw [show t*(a-b) = -(t*(b-a)) by ring, cos_neg]

theorem formula1 (t : ℝ) : U t = 1 + 2*(cos (t*(2-X)) + cos (t*(X-Y)) + cos (t*(Y-Z))) := by
  rw [U, response, sum7]
  simp only [zero_add, show (1:ZMod 7) + 1 = 2 by decide,
    show (2:ZMod 7) + 1 = 3 by decide,
    show (3:ZMod 7) + 1 = 4 by decide,
    show (4:ZMod 7) + 1 = 5 by decide,
    show (5:ZMod 7) + 1 = 6 by decide,
    show (6:ZMod 7) + 1 = 0 by decide, z0,z4,z5,z6,
    show mode (1:ZMod 7) = X by rfl, show mode (2:ZMod 7) = Y by rfl,
    show mode (3:ZMod 7) = Z by rfl, sub_self, mul_zero, cos_zero]
  rw [reverse t X 2, reverse t Y X, reverse t Z Y]
  ring

theorem formula2 (t : ℝ) : V t = 1 + 2*(cos (t*(2-Y)) + cos (t*(X-Z)) + cos (t*(Y-Z))) := by
  rw [V, response, sum7]
  simp only [zero_add, show (1:ZMod 7) + 2 = 3 by decide,
    show (2:ZMod 7) + 2 = 4 by decide,
    show (3:ZMod 7) + 2 = 5 by decide,
    show (4:ZMod 7) + 2 = 6 by decide,
    show (5:ZMod 7) + 2 = 0 by decide,
    show (6:ZMod 7) + 2 = 1 by decide, z0,z4,z5,z6,
    show mode (1:ZMod 7) = X by rfl, show mode (2:ZMod 7) = Y by rfl,
    show mode (3:ZMod 7) = Z by rfl, sub_self, mul_zero, cos_zero]
  rw [reverse t Y 2, reverse t Z X, reverse t Z Y]
  ring

theorem formula3 (t : ℝ) : W t = 1 + 2*(cos (t*(2-Z)) + cos (t*(X-Z)) + cos (t*(X-Y))) := by
  rw [W, response, sum7]
  simp only [zero_add, show (1:ZMod 7) + 3 = 4 by decide,
    show (2:ZMod 7) + 3 = 5 by decide,
    show (3:ZMod 7) + 3 = 6 by decide,
    show (4:ZMod 7) + 3 = 0 by decide,
    show (5:ZMod 7) + 3 = 1 by decide,
    show (6:ZMod 7) + 3 = 2 by decide, z0,z4,z5,z6,
    show mode (1:ZMod 7) = X by rfl, show mode (2:ZMod 7) = Y by rfl,
    show mode (3:ZMod 7) = Z by rfl, sub_self, mul_zero, cos_zero]
  rw [reverse t Z 2, reverse t Z X, reverse t Y X]
  ring

def a1 (j : ℕ) : ℝ := (b1 j:ℝ)/(D:ℝ)^j
def a2 (j : ℕ) : ℝ := (b2 j:ℝ)/(D:ℝ)^j
def a3 (j : ℕ) : ℝ := (b3 j:ℝ)/(D:ℝ)^j

def time (j : ℕ) : ℝ := (j:ℝ)/42

theorem control (j : ℕ) (hj : j ≤ 82) :
    |U (time j)-a1 j| ≤ 1/10^9 ∧ |V (time j)-a2 j| ≤ 1/10^9 ∧
    |W (time j)-a3 j| ≤ 1/10^9 := by
  obtain ⟨p,q,r,s,t,u⟩ := six
  have h1 := step_bound p (by decide) j hj
  have h2 := step_bound q (by decide) j hj
  have h3 := step_bound r (by decide) j hj
  have h4 := step_bound s (by decide) j hj
  have h5 := step_bound t (by decide) j hj
  have h6 := step_bound u (by decide) j hj
  have hd := pow_ne_zero j Dpos.ne'
  have e1 : a1 j = 1+2*(approx p01 j + approx p12 j + approx p23 j) := by
    unfold a1 b1 approx
    push_cast
    field_simp
  have e2 : a2 j = 1+2*(approx p02 j + approx p13 j + approx p23 j) := by
    unfold a2 b2 approx
    push_cast
    field_simp
  have e3 : a3 j = 1+2*(approx p03 j + approx p13 j + approx p12 j) := by
    unfold a3 b3 approx
    push_cast
    field_simp
  rw [e1,e2,e3,formula1,formula2,formula3,time]
  rw [abs_le] at h1 h2 h3 h4 h5 h6
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;> linarith

#print axioms cos_mul
#print axioms formula
#print axioms control
end CycleMixing.Seven
