import CycleMixing.SevenBounds

/-! Two exact laws from oriented determinants. No floating-point input. -/
noncomputable section
namespace CycleMixing.Seven
open Finset Real MeasureTheory

structure Row where
  x : ℝ
  y : ℝ
  z : ℝ

def vol (a b c : Row) :=
  a.x * (b.y*c.z-c.y*b.z) + b.x * (c.y*a.z-a.y*c.z) + c.x * (a.y*b.z-b.y*a.z)

def actual (j : ℕ) : Row := ⟨U (time j), V (time j), W (time j)⟩
def model (j : ℕ) : Row := ⟨a1 j, a2 j, a3 j⟩

def Near (x u : ℝ) := |x| ≤ 7 ∧ |u| ≤ 8 ∧ |x-u| ≤ 1/10^9

theorem bounded (t : ℝ) (r : ZMod 7) : |response t r| ≤ 7 := by
  unfold response
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : ZMod 7, |cos (t*(mode (j+r)-mode j))|
    _ ≤ ∑ _ : ZMod 7, (1:ℝ) := Finset.sum_le_sum fun _ _ => abs_cos_le_one _
    _ = 7 := by simp [ZMod.card]

theorem near {x u : ℝ} (b : |x| ≤ 7) (c : |x-u| ≤ 1/10^9) : Near x u := by
  refine ⟨b, ?_, c⟩
  rw [abs_le] at b c ⊢
  constructor <;> linarith

theorem three {x y z a b c : ℝ} (hx : Near x a) (hy : Near y b) (hz : Near z c) :
    |x*(y*z)-a*(b*c)| ≤ 2/10^7 := by
  have h1 : |(x-a)*(y*z)| ≤ (1/10^9)*(7*7:ℝ) := by
    simp only [abs_mul]
    gcongr
    · exact hx.2.2
    · exact hy.1
    · exact hz.1
  have h2 : |a*((y-b)*z)| ≤ (8:ℝ)*((1/10^9)*7) := by
    simp only [abs_mul]
    gcongr
    · exact hx.2.1
    · exact hy.2.2
    · exact hz.1
  have h3 : |a*(b*(z-c))| ≤ (8:ℝ)*(8*(1/10^9)) := by
    simp only [abs_mul]
    gcongr
    · exact hx.2.1
    · exact hy.2.1
    · exact hz.2.2
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

theorem row_error (j : ℕ) (hj : j ≤ 82) :
    Near (actual j).x (model j).x ∧ Near (actual j).y (model j).y ∧
    Near (actual j).z (model j).z := by
  obtain ⟨a,b,c⟩ := control j hj
  exact ⟨near (bounded _ _) a, near (bounded _ _) b, near (bounded _ _) c⟩

theorem model_pos (a b c : ℕ) (p : Pos a b c) :
    1/10000 < vol (model a) (model b) (model c) := by
  have hd := Dpos
  have e : (D:ℝ)^(a+b+c) < 10000 * (det a b c:ℝ) := by
    unfold Pos at p
    exact_mod_cast p
  unfold det at e
  push_cast at e
  rw [pow_add, pow_add] at e
  simp only [vol, model, a1, a2, a3]
  field_simp
  linarith

theorem volume_positive {a b c : ℕ} (ha : a ≤ 82) (hb : b ≤ 82) (hc : c ≤ 82)
    (p : Pos a b c) : 0 < vol (actual a) (actual b) (actual c) := by
  obtain ⟨ax,ay,az⟩ := row_error _ ha
  obtain ⟨bx,byy,bz⟩ := row_error _ hb
  obtain ⟨cx,cy,cz⟩ := row_error _ hc
  have v := model_pos _ _ _ p
  have e1 := three ax byy cz
  have e2 := three ax cy bz
  have e3 := three bx cy az
  have e4 := three bx ay cz
  have e5 := three cx ay bz
  have e6 := three cx byy az
  rw [abs_le] at e1 e2 e3 e4 e5 e6
  unfold vol at v ⊢
  linarith only [v,e1,e2,e3,e4,e5,e6]

def mass (a b c d : ℕ) : Fin 4 → ℝ :=
  ![vol (actual b) (actual c) (actual d), vol (actual c) (actual a) (actual d),
    vol (actual a) (actual b) (actual d), vol (actual b) (actual a) (actual c)]

def nodes (a b c d : ℕ) : Fin 4 → ℝ := ![time a,time b,time c,time d]

set_option maxHeartbeats 800000 in
theorem balanced (a b c d : ℕ) (r : ZMod 7) (hr : r ≠ 0) :
    ∑ i, mass a b c d i * response (nodes a b c d i) r = 0 := by
  have cases : ∀ j : ZMod 7, j ≠ 0 → j=1 ∨ j=2 ∨ j=3 ∨ j= -1 ∨ j= -2 ∨ j= -3 := by decide
  rw [Fin.sum_univ_four]
  rcases cases r hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [mass, nodes, vol, actual, U, V, W, response_neg] <;> ring

def Rule (a b c d : ℕ) :=
  atomLaw (fun i => mass a b c d i / ∑ j, mass a b c d j) (nodes a b c d)

theorem realizes {a b c d : ℕ} (ha : a ≤ 82) (hb : b ≤ 82) (hc : c ≤ 82) (hd : d ≤ 82)
    (e : Simplex a b c d) (S : Set ℝ) (i1 : time a ∈ S) (i2 : time b ∈ S)
    (i3 : time c ∈ S) (i4 : time d ∈ S) :
    IsProbabilityMeasure (Rule a b c d) ∧ UAM 7 (Rule a b c d) ∧
    (∀ᵐ t ∂Rule a b c d, t ∈ S) := by
  obtain ⟨v1,v2,v3,v4⟩ := e
  have pos : ∀ i, 0 < mass a b c d i := by
    intro i
    fin_cases i
    · exact volume_positive hb hc hd v1
    · exact volume_positive hc ha hd v2
    · exact volume_positive ha hb hd v3
    · exact volume_positive hb ha hc v4
  have tot : 0 < ∑ j, mass a b c d j := sum_pos (fun j _ => pos j) univ_nonempty
  have nonneg : ∀ i, 0 ≤ mass a b c d i / ∑ j, mass a b c d j :=
    fun i => (div_pos (pos i) tot).le
  have prob : IsProbabilityMeasure (Rule a b c d) := by
    exact atomLaw_prob (by rw [← Finset.sum_div, div_self tot.ne']) nonneg
  refine ⟨prob, ?_, ?_⟩
  · rw [matrix_test (by decide)]
    intro r hr
    unfold Rule
    rw [atomLaw_integral nonneg]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, balanced _ _ _ _ _ hr, zero_div]
  · apply atomLaw_supported
    intro i
    fin_cases i
    · exact i1
    · exact i2
    · exact i3
    · exact i4

#print axioms volume_positive
#print axioms balanced
#print axioms realizes
end CycleMixing.Seven
