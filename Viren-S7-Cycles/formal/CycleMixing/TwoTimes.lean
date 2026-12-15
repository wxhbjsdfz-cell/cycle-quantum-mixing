import CycleMixing.HexagonLaw

/-!
Exact classification of a two-time rule on the hexagon. The two cosines
are put in increasing order. Zero or repeated atoms are allowed as inputs.
-/
noncomputable section
namespace CycleMixing.Hexagon
open Real MeasureTheory Finset

def uStar : ℝ := (1 - √6)/10
def left : ℝ := (2 - √6 - √10)/4
def right : ℝ := (2 - √6 + √10)/4
def mass : ℝ := (right - uStar)/(right - left)

def pairTest (x y w : ℝ) : Prop :=
  w*q₁ x + (1-w)*q₁ y = 0 ∧ w*q₂ x + (1-w)*q₂ y = 0 ∧ w*q₃ x + (1-w)*q₃ y = 0

def Rec (u v p : ℝ) : Prop :=
  1/2-u-v*u+p=0 ∧ (3*u-1/2)/4-v*(1/2-u)+p*u=0 ∧
    3/8-u/2-v*((3*u-1/2)/4)+p*(1/2-u)=0

theorem rec_test (x y w : ℝ) :
    pairTest x y w ↔ Rec (w*x+(1-w)*y) (x+y) (x*y) := by
  unfold pairTest Rec q₁ q₂ q₃
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination -h1/2
    · linear_combination (x+y)/2 * h1 - h2/8
    · linear_combination -(1/4+x*y/2) * h1 + (x+y)/8 * h2 - h3/8
  · rintro ⟨h1,h2,h3⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination -2*h1
    · linear_combination -8*(x+y)*h1 -8*h2
    · linear_combination (4+8*x*y-8*(x+y)^2)*h1 - 8*(x+y)*h2 - 8*h3

theorem rec_forced {u v p : ℝ} (r : Rec u v p) (hv : v ≤ 2) :
    u = uStar ∧ v = 1 - √6/2 ∧ p = -√6/4 := by
  obtain ⟨h1,h2,h3⟩ := r
  have ev : 2*v-10*u-1=0 := by
    linear_combination (-8*(u-3)/3)*h1 - (8*(4*u+3)/3)*h2 - (16*(2*u+3)/3)*h3
  have ep : 4*p-10*u+1=0 := by
    linear_combination (-4*(2*u-7)/3)*h1 - (8*(4*u+1)/3)*h2 - (32*(u+1)/3)*h3
  have eu : 20*u^2-4*u-1=0 := by
    linear_combination (8*(2*u^2-7*u+2)/3)*h1 + (8*(2*u+1)*(4*u-1)/3)*h2 +
      (32*(2*u^2+2*u-1)/3)*h3
  have root := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have lo : 2 < √(6:ℝ) := by nlinarith [Real.sqrt_nonneg 6]
  have he : (10*u-1-√6)*(10*u-1+√6)=0 := by nlinarith
  have sol : 10*u-1+√6=0 := (mul_eq_zero.mp he).resolve_left (by linarith)
  unfold uStar
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem pair_ranges : -1 < left ∧ left < uStar ∧ uStar < right ∧ right < 1 := by
  have sq6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have sq10 := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have lo6 : 2449/1000 < √(6:ℝ) := by nlinarith [Real.sqrt_nonneg 6]
  have hi6 : √(6:ℝ) < 245/100 := by nlinarith
  have lo10 : 3162/1000 < √(10:ℝ) := by nlinarith [Real.sqrt_nonneg 10]
  have hi10 : √(10:ℝ) < 3163/1000 := by nlinarith
  unfold left right uStar
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem pair_mass : 0 < mass ∧ mass < 1 := by
  obtain ⟨_,h1,h2,_⟩ := pair_ranges
  have h := sub_pos.mpr (h1.trans h2)
  exact ⟨div_pos (sub_pos.mpr h2) h,(div_lt_one h).mpr (by linarith)⟩

theorem pair_feasible : pairTest left right mass := by
  obtain ⟨_,h1,h2,_⟩ := pair_ranges
  have hn := (sub_pos.mpr (h1.trans h2)).ne'
  have hu : mass*left+(1-mass)*right=uStar := by
    unfold mass
    field_simp
    ring
  rw [rec_test, hu]
  have sq6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have sq10 := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have hv : left+right=1-√6/2 := by unfold left right; ring
  have hp : left*right= -√6/4 := by unfold left right; nlinarith only [sq6,sq10]
  rw [hv,hp]
  unfold Rec uStar
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [sq6]

theorem pair_iff {x y w : ℝ} (hx : x ≤ y) (hy : y ≤ 1) :
    pairTest x y w ↔ x=left ∧ y=right ∧ w=mass := by
  constructor
  · intro h
    obtain ⟨hu,hs,hp⟩ := rec_forced ((rec_test x y w).mp h) (by linarith)
    have sq6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
    have sq10 := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
    have diff : (y-x)^2=(√10/2)^2 := by
      nlinarith only [congrArg (fun z : ℝ => z^2) hs, hp,sq6,sq10]
    have he : y-x=√10/2 := by
      have hh := congrArg Real.sqrt diff
      rwa [Real.sqrt_sq (sub_nonneg.mpr hx),Real.sqrt_sq (by positivity)] at hh
    have h1 : x=left := by unfold left; linarith
    have h2 : y=right := by unfold right; linarith
    refine ⟨h1,h2,?_⟩
    unfold mass
    obtain ⟨_,hl,hr,_⟩ := pair_ranges
    apply (eq_div_iff (sub_pos.mpr (hl.trans hr)).ne').mpr
    rw [← h1,← h2]
    linarith
  · rintro ⟨rfl,rfl,rfl⟩
    exact pair_feasible

def twoWeights (w : ℝ) : Fin 2 → ℝ := ![w,1-w]
def twoTimes (s t : ℝ) : Fin 2 → ℝ := ![s,t]

theorem two_iff {s t w : ℝ} (h : cos s ≤ cos t) :
    Mixed 6 (twoWeights w) (twoTimes s t) ↔
    cos s = left ∧ cos t = right ∧ w = mass := by
  have hw : ∑ i, twoWeights w i = 1 := by simp [Fin.sum_univ_succ,twoWeights]
  rw [six_iff _ _ hw, ← pair_iff h (cos_le_one _)]
  simp [avg,Fin.sum_univ_succ,twoWeights,twoTimes,pairTest]

theorem two_attained : Mixed 6 (twoWeights mass) (twoTimes (arccos left) (arccos right)) := by
  obtain ⟨hm,hl,hr,hp⟩ := pair_ranges
  have h1 := cos_arccos hm.le (((hl.trans hr).trans hp).le)
  have h2 := cos_arccos ((hm.trans hl).trans hr).le hp.le
  exact (two_iff (by rw [h1,h2]; exact (hl.trans hr).le)).mpr ⟨h1,h2,rfl⟩

theorem two_later {c : ℝ} (hc : Root c) : arccos c < arccos left := by
  obtain ⟨⟨lo,hi⟩,_⟩ := hc
  apply arccos_lt_arccos pair_ranges.1.le _ (by linarith)
  have h6 : 24494/10000 < √(6:ℝ) := by
    nlinarith [Real.sqrt_nonneg 6,Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  have h10 : 31622/10000 < √(10:ℝ) := by
    nlinarith [Real.sqrt_nonneg 10,Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]
  unfold left
  linarith

theorem no_single (s : ℝ) : ¬ Mixed 6 (twoWeights 1) (twoTimes s s) := by
  intro h
  have e := (two_iff (s := s) (t := s) le_rfl).mp h
  exact pair_mass.2.ne e.2.2.symm

theorem two_horizon {s t w : ℝ} (h : cos s ≤ cos t) (hs : 0 ≤ s)
    (hm : Mixed 6 (twoWeights w) (twoTimes s t)) : arccos left ≤ s := by
  rw [← ((two_iff h).mp hm).1]
  rcases le_total s π with hp|hp
  · exact (arccos_cos hs hp).le
  · exact (arccos_le_pi _).trans hp

theorem two_is_later {s t w c : ℝ} (hc : Root c) (h : cos s ≤ cos t) (hs : 0 ≤ s)
    (hm : Mixed 6 (twoWeights w) (twoTimes s t)) : arccos c < s :=
  (two_later hc).trans_le (two_horizon h hs hm)

#print axioms two_horizon
#print axioms two_is_later
#print axioms pair_iff
#print axioms two_iff
#print axioms two_attained
#print axioms two_later
#print axioms no_single
end CycleMixing.Hexagon
