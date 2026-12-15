import CycleMixing.SmallOdd

/-! Paper VI. Integer Chebyshev recurrences on the 1/42 grid.
The connection to the actual cycle is proved in SevenBounds and Seven. -/

namespace CycleMixing.Seven

def D : ℤ := 1000000000000000
def p01 : ℤ := 999839278761975
def p02 : ℤ := 998305968944070
def p03 : ℤ := 995905651156632
def p12 : ℤ := 999188619763605
def p13 : ℤ := 997366265481744
def p23 : ℤ := 999478172828939

def state (p : ℤ) : ℕ → ℤ × ℤ :=
  Nat.rec (1, p) (fun _ a => (a.2, 2*p*a.2-D^2*a.1))

def num (p : ℤ) (j : ℕ) : ℤ := (state p j).1

def b1 (j : ℕ) := D^j + 2*(num p01 j + num p12 j + num p23 j)
def b2 (j : ℕ) := D^j + 2*(num p02 j + num p13 j + num p23 j)
def b3 (j : ℕ) := D^j + 2*(num p03 j + num p13 j + num p12 j)

def det (a b c : ℕ) : ℤ :=
  b1 a * (b2 b*b3 c - b2 c*b3 b) + b1 b * (b2 c*b3 a - b2 a*b3 c) +
    b1 c * (b2 a*b3 b - b2 b*b3 a)

def Pos (a b c : ℕ) := D^(a+b+c) < 10000 * det a b c

instance (a b c : ℕ) : Decidable (Pos a b c) := by unfold Pos; infer_instance

def Simplex (a b c d : ℕ) := Pos b c d ∧ Pos c a d ∧ Pos a b d ∧ Pos b a c

instance (a b c d : ℕ) : Decidable (Simplex a b c d) := by
  unfold Simplex
  infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem discrete : Simplex 36 38 80 82 := by decide +kernel
theorem continuous : Simplex 37 38 79 80 := by decide +kernel

theorem ticks : ∀ m : Fin 41, let j := 2*m.val
    38*D^j ≤ 467792 * b1 j - 827077 * b2 j + 1000000 * b3 j := by decide +kernel

theorem window : ∀ m : Fin 79, let j := m.val
    25 * D^j ≤ 52 * b1 j - 90 * b2 j + 100 * b3 j := by decide +kernel

#print axioms discrete
#print axioms continuous
#print axioms ticks
#print axioms window

end CycleMixing.Seven
