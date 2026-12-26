import AtgCheck.RoutePlane

/-! From two arbitrary finite clusters and a memory split to a strict
gap after slab corrections. All constants and remainders are explicit.
The error charged for a split is in bits, as in Section 17.2. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
variable {k M g w L o : ℝ}

structure Load where
  C : ℝ
  D : ℝ
  E : ℝ
  F : ℝ
  aux : ℝ
  nnC : 0 ≤ C
  nnD : 0 ≤ D
  nnE : 0 ≤ E
  nnF : 0 ≤ F
  nnAux : 0 ≤ aux

def Load.total (m : Load) := m.C + m.D + m.E + m.F + m.aux

def discrepancy (m d : Load) :=
  |d.C-m.C/2| + |d.D-m.D/2| + |d.E-m.E/2| + |d.F-m.F/2|

def length (m d : Load) (η δ x : ℝ) :=
  (m.C-d.C) + d.C * costC η δ + (m.D-d.D) + d.D * costD η δ +
  (m.E-d.E) + d.E * costE η + (m.F-d.F) + d.F * costF η δ x +
  m.aux * costAux η δ x

def lengthB (m d : Load) (η : ℝ) :=
  m.C-d.C + m.D + (d.C + m.aux) * costB η

structure Cluster (I : Type) where
  pos : I → ℝ
  bits : I → ℝ
  nonneg : ∀ i, 0 ≤ bits i

namespace Cluster
variable [Fintype I] [Fintype J] (A : Cluster I) (B : Cluster J)

def weight := ∑ i, A.bits i
def charge (η : ℝ) := ∑ i, A.bits i * label η (A.pos i)

def Fits (A : Cluster I) (a ε : ℝ) : Prop := ∀ i, a ≤ A.pos i ∧ A.pos i ≤ a+ε

/-- Half the perimeter for each output label, plus the shared wire
between endpoints. Here b is the bit size of that wire. -/
def target (η b : ℝ) := b + A.charge η + B.charge η

lemma charge_le (r : ℝ) (h : ∀ i, r ≤ label η (A.pos i)) :
    A.weight * r ≤ A.charge η := by
  rw [charge,weight,Finset.sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (A.nonneg i)

theorem target_lower (aFit : A.Fits (1/3) ε) (bFit : B.Fits (2/3) ε)
    (small : ε ≤ 1/12) (tiny : 8*η^2 ≤ ε)
    (endpoint : n-g ≤ b + A.weight + B.weight)
    (capacity : A.weight + B.weight ≤ n) :
    n-g+η^2*(A.weight/2+B.weight/8-4*ε*n) ≤ A.target B η b := by
  have ha := A.charge_le (η:=η) _
    (fun i => label_A (aFit i).1 (aFit i).2 small)
  have hb := B.charge_le (η:=η) _
    (fun i => label_B (bFit i).1 (bFit i).2 small)
  have k : 0 ≤ A.weight + B.weight :=
    add_nonneg (sum_nonneg (fun i _ => A.nonneg i)) (sum_nonneg (fun i _ => B.nonneg i))
  have e : 0 ≤ ε := le_trans (by positivity) tiny
  unfold target
  linarith only [ha,hb,endpoint,
    mul_le_mul_of_nonneg_right tiny (mul_nonneg (sq_nonneg η) k),
    mul_le_mul_of_nonneg_left capacity (mul_nonneg (sq_nonneg η) e)]

end Cluster

variable (m d : Load)

theorem length_upper (pos : 0 ≤ δ) (small : δ ≤ 1/32)
    (lo : 1/3 ≤ x) (hi : x ≤ 1/3+1/12) :
    length m d η δ x ≤ m.total + η^2*
      (m.C/8+m.D*(1/8-δ/2)+m.E/2+m.F/2+11*δ^2*m.F+2*m.aux+2*discrepancy m d) := by
  have err (a b t : ℝ) (ht : 0 ≤ t) (lt : t ≤ 2) :
      b*t ≤ a/2*t + 2*|b-a/2| := by
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (b-a/2)) ht,
      mul_le_mul_of_nonneg_right lt (abs_nonneg (b-a/2))]
  have extra : d.C/4 + d.D*(1/4-δ) + d.E + d.F*(1+11*δ^2) ≤
      m.C/8 + m.D*(1/8-δ/2) + m.E/2 + m.F/2 + 11*δ^2*m.F + 2*discrepancy m d := by
    unfold discrepancy
    linarith only [err m.C d.C (1/4) (by norm_num) (by norm_num),
      err m.D d.D (1/4-δ) (by linarith) (by linarith),
      err m.E d.E 1 (by norm_num) (by norm_num),
      err m.F d.F (1+11*δ^2) (by positivity) (by nlinarith),
      mul_nonneg (sq_nonneg δ) m.nnF]
  unfold length Load.total
  linarith only [mul_le_mul_of_nonneg_left (controller_C (η:=η) pos small) d.nnC,
    mul_le_mul_of_nonneg_left (controller_D (η:=η) pos small) d.nnD,
    mul_le_mul_of_nonneg_left (follower_E (η:=η)) d.nnE,
    mul_le_mul_of_nonneg_left (follower_F (η:=η) pos small lo hi) d.nnF,
    mul_le_mul_of_nonneg_left (auxiliary (η:=η) pos small lo hi) m.nnAux,
    mul_le_mul_of_nonneg_left extra (sq_nonneg η)]

theorem lengthB_upper (noE : m.E = 0) (noF : m.F = 0) :
    lengthB m d η ≤ m.total + η^2*(m.C/8+m.aux/4+|d.C-m.C/2|/4) := by
  unfold lengthB Load.total
  linarith only [noE,noF,
    mul_le_mul_of_nonneg_left (through_B (η:=η)) (add_nonneg d.nnC m.nnAux),
    mul_le_mul_of_nonneg_left (le_abs_self (d.C-m.C/2)) (sq_nonneg η)]


/-- A finite, normalized form of the size and separation assumptions.
The next file supplies these inequalities eventually from s and N. -/
structure Window (m : Load) (s k η ε g : ℝ) : Prop where
  large : 3 ≤ s
  positive : 0 ≤ g
  small : ε ≤ 1/12
  tiny : 8*η^2 ≤ ε
  auxiliaries : m.aux ≤ k*m.D
  cluster : ε*m.total ≤ k*m.D
  gain : g ≤ η^2*(k*m.D)

/-- The constants δ = 1/(100 M) and c = δ/100 suffice. The input
discrepancy can be smaller than c n_D by any amount. -/
theorem saving (pos : 0 < δ) (ratio : 100*δ*M ≤ 1)
    (fraction : 100*k ≤ δ) (half : discrepancy m d ≤ k*m.D)
    (aux : m.aux ≤ k*m.D) (cluster : ε*m.total ≤ k*m.D)
    (follower : m.F ≤ M*m.D) (payA : m.E + m.F - k*m.D ≤ a)
    (total : m.total - k*m.D ≤ a+b) :
    m.C/8 + m.D*(1/8-δ/2) + m.E/2 + m.F/2 + 11*δ^2*m.F +
      2*m.aux + 2*discrepancy m d + 10*k*m.D ≤ a/2+b/8-4*ε*m.total := by
  unfold Load.total at *
  have reduce : 100*δ^2*m.F ≤ δ*m.D := by
    linarith only [mul_le_mul_of_nonneg_left follower (sq_nonneg δ),
      mul_le_mul_of_nonneg_right ratio (mul_nonneg pos.le m.nnD)]
  linarith only [reduce,payA,total,half,aux,cluster,m.nnAux,
    mul_le_mul_of_nonneg_right fraction m.nnD,mul_nonneg pos.le m.nnD]

theorem saving_B (fraction : 200*k ≤ 1-c)
    (half : |d.C-m.C/2| ≤ k*m.D)
    (aux : m.aux ≤ k*m.D) (cluster : ε*m.total ≤ k*m.D)
    (noE : m.E = 0) (noF : m.F = 0) (total : m.total - c*m.D ≤ b) :
    m.C/8 + m.aux/4 + |d.C-m.C/2|/4 + 10*k*m.D ≤ b/8-4*ε*m.total := by
  unfold Load.total at *
  linarith only [total,half,aux,cluster,noE,noF,abs_nonneg (d.C-m.C/2),
    mul_le_mul_of_nonneg_right fraction m.nnD]

variable {m d} [Fintype I] [Fintype J] (A : Cluster I) (B : Cluster J)

theorem gap (window : Window m s k η ε g)
    (pos : 0 < δ) (small : δ ≤ 1/32) (ratio : 100*δ*M ≤ 1) (fraction : 100*k ≤ δ)
    (lo : 1/3 ≤ x) (hi : x ≤ 1/3+ε)
    (half : discrepancy m d ≤ k*m.D) (follower : m.F ≤ M*m.D)
    (payA : m.E + m.F - k*m.D ≤ A.weight)
    (total : m.total - k*m.D ≤ A.weight+B.weight)
    (aFit : A.Fits (1/3) ε) (bFit : B.Fits (2/3) ε)
    (endpoint : m.total-g ≤ b + A.weight + B.weight)
    (capacity : A.weight + B.weight ≤ m.total)
    (overhead : o ≤ g) :
    length m d η δ x + o ≤ A.target B η b - g := by
  have up := length_upper m d (η:=η) pos.le small lo
    (hi.trans (add_le_add le_rfl window.small))
  have low := A.target_lower B aFit bFit window.small window.tiny endpoint capacity
  have save := saving m d pos ratio fraction half window.auxiliaries window.cluster
    follower payA total
  linarith only [up,low,mul_le_mul_of_nonneg_left save (sq_nonneg η),
    window.gain,window.positive,overhead]

theorem gap_B (window : Window m s k η ε g) (fraction : 200*k ≤ 1-c)
    (half : |d.C-m.C/2| ≤ k*m.D) (noE : m.E = 0) (noF : m.F = 0)
    (noA : A.weight = 0) (total : m.total - c*m.D ≤ B.weight)
    (aFit : A.Fits (1/3) ε) (bFit : B.Fits (2/3) ε)
    (endpoint : m.total-g ≤ b + A.weight + B.weight)
    (capacity : A.weight + B.weight ≤ m.total) (overhead : o ≤ g) :
    lengthB m d η + o ≤ A.target B η b - g := by
  have up := lengthB_upper m d (η:=η) noE noF
  have low := A.target_lower B aFit bFit window.small window.tiny endpoint capacity
  rw [noA] at low
  have save := saving_B m d fraction half window.auxiliaries window.cluster noE noF total
  linarith only [up,low,mul_le_mul_of_nonneg_left save (sq_nonneg η),
    window.gain,window.positive,overhead]

end AtgCheck.Route
