import AtgCheck.ProbePotential

/-! The two terms of f and the piecewise penalty j in Theorem 12.1. The index type is the disjoint union of data pairs and signed tile occurrences. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

abbrev Tile (n N : ℕ) := Fin n × Fin N
abbrev Item (n N k : ℕ) := Fin n ⊕ (Tile n N × Axis k)
abbrev Distances (n N k : ℕ) := Item n N k → ℝ

structure Params where
  M : ℝ
  c : ℝ
  W : ℝ
  t : ℝ
  p₀ : ℝ
  radius : 0 < M
  strong : 0 < c
  exponent : 0 < W
  scale : 0 < t

variable {n N : ℕ}

def data (x : Distances n N k) (i : Fin n) := x (.inl i)
def signed (x : Distances n N k) (j : Tile n N) (u : Axis k) := x (.inr (j,u))
def mean (x : Distances n N k) := totalN n (data x)

namespace Params
variable (P : Params)

def T := P.t^2
def α := 1 / P.W^4
def β := 1 / P.W^2
def fee := P.t^P.p₀
def tol (k : ℕ) := P.T/(100*k)
def threshold (k : ℕ) := P.T/(4*√(k:ℝ))
def B (N : ℕ) := P.α/(N*P.T^2)

lemma T_pos : 0 < P.T := sq_pos_of_pos P.scale
lemma α_pos : 0 < P.α := one_div_pos.mpr (pow_pos P.exponent _)
lemma β_pos : 0 < P.β := one_div_pos.mpr (pow_pos P.exponent _)
lemma fee_pos : 0 < P.fee := Real.rpow_pos_of_pos P.scale _
lemma tol_pos (k : ℕ) [NeZero k] : 0 < P.tol k :=
  div_pos P.T_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos _)))
lemma threshold_pos (k : ℕ) [NeZero k] : 0 < P.threshold k :=
  div_pos P.T_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))))
lemma B_nn (N : ℕ) : 0 ≤ P.B N :=
  div_nonneg P.α_pos.le (by positivity)

def atom : Item n N k → Atom
  | .inl _ => ⟨N,P.M,P.c,0,Nat.cast_nonneg _,P.radius.le,P.strong,le_rfl⟩
  | .inr _ => ⟨P.M+1,P.M,P.c,P.B N,add_nonneg P.radius.le zero_le_one,P.radius.le,P.strong,P.B_nn _⟩

def Box (x : Distances n N k) := Family.Box P.atom x

def f (x : Distances n N k) := Family.value P.atom n x

def grad (x : Distances n N k) := Family.grad P.atom x

def D (y x : Distances n N k) := Family.divergence P.atom n y x

def j (s : ℝ) := P.β * min (1/s) (1/P.T^4)

def excess (s : ℝ) (x : Distances n N k) :=
  if s = 1 then max (P.f x - P.j s) (mean x - 1) else P.f x-P.j s

def v (x : Distances n N k) (j : Tile n N) (u : Axis k) := hinge P.M (signed x j u)
def sum_sq (x : Distances n N k) := ∑ j, ∑ u, P.v x j u^2
def padding (n m : ℕ) := P.fee*m/n
def margin (s : ℝ) (m : ℕ) (y x : Distances n N k) :=
  s/2*P.D y x - P.padding n m

lemma f_eq (x : Distances n N k) :
    P.f x = P.c*innerN n x x + P.B N*P.sum_sq x/n := by
  simp only [f,Family.value,totalN,innerN,Fintype.sum_sum_type,Fintype.sum_prod_type,
    atom,Atom.value,v,signed,sum_sq,zero_mul,sum_add_distrib,← mul_sum,
    sum_const_zero,Tile,Axis,sq]
  ring

lemma D_eq (x y : Distances n N k) :
    P.D y x = P.f y - P.f x - innerN n (P.grad x) (y-x) := rfl

lemma strong_bound (x y : Distances n N k) :
    P.c * innerN n (y-x) (y-x) ≤ P.D y x :=
  Family.strong P.atom n x y (fun i => by cases i <;> exact le_rfl)

lemma upper (x y : Distances n N k) :
    P.D y x ≤ (P.c+P.B N) * innerN n (y-x) (y-x) :=
  Family.upper P.atom n x y (by
    rintro (_|_)
    · exact add_le_add le_rfl (P.B_nn N)
    · exact le_rfl)

lemma sum_sq_nn (x : Distances n N k) : 0 ≤ P.sum_sq x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma v_nn (x : Distances n N k) (i : Tile n N) (u : Axis k) : 0 ≤ P.v x i u := hinge_nn

variable {P} {x y : Distances n N k}

lemma Box.data (h : P.Box x) (i : Fin n) : 0 ≤ data x i ∧ data x i ≤ N := h (.inl i)

lemma Box.signed (h : P.Box x) (i : Tile n N) (u : Axis k) :
    0 ≤ signed x i u ∧ signed x i u ≤ P.M + 1 := h (.inr (i,u))

lemma Box.v_le (h : P.Box x) (i : Tile n N) (u : Axis k) : P.v x i u ≤ 1 :=
  hinge_le (h.signed i u).2

end Params

end AtgCheck.Probe
