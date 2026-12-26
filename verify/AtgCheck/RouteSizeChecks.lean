import AtgCheck.RouteDyadic

/-! A small, decidable certificate of the inequalities on sizes.
The integers are the bit lengths and multiplicities emitted by Zig.
There are no floating-point logs or comparisons at subnormal scales. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank
namespace Dyadic
variable {r t : ℕ} {T : Labels (Letters r t)} {S : Space J K} {H : ℝ}

structure Ratio where
  num : ℕ
  den : ℕ

namespace Ratio
variable (x : Ratio)

def val := (x.num : ℝ) / x.den
def budget : Ratio := ⟨x.den,10000*x.num⟩
def rest : Ratio := ⟨x.den-x.num,200*x.den⟩

lemma bounds (p : 0 < x.den) (h : x.den ≤ x.num) : 1 ≤ x.val ∧ x.budget.val = fraction x.val := by
  have d : (0:ℝ) < x.den := by exact_mod_cast p
  have n : (0:ℝ) < x.num := by exact_mod_cast p.trans_le h
  refine ⟨(one_le_div d).mpr (Nat.cast_le.mpr h),?_⟩
  simp only [val,budget,offset,fraction,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  norm_num

lemma remaining (h : x.num < x.den) : x.val < 1 ∧ x.rest.val = fractionB x.val := by
  have d : (0:ℝ) < x.den := by exact_mod_cast Nat.zero_lt_of_lt h
  refine ⟨(div_lt_one d).mpr (Nat.cast_lt.mpr h),?_⟩
  simp only [val,rest,fractionB,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h.le]
  field_simp

lemma shortfall (p : 0 < x.den) {n d b : ℕ}
    (h : n*x.den ≤ b*x.den + d*x.num) :
    (n:ℝ) - x.val*d ≤ b := by
  have y : (n:ℝ)*x.den ≤ b*(x.den:ℝ)+d*(x.num:ℝ) := by exact_mod_cast h
  have q : (0:ℝ) < x.den := by exact_mod_cast p
  rw [val,sub_le_comm,div_mul_eq_mul_div,le_div_iff₀ q]
  linarith

end Ratio

structure Level where
  j : ℕ
  k : ℕ
  a : ℕ
  e : ℕ
  m : ℕ

namespace Level
variable (u : Level)

def parameter := 2^u.j
def scale := (2:ℝ)^u.k
def lambda := u.j * radices u.a u.e
def twice := (u.m+2)*(4*u.j+3*u.lambda)

def Good : Prop :=
  2 ≤ u.j ∧ 2 ≤ u.k ∧ u.m+2 ≤ 2^(u.j*u.a) ∧ u.k ≤ u.j*u.e

instance : Decidable u.Good := by unfold Good;infer_instance

def Ready (x : Ratio) (d : ℕ) :=
  x.den ≤ x.num * 2^u.k ∧ u.twice * x.den ≤ 2*d*x.num
instance (x : Ratio) (d : ℕ) : Decidable (u.Ready x d) := by unfold Ready;infer_instance

lemma large (h : u.Good) : 3 ≤ u.scale := by
  have a := pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) h.2.1
  exact le_trans (by norm_num) a

lemma loss_eq (J : Type) [Fintype J] (card : Fintype.card J = u.m) :
    2 * loss J u.parameter u.a u.e 1 = u.twice := by
  simp only [loss,parameter,card,twice,lambda,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,Real.logb_pow]
  rw [Real.logb_self_eq_one (by norm_num)]
  ring

lemma threshold {x : Ratio} {d : ℕ} (p : 0 < x.den) (h : u.Ready x d)
    (J : Type) [Fintype J] (card : Fintype.card J = u.m) :
    1 ≤ x.val * u.scale ∧ loss J u.parameter u.a u.e 1 ≤ x.val * (d:ℝ) := by
  have q : (0:ℝ) < x.den := by exact_mod_cast p
  constructor
  · rw [Ratio.val,div_mul_eq_mul_div,one_le_div q,scale]
    exact_mod_cast h.1
  rw [Ratio.val,div_mul_eq_mul_div,le_div_iff₀ q]
  have a : (u.twice:ℝ) * x.den ≤ 2*d*(x.num:ℝ) := by exact_mod_cast h.2
  rw [← u.loss_eq J card] at a
  linarith only [a]

end Level

structure Size where
  level : Level
  C : ℕ
  D : ℕ
  E : ℕ
  F : ℕ
  aux : ℕ
  bA : ℕ
  bB : ℕ
  shared : ℕ
  r : ℕ
  t : ℕ
  peak : Option ℕ

namespace Size
variable (z : Size)

def N := z.C+z.D+z.E+z.F+z.aux
def count := z.r+z.t
def degree := 2*(z.count+1)
def logMass := z.degree*(z.N+1)

def rankOK := match z.peak with
  | none => True
  | some k => k+3000*z.level.k ≤ z.N

instance : Decidable z.rankOK := by unfold rankOK;split <;> infer_instance

def Basic (c : Ratio) : Prop :=
  z.level.Good ∧ 1 ≤ z.N ∧ z.N ≤ z.D * 2^z.level.k ∧
  z.aux * 2^(2*z.level.k) ≤ z.N ∧ z.shared + z.bA + z.bB = z.N ∧
  z.count ≤ 2^(5*z.level.k) ∧ z.rankOK ∧
  z.N*c.den ≤ (z.bA+z.bB)*c.den + z.D*c.num

def Two (M : Ratio) : Prop :=
  0 < M.den ∧ M.den ≤ M.num ∧ z.Basic M.budget ∧ z.level.Ready M.budget z.D ∧
  z.F*M.den ≤ M.num*z.D ∧
  (z.E+z.F)*M.budget.den ≤ z.bA*M.budget.den + z.D*M.budget.num

def One (c : Ratio) : Prop :=
  0 < c.num ∧ c.num < c.den ∧ z.Basic c ∧ z.level.Ready c.rest z.D ∧
  z.r = 0 ∧ z.level.m = 0

instance (c : Ratio) : Decidable (z.Basic c) := by unfold Basic;infer_instance
instance (M : Ratio) : Decidable (z.Two M) := by unfold Two;infer_instance
instance (c : Ratio) : Decidable (z.One c) := by unfold One;infer_instance

end Size
end Dyadic
end AtgCheck.Route
