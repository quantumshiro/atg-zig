import AtgCheck.FeedbackBridgeInduction

/-! Push the second substitution through any short exterior. A branch
only sees a single old exponent and port. The same sequence of
precisions works for every branch. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

open Tasks.Panel Substitution

namespace Catalog
variable {B X : Type} (p : Catalog B X)

def entry (j : ℤ) (b : B) (x : X) : ℚ :=
  ∑ i, if j = p.old i then ((p.jobs i).panel (p.shift i) b x).signed else 0

theorem collect (e : Exterior B) (x : X) :
    result (e.sum p x) = ∑ i, p.entry (e.power i) (e.port i) x := by
  rw [result,Fintype.sum_sigma]
  simp only [entry]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
    if e.power i = p.old j then ((p.jobs j).panel (p.shift j) (e.port i) x).signed else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_filter,sum_subtype _ (show ∀ i, i ∈ univ.filter (fun i => e.power i = p.old j) ↔
    e.power i = p.old j by simp)]
  rfl

end Catalog

namespace Batch
variable {I : Type} [Fintype I] {p : Substitution.Parameters}
  {len : I → ℕ}

abbrev Indices (len : I → ℕ) := Σ a, Fin (len a)
def flat {V : Type*} (f : ∀ a, Fin (len a) → V) (i : Fin (Fintype.card (Indices len))) :=
  let s := (Fintype.equivFin (Indices len)).symm i
  f s.1 s.2

theorem sum {R : Type} [AddCommMonoid R] (f : ∀ a, Fin (len a) → R) :
    ∑ i, flat f i = ∑ a, ∑ j, f a j := by
  rw [← Fintype.sum_sigma' (f:=f)]
  exact (Fintype.equivFin (Indices len)).symm.sum_comp (fun i => f i.1 i.2)

theorem merge (t : ∀ a, Fin (len a) → Path p) (m : ∀ a, Fin (len a) → ℤ)
    (v : Path p → ℚ) :
    contract (flat t) (flat m) v = ∑ a, contract (t a) (m a) v :=
  sum (fun a j => (m a j:ℚ)*v (t a j))

theorem cost {b : ℕ} {cap : ℝ} (m : ∀ a, Fin (len a) → ℤ)
    (card : Fintype.card I ≤ 2^b) (hc : 0 ≤ cap)
    (bound : ∀ a, (∑ j, |(m a j:ℝ)|) ≤ cap) :
    (∑ i, |((flat m i : ℤ):ℝ)|) ≤ (2:ℝ)^b * cap := by
  refine (sum (fun a j => |(m a j:ℝ)|)).le.trans ((sum_le_sum (fun a _ => bound a)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) hc

end Batch

/-- All bounds are for one port, independently of the exterior map.
The weight allowance reserves the selector and descriptor bits once. -/
structure Passes {B X : Type} (f : B → X → ℤ) (p : Catalog B X) (v bits z : ℕ) where
  rounds : ℕ
  count : rounds ≤ Halving.Scale.power z
  spec : ℕ → Substitution.Parameters
  prec : ∀ i, i < rounds → (spec i).z = 2*z
  cap : ℕ → ℝ
  positive : ∀ i, 0 ≤ cap i
  space : ∀ i, i < rounds → (2:ℝ)^bits * cap i ≤ 2^((spec i).b*(spec i).U)
  value : ℕ → ℤ → B → X → ℚ
  first : ∀ j b x, value 0 j b x = (2:ℚ)^j * (f b x:ℚ)
  last : ∀ j b x, |j| ≤ (v:ℤ)^4 → value rounds j b x = p.entry j b x
  size : ℕ → ℤ → B → X → ℕ
  paths : ∀ i j b x, Fin (size i j b x) → Path (spec i)
  weight : ∀ i j b x, Fin (size i j b x) → ℤ
  before : ∀ i, i < rounds → ∀ j b x, |j| ≤ (v:ℤ)^4 →
    value i j b x = contract (paths i j b x) (weight i j b x) Path.exactValue
  after : ∀ i, i < rounds → ∀ j b x, |j| ≤ (v:ℤ)^4 →
    value (i+1) j b x = contract (paths i j b x) (weight i j b x) Path.kept
  bound : ∀ i, i < rounds → ∀ j b x, |j| ≤ (v:ℤ)^4 →
    (∑ k, |(weight i j b x k:ℝ)|) ≤ cap i

namespace Passes
variable {B X : Type} {f : B → X → ℤ} {p : Catalog B X} {v bits z : ℕ}
  (a : Passes f p v bits z)

def combine (e : Exterior B) (fit : e.Fits v bits) (x : X) :
    Islands.Reduction z (e.value f x) (result (e.sum p x)) where
  n := a.rounds
  f i := ∑ r, a.value i (e.power r) (e.port r) x
  start := sum_congr rfl fun _ _ => a.first ..
  finish := by
    rw [p.collect]
    exact sum_congr rfl fun r _ => a.last _ _ _ (fit.bound r)
  count := a.count
  p := a.spec
  prec := a.prec
  size i := Fintype.card (Batch.Indices (fun r => a.size i (e.power r) (e.port r) x))
  paths i := Batch.flat (fun r => a.paths i (e.power r) (e.port r) x)
  amount i := Batch.flat (fun r => a.weight i (e.power r) (e.port r) x)
  input i hi := by
    rw [Batch.merge]
    exact sum_congr rfl fun r _ => a.before _ hi _ _ _ (fit.bound r)
  output i hi := by
    rw [Batch.merge]
    exact sum_congr rfl fun r _ => a.after _ hi _ _ _ (fit.bound r)
  budget i hi := (Batch.cost _ fit.count (a.positive i)
    (fun r => a.bound i hi _ _ _ (fit.bound r))).trans (a.space _ hi)

end Passes

variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}

theorem Display.reduce {z : ℕ} (a : Passes y.graph p v (s.m+1+y.a.bits) z) :
    y.Reduced p z := fun e fit x => ⟨a.combine e fit x⟩

end AtgCheck.Feedback.Bridge
