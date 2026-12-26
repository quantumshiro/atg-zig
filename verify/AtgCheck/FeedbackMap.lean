import AtgCheck.FeedbackTape

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! The graph supplied to the second compression performs the long
sum over w internally. Its exterior map retains separate witnesses
for every pair (old selector, accelerator descriptor). -/

structure Accelerator (A X : Type) (V : ℕ) where
  Desc : Type
  [finite : Fintype Desc]
  bits : ℕ
  code : Desc ↪ Word bits
  power : Desc → ℤ
  bound : ∀ t, |power t| ≤ (V:ℤ)^3
  term : Desc → A → X → ℝ

attribute [instance] Accelerator.finite

variable {A X B F : Type} {L : Layout F X} {s : Size} {V : ℕ}

def Accelerator.value (a : Accelerator A X V) (p : A) (x : X) :=
  ∑ t, (2:ℝ)^(a.power t) * a.term t p x

def Controller.tape (c : Controller L A s) (d : c.Label) : Tape (c.length d) :=
  ⟨s.limit,16*s.limit,c.room d,by omega⟩

structure Main (c : Controller L A s) (a : Accelerator A X V) (B : Type) where
  pins : c.Label × a.Desc → B
  graph : B → X → ℝ
  wired : ∀ d : c.Label, a.Desc → Word (c.tape d).size → X → ℝ
  internal : ∀ d t x, graph (pins (d,t)) x =
    ∑ v ∈ univ.filter (c.tape d).valid, wired d t v x
  legal : ∀ d t w x, wired d t ((c.tape d).encode w) x =
    a.term t (c.pin d w) (c.perm d x)

namespace Main
variable {c : Controller L A s} {a : Accelerator A X V}

abbrev Pair (c : Controller L A s) (a : Accelerator A X V) := c.Label × a.Desc

def exponent (c : Controller L A s) (a : Accelerator A X V) (p : Pair c a) :=
  c.exponent p.1 + a.power p.2

def bucket (c : Controller L A s) (a : Accelerator A X V) (j : ℤ) :=
  univ.filter (exponent c a · = j)

lemma exponent_bound (h : 100*s.E + V^3 ≤ V^4) (p : Pair c a) :
    |exponent c a p| ≤ (V:ℤ)^4 := by
  apply (abs_add_le ..).trans
  exact (add_le_add (c.shift p.1) (a.bound p.2)).trans (by exact_mod_cast h)

lemma pair_count (j : ℤ) : (bucket c a j).card ≤ 2^(s.m+1+a.bits) := by
  apply (card_le_univ _).trans
  change Fintype.card (c.Label × a.Desc) ≤ _
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul c.labels.le ((Fintype.card_le_of_injective a.code a.code.injective).trans_eq
    (words _))

variable (m : Main c a B)

def exterior (j : ℤ) (v : B → X → ℝ) (x : X) :=
  ∑ p ∈ bucket c a j, v (m.pins p) x

theorem internal_sum (d : c.Label) (t : a.Desc) (x : X) :
    m.graph (m.pins (d,t)) x = ∑ w, a.term t (c.pin d w) (c.perm d x) := by
  rw [m.internal,(c.tape d).sum (fun v => m.wired d t v x)]
  exact sum_congr rfl (fun _ _ => m.legal ..)

theorem pairs (x : X) : c.Z a.value x =
    ∑ p : Pair c a, (2:ℝ)^(exponent c a p) * m.graph (m.pins p) x := by
  rw [c.formula,Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  simp only [Accelerator.value]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [m.internal_sum,←mul_sum,exponent,zpow_add₀ (by norm_num)]
  exact (mul_assoc ..).symm

/-- Exact regrouping by the old exponent j₀. Empty buckets contribute
zero. The index of summation is the pair, so identical pins add. -/
theorem group (J : Finset ℤ) (cover : ∀ p, exponent c a p ∈ J) (x : X) :
    c.Z a.value x = ∑ j ∈ J, (2:ℝ)^j * m.exterior j m.graph x := by
  rw [m.pairs,←sum_fiberwise_of_maps_to (s:=univ) (fun p _ => cover p)
    (fun p => (2:ℝ)^(exponent c a p)*m.graph (m.pins p) x)]
  refine sum_congr rfl fun j _ => ?_
  rw [exterior,bucket,mul_sum]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem full (h : 100*s.E + V^3 ≤ V^4) (x : X) :
    c.Z a.value x =
      ∑ j ∈ Finset.Icc (-((V:ℤ)^4)) ((V:ℤ)^4), (2:ℝ)^j * m.exterior j m.graph x := by
  exact m.group _ (fun p => mem_Icc.mpr (abs_le.mp (exponent_bound h p))) x

end Main
end AtgCheck.Feedback
