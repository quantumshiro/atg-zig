import AtgCheck.FeedbackCluster

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Verification at the level of an individual elementary factor.
Only its accepting count at fixed pins is supplied by the interpreter.
The contraction, summation over words and the two branches are proved. -/

variable {A B F : Type} {s : Size} {V d T : ℕ} {b : Bundle F}

abbrev Devices (A : Type) (b : Bundle F) (T : ℕ) := Fin T → A → b.Index → ℝ

def network (v : Devices A b T) (a : A) (x : b.Index) := ∏ i, v i a x

def equalityTest (owner : b.J → Fin T) (i : Fin T) (x : b.Index) :=
  ∏ j ∈ univ.filter (owner · = i), if ∀ u t, x j u = x j t then (1:ℝ) else 0

variable {c orig : Controller b.layout A s} {a : Accelerator A b.Index V}
variable {m : Main orig a B} {p : Plan m} {code : Word d} {v : Devices A b T}

structure Loaded (c : Controller b.layout A s) (p : Plan m) (code : Word d)
    (v : Devices A b T) : Prop where
  room : p.bits+1 ≤ s.m
  accept : ∀ z, z ∈ Set.range c.code ↔ z ∈ Set.range (p.selectors room)
  identity : ∀ i, c.code i = p.selectors room none →
    c.exponent i = 0 ∧ c.length i = 0 ∧
    ∃ owner : b.J → Fin T, ∀ u z x,
      v u (c.pin i z) (c.perm i x) = equalityTest owner u x
  execute : ∀ (k : p.Kept) i, c.code i = p.selectors room (some k) →
    c.exponent i = p.shift k.val ∧
    ∃ (u : Side m code) (q : Cluster u (p.old k.val) (p.task k.val) (c.length i))
      (f : Fin T ≃ q.Factor), ∀ z x w,
      v w (c.pin i z) (c.perm i x) = q.worker.value (f w) x z

namespace Loaded
open Execution
variable (g : Loaded c p code v)

lemma equality_branch (x : b.Index) (i : c.Label)
    (hi : c.code i = p.selectors g.room none) :
    branch c (network v) x i = b.Y ℝ x := by
  obtain ⟨a,l,o,h⟩ := g.identity i hi
  have k : ∀ z, network v (c.pin i z) (c.perm i x) = b.Y ℝ x := by
    intro z
    simp only [network,h]
    apply Eq.trans _ (equality _ o x)
    exact prod_congr rfl fun _ _ => prod_congr (by ext; simp) fun _ _ => rfl
  simp only [branch,k,a,zpow_zero,one_mul,sum_const,card_univ,words,l,pow_zero,one_smul]

lemma term (x : b.Index) (k : p.Kept) (i : c.Label)
    (hi : c.code i = p.selectors g.room (some k)) :
    branch c (network v) x i = (2:ℝ)^(p.shift k.val) * p.term k.val x := by
  obtain ⟨a,u,q,f,h⟩ := g.execute k i hi
  rw [branch,a]
  apply congrArg ((2:ℝ)^(p.shift k.val)*·)
  apply Eq.trans _ (q.run x)
  exact sum_congr rfl fun z _ => Fintype.prod_equiv f _ _ (h z x)

include g in
theorem exact : c.Z (network v) = b.Y ℝ + p.reduced := by
  obtain ⟨f,hf⟩ := p.reindex c g.room g.accept
  funext x
  rw [c.formula,Pi.add_apply,p.retained]
  change ∑ i, branch c (network v) x i = _
  rw [← f.sum_comp (branch c (network v) x),Fintype.sum_option,g.equality_branch x _ (hf none)]
  exact congrArg (b.Y ℝ x + ·) (sum_congr rfl fun k _ => g.term x k _ (hf (some k)))

end Loaded
end AtgCheck.Feedback
