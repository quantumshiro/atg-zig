import AtgCheck.FeedbackBranch

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Verify the equation Z(u)=I+F(u) from the local behavior of the
chosen interpreter. The side checker and packed messages are expanded
at each public setting before summing over selectors. -/

variable {A X B F : Type} {L : Layout F X} {s : Size} {V d : ℕ}
variable {c orig : Controller L A s} {a : Accelerator A X V} {m : Main orig a B}
variable {p : Plan m} {u : Word d} {v : A → X → ℝ} {I : X → ℝ}

structure Execution (c : Controller L A s) (p : Plan m) (u : Word d) (v : A → X → ℝ) (I : X → ℝ) : Prop where
  room : p.bits+1 ≤ s.m
  accept : ∀ w, w ∈ Set.range c.code ↔ w ∈ Set.range (p.selectors room)
  identity : ∀ i, c.code i = p.selectors room none →
    c.exponent i = 0 ∧ c.length i = 0 ∧
      ∀ w x, v (c.pin i w) (c.perm i x) = I x
  execute : ∀ (k : p.Kept) i, c.code i = p.selectors room (some k) →
    c.exponent i = p.shift k.val ∧
    ∃ (side : Side m u) (work : Workers (p.task k.val) (c.length i)),
      ∀ z x, v (c.pin i z) (c.perm i x) = work.signed side (p.old k.val) x z

namespace Execution
variable (e : Execution c p u v I)

def branch (c : Controller L A s) (v : A → X → ℝ) (x : X) (i : c.Label) :=
  (2:ℝ)^(c.exponent i)*∑ w, v (c.pin i w) (c.perm i x)

lemma first (x : X) (i : c.Label) (hi : c.code i = p.selectors e.room none) :
    branch c v x i = I x := by
  obtain ⟨hz,hl,h⟩ := e.identity i hi
  simp only [branch,h,hz,zpow_zero,one_mul,sum_const,card_univ,words,hl,pow_zero,one_smul]

lemma other (x : X) (k : p.Kept) (i : c.Label)
    (hi : c.code i = p.selectors e.room (some k)) :
    branch c v x i = (2:ℝ)^(p.shift k.val) * p.term k.val x := by
  obtain ⟨hz,side,w,h⟩ := e.execute k i hi
  simp only [branch,h,hz]
  exact congrArg ((2:ℝ)^(p.shift k.val) * ·) (w.realizes side _ x)

include e in
theorem identity_sum : c.Z v = I + p.reduced := by
  obtain ⟨f,hf⟩ := p.reindex c e.room e.accept
  funext x
  rw [c.formula,Pi.add_apply,p.retained]
  change ∑ i, branch c v x i = _
  rw [← f.sum_comp (branch c v x),Fintype.sum_option,e.first x _ (hf none)]
  exact congrArg (I x + ·) (sum_congr rfl fun k _ => e.other x k _ (hf (some k)))

end Execution
end AtgCheck.Feedback
