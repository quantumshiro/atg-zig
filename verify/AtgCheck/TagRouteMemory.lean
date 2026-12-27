import AtgCheck.TagRouteSkip

/-! Radix keys encode address and chronological rank only. The scan over real records, skipping all dummies, checks the exact memory history including first reads. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Radix
open Packing
variable {L q d b m g a r : ℕ}

namespace Memory
open AtgCheck.Feedback
variable {A D : Type} [LinearOrder A] [Fintype A]
  (p : 0 < q) (t : 0 < b) (s : 0 < r) (addr : Fin n → A)

def number (x : A) :=
  (Fintype.orderIsoFinOfCardEq A rfl).symm x

def code (i : Fin n) := (flat (number (addr i)) i).val

lemma increasing {i j : Fin n} (e : toLex (addr i,i) < toLex (addr j,j)) :
    code addr i < code addr j := by
  rcases Prod.Lex.lt_iff.mp e with h|⟨h,u⟩
  · exact early ((Fintype.orderIsoFinOfCardEq A rfl).symm.strictMono h) _ _
  change addr i = addr j at h
  rw [code,code,h]
  exact tied _ u

variable (j : ℕ) (space : Fintype.card A * n ≤ r^j)

def arrival := Skip.read (Iteration.index p t s (code addr) j)

include space in
theorem strict :
    StrictMono (fun i => toLex (addr (arrival p t s addr j i),arrival p t s addr j i)) := by
  let a := arrival p t s addr j
  intro i u e
  by_contra! l
  rcases l.lt_or_eq with h|h
  · have bound (v : Fin n) : code addr v < r^j := (flat (number (addr v)) v).isLt.trans_le space
    have z := increasing addr (i:=a u) (j:=a i) h
    have q := Iteration.sorted p t s (code addr) j bound (Or.inl z)
    exact q.not_ge ((Skip.monotone (Iteration.index p t s (code addr) j)) e).le
  exact e.ne (a.injective (congrArg (fun w => (ofLex w).2) h).symm)

def order : Feedback.Memory.Order addr :=
  ⟨arrival p t s addr j,strict p t s addr j space⟩

theorem scan [Zero D] (before after : Fin n → D) :
    (order p t s addr j space).Local before after ↔
      ∀ i, before i = Feedback.Memory.history addr after i.val (addr i) :=
  Feedback.Memory.Order.equivalent _ _ _

end Memory
end Radix

end AtgCheck.TagRoute
