import AtgCheck.TagRouteLedger

/-! Fuelled reduction loops. Each failing iteration must decrease the score for every allowed choice of that round. The estimate does not require a lower bound on the ledger. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Ledger
variable [Fintype I] {q : I → Atom} {m w H g j : ℕ}
  {p r : Ledger I} {z u : I → ℝ}

def run (step : ℕ → Ledger I → Ledger I) (p : Ledger I) : ℕ → Ledger I
  | 0 => p
  | d+1 => step d (run step p d)

variable {step : ℕ → Ledger I → Ledger I}

omit [Fintype I] in
theorem sum_changes (V : ℕ → Ledger I → ℝ) (f : ℕ → ℝ) (hp : p.capped w H)
    (h : ∀ i < m, ∀ x : Ledger I, x.capped w H →
      (step i x).capped w H ∧ V (i+1) (step i x) ≤ V i x + f i) :
    (run step p m).capped w H ∧ V m (run step p m) ≤ V 0 p + ∑ i ∈ range m, f i := by
  induction m with
  | zero => simpa [run] using hp
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (fun i g => h i (by omega))
    obtain ⟨d,e⟩ := h m (by omega) _ a
    rw [run,sum_range_succ,← add_assoc]
    exact ⟨d,e.trans (add_le_add b le_rfl)⟩

def guard (P : Ledger I → Prop) (step : ℕ → Ledger I → Ledger I)
    (i : ℕ) (p : Ledger I) := if P p then p else step i p

def pump (P : Ledger I → Prop) (step : ℕ → Ledger I → Ledger I)
    (L : ℕ) (p : Ledger I) := run (guard P step) p L

structure Reduces (q : I → Atom) (n w H : ℕ) (s γ : ℝ) (P : Ledger I → Prop)
    (step : ℕ → Ledger I → Ledger I) : Prop where
  drop (i : ℕ) (x : Ledger I) : x.capped w H → ¬ P x →
    (step i x).capped w H ∧ (step i x).score q n w s ≤ x.score q n w s - γ

variable {P : Ledger I → Prop} {L : ℕ}

theorem Reduces.result (h : Reduces q n w H s γ P step) (hp : p.capped w H)
    (g : 0 ≤ γ) :
    let y := pump P step L p
    y.capped w H ∧ (P y ∧ y.score q n w s ≤ p.score q n w s ∨
      y.score q n w s ≤ p.score q n w s - L*γ) := by
  simp only [pump]
  induction L with
  | zero => simp [run,hp]
  | succ d ih =>
    rw [run,guard]
    split
    next yes =>
      refine ⟨ih.1,.inl ⟨yes,?_⟩⟩
      exact ih.2.elim And.right fun a => a.trans (sub_le_self _ (by positivity))
    next no =>
      obtain ⟨c,e⟩ := h.drop d _ ih.1 no
      refine ⟨c,Or.inr ?_⟩
      push_cast
      linarith only [e,ih.2.resolve_left (fun a => no a.1)]

end Ledger

end AtgCheck.TagRoute
