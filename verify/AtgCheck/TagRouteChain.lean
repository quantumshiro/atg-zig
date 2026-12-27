import AtgCheck.TagRouteStep

/-! Repeated global truncation. Exact regrouping at an intermediate network boundary identifies one retained sum with the next contraction. Telescoping loses only log₂ of the number of passes. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

structure Chain (p : Parameters) (X : Type) (passes : ℕ) where
  state : ℕ → X → ℚ
  run : Fin passes → Step p X
  before (i : Fin passes) : state i = (run i).exact
  after (i : Fin passes) : state (i+1) = (run i).sum

namespace Chain
variable (A : Chain p X l) {U c : ℕ}

def safe (p : Parameters) (l U c : ℕ) := l ≤ 2^U ∧ (c+1)*U ≤ p.z

theorem near (ok : safe p l U c) (x : X) :
    Near (c*U) (A.state 0 x) (A.state l x) := by
  let f := fun i => A.state i x
  have a (i : Fin l) : Near p.z (f i) (f (i+1)) := by
    unfold f
    rw [A.before i,A.after i]
    exact (A.run i).near x
  have b : c*U + Nat.clog 2 (Nat.card (Fin l)) ≤ p.z := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fin]
    refine le_trans (Nat.add_le_add_left ((Nat.clog_le_iff_le_pow (by decide : 1<2)).2 ok.1) _) ?_
    simpa [add_mul] using ok.2
  have t := Near.sum a b
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun i => f (i+1))] at t
  have e : (∑ i ∈ range l, f (i+1)) + f 0 = (∑ i ∈ range l, f i) + f l :=
    (sum_range_succ' f l).symm.trans (sum_range_succ f l)
  have q := t.add_right (f 0-∑ i ∈ range l, f i)
  rw [show (∑ i ∈ range l, f i)+(f 0-∑ i ∈ range l, f i)=f 0 by ring,
    show (∑ i ∈ range l, f (i+1))+(f 0-∑ i ∈ range l, f i)=f l by linarith only [e]] at q
  exact q

theorem split (ok : safe p l U c) :
    ∃ G : X → ℤ, ∃ L : X → ℚ,
      (∀ x, A.state 0 x = (2:ℚ)^(c*U) * G x + L x + A.state l x) ∧
      ∀ x, |L x| ≤ (2:ℚ)^(-((c*U:ℕ):ℤ)) := by
  choose d hd using A.near ok
  exact ⟨d, fun x => A.state 0 x - A.state l x - (2:ℚ)^(c*U)*d x,
    fun _ => by ring,hd⟩

end Chain
end Digit

end AtgCheck.TagRoute
