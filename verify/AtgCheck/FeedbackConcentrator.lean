import AtgCheck.FeedbackGreedy

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Concentrator
open Equiv

/-! A fixed bounded-degree superconcentrator. The recursive path
certificate consists of a direct matching and two disjoint
compactions into the half-size graph. -/

abbrev Port (b : ℕ) := Fin (2^b)
abbrev Selection (b : ℕ) := Vertices (2^b)

structure Stage (b : ℕ) where
  direct : Advice (2^(b+1))
  compact : Port (b+1) → Port b → Prop
  hits : Hits direct
  bounded : Compact.Bounded compact (Compact.cap 2)
  routes : ∀ s : Selection (b+1), s.card ≤ (2^b)/2 → Compact.Feasible compact s

theorem stage (b : ℕ) : Nonempty (Stage b) := by
  obtain ⟨g,h⟩ := exists_advice (by positivity : 0 < (2:ℕ)^(b+1))
  obtain ⟨A,k,u,_⟩ := Compact.compaction (by decide : 1 ≤ 2)
    (by positivity : 0 < (2:ℕ)^(b+1)) (by positivity : 0 < (2:ℕ)^b)
    (by rw [pow_succ'])
  exact ⟨g,A,h,k,u⟩

def hardware (b : ℕ) : Stage b := Classical.choice (stage b)

def Connect (net : ∀ b, Stage b) : (b : ℕ) → Selection b → Selection b → Prop
  | 0, s, t => s.card = t.card
  | b+1, s, t =>
      ∃ u ⊆ s, ∃ v ⊆ t, Links (edge (net b).direct) u v ∧
        ∃ a z, Links (net b).compact (s \ u) a ∧ Links (net b).compact (t \ v) z ∧
          Connect net b a z

theorem route (net : ∀ b, Stage b) (b : ℕ) (s t : Selection b) (eq : s.card = t.card) :
    Connect net b s t := by
  induction b with
  | zero => exact eq
  | succ b ih =>
    obtain ⟨u,hu,v,hv,k,size,sm⟩ := partial_match (net b).hits s t eq
    have le : (s \ u).card ≤ (2^b)/2 := by
      unfold cutoff at sm
      have := pow_succ' (2:ℕ) b
      omega
    obtain ⟨x,l⟩ := compact ((net b).routes _ le)
    obtain ⟨y,r⟩ := compact ((net b).routes _ (size.ge.trans le))
    exact ⟨u,hu,v,hv,k,x,y,l,r,ih _ _ (l.card.symm.trans (size.trans r.card))⟩

theorem exact {net : ∀ b, Stage b} {b : ℕ} {s t : Selection b}
    (h : Connect net b s t) : s.card = t.card := by
  induction b with
  | zero => exact h
  | succ b ih =>
    obtain ⟨u,hu,v,hv,k,x,y,l,r,g⟩ := h
    have e := l.card.trans ((ih g).trans r.card.symm)
    rw [card_sdiff_of_subset hu,card_sdiff_of_subset hv] at e
    have := card_le_card hu
    have := card_le_card hv
    have := k.card
    omega

/-- Per layer charge for all direct edges and two linear-time
compactions. The factor 96 also bounds the direct scan at each vertex. -/
def unitCost := 96 + 2*(3*2*Compact.cap 2+2*2+4)

def work : ℕ → ℕ
  | 0 => 1
  | b+1 => unitCost*2^(b+1)+work b

theorem linear (b : ℕ) : work b ≤ (2*unitCost+1)*2^b := by
  induction b with
  | zero => simp [work]
  | succ b ih =>
    rw [work,pow_succ]
    nlinarith only [ih,Nat.zero_le (2^b)]

theorem fixed (b : ℕ) : (∀ s t : Selection b, Connect hardware b s t ↔ s.card = t.card) ∧
    work b ≤ (2*unitCost+1)*2^b :=
  ⟨fun s t => ⟨exact,route hardware b s t⟩,linear b⟩

end Concentrator
end AtgCheck.Feedback
