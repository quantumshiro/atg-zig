import AtgCheck.RouteScript

/-! The metric hypotheses of a complete script. These are precisely
gaps between letters, placement of the bend after A, and separation
of the resets when present. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
namespace Bank
variable {B : Bank J K} {r t : ℕ} {P : Drawing}
variable {T : Labels (Letters r t)}

def firstDates (T : Labels (Letters r t)) (i : Fin r) := T.pos (.inl i)
def lastDates (T : Labels (Letters r t)) (i : Fin t) := T.pos (.inr i)

structure Chart (T : Labels (Letters r t)) (P : Drawing) (s : ℝ) : Prop where
  large : 3 ≤ s
  count : ((r+t:ℕ):ℝ) ≤ s^5
  left : Spaced s (1/3) (firstDates T)
  right : Spaced s (2/3) (lastDates T)
  bend : ∀ i, firstDates T i ≤ P.last
  resets : P.single = false → slab s ≤ P.δ
  noA : P.single = true → r = 0

namespace Chart
variable (g : Chart T P s)

include g

lemma both (i : Fin r) : P.single = false := by
  cases h : P.single
  · rfl
  exact (Nat.not_lt_zero i.val (i.isLt.trans_le (g.noA h).le)).elim

lemma after (i : Letters r t) :
    endCut s (1/3) ≤ beginCut s (sample s (T.pos i)) := by
  rcases i with i|i
  · exact g.left.first_clear g.large i
  exact le_trans (by unfold endCut;linarith) (g.right.first_clear g.large i)

lemma position (i : Letters r t) :
    0 ≤ beginCut s (sample s (T.pos i)) ∧ T.pos i ≤ 1 := by
  have hi := (hierarchy g.large).2.2.2.2
  refine ⟨le_trans (by unfold endCut;linarith [positive_slab g.large]) (g.after i),?_⟩
  rcases i with i|i
  · exact (g.left.interval g.large i).2.trans (by linarith)
  exact (g.right.interval g.large i).2.trans (by linarith)

lemma present (B : Bank J K) (i : Letters r t) :
    B.Available (action P.single i) (atTime (B.tracks P) P.η (sample s (T.pos i)))
      (line P.η (sample s (T.pos i))) := by
  rcases i with i|i
  · obtain ⟨l,u⟩ := g.left.in_range g.large i
    exact B.siteA (g.both i) l (u.trans (g.bend _)) _
  obtain ⟨l,u⟩ := g.right.in_range g.large i
  have v := u.trans (g.position (.inr i)).2
  cases h : P.single
  · exact B.siteB h l v _ (.inr ⟨i.val,rfl⟩)
  exact B.site_alone P l v _

lemma record (B : Bank J K) (i : Letters r t) :
    atTime (B.tracks P) P.η (T.pos i) none = line P.η (T.pos i) := by
  rcases i with i|i
  · exact B.auxA (g.both i) (g.left.interval g.large i).1 (g.bend i)
  exact B.auxB P (g.right.interval g.large i).1 (g.position (.inr i)).2

lemma between :
    0 ≤ beginCut s (2/3-P.δ) ∧ endCut s (2/3-P.δ) ≤ 1 ∧
    0 ≤ beginCut s (2/3) ∧ endCut s (2/3) ≤ 1 := by
  obtain ⟨w,t₀,r₀,j,f⟩ := hierarchy g.large
  unfold beginCut endCut
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [P.small,P.positive]

end Chart

namespace Script
variable [Fintype J] [Fintype K] [Fintype A] (D : Script B A V T)

def Small (s : ℝ) := ∀ i, (D.rank i:ℝ) ≤ allowance (B.Store A) s

theorem available (g : Chart T P s) (rank : Small D s) (i : Letters r t) :
    Ready (D.execution P.single) P (T.bundle P.η).layout s (D.read P s i) := by
  constructor
  · rw [D.read_op,D.read_table]
    exact ⟨original_action _ _,rfl⟩
  · intro x j k jk
    simp only [read,packet,Event.seen,gate,jk]
  · rw [D.read_op]
    apply (Nat.cast_le.mpr (step_count P.single i)).trans
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact add_le_add g.count le_rfl
  · rw [D.read_op]
    exact g.present B i
  · exact packet_placed g.large (g.position i).1 (record_clear g.large) (g.position i).2
  · intro x y j k xy jk
    have eq : j.2.2 = k.2.2 := jk none (g.record B i).symm
    have lett := T.output_local (η:=P.η) i x y xy
    simp only [read,packet,Event.seen,gate,eq,lett]
  intro q h
  change some (D.gate P.single i) = some q at h
  cases Option.some.inj h
  exact rank i

end Script
end Bank
end AtgCheck.Route
