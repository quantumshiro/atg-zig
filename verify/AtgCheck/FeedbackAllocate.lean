import AtgCheck.FeedbackWires

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

open Balance Balance.Messages Balance.Relay
variable (b : Budget) {I : Type} [Fintype I] {n : ℕ}

def R (n : ℕ) := b.p n / b.Q n
abbrev Table (I : Type) (n : ℕ) := Jobs I b.k (T n) (b.R n)

structure Assignment (j : b.Table I n) where
  owner : I → Fin (T n)
  rails : Fin b.k → Relay.Assignment (RailID (T n) (b.R n)) (T n) (b.R n)
  fair : j.Even owner (b.Q n) b.ρ (power J 0.7 n)
  restored : j.assigned owner rails
  size : total (packed (b.Q n) (j.full owner rails (b.Q n))) ≤ b.limit n
  whole : b.Q n ∣ total (packed (b.Q n) (j.full owner rails (b.Q n)))
  incident : ∀ u, Messages.incident (packed (b.Q n) (j.full owner rails (b.Q n))) u*T n
    ≤ 2*b.limit n
  slots : Placement (j.full owner rails (b.Q n)) (b.Q n) (b.limit n) (b.pw n)

lemma Aligned.whole {b : Budget} (g : b.Aligned n) :
    b.R n*b.Q n = b.p n ∧ b.Q n ∣ b.pw n ∧ b.Q n ∣ b.limit n := by
  have a := b.qp n
  refine ⟨Nat.div_mul_cancel (a.trans g.p),a.trans g.pw,?_⟩
  exact dvd_mul_of_dvd_left (a.trans g.broadcast) _

lemma tape (n : ℕ) : T n*b.pw n = 16*b.limit n := by rw [pw,limit,mul_left_comm]

theorem allocate :
    ∀ᶠ n in atTop, ∀ (I : Type) [Fintype I] [LinearOrder I] (j : b.Table I n),
    (∀ i d, (j.coord (b.Q n) i d:ℝ) ≤ power J 0.6 n) →
    64*(∑ i, ∑ z, j.links i z) ≤ b.limit n → Nonempty (b.Assignment j) := by
  filter_upwards [b.eventual,b.allocation (Coord b.k),b.moves,b.spare_incident,b.pair_pad]
    with n g alloc moved slack pad
  intro I _ _ j cap full
  obtain ⟨tags,h⟩ := alloc I (j.coord (b.Q n)) cap
  let a := cyclic (T n) tags
  have even : j.Even a (b.Q n) b.ρ (power J 0.7 n) := h
  obtain ⟨f,k⟩ := j.move a
  have links : 2*(b.k:ℝ)*(b.ρ*((b.R n:ℝ)*b.Q n)+power J 0.7 n) ≤
      b.limit n / (16*(T n:ℝ)) := by
    rwa [←Nat.cast_mul,g.whole.1]
  have raw := Jobs.combined k even full b.rho_le links slack
  obtain ⟨small,whole,fits⟩ := Messages.room _ (b.qpos _) Tpos raw pad
  have inc (u) := (fits u).1
  obtain ⟨z⟩ := place_units _ Tpos (b.qpos n) g.whole.2.2 g.whole.2.1
    (by rw [b.tape]; omega) small inc
  exact ⟨⟨a,f,even,k,small,whole,inc,z⟩⟩

end Budget
end AtgCheck.Feedback
