import AtgCheck.TagRouteVolumes

/-! One parent's physical and enabled calls. A bijection assigns each actual transport to one group. The flag count remains forced even when the child data and tags are free. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Packing
variable {w h b m u v : ℕ}

structure Rack (n b h w : ℕ) where
  Row : Type
  Link : Type
  [rows : Fintype Row]
  [links : Fintype Link]
  cap : Row → ℕ
  assign (i : Row) : Group (cap i) h
  segment : Link → ℕ
  cover : (Σ i, Fin (slots (segment i) w)) ≃ (Σ i, Fin (assign i).actual)
  gap : Fintype.card Row * (2*h*w) ≤ n*b

attribute [instance] Rack.rows Rack.links

namespace Rack
variable (A : Rack n b h w)

def transports := ∑ i, slots (A.segment i) w
def physical := ∑ i, slots (A.cap i) h
def enabled := ∑ i, Group.count (A.assign i).flag

lemma amount : A.transports = ∑ i, (A.assign i).actual := by
  simpa [transports,Fintype.card_sigma] using Fintype.card_congr A.cover

lemma marked : A.enabled = ∑ i, slots (A.assign i).actual h := by
  simp only [enabled,Group.flags]

lemma nested : A.enabled ≤ A.physical := by
  rw [marked]
  exact sum_le_sum fun i _ => ordered (A.assign i).room (A.assign i).positive

lemma structural (room : (∑ i, A.cap i)*w ≤ m*(n*b)) :
    A.physical*(2*h*w) ≤ (2*m+1)*(n*b) := by
  apply (batches A.cap w h).trans
  linarith only [room,A.gap]

lemma load (weight : (w:ℝ) ≤ t) :
    ((A.enabled*(2*h*w):ℕ):ℝ) ≤
      2*(∑ i, ((A.segment i:ℝ)+t)) + n*(b:ℝ) := by
  have q := batches (fun i => (A.assign i).actual) w h
  rw [← A.marked,← A.amount] at q
  have u := (Nat.cast_le (α:=ℝ)).mpr q
  have e := (Nat.cast_le (α:=ℝ)).mpr A.gap
  have s : ((A.transports*w:ℕ):ℝ) ≤ ∑ i, ((A.segment i:ℝ)+t) := padding A.segment weight
  push_cast at u s e ⊢
  linarith only [u,e,s]

lemma checked (flags : ∀ i, Group.Child (A.cap i) h → Bool)
    (reported : ℕ) (read : ∀ i j, flags i j = (A.assign i).flag j)
    (count : (∑ i, Group.count (flags i)) = reported) : reported = A.enabled := by
  rw [← count]
  exact sum_congr rfl fun i _ => congrArg Group.count (funext (read i))

end Rack
end Packing

end AtgCheck.TagRoute
