import AtgCheck.TagRoutePenalty

/-! The ledger separates actual wire and padding charges, less the catalyst credits, from outstanding integer widths. Its balance may be negative. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Ledger (I : Type) where
  paid : ℝ
  pending : I → ℕ

namespace Ledger
variable [Fintype I] {q : I → Atom} {m w H g j : ℕ}
  {p r : Ledger I} {z u : I → ℝ}

def scaled (w : ℕ) (bits : I → ℕ) := fun i => (bits i:ℝ)/w

def load (w : ℕ) (p : Ledger I) := scaled w p.pending

def score (q : I → Atom) (n w : ℕ) (s : ℝ) (p : Ledger I) :=
  p.paid + Box.dual q n s (p.load w)

def proposal (q : I → Atom) (w : ℕ) (s : ℝ) (p : Ledger I) := Box.arg q s (p.load w)

def rounded (q : I → Atom) (g w : ℕ) (s : ℝ) (p : Ledger I) :=
  Mesh.round g (proposal q w s p)

def capped (w H : ℕ) (p : Ledger I) := ∀ i, p.pending i ≤ w*H^2

def pay (p : Ledger I) (a : ℝ) : Ledger I := ⟨p.paid+a,p.pending⟩
def deposit (p : Ledger I) (bits : I → ℕ) : Ledger I := ⟨p.paid,p.pending+bits⟩
def finish (q : I → Atom) (n w : ℕ) (p : Ledger I) :=
  p.paid + innerN n (Family.top q) (p.load w)

def settle (q : I → Atom) (n w H : ℕ) (p : Ledger I) : Ledger I :=
  let cut := fun i => min (w*H^2) (p.pending i)
  ⟨p.paid+innerN n (Family.top q) (p.load w - scaled w cut),cut⟩

omit [Fintype I] in
lemma scaled_nn (bits : I → ℕ) (w : ℕ) : 0 ≤ scaled w bits := by
  intro i
  change 0 ≤ (bits i:ℝ)/w
  positivity

omit [Fintype I] in
lemma nn (p : Ledger I) (w : ℕ) : 0 ≤ p.load w := scaled_nn p.pending w

omit [Fintype I] in
lemma bounded (h : p.capped w H) (hw : 0 < w) (i : I) : p.load w i ≤ (H:ℝ)^2 := by
  rw [load,scaled,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast h i

omit [Fintype I] in
lemma deposit_load (w : ℕ) (p : Ledger I) (bits : I → ℕ) :
    (p.deposit bits).load w = p.load w + scaled w bits := by
  ext
  simp [deposit,scaled,load,add_div]

lemma pay_score (q : I → Atom) (n w : ℕ) (s : ℝ) (p : Ledger I) (a : ℝ) :
    (p.pay a).score q n w s = p.score q n w s + a := by
  simp only [pay,score,load]
  ring

lemma settle_capped (q : I → Atom) (n w H : ℕ) (p : Ledger I) :
    (p.settle q n w H).capped w H := fun _ => min_le_left ..

lemma settle_score (r : Box.Regular q n H) (hs : 0 < s) (hu : s ≤ 1)
    (hw : 0 < w) (p : Ledger I) :
    (p.settle q n w H).score q n w s = p.score q n w s := by
  have e : (p.settle q n w H).load w = Box.clip ((H:ℝ)^2) (p.load w) :=
    funext fun i => Mesh.decode H (p.pending i) hw
  rw [score,score,Box.clipped q (z:=p.load w) hs (r.cap_grad hu),← e,
    add_comm (Box.dual ..),← add_assoc]
  rfl

lemma finish_le (hs : 0 < s) (p : Ledger I) :
    p.finish q n w ≤ p.score q n w s + s*Family.value q n (Family.top q) := by
  rw [finish,swap_inner,score,add_assoc]
  exact add_le_add le_rfl (Box.lower_bound q hs)

lemma finish_bounded (r : Box.Regular q n H) (hs : 0 < s)
    (hw : 0 < w) (h : p.capped w H) :
    p.finish q n w ≤ p.score q n w s + (H:ℝ)^4 := by
  rw [finish,score,add_assoc]
  exact add_le_add le_rfl ((r.direct (p.nn _) (bounded h hw)).trans
    (le_add_of_nonneg_left (Box.nn q hs)))

end Ledger

end AtgCheck.TagRoute
