import AtgCheck.TagRouteClipFlow

/-! Billing semantics of all scheduled loops. A failed test charges its actual replacement, a passed test changes no widths, and a probe counts every restored bit exactly once. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
open Motif
variable {Z : Type} {w m H L j : ℕ} {P : Params} {U : Rules} {D : Settings}
  {q : I → Atom} {p y r : Ledger I} {u v : I → ℕ}

namespace Post
variable [Fintype I] [Fintype Z]

def loop (step : ℕ → Ledger I → Ledger I) (send : ℕ → I → ℕ) (m j : ℕ)
    (a : ∀ i < m, ∀ x, Post Z P q n w U x (step i x) (send i) j)
    (p : Ledger I) :
    Post Z P q n w U p (Ledger.run step p m) (∑ i ∈ range m, send i) (m*j) := by
  induction m with
  | zero =>
    rw [Ledger.run,range_zero,sum_empty,zero_mul]
    exact skip p 0
  | succ d ih =>
    rw [Ledger.run,sum_range_succ,Nat.succ_mul]
    exact (ih (fun i b => a i (by omega))).join (a d (by omega) _)

def test (test : Ledger I → Prop) (step : ℕ → Ledger I → Ledger I)
    (a : ∀ i x, Post Z P q n w U x (step i x) 0 j) (L : ℕ) (p : Ledger I) :
    Post Z P q n w U p (Ledger.pump test step L p) 0 (L*j) := by
  have h (i : ℕ) (x : Ledger I) :
      Post Z P q n w U x (Ledger.guard test step i x) 0 j := by
    rw [Ledger.guard]
    split
    · exact skip _ _
    exact a i x
  simpa only [sum_const_zero,Ledger.pump] using loop _ (fun _ => 0) L j (fun i _ => h i) p

def tick (hn : 0 < n) (hw : 0 < w)
    (check : Ledger I → Prop) (step : ℕ → Ledger I → Ledger I)
    (a : ∀ i x, Post Z P q n w U x (step i x) 0 j)
    (L H : ℕ) (v : I → ℕ) (p : Ledger I) :
    Post Z P q n w U p (Ledger.tick q n w H L check step v p) v (L*j) := by
  simpa only [zero_add,add_zero,Ledger.tick] using
    (((test check step a L p).join (add v _)).join (settle hn hw _ H))

def phase (hn : 0 < n) (hw : 0 < w) (R : Phase I) (check : ℕ → Ledger I → Prop)
    (step : ℕ → ℕ → Ledger I → Ledger I)
    (a : ∀ i < m, ∀ r x, Post Z P q n w U x (step i r x) 0 j)
    (L H : ℕ) (p : Ledger I) :
    Post Z P q n w U p (R.execute q n m w H L check step p)
      (∑ i ∈ range m, R.send m i) (m*(L*j)) :=
  loop (R.next q n m w H L check step) (R.send m) m (L*j)
    (fun i b => tick hn hw _ _ (a i b) L H _) p

def restore (hn : 0 < n) (hw : 0 < w) (hm : 0 < m)
    (check : ℕ → Ledger I → Prop) (step : ℕ → ℕ → Ledger I → Ledger I)
    (a : ∀ i < m, ∀ r x, Post Z P q n w U x (step i r x) 0 j)
    (L H count : ℕ) (s : ℝ) (p : Ledger I) :
    Post Z P q n w U p
      (Restore.result q n m w H L s (P.padding n count) check step p) 0 (m*(L*j)) := by
  let b := phase hn hw (Restore.route p s m) check step a L H
    (Restore.hold p (P.padding n count) m)
  have d : Post Z P q n w U (p.pay (P.padding n count))
      (Restore.result q n m w H L s (P.padding n count) check step p) 0 (m*(L*j)) := by
    refine ⟨b.bill,b.enough,fun i => ?_,b.cost⟩
    rw [Restore.result,b.flow,Finset.sum_apply,Restore.complete hm]
    simp [Ledger.pay]
  simpa only [zero_add] using (install (P:=P) hn count p).join d

end Post
end Traffic

end AtgCheck.TagRoute
