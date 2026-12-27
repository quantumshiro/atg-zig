import AtgCheck.FeedbackBridgePins
import AtgCheck.FeedbackFits

/-! Lift the allocation in whole intervals to actual tape addresses.
Each bit has a sender and a receiver at the same offset. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

open Balance.Messages

namespace Dispatch
variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ}
  (u : Board frame (b.controller n) ((h n)^2) (T n))
  {I : Type} [Fintype I] {j : b.Table I n} (x : b.Assignment j)

def split (a c : ℕ) {N : ℕ} (eq : a*c=N) : Fin a × Fin c ≃ Fin N :=
  finProdFinEquiv.trans (Fin.castOrderIso eq).toEquiv

theorem bucket : u.bucket = b.pw n := by
  have h := Fintype.card_congr u.divide
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  exact Nat.eq_of_mul_eq_mul_left Tpos (h.trans (b.tape n).symm)

variable (ok : b.Aligned n)
include ok in
theorem slots : b.pw n / b.Q n * b.Q n = u.bucket :=
  (Nat.div_mul_cancel ok.whole.2.1).trans (bucket u).symm

def position (ok : b.Aligned n) :
    Fin x.slots.tape.size × Fin (b.Q n) ≃ Fin (T n) × Fin u.bucket :=
  (x.slots.route.prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (split _ _ (slots u ok))))

def spool : Fin x.slots.tape.size × Fin (b.Q n) ≃ Fin (16*b.limit n) :=
  split _ _ (x.slots.size_eq.trans (b.tape n))

def transfer (ok : b.Aligned n) : Equiv.Perm (Fin (16*b.limit n)) :=
  u.divide.symm.trans ((position u x ok).symm.trans (spool x))

def blank {s : Size} {d t : ℕ} (v : Board frame s d t) : v.Firmware :=
  fun _ => (fun _ => (0,0),fun _ => 0)

def output (ok : b.Aligned n) (π : Equiv.Perm frame.Index) (locality : frame.layout.Local frame.layout π) :
    Output u where
  firmware := blank u
  length := x.length
  room := x.size
  block := x.whole
  transfer := transfer u x ok
  perm := π
  stays := locality

theorem route (i : Fin x.slots.tape.size) (r : Fin (b.Q n)) :
    transfer u x ok (u.divide (position u x ok (i,r))) = spool x (i,r) := by
  change spool x ((position u x ok).symm (u.divide.symm (u.divide
    (position u x ok (i,r))))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

def sourceBit (i : Fin (total (units (j.full x.owner x.rails (b.Q n)) (b.Q n))))
    (r : Fin (b.Q n)) : Fin x.length :=
  split _ _ (intervals _ _).1 (i,r)

variable (π : Equiv.Perm frame.Index) (locality : frame.layout.Local frame.layout π)
theorem copies (z : Word x.length)
    (i : Fin (total (units (j.full x.owner x.rails (b.Q n)) (b.Q n)))) (r : Fin (b.Q n)) :
    let o := output u x ok π locality
    let read := fun k => o.tape.encode z (o.transfer (u.divide (position u x ok (k,r))))
    read (x.slots.tape.first i) = z (sourceBit x i r) ∧
    read (x.slots.tape.second i) = z (sourceBit x i r) := by
  let o := output u x ok π locality
  have first : spool x (x.slots.tape.first i,r) = o.tape.first (sourceBit x i r) := by
    apply Fin.ext
    rfl
  have second : spool x (x.slots.tape.second i,r) = o.tape.second (sourceBit x i r) := by
    apply Fin.ext
    change r.val + b.Q n*(x.slots.tape.capacity + i.val) =
      b.limit n + (r.val + b.Q n*i.val)
    rw [Nat.mul_add,Nat.mul_comm _ x.slots.tape.capacity,x.slots.limit_eq]
    omega
  change o.tape.encode z (transfer u x ok _) = _ ∧ o.tape.encode z (transfer u x ok _) = _
  rw [route,route,first,second]
  exact ⟨o.tape.left z (sourceBit x i r),o.tape.right z (sourceBit x i r)⟩

theorem owners
    (e : Raw (units (j.full x.owner x.rails (b.Q n)) (b.Q n))) (r : Fin (b.Q n)) :
    (position u x ok (x.slots.tape.first (concat _ e),r)).1 = e.1 ∧
    (position u x ok (x.slots.tape.second (concat _ e),r)).1 = e.2.1 :=
  Balance.Messages.Placement.layout (j.full x.owner x.rails (b.Q n)) x.slots e

end Dispatch
end AtgCheck.Feedback.Bridge
