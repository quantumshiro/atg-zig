import AtgCheck.IslandRamLoop

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Finite alphabets for the tagged witness. An alphabet can be
shared by a whole finite family. Running the finite verifier agrees
with the unbounded semantics whenever the alphabet contains each
visited location, processor state and written word. -/
open Feedback

structure Catalog (S : Type) where
  states : Finset S
  addresses : ℕ
  words : ℕ

namespace Catalog
variable {S : Type} (a : Catalog S)

abbrev Control := {s // s ∈ a.states}
abbrev Address := Fin (a.addresses+1)
abbrev Word := Fin (a.words+1)

structure Fits (d : Device S) (z : ℕ) : Prop where
  states : ∀ i, (d.ram z).states i ∈ a.states
  addresses : ∀ i, (d.ram z).addr (d.ram z).states i ≤ a.addresses
  words : ∀ i, (d.ram z).written (d.ram z).states (d.ram z).reads i ≤ a.words

def clip (n x : ℕ) : Fin (n+1) := ⟨min n x,Nat.lt_succ_of_le (min_le_left ..)⟩

theorem clipped {x n : ℕ} (h : x≤n) : (clip n x).val = x := min_eq_right h

def encode (v : a.Control) (s : S) : a.Control :=
  if h : s ∈ a.states then ⟨s,h⟩ else v

theorem encoded (v : a.Control) {s : S} (h : s ∈ a.states) :
    (a.encode v s).val = s := by rw [encode,dif_pos h]

def finite (d : Device S) (v : a.Control) (z : ℕ) : RAM a.Control a.Address a.Word z where
  initial := v
  address _ s := clip a.addresses (d.address s.val)
  step _ s t := (a.encode v (d.action s.val t.val).1,clip a.words (d.action s.val t.val).2)

namespace Fits
variable {a} {d : Device S} {z : ℕ} (h : a.Fits d z)

def start : a.Control := ⟨d.initial,by
  have t := h.states 0
  rwa [RAM.states,RAM.start] at t⟩

abbrev machine := a.finite d h.start z

include h in
lemma left (i : Memory.Tick z) :
    (clip a.addresses (d.address ((d.ram z).run i.castSucc).1)).val =
    d.address ((d.ram z).run i.castSucc).1 :=
  clipped (h.addresses i)

lemma indexes (i : Memory.Tick z) (s : a.Control) :
    h.machine.address i s = clip a.addresses (d.address s.val) := rfl
lemma updates (i : Memory.Tick z) (s : a.Control) (x : a.Word) :
    h.machine.step i s x =
      (a.encode h.start (d.action s.val x.val).1,clip a.words (d.action s.val x.val).2) := rfl

lemma address (i : Memory.Tick z) (s : S) : (d.ram z).address i s = d.address s := rfl
lemma action (i : Memory.Tick z) (s : S) (x : ℕ) : (d.ram z).step i s x = d.action s x := rfl

lemma mem_step {U A D : Type} [Zero D] (r : RAM U A D z) (i : Memory.Tick z) (j : A)
    (e : r.addr r.states i = j) :
    (r.run i.succ).2 j = r.written r.states r.reads i := by
  rw [RAM.next]
  exact if_pos e

lemma miss_step {U A D : Type} [Zero D] (r : RAM U A D z) (i : Memory.Tick z) (j : A)
    (e : r.addr r.states i ≠ j) :
    (r.run i.succ).2 j = (r.run i.castSucc).2 j := by
  rw [RAM.next]
  exact if_neg e

theorem follows (i : RAM.Clock z) :
    (h.machine.run i).1.val = ((d.ram z).run i).1 ∧
    ∀ j : a.Address, ((h.machine.run i).2 j).val = ((d.ram z).run i).2 j.val := by
  induction i using Fin.induction with
  | zero => rw [RAM.start,RAM.start];exact ⟨rfl,fun _ => rfl⟩
  | succ i ih =>
    have q : (d.action ((d.ram z).run i.castSucc).1 ((d.ram z).reads i)).1 ∈ a.states := by
      have r := h.states i.succ
      rw [RAM.states,RAM.next] at r
      exact r
    let addr := d.address ((d.ram z).run i.castSucc).1
    have read : ((h.machine.run i.castSucc).2 (clip a.addresses addr)).val = (d.ram z).reads i := by
      rw [ih.2,h.left]
      rfl
    have write : (d.action ((d.ram z).run i.castSucc).1 ((d.ram z).reads i)).2 ≤ a.words := h.words i
    have same : h.machine.addr h.machine.states i = clip a.addresses addr := by
      rw [RAM.addr,RAM.states,h.indexes,ih.1]
    constructor
    · rw [RAM.next,RAM.next]
      simp only [RAM.execute,h.indexes,h.updates,address,action,ih.1]
      rw [read,a.encoded _ q]
      rfl
    intro j
    by_cases e : clip a.addresses addr=j
    · have f : addr=j.val := (h.left i).symm.trans (congrArg Fin.val e)
      rw [mem_step _ _ _ (same.trans e),mem_step (d.ram z) _ _ f]
      rw [RAM.written,h.updates,RAM.states,ih.1,RAM.reads,same,read,clipped write]
      rfl
    have f : addr ≠ j.val := fun t => e (Fin.ext ((h.left i).trans t))
    rw [miss_step _ _ _ (fun t => e (same.symm.trans t)),miss_step (d.ram z) _ _ f]
    exact ih.2 j

end Fits
end Catalog
end AtgCheck.IslandRam
