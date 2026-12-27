import AtgCheck.IslandRamCalls

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Protected input words include the dictionary and constants.
The low region remains unchanged even across consecutive blocks with
different scratch addresses and message lengths. -/

def Below (base : ℕ) (m : Mem) : Inv := fun s => ∀ i, i < base → s.mem i = m i

lemma Below.put {base : ℕ} {m : Mem} {s : State} (h : Below base m s) (v : ℕ) :
    Below base m (s.put v) := h

lemma Below.exists (base : ℕ) (m : Mem) : ∃ s, Below base m s :=
  ⟨⟨0,m⟩,fun _ _ => rfl⟩

structure Engine (b : ℕ) (g : Graph) where
  n : ℕ
  wiring : Packing b n g.bits
  masks : Fin n → ℕ
  slot : ℕ
  calls : Calls g

namespace Engine
variable {b : ℕ} {g : Graph} (e : Engine b g)

def fixed (w : g.Wire) :=
  e.wiring.tape w ++ zeros (e.calls.issue b e.slot).length

def instructions :=
  Messages.emit (e.slot+1) e.masks e.wiring.bad ++ linear (e.calls.issue b e.slot)

def ready (m : Mem) :=
  Messages.Fits m (e.slot+1) e.masks e.wiring.bad ∧
    ∀ w, e.calls.Formed b e.slot (e.wiring.memory m (e.slot+1) w) w

def Ready (base : ℕ) (m : Mem) :=
  base ≤ e.slot ∧ ∀ s, Below base m s → e.ready s.mem

variable {e} {m : Mem} {base : ℕ}

theorem Ready.run {s : State} (h : e.Ready base m) (hs : Below base m s) :
    Exact b e.instructions e.fixed g.run (Has s.mem) (fun _ => Below base m) := by
  obtain ⟨mask,hq⟩ := h.2 s hs
  have first := e.wiring.exact mask
  have last := first.suffix (e.calls.issue b e.slot) (w:=g.run)
    (v:=fun _ => Below base m) (fun w t ht => by
      obtain ⟨p,y⟩ := (hq w).execute (Stable.init ht)
      refine ⟨fun i hi => ?_,y⟩
      have small := hi.trans_le h.1
      rw [p _ small.ne,Packing.memory,Messages.before _ _ _ _ (by omega)]
      exact hs _ hi)
  exact last.change (fun _ => rfl) (fun _ => one_mul _) (fun _ _ q => q)

theorem Ready.exact (h : e.Ready base m) :
    Exact b e.instructions e.fixed g.run (Below base m) (fun _ => Below base m) := by
  obtain ⟨s,hs⟩ := Below.exists base m
  have v := h.run hs
  exact ⟨v.fits,v.unique,fun hy i => (h.run hy).enter rfl i,
    fun {_} hy {_ _} hh => (h.run hy).complete rfl hh⟩

open Messages
lemma same_time {n : ℕ} (bad : Fin n → ℕ) (x y : Row b bad) :
    (slots x).length = (slots y).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [slots,slots,List.length_append,List.length_append]
    exact congrArg (_ + ·) (ih (next bad) _ _)

def time (e : Engine b g) := (e.fixed (fun _ => false)).length

lemma duration (e : Engine b g) (x : g.Wire) : (e.fixed x).length = e.time := by
  rw [time,fixed,fixed,List.length_append,List.length_append]
  exact congrArg (· + _) (same_time _ _ _)

end Engine
end AtgCheck.IslandRam
