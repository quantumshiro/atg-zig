import AtgCheck.IslandRamSource

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Issue both message endpoints from a single shared address. The
public map is independent of all message assignments. Fixed pins are
ordinary literals. Other pins can appear in any physical order. -/

namespace Source
variable {b cap slot : ℕ} {m u : Mem}

def input (cap : ℕ) (m : Mem) : Source b → Prop
  | .pin a _ => a < cap ∧ m a < 2^b
  | .fixed _ => True

lemma copied {x : Source b} (h : input cap m x) (k : cap ≤ slot)
    (same : ∀ i, i < cap → u i=m i) :
    legal slot u x ∧ signal u x = signal m x := by
  cases x with
  | fixed _ => exact ⟨trivial,rfl⟩
  | pin a _ =>
    have eq := same a h.1
    exact ⟨⟨(h.1.trans_le k).ne,eq.trans_lt h.2⟩,
      by rw [signal,signal,eq]⟩
end Source

structure Wiring (b : ℕ) (g : Graph) where
  slot : ℕ
  n : ℕ
  wiring : Packing b n g.bits
  masks : Fin n → ℕ
  one : ℕ
  pin : g.X → Source b
  order : Fin (Fintype.card g.P) ≃ g.P
  table : g.P → ℕ
  plus : g.P → ℕ

namespace Wiring
variable {b base : ℕ} {g : Graph} {m : Mem} {s : State} (x : Wiring b g)

def endpoint (i : Fin g.bits) : Source b :=
  .pin (x.slot+1+(x.wiring.place i).1.1.val) (x.wiring.place i).1.2

def input (p : g.X ⊕ Bool × Fin g.bits) : Source b :=
  Sum.elim x.pin (fun i => x.endpoint i.2) p

/-- A message's endpoints are different physical reads of the same
guess, even at a self-loop. -/
theorem both (i : Fin g.bits) :
    g.ports.wires.symm (.inr (false,i)) ≠ g.ports.wires.symm (.inr (true,i)) ∧
      x.input (.inr (false,i)) = x.input (.inr (true,i)) :=
  ⟨g.ports.two i,rfl⟩

def locations (p : g.P) := List.ofFn (fun i => x.input (g.ports.wires ⟨p,i⟩))

def calls : Calls g :=
  ⟨x.order,fun p => (x.locations p).map (Source.piece x.one),x.table,x.plus⟩

def engine : Engine b g := ⟨x.n,x.wiring,x.masks,x.slot,x.calls⟩

structure Ready (base : ℕ) (m : Mem) : Prop where
  bound : base ≤ x.slot
  input : ∀ i, Source.input base m (x.pin i) ∧ (x.pin i).signal m = g.input i
  one : x.one < base ∧ m x.one = 1
  masks : Messages.Fits m base x.masks x.wiring.bad
  data : ∀ p, (x.calls.atPos p).table.Resident b base m
  add : ∀ p, x.plus p < base ∧ m (x.plus p) = (x.calls.atPos p).offset

def loaded (s : State) (w : g.Wire) := x.wiring.memory s.mem (x.slot+1) w

variable {x} {w : g.Wire}

lemma Ready.copied (r : x.Ready base m) (h : Below base m s)
    (w : g.Wire) (i : ℕ) (small : i < base) : x.loaded s w i = m i := by
  rw [loaded,Packing.memory,Messages.before _ _ _ _ (by have := r.bound;omega),h _ small]

lemma Ready.read (r : x.Ready base m) (h : Below base m s)
    (w : g.Wire) (p : g.X ⊕ Bool × Fin g.bits) :
    Source.legal x.slot (x.loaded s w) (x.input p) ∧
      (x.input p).signal (x.loaded s w) = Tasks.Ports.deliver g.input w p := by
  rcases p with i | ⟨j,i⟩
  · obtain ⟨a,c⟩ := Source.copied (r.input i).1 r.bound (r.copied h w)
    exact ⟨a,c.trans (r.input i).2⟩
  change Source.legal _ _ (Source.pin _ _) ∧ Source.signal _ (Source.pin _ _) = _
  refine ⟨⟨by omega,?_⟩,x.wiring.pin _ _ _ _⟩
  rw [loaded,Packing.loaded]
  exact Fin.isLt _

lemma Ready.valid (r : x.Ready base m) (h : Below base m s)
    (w : g.Wire) (p : g.P) : (x.calls.atPos p).Valid b x.slot (x.loaded s w) := by
  constructor
  · apply Source.valid (x.locations p)
      ⟨(r.one.1.trans_le r.bound).ne,(r.copied h w _ r.one.1).trans r.one.2⟩
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact (r.read h w _).1
  · rw [calls,Calls.atPos]
    change Fields.size ((x.locations p).map (Source.piece _)) = Tasks.inputs _
    rw [Source.width,locations,List.length_ofFn]
  · obtain ⟨a,c,q⟩ := r.data p
    refine ⟨a,c.trans r.bound,fun i => ?_⟩
    exact (r.copied h w _ ((Nat.add_lt_add_left i.isLt _).trans_le c)).trans (q _)
  · intro _ _
    obtain ⟨a,c⟩ := r.add p
    exact ⟨(a.trans_le r.bound).ne,(r.copied h w _ a).trans c⟩

lemma Ready.formed (r : x.Ready base m) (h : Below base m s) (w : g.Wire) :
    x.calls.Formed b x.slot (x.loaded s w) w := by
  refine ⟨r.valid h w,fun p => ?_⟩
  change Fields.digits _ ((x.locations p).map (Source.piece _)) = _
  rw [Source.assembled,locations,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => (r.read h w (g.ports.wires ⟨p,i⟩)).2)

theorem Ready.engine (r : x.Ready base m) : x.engine.Ready base m := by
  refine ⟨r.bound,fun s h => ⟨?_,r.formed h⟩⟩
  intro i hi
  obtain ⟨a,c⟩ := r.masks i hi
  exact ⟨(a.trans_le r.bound).trans (Nat.lt_succ_self _),(h _ a).trans c⟩

end Wiring
end AtgCheck.IslandRam
