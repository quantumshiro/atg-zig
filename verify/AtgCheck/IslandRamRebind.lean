import AtgCheck.IslandRamCollection

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Retarget mathematical specifications at a fixed RAM image.
The resulting graph has the same nodes, wires and dictionary. -/
variable {b : ℕ} {g : Graph}

def inputOf (g : Graph) (x : g.X → Bool) : Graph := {g with input:=x}

def Engine.rebind (e : Engine b g) (x : g.X → Bool) : Engine b (inputOf g x) :=
  ⟨e.n,e.wiring,e.masks,e.slot,⟨e.calls.order,e.calls.fields,e.calls.base,e.calls.plus⟩⟩

def Wiring.rebind (t : Wiring b g) (x : g.X → Bool) : Wiring b (inputOf g x) :=
  ⟨t.slot,t.n,t.wiring,t.masks,t.one,t.pin,t.order,t.table,t.plus⟩

theorem Wiring.engine_rebind (t : Wiring b g) (x : g.X → Bool) :
    (t.rebind x).engine = t.engine.rebind x := rfl

namespace Region
variable {I : Type} [Fintype I] {f : I → Graph} {k : ℕ} (hb : 0 < b)
  (p : Ports f k) (x : Fin k → Bool)

def signal (i : I) (j : (f i).X) := Sum.elim x id (p i j)

theorem rebound (small : capacity f k b ≤ 2^b) (i : I) :
    ((build hb p i).engine.rebind (signal p x i)).Ready (size f k b) (memory hb p x) := by
  rw [←Wiring.engine_rebind]
  apply Wiring.Ready.engine
  constructor
  · exact lower _ _ _ _
  · exact fun j => pins hb p x (p i j)
  · exact ⟨(locate f k b _).isLt,one_eq ..⟩
  · intro j _
    exact ⟨(locate f k b _).isLt,mask_eq hb p x i j⟩
  · intro a
    have c := allocated f k b ⟨i,a⟩
    exact ⟨c.trans ((allocated_le ..).trans small),c,table_eq hb p x ⟨i,a⟩⟩
  · intro a
    exact ⟨(locate f k b _).isLt,plus_eq hb p x ⟨i,a⟩⟩

end Region

namespace Menu
variable (m : Menu b) (x : ∀ i, (m.graph i).X → Bool)
def rebind : Menu b where
  count := m.count
  one := m.one
  graph i := inputOf (m.graph i) (x i)
  engine i := (m.engine i).rebind (x i)

theorem same : (m.rebind x).instructions = m.instructions ∧
    (m.rebind x).time = m.time := ⟨rfl,rfl⟩
end Menu

namespace Program
variable {n : ℕ} (y : Fin n → Menu b) (x : ∀ i j, ((y i).graph j).X → Bool)

abbrev rebind (i : Fin n) := (y i).rebind (x i)

theorem same : instructions (rebind y x) = instructions y ∧ duration (rebind y x) = duration y := by
  refine ⟨?_,sum_congr rfl fun i _ => ((y i).same (x i)).2⟩
  exact congrArg (fun f => (List.ofFn f).flatten)
    (funext fun i => ((y i).same (x i)).1)

end Program
end AtgCheck.IslandRam
