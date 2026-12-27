import AtgCheck.IslandRamRebind

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Rebinding a graph changes its mathematical input. The bytecode
and all constant words stay fixed. A finite family also admits a
default layout giving each physical input its own pin. -/
namespace Collection
variable {n k b steps : ℕ} (f : Collection n)

def feed (p : f.Ports k) (x : Fin k → Bool) : Collection n where
  Local := f.Local
  graph i j := { f.graph i j with input := fun a => Sum.elim x id (p ⟨i,j⟩ a) }

lemma coherent (p : f.Ports k) (x : Fin k → Bool) :
    Region.Agrees (g:=(f.feed p x).all) p x := fun _ _ => rfl

def signals (hb : 0 < b) (p : f.Ports k) (x : Fin k → Bool)
    (i : Fin n) (j : Fin (f.program hb p i).count) :=
  Region.signal p x ⟨i,f.list i j⟩

def rebound (hb : 0 < b) (p : f.Ports k) (x : Fin k → Bool) :=
  Program.rebind (f.program hb p) (f.signals hb p x)

theorem reusable (hb : 0 < b) (p : f.Ports k) (x : Fin k → Bool) :
    Program.instructions (f.rebound hb p x) = Program.instructions (f.program hb p) ∧
    Program.duration (f.rebound hb p x) = f.cost hb p :=
  Program.same (f.program hb p) (f.signals hb p x)

theorem constant (hb : 0 < b) (p : f.Ports k) (x y : Fin k → Bool) {i : ℕ}
    (h : Contiguous.count b k ≤ i) :
    (f.initial hb p x).mem i = (f.initial hb p y).mem i :=
  Region.stable hb p x y i h

theorem setup (hb : 0 < b) (p : f.Ports k) (x : Fin k → Bool) (small : f.space k b ≤ 2^b) :
    Program.Ready (f.rebound hb p x) (Region.size f.all k b) (Region.memory hb p x) := by
  intro i
  have inject : Function.Injective (fun j : f.Local i => (⟨i,j⟩ : f.Index)) := by
    intro a c eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  have t := Fintype.card_le_of_injective _ inject
  refine ⟨t.trans ((Region.choices_le ..).trans small),fun _ => ?_,fun j => ?_⟩
  · exact ⟨(Region.locate f.all k b _).isLt,Region.one_eq ..⟩
  · exact Region.rebound hb p x small ⟨i,f.list i j⟩

theorem uniform (hb : 0 < b) (p : f.Ports k) (small : f.space k b ≤ 2^b)
    (time : f.cost hb p < steps) (x : Fin k → Bool) :
    (∑ r : Slots b steps, f.run hb p x r) = (f.feed p x).signed ∧
    (∑ r : Slots b steps, |f.run hb p x r|) = (f.feed p x).count := by
  obtain ⟨code,cost⟩ := f.reusable hb p x
  obtain ⟨u,v⟩ := Program.contraction _ (f.setup hb p x small)
    (cost.trans_lt time) (s:=f.initial hb p x) (fun _ _ => rfl)
  unfold Program.run at u v
  rw [code] at u v
  exact ⟨u.trans (prod_congr rfl fun i _ =>
    (f.list i).sum_comp (fun j => ((f.feed p x).graph i j).signed)),
    v.trans (prod_congr rfl fun i _ =>
    (f.list i).sum_comp (fun j => ((f.feed p x).graph i j).paths))⟩

@[instance_reducible] def finiteX (g : Graph) : Fintype g.X :=
  Fintype.ofInjective (fun i => g.ports.wires.symm (.inl i))
    (g.ports.wires.symm.injective.comp Sum.inl_injective)
local instance (i : f.Index) : Fintype (f.all i).X := finiteX _

abbrev Pin := Σ i : f.Index, (f.all i).X
def slots := Fintype.card f.Pin
def addr : f.Pin ≃ Fin f.slots := Fintype.equivFin _
def connect : f.Ports f.slots := fun i j => .inl (f.addr ⟨i,j⟩)
def input := (fun i : f.Pin => (f.all i.1).input i.2) ∘ f.addr.symm

theorem wired : Region.Agrees (g:=f.all) f.connect f.input := by
  intro i j
  change f.input (f.addr ⟨i,j⟩) = _
  rw [input,Function.comp_apply,Equiv.symm_apply_apply]

end Collection
end AtgCheck.IslandRam
