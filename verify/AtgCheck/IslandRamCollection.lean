import AtgCheck.IslandRamActivation

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A list of arbitrary finite menus with a common external pin word.
Selector labels are enumerated once when the program is built. -/
structure Collection (n : ℕ) where
  Local : Fin n → Type
  [finite : ∀ i, Fintype (Local i)]
  graph : ∀ i, Local i → Graph
attribute [instance] Collection.finite

namespace Collection
variable {n k b steps : ℕ} (f : Collection n)
abbrev Index := Sigma f.Local
abbrev all (i : f.Index) := f.graph i.1 i.2
abbrev Ports (k : ℕ) := Region.Ports f.all k
def signed := ∏ i, ∑ j, (f.graph i j).signed
def count := ∏ i, ∑ j, (f.graph i j).paths

def list (i : Fin n) := (Fintype.equivFin (f.Local i)).symm
abbrev program (hb : 0 < b) (p : f.Ports k) (i : Fin n) : Menu b where
  count := Fintype.card (f.Local i)
  graph j := f.graph i (f.list i j)
  engine j := (Region.build hb p ⟨i,f.list i j⟩).engine
  one := Region.one f.all k b

def initial (hb : 0 < b) (p : f.Ports k) (x : Fin k → Bool) : State :=
  ⟨0,Region.memory hb p x⟩

def cost (hb : 0 < b) (p : f.Ports k) := Program.duration (f.program hb p)
def space (k b : ℕ) := Region.capacity f.all k b

def run (hb : 0 < b) (p : f.Ports k) (x : Fin k → Bool) (r : Slots b steps) :=
  Program.run (f.program hb p) (f.initial hb p x) r

variable {f} (hb : 0 < b) {p : f.Ports k} {x : Fin k → Bool}

theorem ready (small : f.space k b ≤ 2^b) (h : Region.Agrees p x) :
    Program.Ready (f.program hb p) (Region.size f.all k b) (Region.memory hb p x) := by
  intro i
  have inject : Function.Injective (fun j : f.Local i => (⟨i,j⟩ : f.Index)) := by
    intro a c eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  have t := Fintype.card_le_of_injective _ inject
  refine ⟨t.trans ((Region.choices_le ..).trans small),fun _ => ?_,fun j => ?_⟩
  · exact ⟨(Region.locate f.all k b _).isLt,Region.one_eq ..⟩
  · exact (Region.ready hb small h ⟨i,f.list i j⟩).engine

theorem contraction (small : f.space k b ≤ 2^b) (h : Region.Agrees p x)
    (time : f.cost hb p < steps) :
    (∑ r : Slots b steps, f.run hb p x r) = f.signed ∧
    (∑ r : Slots b steps, |f.run hb p x r|) = f.count := by
  obtain ⟨u,v⟩ := Program.contraction _ (ready hb small h) time
    (s:=f.initial hb p x) (fun _ _ => rfl)
  exact ⟨u.trans (prod_congr rfl fun i _ =>
    (f.list i).sum_comp (fun j => (f.graph i j).signed)),
    v.trans (prod_congr rfl fun i _ =>
    (f.list i).sum_comp (fun j => (f.graph i j).paths))⟩

end Collection
end AtgCheck.IslandRam
