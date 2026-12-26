import AtgCheck.TaskPorts

/-! Reordering evaluations by task and fixing all dictionary answers
introduces no new signed paths. -/
noncomputable section
namespace AtgCheck.Tasks
open Finset
open scoped Classical
variable {P X M T D : Type}

namespace Ports
variable (g : Ports P X M T)

def Covers (keys : List Key) := ∀ x b p, g.packet x b p ∈ keys
def trace (keys : List Key) (x : X → Bool) (b : M → Bool) (p : P) :=
  (Trie.compile answer keys).scan (key.put (g.packet x b p))

theorem agrees {keys : List Key} (h : g.Covers keys) (x : X → Bool) (b : M → Bool) (p : P) :
    g.trace keys x b p = answer (g.packet x b p) := Trie.query _ (h x b p)

def checks (keys : List Key) (x : X → Bool) (b : M → Bool) (r : P → ℤ) :=
  ∀ p, r p = g.trace keys x b p

theorem unique_trace {keys : List Key} (h : g.Covers keys) (x : X → Bool) (b : M → Bool) :
    ∃! r, g.checks keys x b r := by
  refine ⟨fun p => answer (g.packet x b p),fun p => (g.agrees h x b p).symm,?_⟩
  intro r ok
  exact funext fun p => (ok p).trans (g.agrees h x b p)

variable [Fintype P]
def value (x : X → Bool) (b : M → Bool) :=
  ∏ p, answer (g.packet x b p)

def perTask (keys : List Key) (x : X → Bool) (b : M → Bool) (t : T) :=
  ∏ p with g.owner p=t, g.trace keys x b p

theorem bounded (x : X → Bool) (b : M → Bool) : |g.value x b| ≤ 1 := by
  rw [value,abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => abs_le.mpr (answer_unit _))).trans ?_
  simp

variable [Fintype T]
theorem realizes {keys : List Key} (h : g.Covers keys) (x : X → Bool) (b : M → Bool) :
    ∏ t, g.perTask keys x b t = g.value x b := by
  unfold perTask value
  refine (Finset.prod_fiberwise univ g.owner (g.trace keys x b)).trans ?_
  exact prod_congr rfl fun p _ => g.agrees h x b p

theorem signed {keys : List Key} (h : g.Covers keys) (x : X → Bool) (b : M → Bool) :
    ∏ t, g.perTask keys x b t ∈ ({-1,0,1} : Finset ℤ) := by
  have v := abs_le.mp (g.bounded x b)
  rw [g.realizes h]
  simp only [mem_insert,mem_singleton]
  omega

end Ports
end AtgCheck.Tasks
