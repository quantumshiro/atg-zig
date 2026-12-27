import AtgCheck.IslandRamDevice

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A flat numeric address space. The two instruction words
precede the initialized data and the private zero workspace. -/
open Assembly

structure Bus where
  width : ℕ
  code : ROM
  size : ℕ
  data : Mem
  guesses : Tape

namespace Bus
variable (u : Bus)

def base := 2*u.code.length
def beginData (i : ℕ) := u.base+i
def image := u.beginData u.size

def storage (m : Mem) : Mem := fun i =>
  if i < u.base then
    let raw := read u.code (i/2)
    if i%2 = 0 then raw.1 else raw.2
  else m (i-u.base)

def contents := u.storage u.data

def loaded (t : ℕ) : Mem := fun i => if i<t then u.contents i else 0

theorem first : u.loaded 0 = (fun _ => 0) := by
  ext i
  simp [loaded]

theorem advance (t : ℕ) :
    u.loaded (t+1) = Function.update (u.loaded t) t (u.contents t) := by
  ext i
  by_cases h : i=t
  · subst i
    simp [loaded]
  rw [Function.update_of_ne h]
  simp only [loaded,show (i<t+1) ↔ (i<t) by omega]

def Initialized := ∀ i, u.size ≤ i → u.data i = 0

theorem initialized (h : u.Initialized) : u.loaded u.image = u.contents := by
  ext i
  rw [loaded]
  split
  · rfl
  rename_i w
  unfold image beginData at w
  rw [contents,storage,if_neg (by omega)]
  exact (h _ (by omega)).symm

theorem load (m : Mem) (i : ℕ) : u.storage m (u.beginData i) = m i := by
  simp [storage,beginData]

theorem store (m : Mem) (i v : ℕ) :
    Function.update (u.storage m) (u.beginData i) v = u.storage (Function.update m i v) := by
  ext j
  by_cases h : j=u.beginData i
  · subst j
    rw [Function.update_self,u.load,Function.update_self]
  rw [Function.update_of_ne h,storage,storage]
  split
  · rfl
  unfold beginData at h
  exact (Function.update_of_ne (show j-u.base ≠ i by omega) _ _).symm

theorem fetch (m : Mem) (pc : ℕ) (h : pc<u.code.length) :
    (u.storage m (2*pc),u.storage m (2*pc+1)) = read u.code pc := by
  have q : 2*pc+1 < u.base := by unfold base;omega
  rw [storage,storage,if_pos (show 2*pc<u.base by omega),if_pos q]
  simp [show 2*pc/2 = pc by omega,show (2*pc+1)/2 = pc by omega,
    show (2*pc+1)%2 = 1 by omega]

end Bus
end AtgCheck.IslandRam
