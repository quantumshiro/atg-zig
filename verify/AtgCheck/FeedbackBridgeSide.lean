import AtgCheck.FeedbackBridgeScript

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! A finite side RAM. It executes the same two passes on the
supplied source, keeping the old public pair in a separate register.
Neither the program nor the side job reads a previous receipt. -/
namespace Copy
variable {d : ℕ} {P : Type} (q : Word d) (p : P)

abbrev Addr (d : ℕ) := Fin (2^height d)
abbrev Reg (d : ℕ) (P : Type) := (Word d × P) × Word d

def location (i : Memory.Tick (height d)) : Addr d :=
  ⟨pc d i.val,by unfold pc; split <;> omega⟩

def binary (x : ℕ) : Fin 2 := ⟨x%2,by omega⟩

def localRAM : RAM (Reg d P) (Addr d) (Fin 2) (height d) where
  initial := ((q,p),fun _ => false)
  address i _ := location i
  step i s v :=
    let r := transition (program d) s.1.1 i.val s.2 v.val
    ((s.1,r.1),binary r.2)

lemma bit (n i : ℕ) :
    (binary (memory q n i)).val = memory q n i := by
  rw [binary]
  apply Nat.mod_eq_of_lt
  rw [memory]
  split
  · exact Bool.toNat_lt _
  decide

theorem matches_source (i : RAM.Clock (height d)) :
    (localRAM q p).run i = (((q,p),state (program d) q i.val),
        fun j => binary (memory q i.val j.val)) := by
  induction i using Fin.induction with
  | zero =>
    rw [RAM.start]
    apply Prod.ext
    · exact Prod.ext rfl (by ext; simp [localRAM,state])
    ext j
    simp [memory,binary]
  | succ i ih =>
    rw [RAM.next,ih]
    simp only [RAM.execute,localRAM,location,bit,Fin.val_castSucc,Fin.val_succ,cycle]
    refine Prod.ext rfl ?_
    funext j
    have k := congrFun (access (program d) q i.val) j.val
    simp only [Fin.ext_iff]
    split
    next e =>
      rw [if_pos e] at k
      rw [k]
    next e =>
      rw [if_neg e] at k
      rw [k]

theorem finish :
    ((localRAM q p).record.1 (Fin.last _)) = ((q,p),q) := by
  change ((localRAM q p).run (Fin.last _)).1 = _
  rw [matches_source]
  have h := copies q
  rw [output,RAM.states,replay] at h
  exact Prod.ext rfl h

end Copy

namespace Display
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} (y : Display u.Input frame.Index v D)
  (e : Book u) (q : Word d)

abbrev Old := e.Key × y.a.Desc

def side : Side (y.main e q) q where
  State := Copy.Reg d (y.Old e)
  Addr := Copy.Addr d
  Data := Fin 2
  b := Copy.height d
  ram := Copy.localRAM
  source s := s.1.1
  load _ _ := rfl
  output h :=
    let w := h.1 (Fin.last _)
    (e.output w.1.2.1,w.2,w.1.2.2)
  emit p := by
    exact congrArg (fun w : Copy.Reg d (y.Old e) =>
      (e.output w.1.2.1,w.2,w.1.2.2)) (Copy.finish q (show y.Old e from p))

end Display

end Bridge
end AtgCheck.Feedback
