import AtgCheck.FeedbackBridgeCompiler

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! At most four instructions per Boolean gate. The other six
set the input mask, reject or accept, and record the sign. -/
open AtgCheck.IslandRam

def Gate.top {k : ℕ} : Gate k → ℕ
  | .fixed _ | .pin _ => 0
  | .neg i => i
  | .meet i j | .join i j => max i j

def Circuit.top {k : ℕ} (c : Circuit k) :=
  max (max c.accept c.negative) ((c.gates.toFinset).sup fun g => max g.1 g.2.top)

namespace Board
variable {F : Type} {frame : Bundle F} {z : Size} {d t : ℕ} (u : Board frame z d t)

theorem enough (l : List Act) (code : l.length+2 ≤ u.commands) (time : l.length < u.steps)
    (word : ∀ i ∈ l, ∀ j b, b ≤ u.commands →
      (Assembly.encode j b (.act i)).2 < 2^u.width) : u.Fits l := by
  rw [←size_program] at code
  refine ⟨code,time,fun i => ?_⟩
  unfold Assembly.entry
  generalize e : (program l).drop i = xs
  cases xs with
  | nil => exact Nat.two_pow_pos _
  | cons a xs =>
    have h : a ∈ program l := List.mem_of_mem_drop (by rw [e];simp)
    rw [List.headD_cons]
    simp [program,Exact.halt,linear] at h
    rcases h with ⟨x,hx,rfl⟩|rfl|rfl
    · exact word _ hx _ _ code
    · exact Nat.two_pow_pos _
    exact Nat.two_pow_pos _

theorem linear_size (l : List (Step u.pins)) :
    (u.instructions l).length ≤ 4*l.length := by
  induction l with
  | nil => simp [instructions]
  | cons g gs ih =>
    have h : (u.emit g).length ≤ 4 := by
      unfold emit
      cases g.2 <;> simp [instruction]
    rw [instructions,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add h ih).trans_eq (add_comm ..)

structure Space (c : Circuit u.pins) : Prop where
  code : 4*c.gates.length + 8 ≤ u.commands
  time : 4*c.gates.length + 7 ≤ u.steps
  rom : u.commands < 2^u.width
  registers : u.addr c.top < 2^u.width

namespace Space
variable {u} {c : Circuit u.pins} (h : u.Space c)

include h
lemma address {i : ℕ} (e : i ≤ c.top) : u.addr i < 2^u.width :=
  (Nat.add_le_add_left e _).trans_lt h.registers

lemma short : u.words < 2^u.width := by
  have a := h.registers
  unfold addr at a
  omega

lemma arg (g : Step u.pins) (hg : g ∈ c.gates) (i : Act) (hi : i ∈ u.emit g)
    (j b : ℕ) : (Assembly.encode j b (.act i)).2 < 2^u.width := by
  have le : max g.1 g.2.top ≤ c.top :=
    (Finset.le_sup (f:=fun k : Step u.pins => max k.1 k.2.top)
      (List.mem_toFinset.mpr hg)).trans (le_max_right ..)
  obtain ⟨a,m⟩ := max_le_iff.mp le
  simp only [emit,List.mem_append,List.mem_singleton] at hi
  rcases hi with hi|rfl
  · generalize g.2 = v at hi m
    have k : 1 < 2^u.width := Nat.one_lt_two_pow u.pos.ne'
    cases v with
    | fixed x =>
      simp only [instruction,List.mem_singleton] at hi
      subst i
      exact (Bool.toNat_lt x).trans_le k
    | pin x =>
      simp only [instruction,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl
      · exact ((u.place.place x).val.1.isLt).trans h.short
      · change u.width-1-_ < _
        have := Nat.lt_two_pow_self (n:=u.width)
        omega
      exact h.short
    | neg x =>
      simp only [instruction,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · exact k
      exact h.address m
    | meet x y | join x y =>
      simp only [instruction,List.mem_cons,List.not_mem_nil,or_false] at hi
      obtain ⟨l,r⟩ := max_le_iff.mp m
      rcases hi with rfl|rfl
      · exact h.address l
      exact h.address r
  exact h.address a

theorem capacity : u.Capacity c := by
  have bound : (u.compile c).length ≤ 4*c.gates.length+6 := by
    have a := u.linear_size c.gates
    simp only [compile,List.length_append,beginProgram,finish,List.length_cons,List.length_nil]
    omega
  refine u.enough _ (by have := h.code; omega) (bound.trans_lt h.time) ?_
  intro i hi j b hb
  simp only [compile,beginProgram,finish,instructions,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,List.mem_flatMap] at hi
  rcases hi with ((rfl|rfl)|⟨g,hg,hi⟩)|rfl|rfl|rfl|rfl
  · exact Nat.one_lt_two_pow u.pos.ne'
  · exact h.short
  · exact h.arg g hg i hi j b
  · exact h.address ((le_max_left ..).trans (le_max_left ..) : c.accept ≤ c.top)
  · exact hb.trans_lt h.rom
  · exact h.address ((le_max_right ..).trans (le_max_left ..) : c.negative ≤ c.top)
  exact Nat.two_pow_pos _

end Space
end Board

end Bridge
end AtgCheck.Feedback
