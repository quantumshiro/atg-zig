import AtgCheck.TagRouteCoolProgram

/-! The full schedule for one permutation, before numerical corrections. There are at most D₀ simultaneous substitution slots, including null slots. Catalyst bits routed unused through their center cancel against the debit exactly. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Settings
open Tests
variable [NeZero l] {P : Params} {D : Settings} {A : Layout P.M n N k l}

variable {p : Ledger (Item n N k)}

abbrev Slot (D : Settings) := Bool × Fin D.m × Fin D.L × Option (Fin D.m × Fin D.L)

def steps (D : Settings) := 2*D.m*D.L*(1+D.m*D.L)

lemma slots (D : Settings) : Fintype.card D.Slot = D.steps := by
  simp [Slot,steps]
  ring

def quota (n N k : ℕ) := (1+2*k)*N*n

def start (P : Params) (n N k : ℕ) : State n N k :=
  ⟨P.padding n (quota n N k),0⟩

def run (T : Policy D A) :=
  execute T 1 D.cooling (execute T 0 D.input (start P n N k))

def total (T : Policy D A) := (run T).finish P.atom n D.w

omit [NeZero l] in
lemma start_score (P : Params) (n' N k w : ℕ) [NeZero n'] :
    (start P n' N k).score P.atom n' w 1 = (1+2*k)*N*P.fee := by
  have e : (start P n' N k).load w = 0 := by
    ext
    simp [start,Ledger.load,Ledger.scaled]
  rw [Ledger.score,e,Box.zero _ zero_lt_one,add_zero,start,Params.padding,quota]
  have a : (n':ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n')
  push_cast
  field_simp

variable [NeZero n] [NeZero N] [NeZero k]

theorem Good.normalized (h : D.Good A) (T : Policy D A) : total T < 6 := by
  have z : (start P n N k).capped D.w D.H := fun _ => Nat.zero_le _
  obtain ⟨a,b⟩ := h.data T z
  obtain ⟨_,c⟩ := h.cool T a
  rw [start_score] at b
  unfold total run
  exact (h.end_score _).trans_le (by linarith only [b,c,h.ready.core])

theorem Good.length (h : D.Good A) (T : Policy D A)
    (reserve : ℕ) (wires padding extra : ℝ)
    (ledger : wires+padding ≤ total T * ((n:ℝ)*D.w) + 2*P.M*reserve + extra) :
    wires+padding ≤ 10*((n:ℝ)*D.w) + 2*P.M*reserve + extra := by
  have d : total T ≤ 10 := by linarith [h.normalized T]
  exact ledger.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right d
    (by positivity)) le_rfl) le_rfl)

lemma unused (M : ℝ) (available taken : ℕ) (h : taken ≤ available) :
    2*M*((available-taken:ℕ):ℝ) - 2*M*available = -2*M*taken := by
  rw [Nat.cast_sub h]
  ring

end Settings

end AtgCheck.TagRoute
