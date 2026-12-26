import AtgCheck.FeedbackRAM

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Canonical side computation for a fixed public j₀. A receipt
contains the old pair as well as its RAM rows and sorting log.
Two receipts with equal pin data remain distinguishable. -/

variable {A X B F : Type} {L : Layout F X} {s : Size} {V d : ℕ}
variable {c : Controller L A s} {a : Accelerator A X V} {m : Main c a B}

/-- Program bits are an ordinary input of the checker. Loading them
uses no call to the computation being certified. -/
structure Side (m : Main c a B) (code : Word d) where
  State : Type
  Addr : Type
  Data : Type
  [states : Fintype State]
  [addresses : Fintype Addr]
  [words : Fintype Data]
  [addrOrder : LinearOrder Addr]
  [wordOrder : LinearOrder Data]
  [zero : Zero Data]
  b : ℕ
  ram : Word d → Main.Pair c a → RAM State Addr Data b
  source : State → Word d
  load : ∀ u p, source (ram u p).initial = u
  output : RAM.Trace State Addr Data b → B
  emit : ∀ p, output (ram code p).record = m.pins p

attribute [instance] Side.states Side.addresses Side.words Side.addrOrder Side.wordOrder Side.zero

namespace Side
variable {code : Word d} (u : Side m code)

abbrev Record := RAM.Trace u.State u.Addr u.Data u.b
abbrev Receipt := Main.Pair c a × u.Record

def accepts (j : ℤ) (e : u.Receipt) :=
  Main.exponent c a e.1 = j ∧ (u.ram code e.1).verifies e.2

theorem initialization {j : ℤ} {e : u.Receipt} (h : u.accepts j e) :
    u.source (e.2.1 0) = code := by
  rw [h.2.1,u.load]

theorem unique (j : ℤ) (p : Main.Pair c a) :
    (∃! t, u.accepts j (p,t)) ↔ Main.exponent c a p = j := by
  constructor
  · rintro ⟨t,h,_⟩
    exact h.1
  intro he
  exact ⟨(u.ram code p).record,⟨he,(u.ram code p).complete⟩,
    fun _ h => (u.ram code p).sound h.2⟩

def choose (j : ℤ) :
    {p // Main.exponent c a p = j} ≃ {e // u.accepts j e} where
  toFun p := ⟨(p.1,(u.ram code p.1).record),p.2,(u.ram code p.1).complete⟩
  invFun e := ⟨e.1.1,e.2.1⟩
  left_inv _ := rfl
  right_inv e := Subtype.ext (Prod.ext rfl ((u.ram code e.1.1).sound e.2.2).symm)

def sum (j : ℤ) (f : B → ℝ) :=
  ∑ e ∈ univ.filter (u.accepts j), f (u.output e.2)

theorem exact (j : ℤ) (f : B → ℝ) :
    u.sum j f = ∑ p ∈ Main.bucket c a j, f (m.pins p) := by
  rw [sum, sum_subtype _ (show ∀ e, e ∈ univ.filter (u.accepts j) ↔ u.accepts j e by simp),
    sum_subtype _ (show ∀ i, i ∈ Main.bucket c a j ↔ Main.exponent c a i = j by
      simp [Main.bucket])]
  symm
  exact Fintype.sum_equiv (u.choose j) _ _
    (fun p => congrArg f (u.emit p.1).symm)

end Side
end AtgCheck.Feedback
