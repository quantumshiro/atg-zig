import AtgCheck.FeedbackBridgeTrace

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! The original state consists of the elementary processors.
A successor is an integer-valued graph at each descriptor. The
replica occupancy and the descriptor length are separate budgets. -/
variable {A X F : Type} {v D : ℕ} {s : Size} {d t : ℕ} {frame : Bundle F}

structure Display (A X : Type) (v D : ℕ) where
  size : ℕ
  occupied : ℕ
  a : Accelerator A X v
  short : a.bits ≤ D
  integer : ∀ i p x, ∃ n : ℤ, a.term i p x = n

namespace Board
variable (u : Board frame s d t)

def start (v D : ℕ) : Display u.Input frame.Index v D where
  size := t*v
  occupied := 0
  a := {
    Desc := Unit
    bits := 0
    code := ⟨fun _ _ => false,fun _ _ _ => Subsingleton.elim ..⟩
    power := fun _ => 0
    bound := by intro; simp
    term := fun _ => network u.devices
  }
  short := Nat.zero_le _
  integer _ p x := ⟨_,u.value p x⟩

theorem original (v D : ℕ) (p : u.Input) :
    (u.start v D).a.value p = network u.devices p := by
  ext x
  change (∑ _ : Unit, (2:ℝ)^(0:ℤ)*network u.devices p x) = network u.devices p x
  simp

/-- The admissible stage descriptions of the compressor. The initial
processor state is included automatically. -/
structure Archive (v D : ℕ) where
  State : Type
  graph : State → Display u.Input frame.Index v D

namespace Archive
variable {u} (a : u.Archive v D)

def display : Option a.State → Display u.Input frame.Index v D
  | none => u.start v D
  | some i => a.graph i

def program : Program (Option a.State) u.Input frame.Index where
  size i := (a.display i).size
  bits i := (a.display i).occupied
  value i := (a.display i).a.value

theorem begin (p : u.Input) : a.program.value none p = network u.devices p :=
  u.original v D p

end Archive
end Board

variable {r : Series.Rate} {c : Config r} {g : Geometry} {W : ℝ} {K z j u n : ℕ}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem Threshold.select (h : Threshold c g W K z j u n)
    (op : Opposite F frame) (width : Poles.ceiling F ≤ W)
    (rails : Rails c.A n s.E) {v : Board frame s d (T n)} (a : v.Archive (V n) D)
    (build : c.Builds a.program frame.layout g h.ready rails j) :
    ∃ y : Display v.Input frame.Index (V n) D,
      (y.size:ℝ)+switches c.A z n ≤ (e c.A n:ℝ)*hp r.ε n ∧
      y.occupied ≤ j*c.L*(n+1)^2 ∧
      (∃ q : ℕ, 2^y.occupied * H K n * q = T n ∧ 0 < q) ∧
      ∀ i, Saved (Frame.cost frame.layout) s.E (e c.A n*H u n) (g.delta/2)
        (network v.devices i) (y.a.value i) := by
  obtain ⟨k,hk,p,m,w⟩ := h.accelerate _ rails a.program frame.layout _
    ((Poles.width op).trans width) (Frame.laws (Bundle.On.supp frame.on_sites)) build none le_rfl rfl
  exact ⟨a.display k,hk,p,m,fun i => by rw [←a.begin]; exact w i⟩

end Bridge
end AtgCheck.Feedback
