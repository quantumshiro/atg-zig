import AtgCheck.RouteRank
import AtgCheck.CircuitPolynomial

/-! Price a full matrix product in §17. Each event consists of a
free boundary on the left, an operation, a free boundary on the right,
and a separate output projector. A reset has no projector. We retain
the endpoint and all output labels in the external layout all along. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}
open AtgCheck.Circuit
variable {V : Type}

structure Event (I M V X : Type) where
  serial : ℕ
  spec : Option (Gate M V X)
  low : ℝ
  entry : I → Plane
  active : I → Plane
  exit : I → Plane
  after : I → Plane
  step : Plane
  output : Plane

namespace Event
variable {D : Ports I M} {L : Layout Plane X}
variable (e : Event I M V X)

def seen (x : X) (i : M) :=
  match e.spec with
  | none => true
  | some g => g.seen x i

def project (u : Matrix M X ℂ) :=
  Matrix.of fun i x => if e.seen x i then u i x else 0

structure Located (D : Ports I M) (L : Layout Plane X) (s : ℝ) : Prop where
  left : Ports.AtCut e.entry s (bits M) e.low
  right : Ports.AtCut e.exit s (bits M) (e.low + slab s)
  recorded : ∀ x y i j, L.rel e.output x y → (D.layout e.after).rel e.output i j →
    e.seen x i = e.seen y j

def LocalStep [Fintype M] (D : Ports I M) (s : ℝ) (a : Matrix M M ℂ) : Prop :=
  ∃ A K, a = A+K ∧ D.Acts e.active e.step A ∧
    (K.rank : ℝ) ≤ Fintype.card M * (s^2000)⁻¹

abbrev Schedule (I M V X : Type) := List (Event I M V X)
abbrev Rules (I M V X : Type) := Event I M V X → Matrix M M ℂ

variable (es : Schedule I M V X)
def boundary : Schedule I M V X → (I → Plane)
  | [] => fun _ => origin
  | e :: _ => e.after

variable [Fintype I]

def segment (D : Ports I M) (p : I → Plane) :=
  D.charge p e.entry + D.charge e.entry e.active +
    D.charge e.active e.exit + D.charge e.exit e.after

def accumulated (D : Ports I M) : Schedule I M V X → ℝ
  | [] => 0
  | e :: es => accumulated D es + e.segment D (boundary es)

def wires (D : Ports I M) :=
  accumulated D es + D.charge (boundary es) (fun _ => goal)

variable [Fintype M] (a : Matrix M X ℂ) (b : Matrix X M ℂ) (m : Rules I M V X)

/-- The event list is stored in the order of the displayed matrix
product, hence recursion evaluates the earlier events first. -/
def states : Schedule I M V X → Matrix M X ℂ
  | [] => a
  | e :: rest => e.project (m e * states rest)

def run (x : X) := ∑ i, b x i * states a m es i x

def Starts (L : Layout Plane X) : Prop :=
  ∀ x y, L.rel origin x y → ∀ i, a i x = a i y
def Ends (L : Layout Plane X) : Prop :=
  ∀ x y, L.rel goal x y → ∀ i, b x i = b y i

variable {a b m es e} [Fintype X] [Nonempty M] [Nonempty I]

theorem pay {p : I → Plane} {u : Matrix M X ℂ} {k : Matrix M M ℂ}
    (hs : 3 ≤ s) (hn : 1 ≤ bits M)
    (loc : e.Located D L s) (op : e.LocalStep D s k)
    (h : Cost (D.layout p) L u w) :
    Cost (D.layout e.after) L (e.project (k*u)) (w + e.segment D p + tax s) := by
  obtain ⟨A,K,rfl,act,rank⟩ := op
  have part := Ports.step_cost hs hn loc.left loc.right act rank
  have prior := (D.wires p e.entry).mul h
  have next := (D.wires e.exit e.after).mul (part.mul prior)
  rw [Matrix.one_mul,Matrix.one_mul] at next
  apply (Ports.project next e.seen loc.recorded).mono
  unfold segment
  linarith

theorem state_cost (hs : 3 ≤ s) (hn : 1 ≤ bits M)
    (lin : Starts a L) (loc : ∀ e ∈ es, Located e D L s)
    (op : ∀ e ∈ es, LocalStep e D s (m e)) :
    Cost (D.layout (boundary es)) L (states a m es)
      (accumulated D es + es.length * tax s) := by
  induction es with
  | nil =>
    rw [states,boundary,accumulated,List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    apply free
    apply Layout.At.pure (s:=origin)
    intro x y eq
    have first := D.meet origin _ _ eq.1
    simp only [kernel,first,lin _ _ eq.2]
  | cons e es ih =>
    have last := ih (fun f h => loc _ (List.mem_cons_of_mem e h))
      (fun f h => op _ (List.mem_cons_of_mem e h))
    have p := pay hs hn (loc _ List.mem_cons_self) (op _ List.mem_cons_self) last
    rw [states,boundary,accumulated,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact p.mono (le_of_eq (by ring))

/-- All contractions, both endpoints and all projectors are included. -/
theorem price (hs : 3 ≤ s) (hn : 1 ≤ bits M)
    (lin : Starts a L) (out : Ends b L)
    (loc : ∀ e ∈ es, Located e D L s)
    (op : ∀ e ∈ es, LocalStep e D s (m e)) :
    Bound L (run es a b m) (wires es D + es.length * tax s) := by
  have all := (D.wires (boundary es) (fun _ => goal)).mul (state_cost hs hn lin loc op)
  rw [Matrix.one_mul] at all
  have h : ((D.layout (fun _ => goal)).prod L).At goal (fun p => b p.2 p.1) := by
    intro x y eq
    have same := D.meet goal _ _ eq.1
    exact (out _ _ eq.2 _).trans (congrArg (b y.2) same)
  have f := all.finish _ h.pure
  intro p hp ne
  apply (f p hp ne).trans
  unfold wires
  linarith

end Event
end AtgCheck.Route
