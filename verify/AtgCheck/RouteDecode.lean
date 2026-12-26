import AtgCheck.RouteProgram

/-! Arbitrary intervening changes of memory basis. Each change must
preserve the recorded letter. The final matrix-product tensor is
unchanged after absorbing two changes into the endpoints. -/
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

namespace Event
variable [Fintype M]
variable {e : Event I M V X} {a : Matrix M X ℂ} {b : Matrix X M ℂ}
variable {es : Schedule I M V X} {m : Rules I M V X}
variable {D : Ports I M} {L : Layout Plane X}

/-- A basis change at a free boundary, in the decoding direction. -/
structure Basis (M : Type) [Fintype M] where
  read : Matrix M M ℂ
  write : Matrix M M ℂ
  cancel : read * write = 1
  invert : write * read = 1

def Preserves (e : Event I M V X) (r : Matrix M M ℂ) : Prop :=
  ∀ x i j, r i j ≠ 0 → e.seen x i = e.seen x j

lemma Preserves.commutes {r : Matrix M M ℂ} (h : e.Preserves r) (a : Matrix M X ℂ) :
    e.project (r * a) = r * e.project a := by
  ext i x
  simp only [project,Matrix.of_apply,Matrix.mul_apply]
  split
  next yes =>
    refine sum_congr rfl fun j _ => ?_
    by_cases n : r i j = 0
    · rw [n,zero_mul,zero_mul]
    rw [← h x _ _ n,if_pos yes]
  next no =>
    symm
    apply sum_eq_zero
    intro j _
    by_cases n : r i j = 0
    · rw [n,zero_mul]
    rw [← h x _ _ n,if_neg no,mul_zero]

structure Decode (I M V X : Type) [Fintype M] where
  initial : Basis M
  before : Event I M V X → Basis M
  after : Event I M V X → Basis M

namespace Decode
variable (B : Decode I M V X)

def last : Schedule I M V X → Basis M
  | [] => B.initial
  | e :: _ => B.after e

def Compatible : Schedule I M V X → Prop
  | [] => True
  | e :: rest =>
    B.before e = B.last rest ∧ e.Preserves (B.after e).read ∧ Compatible rest

def physical (m : Rules I M V X) (e : Event I M V X) :=
  (B.after e).write * m e * (B.before e).read

def logical (m : Rules I M V X) (e : Event I M V X) :=
  (B.after e).read * m e * (B.before e).write

theorem undo (m : Rules I M V X) : B.logical (B.physical m) = m := by
  funext e
  simp only [logical,physical,← Matrix.mul_assoc,(B.after e).cancel,Matrix.one_mul]
  rw [Matrix.mul_assoc,(B.before e).cancel,Matrix.mul_one]

theorem redo (m : Rules I M V X) : B.physical (B.logical m) = m := by
  funext e
  simp only [logical,physical,← Matrix.mul_assoc,(B.after e).invert,Matrix.one_mul]
  rw [Matrix.mul_assoc,(B.before e).invert,Matrix.mul_one]

theorem telescopes (h : B.Compatible es) (m : Rules I M V X) (a : Matrix M X ℂ) :
    states a (B.logical m) es =
      (B.last es).read * states (B.initial.write * a) m es := by
  induction es with
  | nil =>
    rw [states,states,last,← Matrix.mul_assoc,B.initial.cancel,Matrix.one_mul]
  | cons e rest ih =>
    obtain ⟨first,keep,good⟩ := h
    rw [states,states,ih good,last,← keep.commutes,logical,first]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B.last rest).write (B.last rest).read,
      (B.last rest).invert,Matrix.one_mul]

theorem output (h : B.Compatible es) (m : Rules I M V X)
    (a : Matrix M X ℂ) (b : Matrix X M ℂ) :
    run es a b (B.logical m) =
      run es (B.initial.write * a) (b * (B.last es).read) m := by
  funext x
  change (b * states a (B.logical m) es) x x = _
  rw [B.telescopes h,← Matrix.mul_assoc]
  exact Matrix.mul_apply ..

theorem absorb_left (r : Matrix M M ℂ) (h : Starts a L) : Starts (r*a) L := by
  intro x y eq i
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun j _ => congrArg (r i j * ·) (h _ _ eq j)

theorem absorb_right (r : Matrix M M ℂ) (h : Ends b L) : Ends (b*r) L := by
  intro x y eq i
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun j _ => congrArg (· * r j i) (h _ _ eq j)

end Decode

def Routed (D : Ports I M) (s : ℝ) (es : Schedule I M V X) (m : Rules I M V X) : Prop :=
  ∃ B : Decode I M V X, B.Compatible es ∧ ∀ e ∈ es, LocalStep e D s (B.physical m e)

variable [Fintype I] [Fintype X] [Nonempty M] [Nonempty I]

theorem routed_price (hs : 3 ≤ s) (hn : 1 ≤ bits M)
    (lin : Starts a L) (out : Ends b L)
    (loc : ∀ e ∈ es, Located e D L s)
    (op : Routed D s es m) :
    Bound L (run es a b m) (wires es D + es.length * tax s) := by
  obtain ⟨B,good,rule⟩ := op
  have h := B.output good (B.physical m) a b
  rw [B.undo] at h
  rw [h]
  exact price hs hn (Decode.absorb_left _ lin) (Decode.absorb_right _ out) loc rule

end Event
end AtgCheck.Route
