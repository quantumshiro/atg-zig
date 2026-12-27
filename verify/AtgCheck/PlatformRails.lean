import AtgCheck.PlatformCapacity

/-! Physical equality branch. Each worker has two input pins for each
assigned axis. A single placement works for every source, graph and
tape, and realizes the lower bound on the number of equality checks. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open StageDescent Finset StageDescent.Series
open scoped Classical
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {b : Budget} {D : ℕ → ℕ} {n m : ℕ}
  (a : Platform F b D n) (room : b.E n ≤ T n*m)

namespace Bank

def seat : a.frame.J ↪ Fin (T n) × Fin m :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,←a.count]
    exact room)).some

def letter (j : a.frame.J) : a.frame.A j ≃ Word 1 :=
  Fintype.equivOfCardEq (by
    have h := (a.axes.1 j).1
    rw [Nat.card_eq_fintype_card] at h
    rw [h,words,pow_one])

def port (j : a.frame.J) : a.frame.P j ≃ Fin 2 :=
  Fintype.equivFinOfCardEq (by
    have h := (a.axes.1 j).2.1
    rwa [Nat.card_eq_fintype_card] at h)

def read (i : Fin (T n)) (x : a.frame.Index) : Word (m*2) := fun r =>
  let p := finProdFinEquiv.symm r
  Function.extend (seat a room)
    (fun j => letter a j (x j ((port a j).symm p.2)) 0) (fun _ => false) (i,p.1)

def board : Board a.frame (b.controller n) ((h n)^2) (T n) :=
  { a.board with rails := m*2, read := read a room }

def rails : Link.Identity.Rails a.frame (board a room).pins (T n) where
  owner j := (seat a room j).1
  bits _ := 1
  letter j := (letter a j).toEmbedding
  pin j t _ := Fin.castAdd ((h n)^2+a.board.bucket)
    (finProdFinEquiv ((seat a room j).2,port a j t))
  first j := (port a j).symm 0

theorem mapped (i x q w j) (hi : (rails a room).owner j = i) (p r) :
    (board a room).localPins i x q w ((rails a room).pin j p r) =
      (rails a room).letter j (x j p) r := by
  subst i
  change Fin 1 at r
  obtain rfl : r = 0 := Subsingleton.elim ..
  simp only [Board.localPins,board,rails,Fin.append_left,read,Equiv.symm_apply_apply,
    Prod.mk.eta,Function.Injective.extend_apply (seat a room).injective]
  rfl

theorem length (j : a.frame.J) : ((rails a room).labels j).length = 2 := by
  have h := (a.axes.1 j).2.1
  rw [Nat.card_eq_fintype_card] at h
  rw [Link.Identity.Rails.labels,List.length_map,length_toList,card_univ,
    Fintype.card_prod,Fintype.card_fin,h]
  rfl

theorem total : ∑ i, ((rails a room).schedule i).length = 2*b.E n := by
  rw [Link.Identity.Rails.schedule,Link.Distribute.count]
  simp [length,a.count,mul_comm]

theorem load (i : Fin (T n)) : ((rails a room).schedule i).length ≤ 2*m := by
  let s := univ.filter (fun j => (rails a room).owner j = i)
  have count : s.card ≤ m := by
    rw [← Fintype.card_fin m,←card_univ]
    apply card_le_card_of_injOn (fun j => (seat a room j).2) (fun _ _ => mem_univ _)
    intro x hx y hy h
    exact (seat a room).injective (Prod.ext
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h)
  simp only [Link.Identity.Rails.schedule,Link.Distribute.worker,List.length_flatMap,sum_map_toList]
  change ∑ j ∈ s, ((rails a room).labels j).length ≤ _
  simpa [length,mul_comm] using Nat.mul_le_mul_left 2 count

def layoutFor {D₁ : ℕ → ℕ} {y : Display (board a room).Input a.frame.Index (V n) (D₁ n)}
    (p : Catalog y.Port a.frame.Index) (header : p.bits ≤ b.D n)
    (chip : Dispatch.Chip (board a room))
    (rom : 824*m+12 ≤ a.board.commands) (clock : 824*m+11 ≤ a.board.steps)
    (jobs : p.Kept (b.E n) → Dispatch.Load (board a room)) :
    Dispatch.Layout (D:=D₁) (y:=y) (board a room) p where
  header := header
  chip := chip
  rails := rails a room
  read := mapped a room
  identity i := by
    change 412*((rails a room).schedule i).length + 12 ≤ a.board.commands ∧
      412*((rails a room).schedule i).length + 11 ≤ a.board.steps
    have := load a room i
    omega
  load := jobs

def layout {y : Display (board a room).Input a.frame.Index (V n) (D n)}
    (p : Catalog y.Port a.frame.Index) (header : p.bits ≤ b.D n)
    (chip : Dispatch.Chip (board a room))
    (rom : 824*m+12 ≤ a.board.commands) (clock : 824*m+11 ≤ a.board.steps)
    (jobs : p.Kept (b.E n) → Dispatch.Load (board a room)) :
    Dispatch.Layout (D:=D) (y:=y) (board a room) p :=
  layoutFor a room (D₁:=D) (y:=y) p header chip rom clock jobs

end Bank
end AtgCheck.Feedback.Bridge.Platform
