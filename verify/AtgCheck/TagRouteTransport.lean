import AtgCheck.TagRouteComplete

/-! Data semantics of the full local permutations. The unused input
positions are fixed to zero, so there is a unique extension of the
external data. No hypothesis on the symbol alphabet or word size. -/
noncomputable section
namespace AtgCheck.Probe
open scoped Classical
variable {X G : Type} {m : G → ℕ} {n N : ℕ} [NeZero N]

namespace Positions
variable (p : Positions (Tile n N) G m)

omit [NeZero N] in
def fill (zero : X) (x : Fin n → X) (s : Slot m) :=
  if h : s ∈ Set.range p.src then x h.choose.1 else zero

omit [NeZero N] in
theorem live (zero : X) (x : Fin n → X) (a : Tile n N) :
    p.fill zero x (p.src a) = x a.1 := by
  have h : p.src a ∈ Set.range p.src := ⟨a,rfl⟩
  rw [fill,dif_pos h,p.src_inj h.choose_spec]

structure Trace (zero : X) (x y : Fin n → X) (f : Slot m → X) : Prop where
  start : ∀ i, f (p.src (i,0)) = x i
  motion : ∀ i (a b : Fin N), a.val+1 = b.val →
    f (p.src (i,b)) = f (p.wiring.symm (p.dst (i,a)))
  stop : ∀ i (a : Fin N), a.val+1 = N → y i = f (p.wiring.symm (p.dst (i,a)))
  unused : ∀ s, s ∉ Set.range p.src → f s = zero

omit [NeZero N] in
theorem reverse (a : Tile n N) : p.wiring.symm (p.dst a) = p.src a :=
  p.wiring.symm_apply_eq.mpr (p.connected a).symm

theorem exact (zero : X) (x y : Fin n → X) (f : Slot m → X) :
    p.Trace zero x y f ↔ y = x ∧ f = p.fill zero x := by
  constructor
  · intro h
    have atSlot (i : Fin n) (a : Fin N) : f (p.src (i,a)) = x i := by
      obtain ⟨j,hj⟩ := a
      induction j with
      | zero => exact h.start i
      | succ j ih =>
        have h' : j < N := by omega
        exact (h.motion i ⟨j,h'⟩ ⟨j+1,hj⟩ rfl).trans (by rw [p.reverse]; exact ih h')
    constructor
    · funext i
      let a : Fin N := ⟨N-1,by have := NeZero.pos N;omega⟩
      rw [h.stop i a (by have := NeZero.pos N;dsimp [a];omega),p.reverse,atSlot]
    funext s
    by_cases hs : s ∈ Set.range p.src
    · obtain ⟨⟨i,j⟩,rfl⟩ := hs
      exact (atSlot i j).trans (p.live zero x (i,j)).symm
    rw [h.unused s hs,fill,dif_neg hs]
  rintro ⟨rfl,rfl⟩
  exact ⟨fun i => p.live _ _ _,fun _ _ _ _ => by rw [p.reverse,p.live,p.live],
    fun _ _ _ => by rw [p.reverse,p.live],fun s hs => by rw [fill,dif_neg hs]⟩

end Positions

namespace Express
variable {T : Harness n m} {p : Positions (Tile n N) G m}
    {τ : Equiv.Perm (Fin n)}

/-- The fixed harness and the completed switches realize exactly
the tag predicate on any pair of word arrays. -/
def Network (T : Harness n m) (p : Positions (Tile n N) G m)
    (τ : Equiv.Perm (Fin n)) (zero : X) (x y : Fin n → X) (f : Slot m → X) :=
  Express T p τ ∧ p.Trace zero x (y ∘ τ) f

theorem unique (h : Express T p τ) (zero : X) (x y : Fin n → X) :
    (∃! f, Network T p τ zero x y f) ↔ ∀ i, y (τ i) = x i := by
  constructor
  · rintro ⟨f,⟨_,w⟩,_⟩
    exact congrFun ((p.exact ..).mp w).1
  intro e
  exact ⟨p.fill zero x,⟨h,(p.exact ..).mpr ⟨funext e,rfl⟩⟩,
    fun _ a => ((p.exact ..).mp a.2).2⟩

end Express
end AtgCheck.Probe
