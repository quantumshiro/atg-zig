import AtgCheck.RouteMemory

/-! Full proof of the access rule for all two-phase gates. At a
controller proposal the follower transition can depend on the proposed
controllers but uses precisely its own active detours. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset Radix Event AtgCheck.Circuit
variable {J K A I X V : Type}

namespace Bank
variable (B : Bank J K)

variable (o : Operation)

structure Accepted (x y : B.Store A) (c : B.Controls) (d : B.Followers) : Prop where
  control : (B.readC o).suggests x.1 y.1 c
  allowed : o.allowed y.2.2 x.2.2
  follow : (B.readF o (c,x.2.2)).suggests x.2.1 y.2.1 d

variable [Fintype J] (T : B.Blocks A) (t z : ℂ)

def physical := (B.controllers o T t).raw (B.splitC A) z

variable {B o T t z} {x y u v : B.Store A} {c : B.Controls} {d : B.Followers}

theorem path (nz : B.physical o T t z y x ≠ 0) : ∃ c d, B.Accepted o x y c d := by
  rw [physical,B.raw_second,Term.evaluate] at nz
  obtain ⟨c,p,h⟩ := Trial.term_nonzero _ (left_ne_zero_of_mul nz)
  unfold routedBlock at h
  split at h
  next yes =>
    rw [Term.evaluate] at h
    obtain ⟨d,q,_⟩ := Trial.term_nonzero _ (left_ne_zero_of_mul h)
    exact ⟨c,d,p,yes,q⟩
  exact (h rfl).elim

lemma Accepted.entry (h : B.Accepted o x y c d) (T : B.Blocks A) (t z : ℂ) :
    B.physical o T t z y x =
      (T y.2.2 x.2.2 ((B.readC o).report c) d *
        (Encoding.nonzero t)^((B.readF o (c,x.2.2)).toll x.2.1 d)) *
        (Encoding.nonzero z)^((B.readC o).toll x.1 c) := by
  rw [physical,B.raw_second,h.control.term,Term.evaluate]
  simp only
  rw [routedBlock,if_pos h.allowed,h.follow.term]
  rfl

omit [Fintype J] in
lemma Accepted.fixed (h : B.Accepted o x y c d) : B.frozen o x y := by
  intro i off
  rcases i with _|⟨b,i|j⟩
  · exact (off trivial).elim
  · cases b
    · exact h.control.fixed i
    exact congrArg detour (h.control.unused (i:=i)
      (by change ¬o.control i at off;simp [readC,off])).1
  cases b
  · exact h.follow.fixed j
  exact congrArg detour (h.follow.unused (i:=j) (not_not.mp off)).1

lemma Accepted.agrees (h : B.Accepted o x y c d) (sx : B.same o x u) (sy : B.same o y v)
    (stay : B.frozen o u v) (T : B.Blocks A) (t z : ℂ) :
    B.physical o T t z y x = B.physical o T t z v u := by
  have aux : x.2.2 = u.2.2 := sx none trivial
  have aux' : y.2.2 = v.2.2 := sy none trivial
  have ctl (i : Bool) :
      (B.readC o i).mode ≠ .idle ↔ B.uses o (some (true,.inl i)) := by
    change (if o.control i then Mode.read else .idle) ≠ .idle ↔ o.control i
    cases o.control i <;> simp
  obtain ⟨first,pay⟩ := Trial.move (x':=u.1) (y':=v.1) h.control
    (fun i => B.freeze stay (.inl i))
    (fun i idle => B.quiet stay (.inl i) (fun h => (ctl i).mpr h idle))
    (fun i k => sx (some (true,.inl i)) ((ctl i).mp k))
    (fun i k => sy (some (true,.inl i)) ((ctl i).mp k))
  obtain ⟨second,rate⟩ := Trial.move (x':=u.2.1) (y':=v.2.1) h.follow
    (fun i => B.freeze stay (.inr i))
    (fun i idle => B.quiet stay (.inr i) (fun h => h idle))
    (fun i k => sx (some (true,.inr i)) k)
    (fun i k => sy (some (true,.inr i)) k)
  have rep : B.Accepted o u v c d := by
    refine ⟨first,?_,?_⟩
    · rw [← aux,← aux']
      exact h.allowed
    rw [← aux]
    exact second
  rw [h.entry,rep.entry,pay,rate,aux,aux']

variable [Fintype A] [Fintype K]
variable {p : Cell J → Plane} {site : Plane}

/-- Physical access at a designated step. No block values, masks or
proposals other than the available detours are consulted. -/
theorem local_gate (h : B.Available o p site) :
    (B.ports A).Acts p site (B.physical o T t z) := by
  have visible (x u : B.Store A) (eq : ((B.ports A).layout p).rel site x u) :
      B.same o x u := fun i hi => eq i (h _ hi).symm
  have get (x y u v : B.Store A)
      (a : ((B.ports A).layout p).rel site x u)
      (b : ((B.ports A).layout p).rel site y v)
      (outside : (B.ports A).outside p site u v)
      (nz : B.physical o T t z y x ≠ 0) :
      B.physical o T t z y x = B.physical o T t z v u := by
    obtain ⟨c,d,w⟩ := path nz
    apply w.agrees (visible _ _ a) (visible _ _ b)
    intro i hi
    by_cases atSite : p i = site
    · exact (a i atSite.symm).symm.trans ((w.fixed i hi).trans (b i atSite.symm))
    exact outside i atSite
  constructor
  · intro y x n
    by_contra nz
    obtain ⟨c,d,w⟩ := path nz
    exact n (fun i off => (w.fixed i (fun hi => off (h _ hi))).symm)
  intro y x v u a b h₁ h₂
  by_cases first : B.physical o T t z y x = 0
  · by_cases second : B.physical o T t z v u = 0
    · exact first.trans second.symm
    exact (get u v x y (((B.ports A).layout p).symm b) (((B.ports A).layout p).symm a)
      (fun i hi => (h₁ i hi).symm) second).symm
  exact get x y u v b a (fun i hi => (h₂ i hi).symm) first

end Bank
end AtgCheck.Route
