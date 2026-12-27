import AtgCheck.ZigTensorEquality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The left argument is conjugated before multiplication. The
proof holds for any represented operation σ on the left scalar,
so a conjugation law can be supplied independently of the exact
specializations, where σ is the identity. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable [Ring R]

structure InnerLaw (allow : Stop → Prop) (rep : K → R → Prop) (api : Family.API K)
    (σ : R → R) : Prop where
  zero : rep api.zero 0
  add : ∀ {x y a b}, rep x a → rep y b → Family.Good allow rep (api.add x y) (a+b)
  mul : ∀ {x y a b}, rep x a → rep y b → Family.Good allow rep (api.mul x y) (a*b)
  conj : ∀ {x a}, rep x a → ∃ y, api.conj x = .ok y ∧ rep y (σ a)

variable {σ : R → R}

theorem InnerLaw.of_exact {api : Family.API K} (a : Family.ExactOps p allow rep api) :
    InnerLaw allow rep api id :=
  ⟨a.zero,a.add,a.mul,fun r => ⟨_,a.conj r,r⟩⟩

def dot (σ : R → R) (X Y : ℕ → R) (n : ℕ) :=
  ∑ i ∈ Finset.range n, σ (X i) * Y i

def dotEntry (f : Links K) (x y acc : K) :=
  ((f.ops.conj x >>= fun u => f.ops.mul u y) >>= f.ops.add acc)

theorem dot_entry {acc : K} (law : InnerLaw allow rep f.ops σ)
    (hx : rep x (X i)) (hy : rep y (Y i)) (ha : rep acc (dot σ X Y i)) :
    Family.Good allow rep (dotEntry f x y acc) (dot σ X Y (i+1)) := by
  obtain ⟨u,eq,ru⟩ := law.conj hx
  rw [dotEntry,eq,ok_bind,dot,Finset.sum_range_succ]
  exact (law.mul ru hy).bind fun _ rv => law.add ha rv

def innerVisit (p fuel : ℕ) (f : Links K) (t : K × K) : Action (State K Acc) K :=
  Control.push t.2 (Control.push t.1 (accumulate.exec p fuel f))

theorem innerVisit_run (p fuel : ℕ) (f : Links K) (h : Heap K) (d e : Tensor) (x y acc : K) :
    innerVisit p fuel f (x,y) ((acc,d,e,()),h) =
      Run.expect ((acc,d,e,()),h) (dotEntry f x y acc)
        (fun a => Run.pure ((a,d,e,()),h)) := by
  simp only [innerVisit,Control.push,accumulate,Code.exec,Term.eval,Slot.get,Slot.put,
    ok_bind,Binary.eval,Unary.eval,Family.Arithmetic.call,dotEntry]
  cases f.ops.conj x with
  | error => rfl
  | ok v =>
    cases hv : f.ops.mul v y with
    | error => simp only [ok_bind,hv]; rfl
    | ok u =>
      simp only [ok_bind,hv]
      cases f.ops.add acc u <;> rfl

def Accumulated (h : Heap K) (d e : Tensor) (rep : K → R → Prop)
    (σ : R → R) (X Y : ℕ → R) (i : ℕ) (z : State K Acc) : Prop :=
  ∃ acc, z = ((acc,d,e,()),h) ∧ rep acc (dot σ X Y i)

def pairTrack (K : Type) (d e : Tensor) (n : ℕ) : Track K (K × K) :=
  (Track.values d.data).pair (Track.values e.data) (some n)

theorem inner_loop (p fuel : ℕ) (law : InnerLaw allow rep f.ops σ)
    (hd : d.Model p rep h ds X) (he : e.Model p rep h ds Y) :
    Progress false (Accumulated h d e rep σ X Y ds.prod) (fun z err => z.2 = h ∧ allow err)
      (Track.loop (.ok (pairTrack K d e ds.prod)) (innerVisit p fuel f)
        ((f.ops.zero,d,e,()),h)) := by
  refine Track.loop_invariant rfl ⟨f.ops.zero,rfl,by simpa [dot] using law.zero⟩ ?_
  rintro i hi _ ⟨acc,rfl,ha⟩
  obtain ⟨x,hx,rx⟩ := hd.flat hi
  obtain ⟨y,hy,ry⟩ := he.flat hi
  refine ⟨(x,y),Track.pair_fetch hx hy _,?_⟩
  rw [innerVisit_run]
  have good := dot_entry law rx ry ha
  cases eq : dotEntry f x y acc with
  | ok v => exact .next ⟨_,rfl,good.success eq⟩
  | error err => exact Progress.halt ⟨rfl,good.failure eq⟩

end Ten
end AtgCheck.Zig.Dense
