import AtgCheck.IslandRamRouter

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Elide the dispatch word for a singleton. An empty local sum
rejects on every input. The labels carry multiplicity even when
their descriptors agree at all table positions. -/
namespace Dispatch

def choose (one : ℕ) : {n : ℕ} → (Fin n → Code) → Code
  | 0,_ => [.reject]
  | 1,c => c 0
  | _+2,c => block one (List.ofFn c)

def choices : {n : ℕ} → {P : Fin n → Type} → (Fin n → Code) →
    ((i : Fin n) → P i → Tape) → Sigma P → Tape
  | 0,_,_,_,p => Fin.elim0 p.1
  | 1,_,_,f,p => f p.1 p.2
  | _+2,_,c,f,p => encode c f p

variable {b one n base : ℕ} {m : Mem}
  {c : Fin n → Code} {P : Fin n → Type} {f : (i : Fin n) → P i → Tape}
  {a : (i : Fin n) → P i → ℤ}

theorem menu (h : n ≤ 2^b) (v : 1<n → one<base ∧ m one=1)
    (ready : ∀ i, Exact b (c i) (f i) (a i) (Below base m) (fun _ => Below base m)) :
    Exact b (choose one c) (choices c f) (fun p => a p.1 p.2)
      (Below base m) (fun _ => Below base m) := by
  match n with
  | 0 =>
    refine ⟨fun p => Fin.elim0 p.1,?_,fun _ p => Fin.elim0 p.1,?_⟩
    · intro p
      exact Fin.elim0 p.1
    intro s _ k t ok
    exact (ok (reject _)).elim
  | 1 =>
    let e : Sigma P ≃ P 0 :=
      ⟨fun p => cast (congrArg P (Subsingleton.elim p.1 0)) p.2,fun p => ⟨0,p⟩,
        by
          rintro ⟨i,p⟩
          obtain rfl := (Subsingleton.elim 0 i)
          rfl,
        fun _ => rfl⟩
    have u : ∀ i : Sigma P, f 0 (e i) = choices c f i ∧ a 0 (e i) = a i.1 i.2 := by
      rintro ⟨i,p⟩
      have z : i=0 := Subsingleton.elim ..
      subst i
      exact ⟨rfl,rfl⟩
    exact ((ready 0).pull e).change (fun p => (u p).1) (fun p => (u p).2)
      (fun _ _ hs => hs)
  | j+2 =>
    exact exact h (v (by omega)).1 (v (by omega)).2 ready

end Dispatch

structure Menu (b : ℕ) where
  count : ℕ
  graph : Fin count → Graph
  engine : ∀ i, Engine b (graph i)
  one : ℕ

namespace Menu
variable {b base : ℕ} {m : Mem} (x : Menu b)
abbrev Choice := Σ i, (x.graph i).Wire

def instructions :=
  Dispatch.choose x.one (fun i => (x.engine i).instructions)
def tape :=
  Dispatch.choices (fun i => (x.engine i).instructions)
    (fun i => (x.engine i).fixed)
def score (p : x.Choice) := (x.graph p.1).run p.2

def Ready (base : ℕ) (m : Mem) :=
  x.count ≤ 2^b ∧ (1<x.count → x.one<base ∧ m x.one=1) ∧
    ∀ i, (x.engine i).Ready base m

theorem exact (h : x.Ready base m) :
    Exact b x.instructions x.tape x.score (Below base m) (fun _ => Below base m) :=
  Dispatch.menu (P:=fun i => (x.graph i).Wire) h.1 h.2.1
    (a:=fun i => (x.graph i).run) (fun i => (h.2.2 i).exact)

def signed := ∑ i, (x.graph i).signed
def paths := ∑ i, (x.graph i).paths

lemma value : ∑ p, x.score p = x.signed := by
  rw [Fintype.sum_sigma]
  rfl

lemma population : ∑ p, |x.score p| = x.paths := by
  rw [Fintype.sum_sigma]
  rfl

end Menu
end AtgCheck.IslandRam
