import AtgCheck.IslandRamStep

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! An exact fragment consumes a prefix code of guess words. A legal
prefix fixes the coefficient and the protected output state. Every
nonzero computation has such a prefix, before any assumptions on the
continuation. -/

abbrev Inv := State → Prop

structure Exact (b : ℕ) {P : Type} (c : Code) (f : P → Tape) (a : P → ℤ)
    (pre : Inv) (post : P → Inv) : Prop where
  fits : ∀ p, ∀ x ∈ f p, x < 2^b
  unique : ∀ {p q t u}, f p ++ t = f q ++ u → p=q ∧ t=u
  enter : ∀ {s}, pre s → ∀ p, ∃ y, post p y ∧ ∀ k t,
    run b s (c++k) (f p ++ t) = a p * run b y k t
  complete : ∀ {s}, pre s → ∀ {k t}, run b s (c++k) t ≠ 0 → ∃ p u, t = f p ++ u

namespace Exact
variable {b : ℕ} {P Q : Type} {c d : Code} {f : P → Tape} {a : P → ℤ}
  {pre : Inv} {post : P → Inv}

theorem zeros_fit (b n : ℕ) : ∀ x ∈ zeros n, x < 2^b := by
  intro x h
  obtain rfl := (List.eq_of_mem_replicate h)
  exact Nat.two_pow_pos _

theorem det (l : List Act) (u : Inv) (v : Inv) (w : ℤ)
    (h : ∀ s, u s → v (state b s l) ∧ weight b s l = w) :
    Exact b (linear l) (fun _ : Unit => zeros l.length) (fun _ => w) u (fun _ => v) := by
  refine ⟨fun _ => zeros_fit _ _,fun e => ⟨Subsingleton.elim ..,List.append_cancel_left e⟩,?_,?_⟩
  · intro s hs _
    obtain ⟨s₁,s₂⟩ := h s hs
    exact ⟨_,s₁,fun _ _ => by rw [execute,s₂]⟩
  intro s _ k t ok
  exact ⟨(),consume ok⟩

theorem empty (u : Inv) : Exact b [] (fun _ : Unit => []) (fun _ => 1) u (fun _ => u) :=
  det [] _ _ _ (fun _ h => ⟨h,rfl⟩)

theorem change (z : Exact b c f a pre post) {f' : P → Tape} {a' : P → ℤ} {post' : P → Inv}
    (e : ∀ p, f p = f' p) (v : ∀ p, a p = a' p) (h : ∀ p s, post p s → post' p s) :
    Exact b c f' a' pre post' := by
  obtain rfl := funext e
  obtain rfl := funext v
  refine ⟨z.fits,z.unique,?_,z.complete⟩
  intro s p i
  obtain ⟨y,hy,hc⟩ := z.enter p i
  exact ⟨y,h i _ hy,hc⟩

theorem pull (z : Exact b c f a pre post) (e : Q ≃ P) :
    Exact b c (fun i => f (e i)) (fun i => a (e i)) pre (fun i => post (e i)) := by
  refine ⟨fun i => z.fits (e i),fun h =>
    ⟨e.injective (z.unique h).1,(z.unique h).2⟩,fun h i => z.enter h _,?_⟩
  intro s hs k t h
  obtain ⟨p,u,hu⟩ := z.complete hs h
  exact ⟨e.symm p,u,by simpa using hu⟩

theorem seq (z : Exact b c f a pre post)
    {g : Q → Tape} {w : P → Q → ℤ} {v : P → Q → Inv}
    (z' : ∀ p, Exact b d g (w p) (post p) (v p)) :
    Exact b (c ++ d) (fun i : P × Q => f i.1 ++ g i.2)
      (fun i => a i.1 * w i.1 i.2) pre (fun i => v i.1 i.2) := by
  constructor
  · rintro ⟨p,q⟩ x h
    exact (List.mem_append.mp h).elim (z.fits p x) ((z' p).fits q x)
  · rintro ⟨p,q⟩ ⟨i,j⟩ t u h
    simp only [List.append_assoc] at h
    obtain ⟨rfl,h'⟩ := z.unique h
    obtain ⟨rfl,rfl⟩ := (z' p).unique h'
    exact ⟨rfl,rfl⟩
  · rintro s hs ⟨p,q⟩
    obtain ⟨r,hr,e⟩ := z.enter hs p
    obtain ⟨y,hy,e'⟩ := (z' p).enter hr q
    refine ⟨y,hy,fun k t => ?_⟩
    rw [List.append_assoc,List.append_assoc,e,e',mul_assoc]
  · intro s hs k t h
    rw [List.append_assoc] at h
    obtain ⟨p,u,rfl⟩ := z.complete hs h
    obtain ⟨r,hr,e⟩ := z.enter hs p
    rw [e] at h
    obtain ⟨q,y,rfl⟩ := (z' p).complete hr (right_ne_zero_of_mul h)
    exact ⟨(p,q),y,(List.append_assoc ..).symm⟩

theorem suffix (z : Exact b c f a pre post) (l : List Act) {w : P → ℤ} {v : P → Inv}
    (h : ∀ p s, post p s → v p (state b s l) ∧ weight b s l = w p) :
    Exact b (c ++ linear l) (fun p => f p ++ zeros l.length)
      (fun p => a p * w p) pre v := by
  let e : P ≃ P × Unit := ⟨fun i => (i,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩
  exact (z.seq (g:=fun _ : Unit => zeros l.length)
    (w:=fun p _ => w p) (v:=fun p _ => v p)
    (fun p => det l _ _ _ (h p))).pull e
end Exact
end AtgCheck.IslandRam
