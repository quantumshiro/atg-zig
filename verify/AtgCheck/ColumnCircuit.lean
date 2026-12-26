import AtgCheck.ColumnBanks

/-! Recursion with a single specified device. Every wire is either
the output of its unique subcall or an unmodified endpoint. -/
noncomputable section
namespace AtgCheck.Column
open scoped Classical
open Finset

variable {R : Type} [LinearOrder R] {n r s : ℕ}

variable {x y z : Fin n → R}

lemma Sorts.unique (p : Sorts x y) (q : Sorts x z) : y = z := by
  obtain ⟨⟨e,ey⟩,m⟩ := p
  obtain ⟨⟨f,fz⟩,l⟩ := q
  have t : Pass (fun _ => 0) y z := by
    refine ⟨⟨f.trans e.symm,fun _ => rfl,?_⟩,fun _ _ le _ => l le⟩
    intro i
    rw [ey,fz,Equiv.trans_apply,e.apply_symm_apply]
  funext i
  obtain ⟨a,ha,v⟩ := t.left i
  obtain ⟨b,hb,u⟩ := t.right i
  exact le_antisymm ((m hb).trans u) (v.trans (m ha))

lemma Sorts.exists_out (x : Fin n → R) : ∃ y, Sorts x y := by
  obtain ⟨e,h⟩ := can_sort _ x
  exact ⟨_,⟨e,fun _ => rfl⟩,h⟩

variable {b h : ℕ} {w : Work}
abbrev Device (R : Type) (b : ℕ) := (Fin (2^b) → R) → Fin (2^b) → R

inductive Circuit (d : Device R b) :
    {n : ℕ} → Work → (Fin n → R) → (Fin n → R) → Prop where
  | basic (x : Fin (2^b) → R) : Circuit d leaf x (d x)
  | four {r s : ℕ} {cost : Work} {u v w x y : Fin (r*s) → R}
      (hr : 0 < r) (even : r/2+r/2=r)
      (first : ∀ c : Fin s, Circuit d cost (u ∘ (full hr c).loc) (v ∘ (full hr c).loc))
      (second : ∀ c : Fin s, Circuit d cost (v ∘ (stripes c).loc) (w ∘ (stripes c).loc))
      (third : ∀ c : Fin s, Circuit d cost (w ∘ (full hr c).loc) (x ∘ (full hr c).loc))
      (last : ∀ c : Fin (s-1), Circuit d cost (x ∘ (shifted hr even c).loc)
        (y ∘ (shifted hr even c).loc))
      (skip : ∀ i, ¬ active s (half r i) → y i = x i) :
      Circuit d (node r s cost) u y

theorem stage {r s : ℕ} (hr : 0 < r) (div : s ∣ r) (large : 2*(s*s) ≤ r)
    (u : Fin (r*s) → R) :
    ∃ v w x y, Pass (col r) u v ∧ Pass (stripe s) v w ∧ Pass (col r) w x ∧
      Pass (half r) x y ∧ (∀ i, ¬ active s (half r i) → y i = x i) ∧ Sorts u y := by
  obtain ⟨v,p⟩ := pass (col r) u
  obtain ⟨w,q⟩ := pass (stripe s) v
  obtain ⟨x,t⟩ := pass (col r) w
  obtain ⟨z,e⟩ := pass (half r) x
  have f := e.skip (active s) fun i j le eq out =>
    t.sorted i j le (endpoints hr i j eq out)
  refine ⟨v,w,x,_,p,q,t,f,fun i out => if_neg out,?_,sorted hr div large p q t f⟩
  obtain ⟨e₁,_,h₁⟩ := p.perm
  obtain ⟨e₂,_,h₂⟩ := q.perm
  obtain ⟨e₃,_,h₃⟩ := t.perm
  obtain ⟨e₄,_,h₄⟩ := f.perm
  exact ⟨((e₄.trans e₃).trans e₂).trans e₁,
    fun i => (h₄ i).trans ((h₃ _).trans ((h₂ _).trans (h₁ _)))⟩

theorem Plan.realize (p : Plan b h w) (d : Device R b) (device : ∀ x, Sorts x (d x)) :
    ∀ {n : ℕ}, n = 2^h → ∀ x y : Fin n → R, Sorts x y → Circuit d w x y := by
  induction p with
  | base =>
    intro n hn x y hxy
    subst n
    rw [hxy.unique (device x)]
    exact .basic x
  | @lift h a cost _ ha large _ ih =>
    intro n hn u z hz
    rw [pow_add] at hn
    subst n
    have hr : 0 < (2:ℕ)^h := by positivity
    have even : (2:ℕ)^h/2 + 2^h/2 = 2^h := by
      obtain ⟨k,hk⟩ := pow_dvd_pow 2 (show 1≤h by omega)
      rw [hk,pow_one]
      omega
    obtain ⟨div,bound⟩ := Plan.dimensions large
    obtain ⟨v,w,x,y,p,q,t,f,skip,answer⟩ := stage hr div bound u
    rw [hz.unique answer]
    exact .four hr even (fun c => ih rfl _ _ (p.read (full hr c)))
      (fun c => ih rfl _ _ (q.read (stripes c))) (fun c => ih rfl _ _ (t.read (full hr c)))
      (fun c => ih rfl _ _ (f.read (shifted hr even c))) skip

end AtgCheck.Column
