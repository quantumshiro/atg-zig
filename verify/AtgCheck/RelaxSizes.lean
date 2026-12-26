import AtgCheck.LaneSlope

/-! An asynchronous relaxation. Every legal update decreases the size of
one group by a factor of at least two. The order of the arcs is arbitrary. -/
noncomputable section
namespace AtgCheck.Repack
open Finset
open scoped BigOperators Classical
variable {V : Type}
namespace Network
variable {N : Network V} {r : ℕ} {a : V → ℝ} {x : ℝ} {b c : V → ℕ}

structure State (N : Network V) (r : ℕ) (x : ℝ) (a : V → ℝ) (b : V → ℕ) : Prop where
  cap : ∀ v, b v ≤ r
  price : ∀ v, a v ≤ 2^(b v)*x
  why : ∀ v, b v=0 ∨ 2^(b v-1)*x < a v ∨ ∃ w, N.near v w ∧ b v+N.l ≤ b w

def Start (r : ℕ) (x : ℝ) (a : V → ℝ) (b : V → ℕ) :=
  ∀ v, b v ≤ r ∧ a v ≤ 2^(b v)*x ∧ (b v=0 ∨ 2^(b v-1)*x < a v)

lemma initial (p : ∀ v, a v ≤ 2^r*x) : ∃ b, Start r x a b := by
  have e (v) : ∃ i : ℕ, a v ≤ 2^i*x := ⟨r,p v⟩
  refine ⟨fun v => Nat.find (e v),fun v => ⟨Nat.find_min' (e v) (p v),Nat.find_spec (e v),?_⟩⟩
  by_cases u : Nat.find (e v)=0
  · exact Or.inl u
  · exact Or.inr (lt_of_not_ge (Nat.find_min (e v) (show Nat.find (e v)-1 < _ by omega)))

lemma start_state (p : Start r x a b) : N.State r x a b :=
  ⟨fun v => (p v).1,fun v => (p v).2.1,fun v => (p v).2.2.imp_right Or.inl⟩

def Step (N : Network V) (b c : V → ℕ) :=
  ∃ v w, N.near v w ∧ b v+N.l < b w ∧ c = Function.update b v (b w-N.l)

lemma move (e : N.Step b c) : (∀ v, b v ≤ c v) ∧ ∃ v, b v < c v := by
  obtain ⟨v,w,_,h,rfl⟩ := e
  constructor
  · intro i
    by_cases hi : i=v
    · subst i;rw [Function.update_self];omega
    · simp [Function.update_of_ne hi]
  · exact ⟨v,by rw [Function.update_self];omega⟩

lemma preserve (hx : 0 ≤ x) (s : N.State r x a b) (e : N.Step b c) : N.State r x a c := by
  have inc := (move e).1
  refine ⟨?_,fun i => (s.price i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (inc i)) hx),?_⟩
  · obtain ⟨v,w,_,_,rfl⟩ := e
    intro i
    by_cases hi : i=v
    · subst i;rw [Function.update_self];exact (Nat.sub_le ..).trans (s.cap w)
    rw [Function.update_of_ne hi]
    exact s.cap i
  · obtain ⟨v,w,n,h,hc⟩ := e
    intro i
    by_cases hi : i=v
    · subst i
      refine Or.inr (Or.inr ⟨w,n,le_trans ?_ (inc w)⟩)
      rw [hc,Function.update_self]
      omega
    have ci : c i=b i := by rw [hc,Function.update_of_ne hi]
    rw [ci]
    rcases s.why i with u|u|⟨j,hj,le⟩
    · exact Or.inl u
    · exact Or.inr (Or.inl u)
    · exact Or.inr (Or.inr ⟨j,hj,le.trans (inc j)⟩)

lemma stable (s : N.State r x a b) (h : ¬ ∃ c, N.Step b c) :
    N.Feasible r x a b ∧ N.Tight x a b := by
  have sl (v w) (e : N.near v w) : b w ≤ b v + N.l :=
    le_of_not_gt fun u => h ⟨_,v,w,e,u,rfl⟩
  refine ⟨⟨s.cap,s.price,sl⟩,fun v => ?_⟩
  rcases s.why v with u|u|⟨j,hj,le⟩
  · exact Or.inl u
  · exact Or.inr (Or.inl u)
  · exact Or.inr (Or.inr ⟨j,hj,le_antisymm (sl v j hj) le⟩)

end Network
end AtgCheck.Repack
