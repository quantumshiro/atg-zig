import AtgCheck.ProbeNetwork

/-! Every requested equality and each installed link inside a core ball is actually tested. Bounded degree yields a uniform bound on the number of tests that see one index. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Network
variable {B : Network X I} {x y : X} {extra : X → X → Prop} {r : ℕ}

lemma Near.symm (h : B.Near x y) : B.Near y x :=
  h.imp (fun _ a => a.symm)

lemma Reach.reverse (h : B.Reach x r y) : B.Reach y r x := by
  have walk (n : ℕ) (a b : X) (f : B.Reach a n b) (z : X) (e : B.Near z a) :
      B.Reach z (n+1) b := by
    induction n generalizing b with
    | zero =>
      change b=a at f
      subst b
      exact (B.root z 0).more e
    | succ n ih =>
      rcases f with f|⟨w,g,t⟩
      · exact Or.inl (ih _ f)
      · exact (ih _ g).more t
  induction r generalizing y with
  | zero =>
    exact (show y=x from h).symm
  | succ n ih =>
    rcases h with f|⟨w,g,t⟩
    · exact Or.inl (ih f)
    · exact walk _ _ _ (ih g) y t.symm

variable [Fintype X]

def bounded (B : Network X I) (D : ℕ) :=
  ∀ x, (univ.filter (fun y => B.Near x y)).card ≤ D

def around (B : Network X I) (x : X) (r : ℕ) := univ.filter (B.Reach x r)

lemma cardinal {D : ℕ} (h : B.bounded D) (x : X) (r : ℕ) :
    (B.around x r).card ≤ (D+1)^r := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact (card_le_card (t:={x}) (fun _ h => mem_singleton.mpr (show _ = x from
      (mem_filter.mp h).2))).trans (card_singleton x).le
  | succ n ih =>
    let candidates (y : X) := insert y (univ.filter (B.Near y))
    have inc : B.around x (n+1) ⊆ (B.around x n).biUnion candidates := by
      intro y hy
      apply mem_biUnion.mpr
      rcases (mem_filter.mp hy).2 with f|⟨z,hz,t⟩
      · exact ⟨y,mem_filter.mpr ⟨mem_univ _,f⟩,mem_insert_self ..⟩
      · exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,mem_insert_of_mem
          (mem_filter.mpr ⟨mem_univ _,t⟩)⟩
    rw [pow_succ]
    refine (card_le_card inc).trans ((card_biUnion_le_card_mul _ _ (D+1) ?_).trans
      (Nat.mul_le_mul_right _ ih))
    exact fun y _ => (card_insert_le ..).trans (Nat.add_le_add_right (h y) _)

variable [Fintype I] {u v : B.Sites x r} {m : 0 ≤ M}

lemma wire {t : Kind} (e : B.Test extra u v t) :
    (B.scope x r extra M m).Wire u v (t.cost M) :=
  ⟨⟨(u,v,t),e⟩,Or.inl rfl,le_rfl⟩

lemma constant (e : B.catalyst u v) :
    (B.scope x r extra M m).Read u v (.inr (2*M)) :=
  ⟨.inr ⟨(u,v),e⟩,Or.inl rfl,rfl⟩

lemma read {i : I} (e : B.pair i = (u.val,v.val)) :
    (B.scope x r extra M m).Read u v (.inl i) := by
  have w : B.Reach x r (B.pair i).1 ∧ B.Reach x r (B.pair i).2 := by
    rw [e]
    exact ⟨u.property,v.property⟩
  refine ⟨.inl ⟨i,w⟩,Or.inl ?_,rfl⟩
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem overlap {D : ℕ} (h : B.bounded D) (i : I) :
    Survey.overlap (fun x => B.scope x r extra M m) i ≤ (D+1)^r := by
  refine (card_le_card ?_).trans (cardinal h (B.pair i).1 r)
  intro y hy
  obtain ⟨t,z⟩ := (mem_filter.mp hy).2
  rcases t with t|t
  · change Sum.inl (β:=ℝ) t.val = .inl i at z
    rw [← Sum.inl.inj z]
    exact mem_filter.mpr ⟨mem_univ _,t.property.1.reverse⟩
  · change Sum.inr (α:=I) (2*M) = .inl i at z
    cases z

end Network

end AtgCheck.Probe
