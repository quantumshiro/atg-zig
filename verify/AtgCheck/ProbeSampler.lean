import AtgCheck.ProbeFrame

/-! A directed sampler on distinct inputs and outputs. A set of at least 2 L a unused tiles contains a simple chain of length L, with at least a possible first tiles. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

abbrev Chain (X : Type) (l : ℕ) := Fin l ↪ X
variable {l a : ℕ} {A U : Finset X} {edge : X → X → Prop}

def Linked (edge : X → X → Prop) (w : Chain X l) :=
  ∀ i j : Fin l, i.val + 1 = j.val → edge (w i) (w j)

def Covers (edge : X → X → Prop) (A : Finset X) (a : ℕ) :=
  ∀ s ⊆ A, a ≤ s.card → ∀ t ⊆ A, a ≤ t.card → ∃ x ∈ s, ∃ y ∈ t, edge x y

def Start (edge : X → X → Prop) (A : Finset X) (l : ℕ) (x : X) :=
  ∃ w : Chain X (l+1), w 0 = x ∧ Linked edge w ∧ ∀ i, w i ∈ A

lemma Start.prepend {x y : X} (next : Start edge A l y) (link : edge x y)
    (hx : x ∈ U) (fresh : x ∉ A) (incl : A ⊆ U) : Start edge U (l+1) x := by
  obtain ⟨w,rfl,linked,inA⟩ := next
  let f : Fin (l+1+1) → X := Fin.cons x (fun i => w i)
  have inj : Function.Injective f := by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [f,Fin.cons_zero,Fin.cons_succ]
    · exact fun _ => trivial
    · exact fun eq => (fresh (eq.symm ▸ inA _)).elim
    · exact fun eq => (fresh (eq ▸ inA _)).elim
    · exact fun eq => congrArg Fin.succ (w.injective eq)
  refine ⟨⟨f,inj⟩,rfl,?_,?_⟩
  · intro i j
    change i.val+1=j.val → edge (f i) (f j)
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [f,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
    · omega
    · rename_i j
      intro hj
      have : j=0 := Fin.ext (by rw [Fin.val_zero];omega)
      exact this.symm ▸ link
    · omega
    · exact fun h => linked _ _ (by omega)
  · intro i
    change f i ∈ U
    induction i using Fin.cases
    · exact hx
    · exact incl (inA _)

lemma Covers.many (mix : Covers edge A a) (incl : U ⊆ A)
    (size : 2*a*(l+1) ≤ U.card) :
    ∃ s ⊆ U, a ≤ s.card ∧ ∀ x ∈ s, Start edge U l x := by
  induction l generalizing U with
  | zero =>
    refine ⟨U,subset_rfl,by omega,fun x hx => ?_⟩
    let w : Chain X 1 := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim ..⟩
    exact ⟨w,rfl,fun i j e => by omega,fun _ => hx⟩
  | succ l ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨B,sub,count⟩ := exists_subset_card_eq (show 2*a ≤ U.card by omega)
    obtain ⟨t,ht,ct,start⟩ := ih (U:=U \ B) (sdiff_subset.trans incl)
      (by rw [card_sdiff_of_subset sub]; omega)
    let s := B.filter (Start edge U (l+1))
    refine ⟨s,(filter_subset ..).trans sub,?_,fun x h => (mem_filter.mp h).2⟩
    by_contra! small
    have bad : a ≤ (B \ s).card := by
      rw [card_sdiff_of_subset (show s ⊆ B from filter_subset ..)]
      omega
    obtain ⟨x,hx,y,hy,e⟩ := mix _ ((sdiff_subset.trans sub).trans incl)
      bad t ((ht.trans sdiff_subset).trans incl) ct
    obtain ⟨xB,notin⟩ := mem_sdiff.mp hx
    exact notin (mem_filter.mpr ⟨xB,(start _ hy).prepend e (sub xB)
      (fun h => (mem_sdiff.mp h).2 xB) sdiff_subset⟩)

theorem Covers.chain (mix : Covers edge A a) (pos : 0 < a) (incl : U ⊆ A)
    (long : 0 < l) (size : 2*a*l ≤ U.card) :
    ∃ w : Chain X l, Linked edge w ∧ ∀ i, w i ∈ U := by
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨s,_,c,b⟩ := mix.many incl size
    obtain ⟨x,h⟩ := card_pos.mp (pos.trans_le c)
    obtain ⟨w,_,link,a⟩ := b x h
    exact ⟨w,link,a⟩

end AtgCheck.Probe
