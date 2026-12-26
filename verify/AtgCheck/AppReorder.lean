import AtgCheck.AppMix

/-! Transport the first-pair calculation to arbitrary labels. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [LinearOrder I] {i j : I}

def key (i j k : I) : ℕ ×ₗ I := toLex (if k = i then 0 else if k = j then 1 else 2,k)

def orderPair (i j : I) := Equiv.ofInjective (key i j)
  (fun _ _ h => congrArg (fun k => (ofLex k).2) h)

lemma pair_front (h : i ≠ j) :
    Front (orderPair i j i) (orderPair i j j) := by
  constructor
  · change key i j i < key i j j
    simp [key,Prod.Lex.toLex_lt_toLex,h.symm]
  intro l a b
  obtain ⟨k,rfl⟩ := (orderPair i j).surjective l
  have x : k ≠ i := fun e => a (congrArg (orderPair i j) e)
  have y : k ≠ j := fun e => b (congrArg (orderPair i j) e)
  change key i j j < key i j k
  simp [key,Prod.Lex.toLex_lt_toLex,h.symm,x,y]

omit [LinearOrder I] in
lemma spans.equiv {v : Columns K I R} (hv : spans v) (e : J ≃ I) : spans (v ∘ e) :=
  spans.of_comp e.symm (by simpa [Function.comp_def] using hv)

lemma mix_reorder [LinearOrder J] (v : Columns K I R) (e : I ≃ J) (i j : I) (c : K) :
    mix (v ∘ e.symm) (e i) (e j) c = mix v i j c ∘ e.symm := by
  funext k
  obtain ⟨l,rfl⟩ := e.surjective k
  simp [mix,Function.update_apply]

variable [Fintype I] [Fintype R] [LinearOrder R]

theorem transvection (v : Columns K I R) (p : Price K E) (b : I → Pos E)
    (h : i ≠ j) (hb : b i = b j) (hv : spans v) (c : K) :
    Φ (mix v i j c) p b = Φ v p b := by
  let e := orderPair i j
  let := Fintype.ofEquiv I e
  have t : (b ∘ e.symm) (e i) = (b ∘ e.symm) (e j) := by simp [hb]
  have g := front_eq _ p _ (pair_front h) t (hv.equiv e.symm) c
  rw [mix_reorder,reindex _ _ _ _ hv,reindex _ _ _ _ (hv.transvect h c)] at g
  exact g

end AtgCheck.Scored
