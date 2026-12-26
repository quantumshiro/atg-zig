import AtgCheck.CompactAdvice
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-! Split overloaded outputs into consecutive chunks of incident
edges. This also bounds degrees in the multigraph, counting repeated
neighbors with their multiplicity. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}

variable {A : Type} [Fintype A] {k : ℕ}

def fiber (f : A → Fin m) (j : Fin m) := Fintype.card {x // f x = j}

def Label (f : A → Fin m) (k : ℕ) := Σ j, Fin (fiber f j / k + 1)

instance (f : A → Fin m) (k : ℕ) : Fintype (Label f k) := by unfold Label; infer_instance

lemma label_count (f : A → Fin m) (room : Fintype.card A ≤ M*k) (hk : 0 < k) :
    Fintype.card (Label f k) ≤ m+M := by
  have mass : (∑ j, fiber f j) = Fintype.card A := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
    rfl
  have le : (∑ j, fiber f j / k) ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [sum_mul]
    exact (sum_le_sum (fun j _ => Nat.div_mul_le_self (fiber f j) k)).trans (mass.le.trans room)
  unfold Label
  simp only [Fintype.card_sigma,Fintype.card_fin,sum_add_distrib,sum_const,card_univ,
    smul_eq_mul,mul_one]
  omega

def pos (f : A → Fin m) (x : A) : Fin (fiber f (f x)) :=
  Fintype.equivFin {y // f y = f x} ⟨x,rfl⟩

lemma pos_inj (f : A → Fin m) (x y : A) (e : f x = f y) (h : (pos f x).val = (pos f y).val) :
    x=y := by
  have map (u : A) (j : Fin m) (q : f u = j) :
      (pos f u).val = (Fintype.equivFin {v // f v = j} ⟨u,q⟩).val := by
    subst j
    rfl
  rw [map x _ e,map y _ rfl] at h
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext h))

def chunk (f : A → Fin m) (k : ℕ) (x : A) : Label f k :=
  ⟨f x,⟨(pos f x).val/k, Nat.lt_succ_of_le (Nat.div_le_div_right (pos f x).isLt.le)⟩⟩

theorem refine_outputs (f : A → Fin m) (hm : 0<m) (hk : 0<k) (room : Fintype.card A ≤ M*k) :
    ∃ (g : A → Fin (m+M)) (proj : Fin (m+M) → Fin m) (port : A → Fin k),
      (∀ x, proj (g x) = f x) ∧ Function.Injective (fun x => (g x,port x)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    ((label_count f room hk).trans (Fintype.card_fin (m+M)).ge)
  have : Nonempty (Label f k) := ⟨⟨⟨0,hm⟩,⟨0,Nat.succ_pos _⟩⟩⟩
  refine ⟨fun x => e (chunk f k x),fun j => (Function.invFun e j).1,
    fun x => ⟨(pos f x).val%k,Nat.mod_lt _ hk⟩,?_,?_⟩
  · exact fun x => congrArg Sigma.fst (Function.leftInverse_invFun e.injective (chunk f k x))
  intro x y h
  have eq := e.injective (congrArg Prod.fst h)
  have hi : (pos f x).val/k = (pos f y).val/k :=
    congrArg (fun z : Label f k => z.2.val) eq
  have lo : (pos f x).val%k = (pos f y).val%k :=
    congrArg (fun z => z.2.val) h
  apply pos_inj f _ _ (congrArg Sigma.fst eq)
  exact (Nat.mod_add_div _ k).symm.trans
    ((congrArg₂ (·+·) lo (congrArg (k*·) hi)).trans (Nat.mod_add_div _ k))

def endpoints (f : Table n m d) (z : Fin n × Fin d) := f z.1 z.2

def Capped (f : Table n m d) (k : ℕ) :=
  ∀ j, (univ.filter (fun x => endpoints f x = j)).card ≤ k

theorem split (f : Table n m d) (hm : 0<m) (hd : 0<d) (hc : 0<c) (hn : n ≤ c*M) :
    ∃ g : Table n (m+M) d, Capped g (c*d) ∧ ∀ s, (nb f s).card ≤ (nb g s).card := by
  have room : Fintype.card (Fin n × Fin d) ≤ M*(c*d) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← mul_assoc,mul_comm M c]
    exact Nat.mul_le_mul_right _ hn
  obtain ⟨g,p,v,h,inj⟩ := refine_outputs (endpoints f) hm (by positivity) room
  let t : Table n (m+M) d := fun x i => g (x,i)
  refine ⟨t,?_,?_⟩
  · intro j
    rw [← Fintype.card_fin (c*d),← card_univ]
    apply card_le_card_of_injOn v (fun _ _ => mem_univ _)
    intro x hx y hy eq
    apply inj
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
  intro s
  apply le_trans _ (card_image_le (s:=nb t s) (f:=p))
  apply card_le_card
  intro j hj
  obtain ⟨x,hx,r⟩ := mem_biUnion.mp hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp r
  exact mem_image.mpr ⟨g (x,i),mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_univ i)⟩,h (x,i)⟩

end AtgCheck.Compact
