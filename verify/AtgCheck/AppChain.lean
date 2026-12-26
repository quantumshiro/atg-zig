import AtgCheck.AppFork
import AtgCheck.AppEndpoint

/-! A chain of n+1 segment copies. The change of variables stores the
n consecutive differences and the starting word. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

open Copy
variable [AddCommGroup C] [Finite C]

def splice (n : ℕ) : ((C × (Fin n → C)) × C) ≃ C × (Fin (n+1) → C) where
  toFun u := (u.1.1, Fin.snoc u.1.2 (u.2 - (u.1.1 + ∑ i, u.1.2 i)))
  invFun w := ((w.1, Fin.init w.2), w.2 (Fin.last _) + (w.1 + ∑ i, Fin.init w.2 i))
  left_inv u := by simp
  right_inv w := by simp

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Ket E C) (v : E)

def heightAt (j : ℕ) := (j+1) • v

def layers (n : ℕ) : Ket E (Fin n → C) where
  X := Fin n → P.X
  lay := Layout.pi fun i => (P.move (heightAt v i.val)).lay
  word c i := P.word (c i)
  inj := fun _ _ h => funext fun i => P.inj (congrFun h i)

omit [InnerProductSpace ℝ E] [AddCommGroup C] [Finite C] in
lemma sees_layers {n : ℕ} (s : E) (u w : Fin n → C) :
    (layers P v n).sees s u w ↔
      ∀ i : Fin n, ∀ t, t + heightAt v i.val = s → P.sees t (u i) (w i) := Iff.rfl

omit [Finite C] in
lemma layers_price (p : Price K E) (hp : p.d = dist) (n : ℕ) :
    p ((layers P v n).obj K) = n * p (P.obj K) := by
  let R (i : Fin n) := P.move (heightAt v i.val)
  have e : (layers P v n).indicator K = tpi (fun i => (R i).indicator K) := by
    funext z
    have elem : z ∈ Set.range (layers P v n).word ↔ ∀ i, z i ∈ Set.range (R i).word := by
      constructor
      · rintro ⟨c,rfl⟩ i
        exact ⟨c i,rfl⟩
      intro h
      choose c hc using h
      exact ⟨c,funext hc⟩
    simp only [Ket.indicator,elem,tpi,prod_boole,mem_univ,forall_const]
    rfl
  have prod : (layers P v n).obj K = ∏ i, (R i).obj K := by
    unfold Ket.obj
    rw [e]
    exact tensorObj_pi (fun i => (R i).lay) (fun i => (R i).indicator K)
  rw [prod,p.prod _ _ (fun i _ => (R i).nonzero)]
  simp [R,P.move_price p hp]

def chain (n : ℕ) : Ket E (C × (Fin n → C)) where
  X := (P.X × P.X) × (layers P v n).X
  lay := (P.lay.prod (P.move (heightAt v n)).lay).prod (layers P v n).lay
  word z := ((P.word z.1,P.word (z.1 + ∑ i, z.2 i)), (layers P v n).word z.2)
  inj := fun _ _ h => Prod.ext (P.inj (congrArg (fun z => z.1.1) h))
    ((layers P v n).inj (congrArg Prod.snd h))

omit [InnerProductSpace ℝ E] [Finite C] in
lemma sees_chain {n : ℕ} (s : E) (u w : C × (Fin n → C)) :
    (chain P v n).sees s u w ↔
      (P.sees s u.1 w.1 ∧ (∀ t, t + heightAt v n = s →
        P.sees t (u.1 + ∑ i, u.2 i) (w.1 + ∑ i, w.2 i))) ∧
      (layers P v n).sees s u.2 w.2 := Iff.rfl

def Subtracts : Prop :=
  ∀ s a b c d, P.sees s a b → P.sees s c d → P.sees s (a-c) (b-d)

omit [InnerProductSpace ℝ E] in
lemma chain_step (sub : Subtracts P) (n : ℕ) :
    (((chain P v n).pair ((P.segment v).move (heightAt v n))).obj K).Res
      ((chain P v (n+1)).obj K) := by
  apply Ket.res _ _ (splice n)
  rintro s ⟨⟨c,u⟩,x⟩ ⟨⟨d,w⟩,y⟩ h
  rw [Ket.sees_pair,sees_chain,Ket.sees_move] at h
  rcases h with ⟨⟨⟨first,last⟩,middle⟩,new⟩
  rw [sees_chain,sees_layers]
  refine ⟨⟨first,?_⟩,?_⟩
  · intro t e
    have atEnd : t+v+heightAt v n = s := by
      rw [← e,heightAt,heightAt,succ_nsmul v (n+1),add_assoc,add_comm v]
    have z := (P.sees_segment v _ x y).mp (new _ atEnd)
    simp only [splice,Equiv.coe_fn_mk,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,
      ← add_assoc,add_sub_cancel]
    exact z.2 t rfl
  intro i
  induction i using Fin.lastCases with
  | last =>
    intro t e
    simp only [splice,Equiv.coe_fn_mk,Fin.snoc_last]
    exact sub _ _ _ _ _ ((P.sees_segment ..).mp (new t e)).1 (last t e)
  | cast i =>
    simp only [splice,Equiv.coe_fn_mk,Fin.snoc_castSucc]
    exact (sees_layers P v s _ _).mp middle i

lemma chain_bound (p : Price K E) (hp : p.d = dist) (sub : Subtracts P) (n : ℕ) :
    p ((chain P v n).obj K) ≤ (n+1) * p ((P.segment v).obj K) := by
  induction n with
  | zero =>
    have base : ((P.segment v).obj K).Res ((chain P v 0).obj K) := by
      let e : C ≃ C × (Fin 0 → C) := (Equiv.prodUnique ..).symm
      apply Ket.res _ _ e
      intro s c d h
      rw [sees_chain,sees_layers]
      simpa [e,heightAt] using (P.sees_segment ..).mp h
    simpa using p.res base
  | succ n ih =>
    have h := p.res (chain_step P v sub n (K := K))
    rw [Ket.pair_price,Ket.move_price _ p hp] at h
    push_cast
    linarith only [h,ih]

end AtgCheck.Abelian
