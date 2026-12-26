import AtgCheck.ProbeLinear

/-! The actual recursive construction with its scan count and mask budget. The record and position maps sent into each subcall are the colored endpoint maps from Ribbon.lift. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G B Y R S J L H : Type} {n N D K W q : ℕ}

namespace Ribbon
variable {t r : ℕ} [NeZero D] [Fintype G] [Fintype I]

structure Execution (F : Masks.Advice D r) (C : Compiled G I D t q)
    (f g : Fin n → G × I) where
  result : C.fixed.Trip f g (moves q)
  work : ℕ
  bill : Masks.Trace F q (Fintype.card (G × I)) work

def execute (F : Masks.Advice D r) (G I : Type) [Fintype G] [Fintype I]
    (q t : ℕ) (size : Fintype.card I = Ribbon.span D t q) (ht : 0 < t)
    (f g : Fin n → G × I) (a : Function.Injective f) (b : Function.Injective g)
    (eq : ∀ i, (f i).1 = (g i).1) :
    Execution F (compile G I D q t size ht) f g := by
  induction q generalizing G I t with
  | zero =>
    exact ⟨(compile G I D 0 t size ht).route F.strategy a b eq,_,.central _⟩
  | succ q ih =>
    let J := Level D t q
    let e := Fintype.equivOfCardEq (size.trans (pieces D t q).symm)
    let u := partition G e ∘ f
    let v := partition G e ∘ g
    let p := F.pick (Prod.snd ∘ u) (Prod.snd ∘ v)
    have k : 0 < quota D := by have := NeZero.pos D;unfold quota;positivity
    have hf : Function.Injective u := (partition G e).injective.comp a
    have hg : Function.Injective v := (partition G e).injective.comp b
    have h := Colors.paid (volume D) k (Colors.load hf) (Colors.load hg) p
    let x := (swap G J D).symm ∘ Colors.place _ _ h.1
    let y := (swap G J D).symm ∘ Colors.place _ _ h.2
    have hx : Function.Injective x := (swap G J D).symm.injective.comp Colors.distinct
    have hy : Function.Injective y := (swap G J D).symm.injective.comp Colors.distinct
    have d : ∀ i, (x i).1 = (y i).1 := fun i => Prod.ext (eq i) rfl
    let inner := ih _ _ (4*t) (next D t q) (by positivity) x y hx hy d
    let keep := (compile (G × Fin D) (J × Fin (quota D)) D q (4*t) (next D t q)
      (by positivity)).fixed
    refine ⟨?_,Masks.paintCost F u v + inner.work,?_⟩
    · rw [show moves (q+1) = moves q+2 by unfold moves;omega]
      exact keep.nest (initial G e) (swap G J D) (show 0 < moves q by unfold moves;omega)
        inner.result a b hx hy (fun _ => rfl) (fun _ => rfl)
    · have count : Fintype.card (G × I) = Fintype.card (G × J) * space D := by
        rw [Fintype.card_prod,Fintype.card_prod,size,← pieces,Fintype.card_prod]
        simp only [J,Level,Fintype.card_fin,mul_assoc]
      rw [count]
      apply Masks.Trace.outer hf hg
      rw [← count,← next_bus size]
      exact inner.bill

end Ribbon

end AtgCheck.Probe
