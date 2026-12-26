import AtgCheck.ProbeExecution

/-! The budgeted recursion returns the same trajectory as the selector-parameterized control. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G B Y R S J L H : Type} {n N D K W q : ℕ}

namespace Ribbon
variable {r : ℕ} [NeZero D]

omit [NeZero D] in
lemma cast_control {F : Ribbon (G × I)} {x y : Fin n → G × I} {N L : ℕ}
    (h : N=L) (c : F.Control L) (a : Function.Injective x) (b : Function.Injective y)
    (e : ∀ i, (x i).1 = (y i).1) :
    (Eq.mpr (congrArg F.Control h) c) a b e =
      Eq.mpr (congrArg (F.Trip x y) h) (c a b e) := by
  cases h
  rfl

lemma result_eq (F : Masks.Advice D r) (G I : Type) [Fintype G] [Fintype I]
    (q t : ℕ) (size : Fintype.card I = Ribbon.span D t q) (ht : 0 < t)
    (f g : Fin n → G × I) (a : Function.Injective f) (b : Function.Injective g)
    (eq : ∀ i, (f i).1 = (g i).1) :
    (execute F G I q t size ht f g a b eq).result =
      (compile G I D q t size ht).route F.strategy a b eq := by
  induction q generalizing G I t with
  | zero => rfl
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
    let parent := (compile (G × Fin D) (J × Fin (quota D)) D q (4*t) (next D t q)
      (by positivity))
    let top := parent.fixed.wrap (initial G e) (swap G J D)
    have hm : moves (q+1) = moves q+2 := by unfold moves;omega
    have hi := ih _ _ (4*t) (next D t q) (by positivity) x y hx hy d
    have z := congrArg (fun h => Eq.mpr (congrArg (top.Trip f g) hm)
      (parent.fixed.nest (initial G e) (swap G J D) (show 0 < moves q by unfold moves;omega)
        h a b hx hy (fun _ => rfl) (fun _ => rfl))) hi
    have t_ := cast_control hm
      (parent.fixed.lift e (show 0 < moves q by unfold moves;omega) F.strategy
        (parent.route F.strategy)) a b eq
    exact z.trans t_.symm

end Ribbon

end AtgCheck.Probe
