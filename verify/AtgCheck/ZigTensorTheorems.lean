import AtgCheck.ZigTensorArithmetic

/-! Interface of the storage and arithmetic tensor methods, stated
on the finite coordinate products of the OpenAI layouts. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable [Ring R]
open Coord
variable {F G : Table ds R}

structure Exact (p fuel : ℕ) (f : Links K) (allow : Stop → Prop) (rep : K → R → Prop) : Prop where
  zero : ∀ {h v ds} owner, Shape p ds → Heap.Words h v ds →
    Computes p h owner Family.Never rep (0 : Table ds R)
      (init.run p fuel (layout p fuel f) (owner,v,()) h)
  load : ∀ {h v w ds} {F : Table ds R} owner, Shape p ds → Heap.Words h v ds → Encoded rep h w F →
    Computes p h owner Family.Never rep F
      (fromSlice.run p fuel (withInit p fuel f) (owner,v,w,()) h)
  read : ∀ {h d ds v} {F : Table ds R}, Represents p rep h d F → ∀ u : Coord ds, h.Words v (digits u) →
    ∃ x, get.run p fuel (layout p fuel f) (d,v,()) h = (h,.ok x) ∧ rep x (F u)
  write : ∀ {h d ds v} {F : Table ds R}, Represents p rep h d F →
    ∀ u : Coord ds, h.Words v (digits u) → ∀ {x a}, rep x a →
    ∃ g, set.run p fuel (layout p fuel f) (d,v,x,()) h = (g,.ok ()) ∧
      Heap.Edit h g d.data ∧ Represents p rep g d (Function.update F u a)
  copy : ∀ {h d ds} {F : Table ds R}, Represents p rep h d F → ∀ owner,
    Computes p h owner Family.Never rep F
      (clone.run p fuel (withCopy p fuel f) (d,owner,()) h)
  equal : ∀ {h d e ds} {F G : Table ds R}, Represents p rep h d F → Represents p rep h e G →
    ∃ b : Bool, eql.run p fuel (links p fuel f) (d,e,()) h = (h,.ok b) ∧ (b = true ↔ F = G)
  size : ∀ {h d ds} {F : Table ds R}, Represents p rep h d F →
    supportSize.run p fuel f (d,()) h = (h,.ok (support F))
  dot : ∀ {h d e ds} {F G : Table ds R}, Represents p rep h d F → Represents p rep h e G →
    let y := inner.run p fuel (links p fuel f) (d,e,()) h
    y.1 = h ∧ Family.Good allow rep y.2 (∑ x, F x * G x)
  times : ∀ {h d ds} {F : Table ds R}, Represents p rep h d F → ∀ owner {x a}, rep x a →
    Computes p h owner allow rep (fun u => F u * a)
      (scale.run p fuel (links p fuel f) (d,owner,x,()) h)
  plus : ∀ {h d e ds} {F G : Table ds R}, Represents p rep h d F → Represents p rep h e G →
    ∀ owner, Computes p h owner allow rep (F+G)
      (add.run p fuel (withCombine p fuel f) (d,owner,e,()) h)
  minus : ∀ {h d e ds} {F G : Table ds R}, Represents p rep h d F → Represents p rep h e G →
    ∀ owner, Computes p h owner allow rep (F-G)
      (sub.run p fuel (withCombine p fuel f) (d,owner,e,()) h)

theorem exact_tensors (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) : Exact p fuel f allow rep where
  zero := tensor_init fuel law
  load := tensor_from_slice fuel f
  read := tensor_get fuel f
  write := fun {_ _ _ _ _} hd u hv {_ _} hx => tensor_set fuel f hd u hv hx
  copy := tensor_clone fuel f
  equal := tensor_eql fuel law
  size := tensor_support fuel law
  dot := tensor_inner fuel (InnerLaw.of_exact law)
  times := fun {_ _ _ _} hd owner {_ _} hx => tensor_scale fuel law errors hd owner hx
  plus := tensor_add fuel law errors
  minus := tensor_sub fuel law errors

end Ten
end AtgCheck.Zig.Dense
