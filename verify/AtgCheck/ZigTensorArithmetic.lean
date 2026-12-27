import AtgCheck.ZigTensorStorage
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact pointwise operations and reduction on finite coordinates.
Support is the number of nonzero entries, including the empty tuple
when the format is scalar. -/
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
open scoped Classical

noncomputable def support (F : Table ds R) : ℕ :=
  (Finset.univ.filter (fun x => F x ≠ 0)).card

theorem support_count (F : Table ds R) : count (coeff F) ds.prod = support F := by
  have h := Coord.sum (fun i => if coeff F i ≠ 0 then (1:ℕ) else 0) ds
  simpa only [count,support,coeff_index,Finset.sum_boole,Nat.cast_id] using h

theorem dot_sum (σ : R → R) (F G : Table ds R) :
    dot σ (coeff F) (coeff G) ds.prod = ∑ x, σ (F x) * G x := by
  rw [dot,Coord.sum]
  simp only [coeff_index]

theorem tensor_eql (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (hd : Represents p rep h d F) (he : Represents p rep h e G) :
    ∃ b : Bool, eql.run p fuel (links p fuel f) (d,e,()) h = (h,.ok b) ∧
      (b = true ↔ F = G) := by
  obtain ⟨b,hb,eq⟩ := eql_correct p fuel f h d e ds ds allow rep (coeff F) (coeff G) law hd he
  exact ⟨b,hb,by simpa only [Same,true_and,ext] using eq⟩

theorem tensor_support (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (hd : Represents p rep h d F) :
    supportSize.run p fuel f (d,()) h = (h,.ok (support F)) := by
  rw [← support_count]
  exact (supportSize_correct p fuel f h d ds allow rep (coeff F) law hd).1

theorem tensor_inner {σ : R → R} (fuel : ℕ) (law : InnerLaw allow rep f.ops σ)
    (hd : Represents p rep h d F) (he : Represents p rep h e G) :
    let y := inner.run p fuel (links p fuel f) (d,e,()) h
    y.1 = h ∧ Family.Good allow rep y.2 (∑ x, σ (F x) * G x) := by
  have ans := inner_correct p fuel f h d e ds ds allow rep σ (coeff F) (coeff G) law hd he
  simp only [if_neg (not_not.mpr (Eq.refl ds)),dot_sum] at ans
  exact ans

theorem tensor_scale (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Represents p rep h d F) (owner : ℕ) {a : R} (hx : rep x a) :
    Computes p h owner allow rep (fun u => F u * a)
      (scale.run p fuel (links p fuel f) (d,owner,x,()) h) := by
  apply lift (scale_correct p fuel f h d ds owner x a allow rep (coeff F) law errors hd hx)
  intro u
  simp only [scaled,coeff_index]

theorem tensor_add (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops) (errors : CheckedErrors allow)
    (hd : Represents p rep h d F) (he : Represents p rep h e G) (owner : ℕ) :
    Computes p h owner allow rep (F+G)
      (add.run p fuel (withCombine p fuel f) (d,owner,e,()) h) := by
  have ans := add_correct p fuel f h d e ds ds owner allow rep (coeff F) (coeff G) law errors hd he
  rw [CheckedPair,if_neg (not_not.mpr (Eq.refl ds))] at ans
  apply lift ans
  intro u
  simp only [Pi.add_apply,coeff_index]

theorem tensor_sub (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops) (errors : CheckedErrors allow)
    (hd : Represents p rep h d F) (he : Represents p rep h e G) (owner : ℕ) :
    Computes p h owner allow rep (F-G)
      (sub.run p fuel (withCombine p fuel f) (d,owner,e,()) h) := by
  have ans := sub_correct p fuel f h d e ds ds owner allow rep (coeff F) (coeff G) law errors hd he
  rw [CheckedPair,if_neg (not_not.mpr (Eq.refl ds))] at ans
  apply lift ans
  intro u
  simp only [Pi.sub_apply,coeff_index]

end Ten
end AtgCheck.Zig.Dense
