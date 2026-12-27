import AtgCheck.ZigTensorFinite
import AtgCheck.ZigMatrixSwap

/-! Coordinate-wise construction, clone, read and update theorems. -/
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

structure Encoded (rep : K → R → Prop) (h : Heap K) (v : Span) (F : Table ds R) : Prop where
  live : h.valid .element v = true
  count : v.len = ds.prod
  cell : ∀ u : Coord ds, Cell rep h v (index u) (F u)

theorem encoded_data (hd : Represents p rep h d F) : Encoded rep h d.data F :=
  ⟨hd.valid.live,hd.valid.len,cell hd⟩

theorem tensor_from_slice (fuel : ℕ) (f : Links K) (owner : ℕ) (hd : Shape p ds)
    (hv : h.Words v ds) (hw : Encoded rep h w F) :
    Computes p h owner Family.Never rep F
      (fromSlice.run p fuel (withInit p fuel f) (owner,v,w,()) h) := by
  apply (fromSlice_valid fuel f owner hd hv hw.live hw.count).map
  intro g out ready cop
  suffices Represents p rep g out F from this.entries
  apply represents ready.valid
  intro u
  exact (hw.cell u).move (cop.2 _ ((index u).isLt.trans_eq hw.count.symm))

theorem tensor_init (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (owner : ℕ) (hd : Shape p ds) (hv : h.Words v ds) :
    Computes p h owner Family.Never rep (0 : Table ds R)
      (init.run p fuel (layout p fuel f) (owner,v,()) h) := by
  rw [init_valid fuel f owner hd hv]
  apply (launched owner hd hv f.ops.zero).map
  intro g out ready cells
  apply Tensor.Entries.congr (init_value g out _ cells law.zero)
  intro i hi
  rw [coeff_eq _ (hi.trans_eq ready.valid.len)]
  rfl

theorem tensor_get (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F)
    (u : Coord ds) (hv : h.Words v (digits u)) :
    ∃ x, get.run p fuel (layout p fuel f) (d,v,()) h = (h,.ok x) ∧ rep x (F u) := by
  obtain ⟨x,hx,rx⟩ := cell hd u
  refine ⟨x,?_,rx⟩
  rw [Ten.read fuel f hd.valid hv (in_bounds u)]
  exact congrArg (Prod.mk h) hx

theorem tensor_set (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F)
    (u : Coord ds) (hv : h.Words v (digits u)) {a : R} (hx : rep x a) :
    ∃ g, set.run p fuel (layout p fuel f) (d,v,x,()) h = (g,.ok ()) ∧
      Heap.Edit h g d.data ∧ Represents p rep g d (Function.update F u a) := by
  rw [write fuel f hd.valid hv (in_bounds u)]
  refine ⟨_,rfl,Heap.Edit.put h (hd.valid.bound (in_bounds u)) x,
    represents (hd.valid.put _ _ _) ?_⟩
  intro z
  by_cases he : z = u
  · subst z
    rw [Function.update_self]
    exact Cell.at_put hd.valid.live (hd.valid.bound (in_bounds u)) hx
  rw [Function.update_of_ne he]
  exact (cell hd z).away (fun eq => he (index_injective (Fin.ext eq))) x

theorem tensor_clone (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F) (owner : ℕ) :
    Computes p h owner Family.Never rep F
      (clone.run p fuel (withCopy p fuel f) (d,owner,()) h) :=
  clone_model fuel f owner hd

end Ten
end AtgCheck.Zig.Dense
