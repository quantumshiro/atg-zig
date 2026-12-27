import AtgCheck.ZigTensorProductLoop
import AtgCheck.ZigTensorProductFormula

/-! Exact element calculation after the digit loop and discharge
of all mutable locals before the next output slot. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
open Split
variable {u t z : List Site} {digit : Site} {ptr : Address}
variable [Ring R]

def productStack (out : Tensor) (v : Span) (d e : Tensor) (owner i : ℕ) : Stack K Factor :=
  (Address.mk out.data i,i,out,v,d,owner,e,())

theorem product_store (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (v : Span)
    (hd : d.Model p rep h (left z) X) (he : e.Model p rep h (right z) Y)
    (inv : Built p h owner (paired (left z) (right z)) out rep
      (multiplied (left z) (right z) X Y) (input z) g) :
    let stack := productStack (K := K) out v d e owner (input z)
    let state := splitState g stack [] z
    Stable true state.1
      (Built p h owner (paired (left z) (right z)) out rep
        (multiplied (left z) (right z) X Y) (input z+1))
      (Stopped p h owner (paired (left z) (right z)) out allow)
      (productStore.exec p fuel f state) := by
  obtain ⟨x,hx,rx⟩ := (hd.transfer inv.1.keeps).entry (valid_left z)
  obtain ⟨y,hy,ry⟩ := (he.transfer inv.1.keeps).entry (valid_right z)
  have hi : input z < (paired (left z) (right z)).prod := by
    rw [pair_dims]
    exact (valid z).bound
  dsimp only
  unfold productStore
  apply inv.write (Γ := DigitsEnv) hi errors fuel
  · rfl
  rw [multiplied_input]
  change Family.Good allow rep
    (do f.ops.mul (← g.load d.data (row z)) (← g.load e.data (col z))) _
  change g.load d.data (row z) = _ at hx
  change g.load e.data (col z) = _ at hy
  rw [hx,ok_bind,hy,ok_bind]
  exact law.mul rx ry

theorem product_visit (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X) (he : e.Model p rep h es Y)
    (hv : h.Words v (paired ds es)) (same : ds.length = es.length)
    (hf : ds.length ≤ fuel) (hi : i < (paired ds es).prod)
    (inv : Built p h owner (paired ds es) out rep (multiplied ds es X Y) i g) :
    Stable true (productStack (K := K) out v d e owner i)
      (Built p h owner (paired ds es) out rep (multiplied ds es X Y) (i+1))
      (Stopped p h owner (paired ds es) out allow)
      (productEntry.exec p fuel f (productStack (K := K) out v d e owner i,g)) := by
  obtain ⟨z,rfl,rfl,rfl⟩ := paired_sites same hi
  rw [pair_dims] at hv
  have keep := inv.1.keeps
  have bound : Bounded p z := ⟨hd.valid.shape.size,he.valid.shape.size⟩
  have enough : z.length ≤ fuel := by simpa only [left,List.length_map] using hf
  rw [productStack,product_entry fuel f out owner _ (hv.advance keep)
    (hd.valid.dims.advance keep) (he.valid.dims.advance keep) bound enough]
  have done := product_store fuel law errors v hd he inv
  exact Stable.drop (Stable.drop (Stable.drop (Stable.drop (Stable.drop (Stable.drop done)))))

end Ten
end AtgCheck.Zig.Dense
