import AtgCheck.ZigTensorSplitHeap

/-! Execution of one reverse-index iteration of Tensor.product.
The two source buffers and the temporary product dimensions are
read from the same heap used by the surrounding pointer loop. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
open Split
variable {u t z : List Site} {digit : Site} {ptr : Address}

def splitState (h : Heap K) (s : Stack K Factor) (u t : List Site) : State K DigitsEnv :=
  ((u.length,(right t).prod,(left t).prod,col t,row t,input u,s),h)

def digitTest : Term DigitsEnv .boolean := .binary (.cmp .ne) d₀ (.nat 0)

theorem digit_test (p : ℕ) (h : Heap K) (f : Links K) (s : Stack K Factor)
    (u t : List Site) :
    digitTest.eval p h f (splitState h s u t).1 = .ok (decide (u.length ≠ 0)) := by
  simp only [digitTest,Term.eval,Slot.get,splitState,ok_bind,check_zero,Binary.eval]
  rfl

theorem product_digit (fuel : ℕ) (f : Links K) (out : Tensor) (owner : ℕ)
    (ptr : Address) (i : ℕ) (hv : h.Words v (dims z))
    (hd : h.Words d.dims (left z)) (he : h.Words e.dims (right z))
    (b : Bounded p z) (eq : z = u ++ digit::t) :
    let stack := (ptr,i,out,v,d,owner,e,())
    productDigit.exec p fuel f (splitState h stack (u ++ [digit]) t) =
      Run.pure (splitState h stack u (digit::t)) := by
  have x := read_left hd eq
  have y := read_right he eq
  have r := read_digit hv eq
  have limit : Bounded p (digit::t) := (eq ▸ b : Bounded p (u ++ digit::t)).suffix
  simp only [productDigit,splitState,List.length_append,List.length_singleton,Code.exec,
    Term.eval,Slot.get,Slot.put,b.one,Run.expect_ok,decrease,ok_bind,Unary.eval,
    Binary.eval,x,y,r,extract,divide,first,second,limit.x_product,limit.y_product,
    limit.x_add,limit.y_add,limit.x_width,limit.y_width,Control.push]
  rfl

end Ten
end AtgCheck.Zig.Dense
