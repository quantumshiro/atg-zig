import AtgCheck.ZigTensorProductDigit
import AtgCheck.ZigDenseDrop

/-! Each traversal starts from the linear address of the current
output slot. It ends at the pair of offsets determined by its
sitewise coordinate split. No fuel beyond the arity is needed. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
open Split
variable {u t z : List Site} {digit : Site} {ptr : Address}

def splitTest (p : ℕ) (f : Links K) (state : State K DigitsEnv) : Result Bool :=
  digitTest.eval p state.2 f state.1

theorem digits_loop (fuel : ℕ) (f : Links K) (out : Tensor) (owner : ℕ)
    (ptr : Address) (i : ℕ) (hv : h.Words v (dims z))
    (hd : h.Words d.dims (left z)) (he : h.Words e.dims (right z))
    (b : Bounded p z) (hf : z.length ≤ fuel) :
    let stack := (ptr,i,out,v,d,owner,e,())
    Run.repeatWhile (splitTest p f) (productDigit.exec p fuel f) Run.pure fuel
      (splitState h stack z []) = Run.pure (splitState h stack [] z) := by
  apply reverse_loop _ _ (splitState h _) _ _ hf
  · exact digit_test p h f _
  exact fun _ _ _ eq => product_digit fuel f out owner ptr i hv hd he b eq

theorem product_entry (fuel : ℕ) (f : Links K) (out : Tensor) (owner : ℕ)
    (ptr : Address) (hv : h.Words v (dims z)) (hd : h.Words d.dims (left z))
    (he : h.Words e.dims (right z)) (b : Bounded p z) (hf : z.length ≤ fuel) :
    let stack := (ptr,input z,out,v,d,owner,e,())
    productEntry.exec p fuel f (stack,h) =
      Control.drop (Control.drop (Control.drop (Control.drop (Control.drop (Control.drop
        (productStore.exec p fuel f (splitState h stack [] z))))))) := by
  have len : v.len = z.length := hv.len.trans (List.length_map ..)
  have run := digits_loop fuel f out owner ptr (input z) hv hd he b hf
  dsimp only
  simp only [productEntry,Code.exec,Term.eval,Slot.get,check_zero,b.one,Run.expect_ok,
    ok_bind,Unary.eval,len,Control.push_drop]
  unfold splitTest at run
  simp only [digitTest,Term.eval,Slot.get,check_zero,ok_bind] at run
  change Control.drop (Control.drop (Control.drop (Control.drop (Control.drop (Control.drop
    (Run.bind (Run.repeatWhile (fun s : State K DigitsEnv =>
      (Binary.cmp .ne).eval p s.2 f s.1.1 0) (productDigit.exec p fuel f) Run.pure fuel
      (splitState h (ptr,input z,out,v,d,owner,e,()) z [])) (productStore.exec p fuel f))))))) = _
  rw [run,Run.bind_next]

end Ten
end AtgCheck.Zig.Dense
