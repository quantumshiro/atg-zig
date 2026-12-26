import AtgCheck.ZigSearch

/-! Every successful unranking step fills exactly one slot and
keeps the residual index in range. The invariant permits arbitrary
initial contents of the caller's buffer. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}
variable {fuel a : ℕ} {bs : Buffer ℕ}

abbrev unrankBody : Cmd .void SubsetIter := cursor.lower r5 r0

theorem unrank_step (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (hb : bs.length = a + (k+1)) (f : Imports) (base : ℕ)
    (budget : n ≤ fuel) (fits : Fits p ((n-l).choose (k+1)))
    (hi : i < (n-l).choose (k+1)) :
    ∃ x j, Selected n l k i x j ∧
      unrankBody.exec p fuel (Choose.link p fuel f) (a,l,i,n,base,bs,()) =
        Run.pure (a,x+1,j,n,base,bs.set a (some x),()) := by
  obtain ⟨x,j,h,e⟩ := seek hp hw hn hb fuel f base l i fuel (by omega) fits hi
  refine ⟨x,j,h,?_⟩
  have hx := h.2.1
  have ha : a < bs.length := by omega
  change Run.bind (Run.repeatWhile (fun _ => .ok true)
    (searchIter.exec p fuel (Choose.link p fuel f))
    (searchInc.exec p fuel (Choose.link p fuel f)) fuel (a,l,i,n,base,bs,()))
      ((Cmd.put (Γ := SubsetIter) r5 x0 x1 searchInc).exec p fuel (Choose.link p fuel f)) = _
  rw [e,Run.bind_next,Cmd.exec]
  simp [Expr.eval,Ref.read,Ref.set,write,ha,search_advance hp hn hx]

theorem unrank_loop (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (f : Imports) (base : ℕ) (budget : n ≤ fuel)
    (k a l i : ℕ) (bs : Buffer ℕ) (hb : bs.length = a+k)
    (fits : Fits p ((n-l).choose k)) (hi : i < (n-l).choose k) :
    ∃ xs y j, Good n l xs ∧ xs.length = k ∧ rank n l xs = i ∧
      Run.each (unrankBody.exec p fuel (Choose.link p fuel f)) (List.range' a k)
        (l,i,n,base,bs,()) = Run.pure (y,j,n,base,bs.take a ++ xs.map some,()) := by
  induction k generalizing a l i bs with
  | zero =>
    have eq : i = 0 := by simp at hi; exact hi
    refine ⟨[],l,i,trivial,rfl,eq.symm,?_⟩
    simp [Run.each,List.take_of_length_le (show bs.length ≤ a by omega)]
  | succ k ih =>
    obtain ⟨x,j,⟨hl,hx,hj,he⟩,ex⟩ := unrank_step hp hw hn hb f base budget fits hi
    have b : Fits p ((n-(x+1)).choose k) := by
      have e := room hl hx k
      exact ((Nat.le_add_left _ _).trans e).trans_lt fits
    obtain ⟨xs,y,t,g,len,idx,exs⟩ := ih (a+1) (x+1) j (bs.set a (some x))
      (by rw [List.length_set]; omega) b hj
    refine ⟨x::xs,y,t,⟨hl,hx,g⟩,by simp [len],by rw [rank,len,idx,he],?_⟩
    have ha : a < (bs.set a (some x)).length := by rw [List.length_set]; omega
    rw [List.take_succ_eq_append_getElem ha,List.getElem_set_self,
      List.take_set_of_le (le_refl _),List.append_assoc,List.singleton_append] at exs
    rw [List.range'_succ,Run.each,Run.enter,ex]
    exact exs

end Combinations
end AtgCheck.Zig
