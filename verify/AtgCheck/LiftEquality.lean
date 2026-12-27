import AtgCheck.SourceRelay

/-! A repeated equality leaf uses the literal four entries emitted by
the Zig builder. The two consecutive slices may meet or overlap. -/
namespace AtgCheck.Lift
open Tasks Finset

abbrev Child := Table × List Slice

def equality (l : ℕ) : Leaf :=
  ⟨2, 2^l, ⟨[0,0], rfl⟩, true, ⟨[some false, none, none, some false], rfl⟩⟩

def tie (l a b : ℕ) : Child :=
  (bottom (2 * 2^l) (equality l), [Truth.arg a (2^l), Truth.arg b (2^l)])

theorem entry (l i : ℕ) (xs : Bits) :
    Leaf.entry (equality l) xs i =
      if xs.getD i false = xs.getD (2^l + i) false then 1 else 0 := by
  have args : Leaf.input (equality l) xs i = [xs.getD i false,xs.getD (2^l + i) false] := by
    change ([0,1] : List ℕ).map (fun j =>
      xs.getD (j*2^l + (i ^^^ ([0,0]:List ℕ).getD j 0)) false) = _
    simp
  unfold Leaf.entry
  rw [args]
  cases xs.getD i false <;> cases xs.getD (2^l + i) false <;> rfl

lemma at_arg (a n i : ℕ) (h : i < n) (xs : Bits) :
    (route xs 0 (Truth.arg a n)).getD i false = xs.getD (a+i) false := by
  simp [route,Truth.arg,List.getD,h]

lemma compare (l a b : ℕ) (xs : Bits) :
    factor xs 0 (tie l a b) =
      if ∀ i : Lanes l, xs.getD (a+i.val) false = xs.getD (b+i.val) false then 1 else 0 := by
  let left := route xs 0 (Truth.arg a (2^l))
  let right := route xs 0 (Truth.arg b (2^l))
  have h : left.length = 2^l := by simp [left,route,Truth.arg]
  have e (i : Lanes l) : Leaf.entry (equality l) (left ++ right) i.val =
      if xs.getD (a+i.val) false = xs.getD (b+i.val) false then 1 else 0 := by
    rw [entry,List.getD_append _ _ _ _ (h.symm ▸ i.isLt),at_arg _ _ _ i.isLt]
    have q : (left ++ right).getD (2^l+i.val) false = right.getD i.val false := by
      simp [List.getD,List.getElem?_append_right (show left.length ≤ 2^l+i.val by omega),h]
    rw [q,at_arg _ _ _ i.isLt]
  have f : (tie l a b).2.flatMap (route xs 0) = left ++ right := by
    simp [tie,left,right]
  rw [factor,f]
  change ((List.range (2^l)).map (Leaf.entry (equality l) (left ++ right))).prod = _
  rw [←List.prod_toFinset _ List.nodup_range,List.toFinset_range,←Fin.prod_univ_eq_prod_range]
  simp only [e,Fintype.prod_ite_zero,prod_const_one]

theorem joined (n : ℕ) (children : List Child) (xs : Bits) :
    (gate n 0 0 children).eval xs = (children.map (factor xs 0)).prod := by
  simp only [gate,total,pow_zero,sum_range_one]
  exact Truth.low (unit_prod _ (fun p => p.1.valid _) children)

theorem product {n : ℕ} (j : ℕ) (c : Fin n → Child) (xs : Bits) :
    (gate j 0 0 (List.ofFn c)).eval xs = ∏ i, factor xs 0 (c i) := by
  rw [joined,List.map_ofFn,List.prod_ofFn]
  rfl

end AtgCheck.Lift
