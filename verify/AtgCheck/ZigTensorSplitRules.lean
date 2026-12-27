import AtgCheck.ZigTensorSplit

/-! Suffix bounds and quotient laws for a reverse walk through a
list of paired digits. Both intermediate products fit whenever
the corresponding complete side fits. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Split
variable {xs ys ds es cs : List ℕ}
variable {u t z : List Site} {a : Site}

theorem input_snoc (u : List Site) (a : Site) :
    input (u ++ [a]) = input u * a.radix + a.digit := by
  simpa only [input,dims,digits,List.map_append,List.map_singleton] using
    (valid u).append_pos a.radix a.digit

theorem input_div (u : List Site) (a : Site) :
    input (u ++ [a]) / a.radix = input u := by
  rw [input_snoc,Nat.mul_comm,Nat.mul_add_div a.radix_pos,
    Nat.div_eq_of_lt a.bound,Nat.add_zero]

theorem input_mod (u : List Site) (a : Site) :
    input (u ++ [a]) % a.radix = a.digit := by
  rw [input_snoc,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt a.bound]

theorem row_step (a : Site) (t : List Site) : row t + (left t).prod * a.x = row (a::t) := by
  rw [Nat.add_comm,Nat.mul_comm]
  rfl

theorem col_step (a : Site) (t : List Site) : col t + (right t).prod * a.y = col (a::t) := by
  rw [Nat.add_comm,Nat.mul_comm]
  rfl

theorem sx_step (a : Site) (t : List Site) : (left t).prod * a.width = (left (a::t)).prod := by
  rw [Nat.mul_comm]
  rfl

theorem sy_step (a : Site) (t : List Site) : (right t).prod * a.height = (right (a::t)).prod := by
  rw [Nat.mul_comm]
  rfl

structure Bounded (p : ℕ) (z : List Site) : Prop where
  x : Fits p (left z).prod
  y : Fits p (right z).prod

theorem Bounded.suffix (b : Bounded p (u ++ t)) : Bounded p t := by
  have le := Nat.le_mul_of_pos_left (left t).prod (valid_left u).positive
  have lr := Nat.le_mul_of_pos_left (right t).prod (valid_right u).positive
  have l := b.x
  have r := b.y
  simp only [left,right,List.map_append,List.prod_append] at l r
  exact ⟨lt_of_le_of_lt le l,lt_of_le_of_lt lr r⟩

theorem Bounded.of_size (h : Fits p (dims z).prod) : Bounded p z := by
  rw [total] at h
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (valid_right z).positive) h,
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (valid_left z).positive) h⟩

theorem Bounded.row_fit (b : Bounded p z) : Fits p (row z) :=
  (valid_left z).bound.trans b.x

theorem Bounded.col_fit (b : Bounded p z) : Fits p (col z) :=
  (valid_right z).bound.trans b.y

theorem Bounded.dx (b : Bounded p (a::t)) : Fits p ((left t).prod*a.x) := by
  have h := b.row_fit
  rw [← row_step] at h
  exact lt_of_le_of_lt (Nat.le_add_left _ _) h

theorem Bounded.dy (b : Bounded p (a::t)) : Fits p ((right t).prod*a.y) := by
  have h := b.col_fit
  rw [← col_step] at h
  exact lt_of_le_of_lt (Nat.le_add_left _ _) h

theorem Bounded.x_width (b : Bounded p (a::t)) :
    Bin.mul.eval p .ptr (left t).prod a.width = .ok (left (a::t)).prod := by
  rw [Bin.eval,sx_step]
  exact if_pos b.x

theorem Bounded.y_width (b : Bounded p (a::t)) :
    Bin.mul.eval p .ptr (right t).prod a.height = .ok (right (a::t)).prod := by
  rw [Bin.eval,sy_step]
  exact if_pos b.y

theorem Bounded.x_add (b : Bounded p (a::t)) :
    Bin.add.eval p .ptr (row t) ((left t).prod*a.x) = .ok (row (a::t)) := by
  rw [Bin.eval,row_step]
  exact if_pos b.row_fit

theorem Bounded.y_add (b : Bounded p (a::t)) :
    Bin.add.eval p .ptr (col t) ((right t).prod*a.y) = .ok (col (a::t)) := by
  rw [Bin.eval,col_step]
  exact if_pos b.col_fit

end Split
end AtgCheck.Zig.Dense
