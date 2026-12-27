import AtgCheck.ZigDenseReverse
import AtgCheck.ZigTensorMapKernel

/-! Reading the just-visited site and evaluating the checked
divisions, remainders, and products used by the digit loops. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Split
variable {xs ys ds es cs : List ℕ}
variable {u t z : List Site} {a : Site}

theorem read_site (f : Site → ℕ) (hv : h.Words v (z.map f)) (eq : z = u ++ a::t) :
    h.loadWord v u.length = .ok (f a) := by
  subst z
  have hi : u.length < (List.map f (u ++ a::t)).length := by simp
  rw [hv.loadWord hi,List.getElem_map,List.getElem_append_right le_rfl]
  simp only [Nat.sub_self,List.getElem_cons_zero]

theorem read_digit (hv : h.Words v (dims z)) (eq : z = u ++ a::t) :
    h.loadWord v u.length = .ok a.radix := read_site _ hv eq

theorem read_left (hv : h.Words v (left z)) (eq : z = u ++ a::t) :
    h.loadWord v u.length = .ok a.width := read_site _ hv eq

theorem read_right (hv : h.Words v (right z)) (eq : z = u ++ a::t) :
    h.loadWord v u.length = .ok a.height := read_site _ hv eq

theorem decrease (p n : ℕ) : Bin.sub.eval p .ptr (n+1) 1 = .ok n := by
  rw [Bin.eval,if_pos (by omega : 1 ≤ n+1),Nat.add_sub_cancel]

theorem divide (p : ℕ) (u : List Site) (a : Site) :
    Bin.div.eval p .ptr (input (u ++ [a])) a.radix = .ok (input u) := by
  rw [Bin.eval,if_neg a.radix_pos.ne',input_div]

theorem extract (p : ℕ) (u : List Site) (a : Site) :
    Bin.mod.eval p .ptr (input (u ++ [a])) a.radix = .ok a.digit := by
  rw [Bin.eval,if_neg a.radix_pos.ne',input_mod]

theorem first (p : ℕ) (a : Site) :
    Bin.div.eval p .ptr a.digit a.height = .ok a.x := by
  rw [Bin.eval,if_neg a.positive.ne',a.div]

theorem second (p : ℕ) (a : Site) :
    Bin.mod.eval p .ptr a.digit a.height = .ok a.y := by
  rw [Bin.eval,if_neg a.positive.ne',a.mod]

theorem Bounded.x_product (b : Bounded p (a::t)) :
    Bin.mul.eval p .ptr (left t).prod a.x = .ok ((left t).prod*a.x) := if_pos b.dx

theorem Bounded.y_product (b : Bounded p (a::t)) :
    Bin.mul.eval p .ptr (right t).prod a.y = .ok ((right t).prod*a.y) := if_pos b.dy

theorem Bounded.one (b : Bounded p t) : check p .ptr 1 = .ok 1 :=
  if_pos (show Fits p 1 from lt_of_le_of_lt (valid_left t).positive b.x)

end Split
end AtgCheck.Zig.Dense
