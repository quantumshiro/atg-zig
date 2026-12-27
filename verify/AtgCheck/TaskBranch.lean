import AtgCheck.TaskProgram

/-! A guard has exactly one continuing bound-bit assignment.
The two branches have separate sums, as in the Zig compiler. -/
namespace AtgCheck.Tasks.Truth

def control (side e x : Bool) := e && (x == side)

def guard (side : Bool) : Program 3 :=
  direct 3 (by decide) fun i =>
    if i.testBit 0 == control side (i.testBit 2) (i.testBit 1) then some false else none

lemma guard_eval (side e x z : Bool) :
    (guard side).table.eval [e,x,z] = if z = control side e x then 1 else 0 := by
  cases side <;> cases e <;> cases x <;> cases z <;> decide

def branch {n : ℕ} (side : Bool) (p : Program (n+1)) : Program (n+2) :=
  pair (n+2) 1 le_rfl (guard side) p [arg 0 2,bound] [bound,arg 2 n]

lemma route_two (e x : Bool) (xs : Bits) (b : ℕ) :
    route (e::x::xs) b (arg 0 2) = [e,x] := rfl

lemma route_bound (xs : Bits) (b : ℕ) : route xs b bound = [b.testBit 0] := rfl

lemma branch_eval {n : ℕ} (side e x : Bool) (p : Program (n+1)) (xs : Bits)
    (h : xs.length = n) :
    (branch side p).table.eval (e::x::xs) = p.table.eval (control side e x::xs) := by
  simp only [branch,pair,gate,total,pow_one,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,factor,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,route_tail _ _ _ _ h,route_two,
    route_bound,List.cons_append,List.nil_append,guard_eval]
  cases hc : control side e x <;>
    simp [show (0:ℕ).testBit 0 = false by decide,show (1:ℕ).testBit 0 = true by decide] <;>
    exact low (p.table.valid _)

def combineBranches {n : ℕ} (a b : Program (n+1)) : Program (n+2) :=
  product (branch false a) (branch true b)

def matchesRow {n : ℕ} (p : Program (n+1)) (f : ℕ → Digit) :=
  ∀ (e : Bool) (xs : Bits), xs.length = n →
    p.table.eval (e::xs) = if e then numeral (f (address xs)) else 1

lemma selected {n : ℕ} (a b : Program (n+1)) (f : ℕ → Digit)
    (ha : matchesRow a f) (hb : matchesRow b (fun i => f (2^n+i))) :
    matchesRow (combineBranches a b) f := by
  intro e xs h
  cases xs with
  | nil => simp at h
  | cons x xs =>
    have hn := Nat.succ.inj h
    rw [combineBranches,product_eval _ _ _ (by simp [hn]),branch_eval _ _ _ _ _ hn,
      branch_eval _ _ _ _ _ hn,ha _ _ hn,hb _ _ hn,addr_cons,hn]
    cases e <;> cases x <;> simp [control]

end AtgCheck.Tasks.Truth
