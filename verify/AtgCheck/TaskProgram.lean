import AtgCheck.TaskLiteral

/-! A compiled table carries its derivation in the actual postfix grammar. -/
namespace AtgCheck.Tasks.Truth

def admissible (x : Node) : Prop :=
  match x.2 with
  | .inl p => p.1 ≤ 4 ∧ p.2.1 = 1
  | .inr j => j.1 ≤ 1 ∧ j.2.1 = 0 ∧ j.2.2.length ≤ 2

structure Program (n : ℕ) where
  nodes : List Node
  table : Table
  valid : Builds nodes [table]
  width : inputs nodes = n
  small : ∀ x ∈ nodes, admissible x

def direct (n : ℕ) (small : n ≤ 4) (f : ℕ → Digit) : Program n where
  nodes := [(n,.inl (literal n f))]
  table := bottom n (literal n f)
  valid := Builds.leaf _ _
  width := rfl
  small := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst x
    exact ⟨small,rfl⟩

def pair {p q : ℕ} (n k : ℕ) (hk : k ≤ 1) (l : Program p) (r : Program q)
    (a b : List Slice) : Program n where
  nodes := (l.nodes++r.nodes)++[(n,.inr (k,0,[a,b]))]
  table := gate n k 0 [(l.table,a),(r.table,b)]
  valid := Builds.close (s:=[r.table,l.table]) n (k,0,[a,b]) (by simp)
    rfl (Builds.forest l.valid r.valid)
  width := by simp [inputs]
  small := by
    intro x hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (h|h)|rfl
    · exact l.small _ h
    · exact r.small _ h
    · exact ⟨hk,rfl,le_rfl⟩

def always {n : ℕ} (p : Program (n+1)) : Program n where
  nodes := p.nodes++[(n,.inr (0,0,[[active,arg 0 n]]))]
  table := gate n 0 0 [(p.table,[active,arg 0 n])]
  valid := Builds.close (s:=[p.table]) n (0,0,[[active,arg 0 n]]) (by simp) rfl p.valid
  width := by simp [inputs]
  small := by
    intro x hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with h|rfl
    · exact p.small _ h
    · exact ⟨Nat.zero_le _,rfl,by simp⟩

lemma always_eval {n : ℕ} (p : Program (n+1)) (xs : Bits) (h : xs.length = n) :
    (always p).table.eval xs = p.table.eval (true::xs) := by
  simp only [always,gate,total,pow_zero,Finset.sum_range_one,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,factor,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,route_arg _ _ h]
  exact low (p.table.valid (true::xs))

def product {n : ℕ} (l r : Program n) :=
  pair n 0 (by decide) l r [arg 0 n] [arg 0 n]

lemma product_eval {n : ℕ} (l r : Program n) (xs : Bits) (h : xs.length = n) :
    (product l r).table.eval xs = l.table.eval xs * r.table.eval xs := by
  simp only [product,pair,gate,total,pow_zero,Finset.sum_range_one,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,factor,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,route_arg _ _ h]
  exact low (unit_mul (l.table.valid xs) (r.table.valid xs))

end AtgCheck.Tasks.Truth
