import AtgCheck.TaskTable

/-! Evaluating serialized trees by a stack. Leaves push a table.
A join removes the specified number of subtrees and pushes one table.
The child order is fixed by the input. -/
namespace AtgCheck.Tasks
abbrev Stack := List Table

def combine (n : ℕ) (j : Join) (children : List Table) :=
  gate n j.1 j.2.1 (children.zip j.2.2)

def push (s : Stack) (p : Node) : Option Stack :=
  match p.2 with
  | .inl l => some (bottom p.1 l :: s)
  | .inr j =>
    let k := j.2.2.length
    if 0 < k ∧ k ≤ s.length then
      some (combine p.1 j (s.take k).reverse :: s.drop k)
    else none

def parse (s : Stack) (ns : List Node) := ns.foldlM push s

theorem append {s t : Stack} {xs : List Node} (h : parse s xs = some t)
    (ys : List Node) : parse s (xs++ys) = parse t ys := by
  unfold parse at *
  rw [List.foldlM_append,h]
  rfl

/-- An ordered derivation of the postfix forest. The stack lists
the most recently completed subtree first. -/
inductive Builds : List Node → Stack → Prop
  | empty : Builds [] []
  | leaf (n : ℕ) (l : Leaf) : Builds [(n,.inl l)] [bottom n l]
  | forest {xs ys : List Node} {s t : Stack}
    (x : Builds xs s) (y : Builds ys t) : Builds (xs++ys) (t++s)
  | close {xs : List Node} {s : Stack} (n : ℕ) (j : Join)
    (pos : 0 < j.2.2.length) (size : j.2.2.length = s.length)
    (h : Builds xs s) : Builds (xs++[(n,.inr j)]) [combine n j s.reverse]

theorem Builds.run {xs : List Node} {t : Stack} (h : Builds xs t) (s : Stack) :
    parse s xs = some (t++s) := by
  induction h generalizing s with
  | empty => rfl
  | leaf => rfl
  | forest _ _ a b => rw [append (a s),b,List.append_assoc]
  | @close xs u n j p e h ih =>
    rw [append (ih s)]
    simp only [parse,List.foldlM_cons,push,e,List.length_append]
    rw [if_pos ⟨by omega,by omega⟩,List.take_left,List.drop_left]
    rfl

theorem Builds.unique {xs : List Node} {s t : Stack} (h : Builds xs s)
    (k : Builds xs t) : s=t := by
  simpa using (h.run []).symm.trans (k.run [])

def answer (k : Key) : ℤ :=
  match parse [] k.1 with
  | some [p] => p.eval k.2.val
  | _ => 0

theorem answer_unit (k : Key) : unit (answer k) := by
  unfold answer
  split
  · exact Table.valid _ _
  simp [unit]

theorem evaluate {k : Key} {t : Table} (h : Builds k.1 [t]) :
    answer k = t.eval k.2.val := by
  rw [answer,h.run]
  rfl

theorem dictionary {ks : List Key} {k : Key} (a : k ∈ ks) {t : Table}
    (h : Builds k.1 [t]) :
    (Trie.compile answer ks).scan (key.put k) = t.eval k.2.val := by
  rw [Trie.query _ a,evaluate h]

end AtgCheck.Tasks
