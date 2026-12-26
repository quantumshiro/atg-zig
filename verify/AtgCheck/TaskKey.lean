import AtgCheck.TaskCode

/-! Prefix-free bit encoding of the finite task dictionary.
Subtree roots are implicit in the postfix sequence and child counts. -/
namespace AtgCheck.Tasks
open Code

abbrev Digit := Option Bool
def numeral (d : Digit) : ℤ :=
  match d with
  | none => 0
  | some false => 1
  | some true => -1

def ternary : Code Digit where
  put d := match d with
    | none => [false]
    | some b => [true,b]
  unique := by
    intro x y v w h
    cases x <;> cases y <;> simp_all

abbrev Slice := (Bool × Bool) × ℕ × ℕ × ℕ
abbrev Leaf := Σ legs : ℕ, Σ copies : ℕ,
  Vec ℕ legs × (Σ uniform : Bool, Vec Digit (2^legs*(if uniform then 1 else copies)))
abbrev Join := ℕ × ℕ × List (List Slice)
abbrev Node := ℕ × (Leaf ⊕ Join)
def inputs (nodes : List Node) : ℕ := ((nodes.getLast?).map Prod.fst).getD 0
abbrev Key := Σ nodes : List Node, Vec Bool (inputs nodes)

def field : Code Slice := (bit.prod bit).prod (number.prod (number.prod number))
def leaf : Code Leaf :=
  number.dep (fun l => number.dep (fun c => (number.fixed l).prod
    (bit.dep fun u => ternary.fixed (2^l*(if u then 1 else c)))))
def join : Code Join := number.prod (number.prod field.seq.seq)
def node : Code Node := number.prod (leaf.alt join)
def key : Code Key := node.seq.dep (fun ns => bit.fixed (inputs ns))

theorem unambiguous {i j : Key} {a b : Bits} (p : key.put i ++ a = key.put j ++ b) :
    i=j ∧ a=b := key.unique p

/-- A table built from any list of valid recipes. The list may include
duplicates and may omit keys that are unreachable on a given network. -/
def lookup (answer : Key → ℤ) (bits : Bits) : List Key → ℤ
  | [] => 0
  | k::ks => if key.put k = bits then answer k else lookup answer bits ks

theorem hit (answer : Key → ℤ) {ks : List Key} {k : Key} (mem : k ∈ ks) :
    lookup answer (key.put k) ks = answer k := by
  induction ks with
  | nil => simp at mem
  | cons i is ih =>
    rw [lookup]
    split
    · rename_i h
      rw [key.unique.inj h]
    · rename_i h
      exact ih ((List.mem_cons.mp mem).resolve_left (fun z => h (congrArg key.put z.symm)))

theorem miss (answer : Key → ℤ) {ks : List Key} {bits : Bits}
    (bad : ∀ k ∈ ks, key.put k ≠ bits) : lookup answer bits ks = 0 := by
  induction ks with
  | nil => rfl
  | cons i is ih =>
    rw [lookup,if_neg (bad i (by simp))]
    exact ih fun k hk => bad k (List.mem_cons_of_mem i hk)

theorem overlong (answer : Key → ℤ) (ks : List Key) (k : Key) (v : Bits) (p : v ≠ []) :
    lookup answer (key.put k ++ v) ks = 0 := by
  apply miss
  intro j _ h
  have e : key.put j ++ [] = key.put k ++ v := by simpa using h
  exact p (unambiguous e).2.symm

end AtgCheck.Tasks
