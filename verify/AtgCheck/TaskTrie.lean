import AtgCheck.TaskKey

/-! Building the dictionary as a binary tree. Each serialized bit
selects one outgoing edge, including transitions into a missing subtree. -/
namespace AtgCheck.Tasks
inductive Trie where
  | empty
  | branch (answer : ℤ) (zero one : Trie)

namespace Trie

def answer : Trie → ℤ
  | empty => 0
  | branch n _ _ => n

def edge : Trie → Bool → Trie
  | empty, _ => empty
  | branch _ u v, b => if b then v else u

def singleton : Bits → ℤ → Trie
  | [], x => branch x empty empty
  | b::bs,x => if b then branch 0 empty (singleton bs x) else branch 0 (singleton bs x) empty

def insert : Trie → Bits → ℤ → Trie
  | empty,bs,x => singleton bs x
  | branch _ u v,[],x => branch x u v
  | branch z u v,b::bs,x =>
    if b then branch z u (insert v bs x) else branch z (insert u bs x) v

def scan (t : Trie) (bits : Bits) := (bits.foldl edge t).answer

@[simp] lemma empty_scan (s : Bits) : empty.scan s = 0 := by
  induction s with
  | nil => rfl
  | cons b bs ih => exact ih

lemma single (a b : Bits) (x : ℤ) :
    (singleton a x).scan b = if a=b then x else 0 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons k s =>
      cases k <;> change empty.scan s = 0 <;> exact empty_scan s
  | cons k s ih =>
    cases b with
    | nil => cases k <;> rfl
    | cons l r =>
      cases k <;> cases l <;> simp [singleton,scan,edge] at ih ⊢
      all_goals first | exact ih r | exact empty_scan r

theorem update (a b : Bits) (x : ℤ) (t : Trie) :
    (insert t a x).scan b = if a=b then x else t.scan b := by
  induction a generalizing b t with
  | nil =>
    cases t with
    | empty => rw [insert,single,empty_scan]
    | branch z u v =>
      cases b with
      | nil => rfl
      | cons k s => cases k <;> rfl
  | cons k s ih =>
    cases t with
    | empty => rw [insert,single,empty_scan]
    | branch z u v =>
      cases b with
      | nil => cases k <;> rfl
      | cons l r =>
        cases k <;> cases l <;> simp [insert,scan,edge] at ih ⊢
        all_goals apply ih

def compile (f : Key → ℤ) : List Key → Trie
  | [] => empty
  | x::xs => insert (compile f xs) (key.put x) (f x)

theorem correct (f : Key → ℤ) (ks : List Key) (s : Bits) :
    (compile f ks).scan s = lookup f s ks := by
  induction ks with
  | nil => exact empty_scan _
  | cons k ks ih => rw [compile,update,ih,lookup]

theorem query {k : Key} (f : Key → ℤ) {ks : List Key} (h : k ∈ ks) :
    (compile f ks).scan (key.put k) = f k := by
  rw [correct,hit f h]

end Trie
end AtgCheck.Tasks
