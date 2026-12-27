import AtgCheck.ZigDensePrimitive

/-! Pure expressions, including slice arithmetic and checked calls.
Every variable reads a typed slot of the enclosing lexical scope. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

inductive Term (Γ : Env) : Kind → Type
  | read {a : Kind} (i : Slot Γ a) : Term Γ a
  | nat (n : ℕ) : Term Γ .word
  | bool (v : Bool) : Term Γ .boolean
  | zero : Term Γ .item
  | one : Term Γ .item
  | unary {a b : Kind} (op : Unary a b) (x : Term Γ a) : Term Γ b
  | binary {a b c : Kind} (op : Binary a b c) (x : Term Γ a) (y : Term Γ b) : Term Γ c
  | either (x y : Term Γ .boolean) : Term Γ .boolean
  | branch {a : Kind} (c : Term Γ .boolean) (x y : Term Γ a) : Term Γ a
  | slice (v : Term Γ .view) (i j : Term Γ .word) : Term Γ .view
  | get (d : Term Γ .mat) (i j : Term Γ .word) : Term Γ .item
  | matrix (owner : Term Γ .allocator) (m n : Term Γ .word) (v : Term Γ .view) : Term Γ .mat
  | tensor (owner : Term Γ .allocator) (dims : Term Γ .indices) (v : Term Γ .view) : Term Γ .tensor

def Term.eval (p : ℕ) (h : Heap K) (f : Links K) (s : Stack K Γ) :
    {a : Kind} → Term Γ a → Result (Value K a)
  | _, .read i => .ok (i.get s)
  | _, .nat n => check p .ptr n
  | _, .bool b => .ok b
  | _, .zero => .ok f.ops.zero
  | _, .one => .ok f.ops.one
  | _, .unary op x => do op.eval h f (← x.eval p h f s)
  | _, .binary op x y => do op.eval p h f (← x.eval p h f s) (← y.eval p h f s)
  | _, .either x y => do if ← x.eval p h f s then return true else y.eval p h f s
  | _, .branch c x y => do if ← c.eval p h f s then x.eval p h f s else y.eval p h f s
  | _, .slice v i j => do (← v.eval p h f s).slice (← i.eval p h f s) (← j.eval p h f s)
  | _, .get d i j => do f.get h (← d.eval p h f s) (← i.eval p h f s) (← j.eval p h f s)
  | _, .matrix owner m n v => do
    return ⟨← owner.eval p h f s,← m.eval p h f s,← n.eval p h f s,← v.eval p h f s⟩
  | _, .tensor owner dims v => do
    return ⟨← owner.eval p h f s,← dims.eval p h f s,← v.eval p h f s⟩

namespace Term

theorem unary_ok {x : Term Γ a} {v : Value K a} (op : Unary a b)
    (hx : x.eval p h f s = .ok v) : (unary op x).eval p h f s = op.eval h f v := by
  rw [eval,hx,ok_bind]

theorem binary_ok {x : Term Γ a} {y : Term Γ b} {u : Value K a} {v : Value K b}
    (op : Binary a b c) (hx : x.eval p h f s = .ok u) (hy : y.eval p h f s = .ok v) :
    (binary op x y).eval p h f s = op.eval p h f u v := by
  rw [eval,hx,ok_bind,hy,ok_bind]

theorem literal (hn : Fits p n) : (nat n : Term Γ .word).eval p h f s = .ok n := by
  rw [eval]
  exact if_pos hn

theorem either_ok {x y : Term Γ .boolean} {u v : Bool}
    (hx : x.eval p h f s = .ok u) (hy : y.eval p h f s = .ok v) :
    (either x y).eval p h f s = .ok (u || v) := by
  rw [eval,hx,ok_bind,hy]
  cases u <;> rfl

end Term
end AtgCheck.Zig.Dense
