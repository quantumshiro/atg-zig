import AtgCheck.ZigScalarResult

/-! Small evaluation rules that isolate primitive arithmetic from
the lexical contexts of the operands. These rules apply uniformly
to every return type in the scalar fragment. -/
namespace AtgCheck.Zig.Scalar
variable {Γ : Ctx} {t : Ty} {w u v : Width} {a b c r : Kind}
variable {p fuel : ℕ} {f : Links} {s : Store Γ}

theorem unary_ok {x : Term Γ a} {v : Data a} (op : Unary a b)
    (hx : x.eval p f s = .ok v) :
    (Term.unary op x).eval p f s = op.eval p f v := by
  rw [Term.eval,hx,ok_bind]

theorem binary_ok {x : Term Γ a} {y : Term Γ b} {u : Data a} {v : Data b}
    (op : Binary a b c) (hx : x.eval p f s = .ok u) (hy : y.eval p f s = .ok v) :
    (Term.binary op x y).eval p f s = op.eval p f u v := by
  rw [Term.eval,hx,ok_bind,hy,ok_bind]

theorem and_ok {x y : Term Γ B} {u v : Bool}
    (hx : x.eval p f s = .ok u) (hy : y.eval p f s = .ok v) :
    (Term.and x y).eval p f s = .ok (u && v) := by
  rw [Term.eval,hx,ok_bind,hy]
  cases u <;> rfl

theorem or_ok {x y : Term Γ B} {u v : Bool}
    (hx : x.eval p f s = .ok u) (hy : y.eval p f s = .ok v) :
    (Term.or x y).eval p f s = .ok (u || v) := by
  rw [Term.eval,hx,ok_bind,hy]
  cases u <;> rfl

theorem intLit {w : Width} {n : ℕ} (h : SignedFits (w.bits p) n) :
    (Term.lit n : Term Γ (I w)).eval p f s = .ok (n:ℤ) := by
  rw [Term.eval]
  exact if_pos h

theorem natLit {w : Width} {n : ℕ} (h : Fits (w.bits p) n) :
    (Term.nat n : Term Γ (U w)).eval p f s = .ok n := by
  rw [Term.eval]
  exact if_pos h

end AtgCheck.Zig.Scalar
