import AtgCheck.ZigMatrixStorage

/-! Uniform finite matrix API for the executable fragment. All
method calls are the checked source programs. Arithmetic may fail
only in the supplied class of declared errors. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {k l u t : ℕ} [Ring R]

structure Exact (p fuel : ℕ) (f : Links K) (allow : Stop → Prop) (rep : K → R → Prop) : Prop where
  zero : ∀ {m n} (h : Heap K) owner, Fits p m → Fits p n →
    Computes p h owner Family.Never rep (0 : Table m n R)
      (init.run p fuel f (owner,m,n,()) h)
  load : ∀ {m n h v} {F : Table m n R}, Encoded rep h v F → ∀ owner, Fits p m → Fits p n →
    Computes p h owner Family.Never rep F
      (fromSlice.run p fuel (withInit p fuel f) (owner,m,n,v,()) h)
  read : ∀ {m n h d} {F : Table m n R}, Represents p rep h d F → ∀ i j,
    ∃ x, get.run p fuel (withRow p fuel f) (d,Fin.val i,Fin.val j,()) h = (h,.ok x) ∧ rep x (F i j)
  write : ∀ {m n h d} {F : Table m n R}, Represents p rep h d F →
    ∀ (i : Fin m) (j : Fin n) {x a}, rep x a →
      ∃ g, set.run p fuel (withRow p fuel f) (d,i.val,j.val,x,()) h = (g,.ok ()) ∧
        Heap.Edit h g d.data ∧ Represents p rep g d (changed F i j a)
  copy : ∀ {m n h d} {F : Table m n R}, Represents p rep h d F → ∀ owner,
    h.accepts owner .element (m*n) = true →
    let y := clone.run p fuel (withCopy p fuel f) (d,owner,()) h
    ∃ out, y.2 = .ok out ∧ Represents p rep y.1 out F ∧
      h.Fresh y.1 owner .element out.data ∧ out.data.id ≠ d.data.id
  unit : ∀ {n} (h : Heap K) owner, Fits p n →
    Computes p h owner Family.Never rep (1 : Table n n R)
      (identity.run p fuel (links p fuel f) (owner,n,()) h)
  equal : ∀ {m n h d e} {F G : Table m n R}, Represents p rep h d F → Represents p rep h e G →
    ∃ b : Bool, eql.run p fuel f (d,e,()) h = (h,.ok b) ∧ (b = true ↔ F = G)
  transposed : ∀ {m n h d} {F : Table m n R}, Represents p rep h d F → ∀ owner,
    Computes p h owner Family.Never rep F.transpose
      (transpose.run p fuel (links p fuel f) (d,owner,()) h)
  select : ∀ {m n k l h d v w} {F : Table m n R}, Represents p rep h d F →
    ∀ owner (rows : Fin k → Fin m) (cols : Fin l → Fin n),
      h.Words v (selectionMap rows) → h.Words w (selectionMap cols) → Fits p k → Fits p l →
      Computes p h owner Family.Never rep (F.submatrix rows cols)
        (submatrix.run p fuel (links p fuel f) (d,owner,v,w,()) h)
  swap : ∀ {m n h d} {F : Table m n R}, Represents p rep h d F → ∀ (i j : Fin m),
    ∃ g, swapRows.run p fuel (links p fuel f) (d,i.val,j.val,()) h = (g,.ok ()) ∧
      Heap.Edit h g d.data ∧ Represents p rep g d (F.submatrix (Equiv.swap i j) id)
  sum : ∀ {m n h d e} {F G : Table m n R}, Represents p rep h d F → Represents p rep h e G →
    ∀ owner, Computes p h owner allow rep (F+G) (add.run p fuel (links p fuel f) (d,owner,e,()) h)
  product : ∀ {m k n h d e} {F : Table m k R} {G : Table k n R},
    Represents p rep h d F → Represents p rep h e G → ∀ owner,
      Computes p h owner allow rep (F*G) (mul.run p fuel (links p fuel f) (d,owner,e,()) h)
  tensor : ∀ {m n k l h d e} {F : Table m n R} {G : Table k l R},
    Represents p rep h d F → Represents p rep h e G → Fits p (m*k) → Fits p (n*l) → ∀ owner,
      Computes p h owner allow rep (tensorProduct F G)
        (kronecker.run p fuel (links p fuel f) (d,owner,e,()) h)

theorem exact_matrices (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) : Exact p fuel f allow rep where
  zero := matrix_init fuel law
  load := matrix_from_slice fuel f
  read := matrix_get fuel f
  write := matrix_set fuel f
  copy := matrix_clone fuel f
  unit := matrix_identity fuel law
  equal := matrix_eql fuel law
  transposed := matrix_transpose fuel f
  select := matrix_submatrix fuel f
  swap := matrix_swap fuel f
  sum := matrix_add fuel law errors
  product := matrix_mul fuel law errors
  tensor := matrix_kron fuel law errors

end Mtx
end AtgCheck.Zig.Dense
