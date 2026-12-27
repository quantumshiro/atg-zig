import AtgCheck.ZigTensorCopy

/-! Independent tensor copies and preservation of every successful
source load. The shape is duplicated even for the scalar format. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

def withCopy (p fuel : ℕ) (f : Links K) : Links K :=
  { withInit p fuel f with
    tFromSlice := fun owner dims data =>
      fromSlice.run p fuel (withInit p fuel f) (owner,dims,data,()) }

theorem clone_run (p fuel : ℕ) (f : Links K) (h : Heap K) (d : Tensor) (owner : ℕ) :
    clone.run p fuel (withCopy p fuel f) (d,owner,()) h =
      fromSlice.run p fuel (withInit p fuel f) (owner,d.dims,d.data,()) h := by
  rw [clone,Method.run,Code.run_tail]
  rfl

def CloneCorrect (proc : Method Alloc .tensor) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (d : Tensor) owner ds,
    d.Valid p h ds →
    Produces p h owner ds Family.Never
      (fun g out => out.dims.id ≠ d.dims.id ∧ Copies h d.data g out)
      (proc.run p fuel (withCopy p fuel f) (d,owner,()) h)

theorem clone_correct : CloneCorrect clone := by
  intro K p fuel f h d owner ds hd
  rw [clone_run]
  apply (fromSlice_valid fuel f owner hd.shape hd.dims hd.live hd.len).map
  exact fun _ _ a copies => ⟨(hd.dims_id.trans_le a.left).ne',copies⟩

theorem Copies.entries (cop : Copies h v g out) (valid : out.Valid p g ds)
    (len : v.len = ds.prod) (cells : Prefix rep h v X v.len) : Tensor.Entries rep g out X := by
  intro i hi
  have hv := (hi.trans_eq valid.len).trans_eq len.symm
  exact (cells i hv).move (cop.2 _ hv)

theorem clone_model (fuel : ℕ) (f : Links K) (owner : ℕ) (hd : d.Model p rep h ds X) :
    Produces p h owner ds Family.Never (Elements rep X)
      (clone.run p fuel (withCopy p fuel f) (d,owner,()) h) :=
  (clone_correct p fuel f h d owner ds hd.valid).map
    (fun _ _ ready copies => copies.2.entries ready.valid hd.valid.len hd.entries)

end Ten
end AtgCheck.Zig.Dense
