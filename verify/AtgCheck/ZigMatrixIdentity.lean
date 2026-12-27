import AtgCheck.ZigMatrixFinish

/-! The identity matrix loop writes exactly the diagonal and leaves
the other freshly initialized cells unchanged, including the case
of the empty square. No scalar arithmetic or comparison is needed. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}

def partialIdentity (zero one : K) (k i j : ℕ) : K :=
  if i = j ∧ i < k then one else zero

def diagonal (zero one : K) (i j : ℕ) := if i = j then one else zero

def IdentityInv (p : ℕ) (h : Heap K) (owner n : ℕ) (out : Mat) (zero one : K)
    (k : ℕ) (g : Heap K) :=
  ResultOf p h owner n n (Elements Eq (partialIdentity zero one k)) g out

def identityStep : Code .mat (("i",.word)::WithOut Square) :=
  .write (.set d₁ d₀ d₀ .one) .done

def identityWork : Code .mat (WithOut Square) :=
  .each false "i" (.range (.nat 0) d₂) identityStep (.ret d₀)

theorem identity_step (fuel : ℕ) (f : Links K) (hi : i < n)
    (inv : IdentityInv p h owner n out f.ops.zero f.ops.one i g) :
    Stable true (i,out,owner,n,()) (IdentityInv p h owner n out f.ops.zero f.ops.one (i+1))
      (fun _ _ => False)
      (identityStep.exec p fuel (links p fuel f) ((i,out,owner,n,()),g)) := by
  obtain ⟨ready,entries⟩ := inv
  have hr := hi.trans_eq ready.rows.symm
  have hc := hi.trans_eq ready.cols.symm
  simp only [identityStep,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,pure,Except.pure,
    invoke_ok,ops,store fuel f ready.shape hr hc,Control.accept_ok]
  apply Stable.next
  refine ⟨ready.put _ _,?_⟩
  apply Mat.Entries.put entries ready.shape hr hc
  · simp [partialIdentity]
  intro u l _ _ hne
  unfold partialIdentity
  split_ifs <;> first | rfl | omega

theorem identity_work (fuel : ℕ) (f : Links K) (ready : Ready p h g owner n n out)
    (entries : Mat.Entries Eq g out (fun _ _ => f.ops.zero)) :
    Clean h Family.Never (ResultOf p h owner n n (Elements Eq (diagonal f.ops.zero f.ops.one)))
      (identityWork.run p fuel (links p fuel f) (out,owner,n,()) g) := by
  rw [identityWork,Code.run,Code.exec]
  apply returned_ok
  have hs : (Source.range (.nat 0) d₂ : Source (WithOut Square) .word).eval p g
      (links p fuel f) (out,owner,n,()) = .ok (Track.start n) := by
    simp only [Source.eval,Term.eval,Slot.get,check_zero,ok_bind,Track.range_zero]
  have base : IdentityInv p h owner n out f.ops.zero f.ops.one 0 g :=
    ⟨ready,entries.congr (by intros; simp [partialIdentity])⟩
  have result := Stable.one (fuel := fuel) (IdentityInv p h owner n out f.ops.zero f.ops.one)
    (fun _ _ => False) _ identityStep hs (m := n) rfl base
    (fun j hj _ hg => ⟨j,rfl,identity_step fuel f hj hg⟩)
  refine result.map ?_ (fun _ _ he => he)
  rintro z ⟨same,final,cells⟩
  refine ⟨same,final,Mat.Entries.congr cells ?_⟩
  intro i j hi _
  simp [partialIdentity,diagonal,hi.trans_eq final.rows]

def IdentityCorrect (proc : Method Square .mat) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (owner n : ℕ), Fits p n →
    Produces p h owner n n Family.Never (Elements Eq (diagonal f.ops.zero f.ops.one))
      (proc.run p fuel (links p fuel f) (owner,n,()) h)

theorem identity_body : identity.body =
    Code.bind "out" true (.init false d₀ d₁ d₁) identityWork := rfl

theorem identity_correct : IdentityCorrect identity := by
  intro K p fuel f h owner n hn
  rw [Method.run,identity_body]
  simp only [Code.run_bind,Call.eval,Term.eval,Slot.get,ok_bind,pure,Except.pure,invoke_ok,allocate]
  apply launch owner hn hn f
  exact fun _ _ ready entries => identity_work fuel f ready entries

end Mtx
end AtgCheck.Zig.Dense
