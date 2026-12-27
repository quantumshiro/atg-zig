import AtgCheck.ZigTensorInit

/-! Length validation and copying from an arbitrary live scalar
window. A copied uninitialized slot remains uninitialized. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

def withInit (p fuel : ℕ) (f : Links K) : Links K :=
  { layout p fuel f with
    tInit := fun a dims => init.run p fuel (layout p fuel f) (a,dims,())
    tDeinit := fun d => deinit.run p fuel f (some d,()) }

theorem linked_init (fuel : ℕ) (f : Links K) (owner : ℕ)
    (hd : Shape p ds) (hv : h.Words v ds) :
    (withInit p fuel f).tInit owner v h = initialized h owner v ds.prod f.ops.zero :=
  init_valid fuel f owner hd hv

def copied (w : Span) (d : Tensor) (g : Heap K) : Outcome K Tensor :=
  (g.copy d.data w).seq (fun _ g => (g,.ok d))

def Copies (h : Heap K) (w : Span) (g : Heap K) (d : Tensor) : Prop :=
  d.data.id ≠ w.id ∧ ∀ i < w.len, g.load d.data i = h.load w i

theorem copy_ok (a : Ready p h g owner ds d) (hw : h.valid .element w = true)
    (he : ds.prod = w.len) :
    Clean h Family.Never (ResultOf p h owner ds (Copies h w)) (copied w d g) := by
  have nw := Heap.valid_id hw
  have sep := (nw.trans_le a.right).ne'
  have hw' := a.keeps.valid nw hw
  have eq := a.valid.len.trans he
  rw [copied,Heap.copy_eq a.valid.live hw' eq (Or.inl sep),Outcome.seq_ok]
  refine ⟨a.overwrite (fun i => g.data w.id (w.start+i)),sep,?_⟩
  intro i hi
  exact (Heap.load_copied a.valid.live hw' eq (hi.trans_eq eq.symm)).trans (a.keeps.load nw hw i)

theorem fromSlice_run (fuel : ℕ) (f : Links K) (owner : ℕ) (hp : 0 < p)
    (hv : h.Words v ds) (w : Span) :
    fromSlice.run p fuel (withInit p fuel f) (owner,v,w,()) h =
      invoke h (Size.product p 1 ds) (fun n g =>
        if n ≠ w.len then (g,.error (.err .invalidShape))
        else ((withInit p fuel f).tInit owner v g).seq (copied w)) := by
  have hsize : (Term.unary .size d₁ : Term Input .word).eval p h (withInit p fuel f)
      (owner,v,w,()) = Size.product p 1 ds := by
    change (h.indices v >>= (withInit p fuel f).size) = _
    rw [hv.indices,ok_bind]
    exact (Size.correct p fuel {} ds hp).2.1
  simp only [fromSlice,Method.run,Code.run_guard_error,Code.run_bind,Code.run_write,Code.run_ret]
  rw [Term.eval,hsize]
  cases Size.product p 1 ds with
  | error => rfl
  | ok n =>
    rw [ok_bind,invoke_ok]
    change invoke h (.ok (decide (n ≠ w.len))) _ = _
    simp only [invoke_ok,decide_eq_true_eq]
    rfl

def FromSliceCorrect (proc : Method Input .tensor) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) owner v w ds, 0 < p → Fits p ds.length →
    h.Words v ds → h.valid .element w = true →
    let y := proc.run p fuel (withInit p fuel f) (owner,v,w,()) h
    match Size.product p 1 ds with
    | .error e => y = (h,.error e)
    | .ok n =>
      if n ≠ w.len then y = (h,.error (.err .invalidShape))
      else Produces p h owner ds Family.Never (Copies h w) y

theorem fromSlice_correct : FromSliceCorrect fromSlice := by
  intro K p fuel f h owner v w ds hp hl hv hw
  rw [fromSlice_run fuel f owner hp hv w]
  cases ho : Size.product p 1 ds with
  | error => rfl
  | ok n =>
    obtain ⟨rfl,hd⟩ := (shape_iff hp hl).mp ho
    rw [invoke_ok]
    by_cases he : ds.prod ≠ w.len
    · simp only [if_pos he]
    simp only [if_neg he,linked_init fuel f owner hd hv]
    apply launch owner hd hv
    exact fun _ _ a _ => copy_ok a hw (not_not.mp he)

theorem fromSlice_valid (fuel : ℕ) (f : Links K) (owner : ℕ) (hd : Shape p ds)
    (hv : h.Words v ds) (hw : h.valid .element w = true) (he : w.len = ds.prod) :
    Produces p h owner ds Family.Never (Copies h w)
      (fromSlice.run p fuel (withInit p fuel f) (owner,v,w,()) h) := by
  have ans := fromSlice_correct p fuel f h owner v w ds hd.width hd.length hv hw
  simp only [planned hd,he,ne_eq,not_true_eq_false,if_false] at ans
  exact ans

end Ten
end AtgCheck.Zig.Dense
