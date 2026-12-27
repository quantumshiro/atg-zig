import AtgCheck.ZigTensorDimensionLoop

/-! Output volume check after building the list of local sizes.
All dimensions are already positive. A total-size overflow exits
without either of the two output allocations. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable {vs : List Span} {o : Outcome K Tensor} {err : Stop}

theorem size_overflow (hp : 0 < p) (pos : 0 < ds.prod) (bad : ¬ Fits p ds.prod) :
    Size.product p 1 ds = .error (.err .overflow) := by
  have hw : Fits p 1 := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne'
  have report := Size.report Nat.one_pos hw ds
  cases ho : Size.product p 1 ds with
  | ok n =>
    obtain ⟨rfl,_,fit⟩ := (Size.success Nat.one_pos hw ds).mp ho
    exact (bad (by simpa using fit)).elim
  | error e =>
    rw [ho] at report
    cases e with
    | trap | timeout => exact report.elim
    | err k =>
      cases k <;> first | rfl | exact report.elim | skip
      obtain ⟨l,r,rfl,_⟩ := report
      simp at pos

theorem allocate_overflow (fuel : ℕ) (f : Links K) (owner : ℕ)
    (hp : 0 < p) (hv : h.Words v ds) (pos : 0 < ds.prod) (bad : ¬ Fits p ds.prod) :
    (links p fuel f).tInit owner v h = (h,.error (.err .overflow)) := by
  change init.run p fuel (layout p fuel f) (owner,v,()) h = _
  rw [init_run fuel f owner hp hv,size_overflow hp pos bad,invoke_error]

variable [Ring R]

theorem product_storage (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X) (he : e.Model p rep h es Y)
    (same : ds.length = es.length) (hf : ds.length ≤ fuel) (pool : h.Scratch g owner vs)
    (hv : g.Words v (paired ds es)) :
    Scoped p h owner vs (paired ds es) (Fail p h owner (paired ds es) allow)
      rep (multiplied ds es X Y)
      (productStorage.run p fuel (links p fuel f) (v,d,owner,e,()) g) := by
  have pos : 0 < (paired ds es).prod :=
    joined_positive .mul hd.valid.shape.positive he.valid.shape.positive same
  by_cases fit : Fits p (paired ds es).prod
  · have shape : Shape p (paired ds es) :=
      ⟨by rw [paired_len same]; exact hd.valid.shape.length,fit,pos⟩
    exact Scoped.produced pool shape (product_valid fuel law errors (hd.transfer pool.keeps)
      (he.transfer pool.keeps) hv same hf shape owner)
  rw [productStorage,Code.run_bind]
  change Scoped _ _ _ _ _ _ _ _ (((links p fuel f).tInit owner v g).seq _)
  rw [allocate_overflow fuel f owner hd.valid.shape.width hv pos fit,Outcome.seq_error]
  exact Scoped.failed pool (Fail.size fit)

theorem product_dimensions (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X) (he : e.Model p rep h es Y)
    (same : ds.length = es.length) (hf : ds.length ≤ fuel)
    (fresh : h.Fresh g owner .index v) (len : v.len = ds.length) :
    Scoped p h owner [v] (paired ds es) (Fail p h owner (paired ds es) allow)
      rep (multiplied ds es X Y)
      (productDimensions.run p fuel (links p fuel f) (v,d,owner,e,()) g) := by
  exact dimensions fuel (links p fuel f) .mul (Γ := Dim) (v,d,owner,e,())
    hd.valid he.valid ((Heap.Scratch.empty h owner).push fresh) same (.head _) len
    d₀ (.unary .dims d₁) (.unary .dims d₃) rfl rfl rfl productStorage
    (fun _ pool hv => product_storage fuel law errors hd he same hf pool hv)

end Ten
end AtgCheck.Zig.Dense
