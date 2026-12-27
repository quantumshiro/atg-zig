import AtgCheck.ZigMatrixModel

/-! Shared equality loop for matrix and tensor storage. The loop
stops at the first distinct pair. Its true result is equivalent to
pointwise equality on the complete physical range. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Equality
variable {rep : K → R → Prop} {allow : Stop → Prop} {X Y : ℕ → R}

abbrev Args (Γ : Env) := ("x",Kind.item)::("y",Kind.item)::Γ

def test (Γ : Env) : Code .boolean (Args Γ) :=
  .guard false (.unary .not (.binary .eql d₀ d₁)) (.ret (.bool false)) .done

def body (p fuel : ℕ) (f : Links K) (Γ : Env) (pair : K × K) : Action (State K Γ) Bool :=
  Control.push pair.2 (Control.push pair.1 ((test Γ).exec p fuel f))

def yes (p fuel : ℕ) (f : Links K) (Γ : Env) : Action (State K Γ) Bool :=
  (Code.ret (.bool true)).exec p fuel f

def pair (K : Type) (v w : Span) : Track K (K × K) :=
  (Track.values v).pair (Track.values w) (some v.len)

theorem step (p fuel : ℕ) (f : Links K) (s : Stack K Γ) (h : Heap K)
    {x y : K} {b : Bool} (he : f.ops.eql x y = .ok b) :
    body p fuel f Γ (x,y) (s,h) =
      if b then Run.pure (s,h) else ((s,h),.yield false) := by
  simp only [body,Control.push,test,Code.exec,Term.eval,Slot.get,ok_bind,Binary.eval,he,
    Unary.eval,Run.expect_ok]
  cases b <;> rfl

def Agree (X Y : ℕ → R) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → X i = Y i

theorem scan [Ring R] (law : Family.ExactOps p allow rep f.ops)
    (fuel : ℕ) (s : Stack K Γ) (hv : ∀ j < v.len, Cell rep h v j (X j))
    (hw : ∀ j < v.len, Cell rep h w j (Y j)) (hi : i+n = v.len) :
    ∃ b : Bool, Run.bind ((pair K v w).steps (body p fuel f Γ) n i (s,h)) (yes p fuel f Γ) =
      ((s,h),.yield b) ∧ (b = true ↔ Agree X Y i v.len) := by
  induction n generalizing i with
  | zero =>
    refine ⟨true,rfl,iff_of_true rfl ?_⟩
    intro j hj hk
    omega
  | succ n ih =>
    have hj : i < v.len := by omega
    obtain ⟨x,hx,rx⟩ := hv _ hj
    obtain ⟨y,hy,ry⟩ := hw _ hj
    obtain ⟨b,hb,eq⟩ := law.eql rx ry
    have fetch : (pair K v w).fetch i h = .ok (x,y) :=
      Track.pair_fetch (t := Track.values v) (u := Track.values w) hx hy _
    rw [Track.steps,fetch,Run.expect_ok,step p fuel f s h hb]
    by_cases e : b = true
    · rw [if_pos e,Run.step_next]
      obtain ⟨v',cert,correct⟩ := ih (i := i+1) (by omega)
      refine ⟨v',cert,correct.trans ⟨?_,?_⟩⟩
      · intro h j lo hi
        by_cases hj : i = j
        · exact hj ▸ eq.mp e
        exact h j (by omega) hi
      intro h j lo hi
      exact h j (by omega) hi
    rw [if_neg e,Run.step_yield,Run.bind_yield]
    exact ⟨false,rfl,iff_of_false (by decide) (fun a => e (eq.mpr (a i le_rfl hj)))⟩

def compare (xs ys : Term Γ .view) : Code .boolean Γ :=
  .zip false "x" "y" (.values xs) (.values ys) (test Γ) (.ret (.bool true))

theorem compare_run [Ring R] (law : Family.ExactOps p allow rep f.ops) (fuel : ℕ)
    {xs ys : Term Γ .view} (hx : xs.eval p h f s = .ok v) (hy : ys.eval p h f s = .ok w)
    (he : v.len = w.len) (hv : ∀ j < v.len, Cell rep h v j (X j))
    (hw : ∀ j < w.len, Cell rep h w j (Y j)) :
    ∃ b : Bool, (compare xs ys).run p fuel f s h = (h,.ok b) ∧
      (b = true ↔ ∀ j < v.len, X j = Y j) := by
  have zip : (Source.values xs).zip p h f s (.values ys) = .ok (pair K v w) := by
    simp only [Source.zip,Source.eval,hx,hy,ok_bind,pure,Except.pure]
    exact Track.zip_eq (n := v.len) rfl (congrArg some he.symm)
  obtain ⟨b,e,ok⟩ := scan law fuel s hv (fun j hj => hw j (hj.trans_eq he)) (Nat.zero_add v.len)
  refine ⟨b,?_,by simpa [Agree] using ok⟩
  rw [compare,Code.run,Code.exec,zip,Track.loop_eq (show (pair K v w).count = some v.len from rfl)]
  unfold body yes at e
  rw [e]
  rfl

end Equality
end AtgCheck.Zig.Dense
