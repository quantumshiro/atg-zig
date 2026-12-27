import AtgCheck.ZigGenericPower

/-! A uniform interface theorem for the record specializations.
The checked laws for the concrete methods supply the hypotheses.
All calls in the conclusion go through the source Ops dispatcher. -/
namespace AtgCheck.Zig.Family.Ops
variable {K R : Type} {p fuel : ℕ} {f : Frame K}
variable {allowed : Stop → Prop} {rep : K → R → Prop}

structure Record (f : Frame K) : Prop where
  custom : f.profile.integer = false
  real : f.profile.hasConj = false
  lift : f.profile = .dyadic → ∀ n, f.init n 0 = f.supplied.fromInt n

lemma from_record (p fuel : ℕ) (h : Record f) (n : ℤ) :
    (methods p fuel f).fromInt n = f.supplied.fromInt n := by
  change fromInt.run _ _ _ _ = _
  rw [fromInt_correct,h.custom,if_neg (by decide : false ≠ true)]
  split
  · rename_i eq
    exact h.lift eq n
  rfl

lemma eql_record (p fuel : ℕ) (h : Record f) (x y : K) :
    (methods p fuel f).eql x y = f.supplied.eql x y := by
  change eql.run _ _ _ _ = _
  rw [eql_correct,h.custom,if_neg (by decide : false ≠ true)]

lemma custom_record (p fuel : ℕ) (h : Record f) (x y : K) (op : Arithmetic) :
    op.call (methods p fuel f) x y = op.call f.supplied x y := by
  have eq := binary_correct op p fuel f x y
  rw [h.custom,if_neg (by decide : false ≠ true)] at eq
  cases op <;> exact eq

lemma neg_record (p fuel : ℕ) (h : Record f) (x : K) :
    (methods p fuel f).neg x = f.supplied.neg x := by
  change neg.run _ _ _ _ = _
  rw [neg_correct,h.custom,if_neg (by decide : false ≠ true)]

lemma conj_record (p fuel : ℕ) (h : Record f) (x : K) :
    (methods p fuel f).conj x = .ok x := by
  change conj.run _ _ _ _ = _
  rw [conj_correct,h.real,if_neg (by decide : false ≠ true)]

lemma constants (p fuel : ℕ) (h : Record f) :
    (methods p fuel f).zero = f.supplied.zero ∧ (methods p fuel f).one = f.supplied.one := by
  simp [methods,Frame.zero,Frame.one,h.custom]

structure RecordLaws [Ring R] (allowed : Stop → Prop) (rep : K → R → Prop) (ops : API K) : Prop where
  zero : rep ops.zero 0
  one : rep ops.one 1
  fromInt : ∀ n : ℤ, SignedFits 128 n → Good allowed rep (ops.fromInt n) n
  eql : ∀ {x y : K} {a b : R}, rep x a → rep y b →
    ∃ v : Bool, ops.eql x y = .ok v ∧ (v = true ↔ a = b)
  add : ∀ {x y : K} {a b : R}, rep x a → rep y b → Good allowed rep (ops.add x y) (a+b)
  sub : ∀ {x y : K} {a b : R}, rep x a → rep y b → Good allowed rep (ops.sub x y) (a-b)
  neg : ∀ {x : K} {a : R}, rep x a → Good allowed rep (ops.neg x) (-a)
  mul : Multiplies allowed rep ops.mul

theorem record_ops [Ring R] (hp : 1 < p) (hf : p ≤ fuel)
    (h : Record f) (laws : RecordLaws allowed rep f.supplied) :
    ExactOps p allowed rep (methods p fuel f) := by
  have h1 : rep (methods p fuel f).one 1 := by rw [(constants p fuel h).2]; exact laws.one
  have hm : Multiplies allowed rep (methods p fuel f).mul := by
    intro x y a b hx hy
    rw [show (methods p fuel f).mul x y = f.supplied.mul x y from custom_record p fuel h x y .mul]
    exact laws.mul hx hy
  refine ⟨?_,h1,fun x _ _ => check_correct p fuel f x,?_,?_,?_,?_,?_,hm,
    fun {_} {_} _ => conj_record p fuel h _,?_⟩
  · rw [(constants p fuel h).1]; exact laws.zero
  · intro n hn
    rw [from_record p fuel h]
    exact laws.fromInt n hn
  · intro x y a b hx hy
    rw [eql_record p fuel h]
    exact laws.eql hx hy
  · intro x y a b hx hy
    rw [show (methods p fuel f).add x y = f.supplied.add x y from custom_record p fuel h x y .add]
    exact laws.add hx hy
  · intro x y a b hx hy
    rw [show (methods p fuel f).sub x y = f.supplied.sub x y from custom_record p fuel h x y .sub]
    exact laws.sub hx hy
  · intro x a hx
    rw [neg_record p fuel h]
    exact laws.neg hx
  intro x a n hn hx
  exact methods_pow_good hp hf hn hm h1 hx

theorem record_division [Field R] {errors : Stop → Prop}
    (p fuel : ℕ) (h : Record f) (laws : RecordLaws allowed rep f.supplied)
    (divides : ExactDivision errors rep f.supplied) :
    ExactDivision errors rep (methods p fuel f) := by
  intro x y a b hx hy
  obtain ⟨v,hv,eq⟩ := laws.eql hy laws.zero
  rw [record_div _ _ _ _ h.custom,hv,ok_bind]
  constructor
  · intro hz
    rw [if_pos (eq.mpr hz)]
  intro hz
  rw [if_neg (eq.not.mpr hz)]
  exact (divides hx hy).2 hz

end AtgCheck.Zig.Family.Ops
