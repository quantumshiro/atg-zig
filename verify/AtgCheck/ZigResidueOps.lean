import AtgCheck.ZigResidueDivision

/-! Link the source dispatch to the checked prime-field operations.
Every arithmetic operation on canonical values succeeds, with a
single exceptional branch for division by zero. A separate theorem
relates the compile-time trial loop to the field hypothesis. -/
namespace AtgCheck.Zig.Family.Residue
variable {p fuel m : ℕ} {x y : ℕ} {a b : ZMod m}

def division (p fuel m : ℕ) (d : Divide) : Divide :=
  fun x y => div.run p fuel (divisionFrame p fuel m d) (x,y,())

lemma divides [Fact m.Prime] (hp : 32 ≤ p) (hf : p ≤ fuel) (hm : Fits 32 m) (d : Divide) :
    ExactDivision Never (rep m) (frame p fuel m (division p fuel m d)).supplied := by
  rintro _ _ a b rfl rfl
  simp only [frame,division,div_correct p fuel m d a b hm hp hf]
  constructor
  · exact fun hz => if_pos hz
  intro hz
  rw [if_neg hz]
  rfl

def nested (p fuel m : ℕ) := division p fuel m (fun _ _ => .error (.trap .badControl))

def api (p fuel m : ℕ) := Ops.methods p fuel (frame p fuel m (nested p fuel m))

theorem exact_ops [Fact m.Prime] (hp : 32 ≤ p) (hf : p ≤ fuel) (hm : Fits 32 m) :
    ExactOps p Never (rep m) (api p fuel m) ∧ ExactDivision Never (rep m) (api p fuel m) := by
  let : Fact (1 < m) := ⟨(Fact.out : m.Prime).one_lt⟩
  have methods := record p fuel m (nested p fuel m)
  have lawful := laws p fuel (nested p fuel m) hm
  exact ⟨Ops.record_ops (by omega) hf methods lawful,
    Ops.record_division p fuel methods lawful (divides hp hf hm _)⟩

theorem field_test (p : ℕ) (hf : 32767 ≤ fuel) (hm : Fits 32 m) :
    Trial.isPrime.run p fuel (base m) (m,()) = .ok true ↔ m.Prime := by
  rw [Trial.isPrime_correct p fuel _ _ hm hf,Except.ok.injEq,decide_eq_true_eq]

def Accepted (p fuel m : ℕ) : Prop :=
  ∃ _ : Fact m.Prime, ExactOps p Never (rep m) (api p fuel m) ∧
    ExactDivision Never (rep m) (api p fuel m)

theorem accepted_iff (hp : 32 ≤ p) (hf : p ≤ fuel) (ht : 32767 ≤ fuel) (hm : Fits 32 m) :
    Trial.isPrime.run p fuel (base m) (m,()) = .ok true ↔ Accepted p fuel m := by
  rw [field_test _ ht hm]
  constructor
  · intro h
    let : Fact m.Prime := ⟨h⟩
    exact ⟨this,exact_ops hp hf hm⟩
  rintro ⟨h,_⟩
  exact h.out

end AtgCheck.Zig.Family.Residue
