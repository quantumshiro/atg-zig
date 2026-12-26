import AtgCheck.PlaneGap

/-! Self-delimiting keys for the finite dictionary in §10. -/
namespace AtgCheck.Tasks
abbrev Bits := List Bool
variable {α β : Type*}

def Prefix (f : α → Bits) : Prop :=
  ∀ ⦃x y : α⦄ ⦃v w : Bits⦄, f x ++ v = f y ++ w → x=y ∧ v=w

theorem Prefix.inj {f : α → Bits} (p : Prefix f) : Function.Injective f := by
  intro x y h
  exact (p (v:=[]) (w:=[]) (by rw [h])).1

theorem leading (n : ℕ) (nz : n ≠ 0) : ∃ t, n.bits.reverse = true :: t := by
  induction n using Nat.binaryRec' with
  | zero => contradiction
  | bit b m e ih =>
    rw [Nat.bits_append_bit _ _ e,List.reverse_cons]
    by_cases z : m=0
    · subst m
      exact ⟨[],by rw [e rfl]; rfl⟩
    obtain ⟨t,h⟩ := ih z
    exact ⟨t++[b], by rw [h]; rfl⟩

lemma binary_inj {m n : ℕ} (p : m.bits = n.bits) : m=n := by
  have x := Binary.digits_ok m
  rw [p,Binary.digits_ok] at x
  exact_mod_cast x.symm

def unary (n : ℕ) := List.replicate n false ++ [true]
def gamma (n : ℕ) := List.replicate ((n+1).bits.length-1) false ++ (n+1).bits.reverse

theorem unary_prefix : Prefix unary := by
  intro n m v w h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa [unary] using h
    | succ m => simp [unary,List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [unary,List.replicate_succ] at h
    | succ m =>
      simp only [unary,List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      exact ⟨congrArg Nat.succ (ih h).1,(ih h).2⟩

lemma form {n : ℕ} {t : Bits} (h : (n+1).bits.reverse = true::t) :
    gamma n = unary t.length ++ t := by
  have e := congrArg List.length h
  simp only [List.length_reverse,List.length_cons] at e
  simp [gamma,h,e,unary]

theorem gamma_prefix : Prefix gamma := by
  intro n m v w h
  obtain ⟨a,ea⟩ := leading (n+1) (by omega)
  obtain ⟨b,eb⟩ := leading (m+1) (by omega)
  rw [form ea,form eb,List.append_assoc,List.append_assoc] at h
  obtain ⟨e,h⟩ := unary_prefix h
  obtain ⟨z,u⟩ := List.append_inj h e
  rw [z,← eb,List.reverse_inj] at ea
  exact ⟨Nat.succ.inj (binary_inj ea),u⟩

end AtgCheck.Tasks
