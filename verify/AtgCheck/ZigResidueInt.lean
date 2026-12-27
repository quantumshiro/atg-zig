import AtgCheck.ZigGenericRecords
import AtgCheck.ZigTrialPrime
import Mathlib.Data.ZMod.Basic

/-! Exact interpretation of PrimeField's single u32 field as the
canonical representative of an element of ZMod. Reduction, equality
and the widened arithmetic need only a nonzero modulus. -/
namespace AtgCheck.Zig.Family.Residue
variable {p fuel m : ℕ} {x y : ℕ} {a b : ZMod m}

def base (m : ℕ) : Frame ℕ where
  profile := .record false
  supplied := { zero := 0, one := 1 }
  modulus := m

def linked (p fuel m : ℕ) : Frame ℕ :=
  { base m with primeInt := fun x => int.run p fuel (base m) (x,()) }

lemma asSigned (h : Fits 32 x) : SignedFits 128 x := by
  unfold SignedFits
  unfold Fits at h
  omega

lemma signed_raw (p : ℕ) (h : Fits 32 x) : signed p .w128 (x:ℤ) = .ok (x:ℤ) :=
  Scalar.checked (p := p) (w := .w128) (asSigned h)

lemma val_width [NeZero m] (hm : Fits 32 m) (a : ZMod m) : Fits 32 a.val :=
  (ZMod.val_lt a).trans hm

lemma reduction [NeZero m] (p : ℕ) (hm : Fits 32 m) (n : ℤ) :
    Scalar.toUnsigned p .w32 (n % (m:ℤ)) = .ok (n : ZMod m).val := by
  have h : ((n:ZMod m).val:ℤ) = n % m := ZMod.val_intCast n
  rw [← h,Scalar.toUnsigned,if_neg (Int.natCast_nonneg _).not_gt,Int.toNat_natCast]
  exact if_pos (val_width hm _)

section
variable {Γ : Env} {α β γ : TypeTag} {f : Frame ℕ} {s : Stack ℕ Γ}

theorem unary {x : Term Γ α} {v : Value ℕ α} (op : Unary α β)
    (hx : x.eval p f s = .ok v) :
    (Term.unary op x).eval p f s = op.eval p f v := by
  rw [Term.eval,hx,ok_bind]

theorem operands {x : Term Γ α} {y : Term Γ β} {u : Value ℕ α} {v : Value ℕ β}
    (op : Binary α β γ) (hx : x.eval p f s = .ok u) (hy : y.eval p f s = .ok v) :
    (Term.binary op x y).eval p f s = op.eval p f u v := by
  rw [Term.eval,hx,ok_bind,hy,ok_bind]
end

lemma int_body (p fuel : ℕ) (f : Frame ℕ) (n : ℤ)
    (hp : (0:ℤ) < f.modulus) (hm : Fits 32 f.modulus) :
    int.run p fuel f (n,()) = Scalar.toUnsigned p .w32 (n % (f.modulus:ℤ)) := by
  unfold int Method.run
  rw [Code.result_ret]
  have h₁ : (Term.unary (.asI false) .modulus : Term N _).eval p f (n,()) =
      .ok (f.modulus:ℤ) := by
    have h₀ : (Term.modulus : Term N _).eval p f (n,()) = .ok f.modulus := rfl
    rw [unary _ h₀,Unary.eval]
    exact signed_raw p hm
  have h₂ : (Term.get .here : Term N .integer).eval p f (n,()) = .ok n := rfl
  have h₃ := operands .mod h₂ h₁
  rw [Binary.eval,Scalar.Integer.eval,if_neg hp.not_ge] at h₃
  exact unary .record h₃

theorem int_run [NeZero m] (p fuel : ℕ) (hm : Fits 32 m) (n : ℤ) :
    int.run p fuel (base m) (n,()) = .ok (n : ZMod m).val := by
  have hp : (0:ℤ) < m := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  exact (int_body p fuel (base m) n hp hm).trans (reduction p hm n)

def IntCorrect (proc : Method N .field) : Prop :=
  ∀ p fuel m [NeZero m] (n : ℤ), Fits 32 m → SignedFits 128 n →
    proc.run p fuel (base m) (n,()) = .ok (n : ZMod m).val

theorem int_correct : IntCorrect int := by
  intro p fuel m ne n hm _
  exact int_run p fuel hm n

theorem int_call [NeZero m] (p fuel : ℕ) (hm : Fits 32 m) (n : ℤ) :
    (linked p fuel m).primeInt n = .ok (n : ZMod m).val := by
  simpa only [linked] using int_run p fuel hm n

def EqlCorrect (proc : Method AB .boolean) : Prop :=
  ∀ p fuel m [NeZero m] (a b : ZMod m), Fits 32 m →
    ∃ v : Bool, proc.run p fuel (linked p fuel m) (a.val,b.val,()) = .ok v ∧ (v = true ↔ a = b)

theorem eql_correct : EqlCorrect eql := by
  intro p fuel m ne a b _
  refine ⟨decide (a.val = b.val),rfl,?_⟩
  rw [decide_eq_true_eq,(ZMod.val_injective m).eq_iff]

end AtgCheck.Zig.Family.Residue
