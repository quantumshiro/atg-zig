import AtgCheck.ZigResidueInt

/-! Every promoted intermediate of the u32 residue methods fits in
i128. The final reduction recovers the canonical representative in
ZMod, including negative differences and negative inputs. -/
namespace AtgCheck.Zig.Family.Residue
variable {p fuel m : ℕ} {x y : ℕ} {a b : ZMod m}

lemma promoted (op : Arithmetic) (hx : Fits 32 x) (hy : Fits 32 y) :
    SignedFits 128 (op.eval x y) := by
  unfold Fits at hx hy
  have h := Nat.mul_lt_mul_of_lt_of_lt hx hy
  unfold SignedFits
  cases op <;> simp only [Arithmetic.eval,← Int.natCast_mul] <;> omega

lemma opposite (h : Fits 32 x) : SignedFits 128 (-(x:ℤ)) := by
  unfold Fits at h
  unfold SignedFits
  omega

def operation (a b : ZMod m) : Arithmetic → ZMod m
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

lemma reduce [NeZero m] (op : Arithmetic) (a b : ZMod m) :
    ((op.eval a.val b.val : ℤ) : ZMod m) = operation a b op := by
  cases op <;> simp [operation,Arithmetic.eval]

lemma widen {Γ : Env} {f : Frame ℕ} {s : Stack ℕ Γ}
    (i : Slot Γ .field) (showCast : Bool) (h : Fits 32 (i.get s)) :
    (Term.unary (.asI showCast) (.unary .residue (.get i))).eval p f s =
      .ok (i.get s : ℤ) := by
  have h₀ : (Term.unary .residue (.get i)).eval p f s = .ok (i.get s) := rfl
  rw [unary _ h₀,Unary.eval]
  exact signed_raw p h

lemma binary_body (p fuel : ℕ) (f : Frame ℕ) (op : Arithmetic)
    (hx : Fits 32 x) (hy : Fits 32 y) :
    (binary op).run p fuel f (x,y,()) = f.primeInt (op.eval x y) := by
  unfold binary Method.run
  rw [Code.result_ret]
  have h₁ := widen (Γ := AB) (p := p) (f := f) (s := (x,y,())) .here true hx
  have h₂ := widen (Γ := AB) (p := p) (f := f) (s := (x,y,())) (.next .here) false hy
  have h₃ := operands (.int op) h₁ h₂
  simp only [Slot.get] at h₃
  rw [Binary.eval,Scalar.checked (show SignedFits (Width.w128.bits p) (op.eval x y) from
    promoted op hx hy)] at h₃
  exact unary .primeInt h₃

def BinaryCorrect (op : Arithmetic) (proc : Method AB .field) : Prop :=
  ∀ p fuel m [NeZero m] (a b : ZMod m), Fits 32 m →
    proc.run p fuel (linked p fuel m) (a.val,b.val,()) = .ok (operation a b op).val

theorem binary_correct (op : Arithmetic) : BinaryCorrect op (binary op) := by
  intro p fuel m ne a b hm
  rw [binary_body _ _ _ _ (val_width hm a) (val_width hm b),int_call p fuel hm,reduce]

def AddCorrect := BinaryCorrect .add
def SubCorrect := BinaryCorrect .sub
def MulCorrect := BinaryCorrect .mul

theorem add_correct : AddCorrect add := binary_correct .add
theorem sub_correct : SubCorrect sub := binary_correct .sub
theorem mul_correct : MulCorrect mul := binary_correct .mul

lemma neg_body (p fuel : ℕ) (f : Frame ℕ) (hx : Fits 32 x) :
    neg.run p fuel f (x,()) = f.primeInt (-(x:ℤ)) := by
  unfold neg Method.run
  rw [Code.result_ret]
  have h₁ := widen (Γ := A) (p := p) (f := f) (s := (x,())) .here true hx
  have h₂ := unary .negateI h₁
  simp only [Slot.get] at h₂
  rw [Unary.eval,Scalar.checked (show SignedFits (Width.w128.bits p) (-(x:ℤ)) from
    opposite hx)] at h₂
  exact unary .primeInt h₂

def NegCorrect (proc : Method A .field) : Prop :=
  ∀ p fuel m [NeZero m] (a : ZMod m), Fits 32 m →
    proc.run p fuel (linked p fuel m) (a.val,()) = .ok (-a).val

theorem neg_correct : NegCorrect neg := by
  intro p fuel m ne a hm
  rw [neg_body _ _ _ (val_width hm a),int_call p fuel hm]
  simp

end AtgCheck.Zig.Family.Residue
