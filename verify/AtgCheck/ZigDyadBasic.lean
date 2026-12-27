import AtgCheck.ZigDyadNormalize

/-! All-input refinement for dyadic construction, powers of two,
negation and equality. Even a valid i128 minimum constructor input
is normalized before checking whether its exponent still fits. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}
variable {Γ : Ctx} {s : Store Γ} {f : Links}

lemma pad (h : SignedFits 32 e) : SignedFits 33 e := by
  unfold SignedFits at *
  omega

theorem promote {a : Term Γ (I .w32)} (mode : Cast)
    (ha : a.eval p f s = .ok e) (he : SignedFits 32 e) :
    (Term.unary (Unary.castI (v := .w64) mode) a).eval p f s = .ok e := by
  rw [Term.eval,ha,ok_bind,Unary.eval]
  exact checked (w := .w64) (p := p) (widen32 he) mode.failure

theorem call_normalize {a : Term Γ (I .w256)} {b : Term Γ (I .w64)} {qual : Bool}
    (ha : a.eval p (base p fuel f) s = .ok m) (hb : b.eval p (base p fuel f) s = .ok e)
    (hm : SignedFits 256 m) (he : SignedFits 33 e) :
    (Term.binary (.normalize qual) a b).eval p (base p fuel f) s = result (value (m,e)) := by
  rw [Term.eval,ha,ok_bind,hb,ok_bind,Binary.eval]
  exact call p fuel f hm he

theorem init_run (p fuel : ℕ) (f : Links) (hm : SignedFits 128 m) (he : SignedFits 32 e) :
    init.run p fuel (base p fuel f) (m,e,()) = result (value (m,e)) := by
  rw [init,Method.result]
  change (Code.ret _).result _ _ _ _ = _
  rw [Code.result_ret]
  exact call_normalize (Fraction.promote _ rfl hm) (promote _ rfl he)
    (widen128 hm).fits (pad he)

def InitCorrect (proc : Method ME D) : Prop :=
  ∀ p fuel f (m e : ℤ), SignedFits 128 m → SignedFits 32 e →
    proc.run p fuel (base p fuel f) (m,e,()) = result (value (m,e))

theorem init_correct : InitCorrect init := by
  intro p fuel f m e hm he
  exact init_run p fuel f hm he

def Pow2Correct (proc : Method E D) : Prop :=
  ∀ p fuel f (e : ℤ), SignedFits 32 e →
    proc.run p fuel f (e,()) = result ((2:ℚ)^e)

theorem pow2_correct : Pow2Correct pow2 := by
  intro p fuel f e he
  have h : result ((2:ℚ)^e) = .ok (1,e) :=
    success.mpr ⟨⟨of_odd odd_one e,by change SignedFits 128 1; unfold SignedFits; decide,he⟩,by simp [value]⟩
  have one : signed p .w128 1 = .ok 1 :=
    checked (by change SignedFits 128 1; unfold SignedFits; decide)
  simp [pow2,Method.result,Code.result_ret,Term.eval,ok_bind,one,Binary.eval,Ref.read,h]

theorem negate_valid (h : Valid x) : Valid (-x.1,x.2) := by
  refine ⟨?_,h.safe.neg.fits,h.2.2⟩
  by_cases hz : x.1 = 0
  · simp [Normal,hz,h.1.zero hz]
  exact of_odd (h.1.odd hz).neg x.2

theorem neg_run (p fuel : ℕ) (f : Links) (h : Valid x) :
    neg.run p fuel f (x,()) = .ok (-x.1,x.2) := by
  have s := checked (w := .w128) (p := p) h.safe.neg.fits (.err .overflow)
  simp only [neg,Method.result,Code.result_ret,Term.eval,Ref.read,ok_bind,Unary.eval,
    Binary.eval,s]

theorem neg_result (h : Valid x) : result (-value x) = .ok (-x.1,x.2) :=
  success.mpr ⟨negate_valid h,by simp [value]⟩

def NegCorrect (proc : Method A D) : Prop :=
  ∀ p fuel f (x : Pair), Valid x → proc.run p fuel f (x,()) = result (-value x)

theorem neg_correct : NegCorrect neg := by
  intro p fuel f x h
  exact (neg_run _ _ _ h).trans (neg_result h).symm

def EqlCorrect (proc : Method AB B) : Prop :=
  ∀ p fuel f (x y : Pair), Normal x → Normal y →
    proc.run p fuel f (x,y,()) = .ok (decide (value x = value y))

theorem eql_correct : EqlCorrect eql := by
  intro p fuel f x y hx hy
  by_cases hm : x.1 = y.1
  · simp [eql,Method.result,Code.result_ret,Term.eval,Ref.read,ok_bind,Unary.eval,Binary.eval,
      Cmp.eval,unique hx hy,Prod.ext_iff,hm]
  simp [eql,Method.result,Code.result_ret,Term.eval,Ref.read,ok_bind,Unary.eval,Binary.eval,
    Cmp.eval,unique hx hy,Prod.ext_iff,hm]
  rfl

end AtgCheck.Zig.Scalar.Dyad
