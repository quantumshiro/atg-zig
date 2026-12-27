import AtgCheck.ZigDyadTrailing

/-! The internal normalizer on every i256 coefficient and i64
exponent. When the exponent is in range for a public caller, the
only possible failure is that the canonical result does not fit. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

def finish (p : ℕ) (x y : ℤ) : Result Pair := do
  let a ← signed p .w128 x (.err .overflow)
  let b ← (signed p .w64 y >>= fun e => signed p .w32 e (.err .overflow))
  .ok (a,b)

def raw (p : ℕ) (m e : ℤ) : Result Pair :=
  if m = 0 then .ok (0,0)
  else
    let t := trailing 256 m.natAbs
    finish p (m / 2^t) (e+(t:ℤ))

lemma nzCount (hm : SignedFits 256 m) (hz : m ≠ 0) :
    trailing 256 m.natAbs < 256 :=
  trailing_lt (abs256 hm) (Int.natAbs_ne_zero.mpr hz)

abbrev T : Ctx := ("t",.u .w8)::Wide
private def shifted : Term T (I .w128) :=
  .unary (.castI .checked) (.binary .shr s₁ s₀)
private def raised : Term T (I .w32) :=
  .unary (.castI .checked) (.binary (.int .add) s₂ (.unary (.toI .implicit) s₀))
private def narrow : Code D T := .ret (.binary (.dyadic true) shifted raised)

private def body : Code D Wide :=
  .decl (t := .u .w8) "t" false true (.unary (.countU .intCast) (.unary .ctz s₀)) narrow

private theorem shifted_eq (p : ℕ) (f : Links) (m e : ℤ) {t : ℕ} (ht : t < 256) :
    shifted.eval p f (t,m,e,()) = signed p .w128 (m / 2^t) (.err .overflow) := by
  have shift : rightShift 256 m t = .ok (m / 2^t) := if_pos ht
  change (rightShift 256 m t >>= fun v => signed p .w128 v (.err .overflow)) = _
  rw [shift]
  exact ok_bind _ (fun v => signed p .w128 v (.err .overflow))

private def readT : Term T (I .w64) := .unary (.toI .implicit) s₀

private theorem readT_eq (p : ℕ) (f : Links) (m e : ℤ) {t : ℕ} (ht : t < 256) :
    readT.eval p f (t,m,e,()) = .ok (t:ℤ) := by
  rw [readT,Term.eval,Term.eval,ok_bind,Unary.eval]
  exact checked (p := p) (w := .w64) (x := (t:ℤ))
    (by change SignedFits 64 _; unfold SignedFits; omega)

private def addition : Term T (I .w64) := .binary (.int .add) s₂ readT

private theorem addition_eq (p : ℕ) (f : Links) (m e : ℤ) {t : ℕ} (ht : t < 256) :
    addition.eval p f (t,m,e,()) = signed p .w64 (e+(t:ℤ)) := by
  rw [addition,Term.eval,Term.eval,ok_bind,readT_eq p f m e ht,ok_bind,Binary.eval,Integer.eval]
  rfl

private theorem raised_eq (p : ℕ) (f : Links) (m e : ℤ) {t : ℕ} (ht : t < 256) :
    raised.eval p f (t,m,e,()) =
      (signed p .w64 (e+(t:ℤ)) >>= fun v => signed p .w32 v (.err .overflow)) := by
  change (Term.unary (Unary.castI (v := .w32) .checked) addition).eval p f (t,m,e,()) = _
  rw [Term.eval,addition_eq p f m e ht]
  rfl

private theorem narrow_eq (p fuel : ℕ) (f : Links) (m e : ℤ) {t : ℕ} (ht : t < 256) :
    narrow.result p fuel f (t,m,e,()) = finish p (m / 2^t) (e+(t:ℤ)) := by
  simp only [narrow,Code.result_ret,Term.eval,shifted_eq p f m e ht,raised_eq p f m e ht,
    Binary.eval,finish]

theorem normalize_raw (p fuel : ℕ) (f : Links) (e : ℤ) (hm : SignedFits 256 m) :
    normalize.run p fuel f (m,e,()) = raw p m e := by
  have z : signed p .w256 0 = .ok 0 :=
    checked (by change SignedFits 256 0; unfold SignedFits; decide)
  change (Code.guard (.binary (.cmpI .eq) s₀ (.lit 0)) (.ret .dZero) body).result
    p fuel f (m,e,()) = _
  simp only [Code.result_guard_return,Term.eval,Ref.read,ok_bind,Nat.cast_zero,z,
    Binary.eval,Cmp.eval,decide_eq_true_eq,raw]
  by_cases hz : m = 0
  · rw [if_pos hz,if_pos hz]
  have ht := nzCount hm hz
  have ct : check p .w8 (trailing 256 m.natAbs) = .ok (trailing 256 m.natAbs) := if_pos ht
  simp only [if_neg hz,body,Code.result_decl,Term.eval,Ref.read,ok_bind,Unary.eval,
    Cast.failure,Width.bits,ct,narrow_eq p fuel f m e ht]

theorem finish_eq (p : ℕ) (h : Normal (m,e)) (he : SignedFits 64 e) :
    finish p m e = result (value (m,e)) := by
  by_cases a : SignedFits 128 m
  · rw [finish,checked (w := .w128) (p := p) a (.err .overflow),ok_bind,
      checked (w := .w64) (p := p) he,ok_bind]
    by_cases b : SignedFits 32 e
    · rw [checked (w := .w32) (p := p) b (.err .overflow),ok_bind,stored ⟨h,a,b⟩]
    rw [overflow (w := .w32) (p := p) b (.err .overflow),err_bind,
      too_large h (fun hf => b hf.2)]
  rw [finish,overflow (w := .w128) (p := p) a (.err .overflow),err_bind,
    too_large h (fun hf => a hf.1)]

theorem normalize_run (p fuel : ℕ) (f : Links) (hm : SignedFits 256 m)
    (he : SignedFits 33 e) : normalize.run p fuel f (m,e,()) = result (value (m,e)) := by
  rw [normalize_raw p fuel f e hm,raw]
  by_cases hz : m = 0
  · rw [if_pos hz,hz,value_zero,zero]
  rw [if_neg hz]
  exact (finish_eq p (of_odd (odd_last (abs256 hm) hz) _)
    (exponent_room he (nzCount hm hz))).trans (congrArg result (value_div m e 256))

def NormalizeCorrect (proc : Method Wide D) : Prop :=
  ∀ p fuel f (m e : ℤ), SignedFits 256 m →
    let out := proc.run p fuel f (m,e,())
    (SignedFits 64 e → out = raw p m e) ∧
    (SignedFits 33 e → out = result (value (m,e)))

theorem normalize_correct : NormalizeCorrect normalize := by
  intro p fuel f m e hm
  exact ⟨fun _ => normalize_raw p fuel f e hm,normalize_run p fuel f hm⟩

def base (p fuel : ℕ) (f : Links) : Links :=
  { f with normalize := fun m e => normalize.run p fuel f (m,e,()) }

theorem call (p fuel : ℕ) (f : Links) (hm : SignedFits 256 m) (he : SignedFits 33 e) :
    (base p fuel f).normalize m e = result (value (m,e)) := normalize_run p fuel f hm he

end AtgCheck.Zig.Scalar.Dyad
