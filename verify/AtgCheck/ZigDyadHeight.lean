import AtgCheck.ZigDyadBound

/-! Source-level ceiling of log₂ |x| and least nonnegative
height. Bounds account for all conversions, including i32.min as
a valid exponent and the optional result for x = 0. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

private def extra : Term A (I .w64) :=
  .binary (.int .add) (.unary (.castI .asTy) (.unary .exponent s₀)) (.lit 128)

private def prev : Term A (U .w128) :=
  .binary (.nat .sub) (.unary .abs (.unary .mantissa s₀)) (.nat 1)

private def zeros : Term A (I .w64) :=
  .unary (.countI .asTy) (.unary .clz prev)

private def nonzero : Code .optional A :=
  .ret (.unary .some (.binary (.int .sub) extra zeros))

private theorem extra_eq (p : ℕ) (f : Links) (hx : Valid x) :
    extra.eval p f (x,()) = .ok (x.2+128) := by
  have h := hx.2.2
  simp [extra,Term.eval,Unary.eval,Ref.read,ok_bind,Binary.eval,Integer.eval,Cast.failure,
    checked (p := p) (w := .w64) (widen32 h),signed128]
  exact checked (p := p) (w := .w64) (by change SignedFits 64 _; unfold SignedFits at *; omega)

private theorem prev_eq (p : ℕ) (f : Links) (hz : x.1 ≠ 0) :
    prev.eval p f (x,()) = .ok (x.1.natAbs-1) := by
  have o : check p .w128 1 = .ok 1 := if_pos (by change 1 < (2:ℕ)^128; decide)
  have h : 1 ≤ x.1.natAbs := Int.natAbs_pos.mpr hz
  simp only [prev,Term.eval,Unary.eval,Ref.read,ok_bind,Binary.eval,Bin.eval,o,if_pos h]

private theorem zeros_eq (p : ℕ) (f : Links) (hz : x.1 ≠ 0) :
    zeros.eval p f (x,()) = .ok (lead x.1:ℤ) := by
  have h := lead_le x.1
  rw [zeros,Term.eval,Term.eval,prev_eq p f hz,ok_bind,Unary.eval,ok_bind,Unary.eval]
  exact checked (p := p) (w := .w64) (x := (lead x.1:ℤ))
    (by change SignedFits 64 _; unfold SignedFits; omega)

private theorem nonzero_eq (p fuel : ℕ) (f : Links) (hx : Valid x) (hz : x.1 ≠ 0) :
    nonzero.result p fuel f (x,()) = .ok (some (top x)) := by
  rw [nonzero,Code.result_ret,Term.eval,Term.eval,extra_eq _ _ hx,ok_bind,
    zeros_eq _ _ hz,ok_bind,Binary.eval,Integer.eval,← top_eq,
    checked (p := p) (w := .w64) (top_bound hx),ok_bind,Unary.eval]

theorem logAbsCeil_run (p fuel : ℕ) (f : Links) (hx : Valid x) :
    logAbsCeil.run p fuel f (x,()) = .ok (ceiling x) := by
  change (Code.guard (.binary (.cmpI .eq) (.unary .mantissa s₀) (.lit 0)) (.ret .null)
    nonzero).result p fuel f (x,()) = _
  simp only [Code.result_guard_return,Term.eval,Ref.read,Unary.eval,ok_bind,Nat.cast_zero,
    signed_zero128,Binary.eval,Cmp.eval,decide_eq_true_eq,ceiling]
  by_cases hz : x.1 = 0
  · rw [if_pos hz,if_pos hz]
  rw [if_neg hz,if_neg hz,nonzero_eq _ _ _ hx hz]

def LogAbsCeilCorrect (proc : Method A .optional) : Prop :=
  ∀ p fuel f (x : Pair), Valid x →
    let out := proc.run p fuel f (x,())
    (out = .ok none ∧ value x = 0) ∨
    ∃ k : ℤ, out = .ok (some k) ∧ SignedFits 64 k ∧ value x ≠ 0 ∧
      ∀ j : ℤ, k ≤ j ↔ |value x| ≤ (2:ℚ)^j

theorem logAbsCeil_correct : LogAbsCeilCorrect logAbsCeil := by
  intro p fuel f x hx
  have h := logAbsCeil_run p fuel f hx
  by_cases hz : x.1 = 0
  · exact .inl ⟨by simpa [ceiling,hz] using h,value_eq_zero.mpr hz⟩
  exact .inr ⟨top x,by simpa [ceiling,hz] using h,top_bound hx,
    value_eq_zero.not.mpr hz,top_iff hx hz⟩

def metrics (p fuel : ℕ) (f : Links) : Links :=
  { f with
    bits := fun x => denominatorBits.run p fuel f (x,())
    ceiling := fun x => logAbsCeil.run p fuel f (x,()) }

private def bits64 : Term A (I .w64) := .unary (.toI .asTy) (.unary .bits s₀)
private def ceiling64 : Term A (I .w64) := .unary .defaultZero (.unary .ceiling s₀)
private def maximum : Term A (I .w64) := .binary (.int .max) bits64 ceiling64

private theorem bits64_eq (p fuel : ℕ) (f : Links) (hx : Valid x) :
    bits64.eval p (metrics p fuel f) (x,()) = .ok ((-x.2).toNat:ℤ) := by
  have b : (metrics p fuel f).bits x = .ok (-x.2).toNat := denominatorBits_run _ _ _ _
  have h := bits_bound hx
  unfold Fits at h
  rw [bits64,Term.eval,Term.eval,Term.eval,ok_bind,Unary.eval]
  change ((metrics p fuel f).bits x >>= fun v =>
    Unary.eval p (metrics p fuel f) (.toI (u := .w32) (v := .w64) .asTy) v) = _
  rw [b,ok_bind,Unary.eval]
  exact checked (p := p) (w := .w64) (x := ((-x.2).toNat:ℤ))
    (by change SignedFits 64 _; unfold SignedFits; omega)

private theorem ceiling64_eq (p fuel : ℕ) (f : Links) (hx : Valid x) :
    ceiling64.eval p (metrics p fuel f) (x,()) = .ok ((ceiling x).getD 0) := by
  have b : (metrics p fuel f).ceiling x = .ok (ceiling x) := logAbsCeil_run _ _ _ hx
  simp only [ceiling64,Term.eval,Ref.read,ok_bind,Unary.eval,b]

theorem height_run (p fuel : ℕ) (f : Links) (hx : Valid x) :
    height.run p fuel (metrics p fuel f) (x,()) = .ok (heightValue x) := by
  change (Code.ret (.unary (.toU (v := .w32) .intCast) maximum)).result p fuel
    (metrics p fuel f) (x,()) = _
  have h := high_bound hx
  rw [Code.result_ret,Term.eval,maximum,Term.eval,bits64_eq _ _ _ hx,ok_bind,
    ceiling64_eq _ _ _ hx,ok_bind,Binary.eval,Integer.eval,ok_bind,Unary.eval]
  exact toUnsigned_eq (m := high x) (w := .w32) (p := p) h.1 (by change Fits 32 _; unfold Fits; omega)

def HeightCorrect (proc : Method A (U .w32)) : Prop :=
  ∀ p fuel f (x : Pair), Valid x →
    ∃ h : ℕ, proc.run p fuel (metrics p fuel f) (x,()) = .ok h ∧ Fits 32 h ∧
      ∀ j : ℕ, h ≤ j ↔ (value x).den ≤ 2^j ∧ |value x| ≤ (2:ℚ)^j

theorem height_correct : HeightCorrect height := by
  intro p fuel f x hx
  have h := high_bound hx
  exact ⟨_,height_run p fuel f hx,by unfold Fits heightValue; omega,height_iff hx⟩

end AtgCheck.Zig.Scalar.Dyad
