import AtgCheck.ZigNormalizeRaw

/-! On the argument domain reached from public rational operations,
normalization cannot trap. An overflow is exactly a failure to store
the reduced numerator or positive denominator in i128. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
theorem overflow {w : Width} {p : ℕ} {x : ℤ} (h : ¬ SignedFits (w.bits p) x)
    (e : Stop := .trap .overflow) : signed p w x e = .error e := if_neg h

namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

def shrink (p : ℕ) (x y : ℤ) : Result Pair := do
  let a ← signed p .w128 x (.err .overflow)
  let b ← signed p .w128 y (.err .overflow)
  .ok (a,b)

theorem shrink_eq (p : ℕ) (q : ℚ) :
    shrink p q.num (q.den : ℤ) = result q := by
  by_cases a : SignedFits 128 q.num
  · rw [shrink,checked (w := .w128) (p := p) a (.err .overflow),ok_bind]
    by_cases b : SignedFits 128 (q.den : ℤ)
    · rw [checked (w := .w128) (p := p) b (.err .overflow),ok_bind,result,
        if_pos (show Representable q from ⟨a,b⟩)]
      rfl
    have e : signed p .w128 (q.den : ℤ) (.err .overflow) =
        .error (.err .overflow) := overflow (p := p) (w := .w128) b (.err .overflow)
    rw [e,err_bind,result,if_neg (fun h : Representable q => b h.2)]
  have e : signed p .w128 q.num (.err .overflow) = .error (.err .overflow) :=
    overflow (p := p) (w := .w128) a (.err .overflow)
  rw [shrink,e,err_bind,result,if_neg (fun h : Representable q => a h.1)]

theorem quotient_safe (p : ℕ) (h : Safe 256 x) (hd : d ≠ 0) :
    rawQuotient p x d = signed p .w128 (x.tdiv d) (.err .overflow) := by
  rw [rawQuotient,Integer.eval,if_neg hd,checked (p := p) (w := .w256) (h.tdiv d).fits]
  exact ok_bind _ (fun t => signed p .w128 t (.err .overflow))

theorem signed_common (p : ℕ) (n : ℤ) (hd : Safe 256 d) (h : d ≠ 0) :
    (if d < 0 then signed p .w256 (-(Int.gcd n d : ℤ)) else .ok (Int.gcd n d : ℤ)) =
      .ok (divisor n d) := by
  unfold divisor
  split
  · exact checked (w := .w256) (p := p) (gcd_safe hd h n).neg.fits
  rfl

theorem raw_safe (p : ℕ) (hn : Safe 256 n) (hd : Safe 256 d) :
    raw p n d = fraction n d := by
  by_cases h : d = 0
  · rw [raw,if_pos h,fraction,if_pos h]
  rw [raw,if_neg h,fraction,if_neg h]
  by_cases a : n = 0
  · rw [if_pos a,a,Rat.zero_divInt,zero]
  rw [if_neg a,checked (p := p) (w := .w256) (gcd_safe hd h n).fits,ok_bind,
    signed_common p n hd h,ok_bind,quotient_safe p hn (divisor_ne h n),
    quotient_safe p hd (divisor_ne h n),numerator h,denominator h]
  exact shrink_eq p (Rat.divInt n d)

theorem normalized_run (p : ℕ) (f : Links) (enough : 512 ≤ fuel)
    (hn : Safe 256 n) (hd : Safe 256 d) :
    normalized.run p fuel (foundations p fuel f) (n,d,()) = fraction n d :=
  (normalized_raw p f enough hn.fits hd.fits).trans (raw_safe p hn hd)

def NormalizedCorrect (m : Method Wide Q) : Prop :=
  ∀ p fuel f (n d : ℤ), 512 ≤ fuel →
    let out := m.run p fuel (foundations p fuel f) (n,d,())
    (SignedFits 256 n → SignedFits 256 d → out = raw p n d) ∧
    (Safe 256 n → Safe 256 d → out = fraction n d)

theorem normalized_correct : NormalizedCorrect normalized := by
  intro p fuel f n d enough
  exact ⟨normalized_raw p f enough,normalized_run p f enough⟩

def links (p fuel : ℕ) (f : Links) : Links :=
  { foundations p fuel f with
    normalized := fun n d => normalized.run p fuel (foundations p fuel f) (n,d,()) }

theorem call (p : ℕ) (f : Links) (enough : 512 ≤ fuel) (hn : Safe 256 n) (hd : Safe 256 d) :
    (links p fuel f).normalized n d = fraction n d := normalized_run p f enough hn hd

end Fraction
end AtgCheck.Zig.Scalar
