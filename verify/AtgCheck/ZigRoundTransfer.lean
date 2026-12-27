import AtgCheck.ZigRationalRound
import AtgCheck.S16Digits

/-! The integer selected by the source method agrees exactly with
the nearest-even real integer used in Section 16's digit proof. -/
namespace AtgCheck.Zig.Scalar.Fraction
open AtgCheck.Transfer

lemma transfer_nearest (q : ℚ) : NearestEven q (Radix.nearest (q:ℝ)) := by
  constructor
  · have h : ((|q-(Radix.nearest (q:ℝ):ℚ)|:ℚ):ℝ) ≤ ((1/2:ℚ):ℝ) := by
      push_cast
      exact Radix.half (q:ℝ)
    exact Rat.cast_le.mp h
  intro tie
  apply Int.even_iff.mpr
  apply Radix.even
  have h := congrArg (fun r : ℚ => (r:ℝ)) tie
  push_cast at h
  exact h

theorem rounded_transfer (q : ℚ) (bits : ℕ) :
    roundedInt q bits = Radix.nearest ((q:ℝ)*2^bits) := by
  have h := (rounded_even q bits).unique (transfer_nearest (q*2^bits))
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using h

def TransferCorrect (proc : Method Bits D) : Prop :=
  ∀ p fuel f (q : ℚ) (bits : ℕ), Representable q → Fits 7 bits →
    proc.run p fuel (Dyad.base p fuel f) (pair q,bits,()) =
      Dyad.result (gridPoint bits (Radix.nearest ((q:ℝ)*2^bits)))

theorem transfer_correct : TransferCorrect roundBinary := by
  intro p fuel f q bits h hb
  rw [roundBinary_run _ _ _ h hb,rounded_transfer]

end AtgCheck.Zig.Scalar.Fraction
