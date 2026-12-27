import AtgCheck.ZigTensorTheorems
import AtgCheck.ZigMatrices

/-! Exact scalar specializations for all verified tensor methods.
The result only uses the actual signed, rational, dyadic and modular
implementations, including their checked intermediates. -/
namespace AtgCheck.Zig.Dense.Ten
open Family Mtx

abbrev Claim := {K R : Type} → [Ring R] → ℕ → ℕ → Links K →
  (Stop → Prop) → (K → R → Prop) → Prop

def All (Q : Claim) : Prop :=
  ∀ p fuel : ℕ, 1 < p → p ≤ fuel →
    (∀ {R : Type} [Field R] [CharZero R] w, 2 ≤ w →
      Q p fuel (source (SignedOps.api p fuel w)) Overflow (SignedOps.rep (R := R) w)) ∧
    (∀ l : Scalar.Links, 512 ≤ fuel →
      Q p fuel (source (RationalOps.api p fuel l)) Overflow RationalOps.rep) ∧
    (∀ l : Scalar.Links,
      Q p fuel (source (DyadicOps.api p fuel l)) Overflow DyadicOps.rep) ∧
    (∀ m [Fact (Nat.Prime m)], Fits 32 m → 32 ≤ p →
      Q p fuel (source (Residue.api p fuel m)) Never (Residue.rep m))

theorem specialize (Q : Claim)
    (claim : ∀ {K R : Type} [Ring R] {p fuel : ℕ} {f : Links K}
      {allow : Stop → Prop} {rep : K → R → Prop}, ExactOps p allow rep f.ops →
      CheckedErrors allow → Q p fuel f allow rep) : All Q :=
  fun _ _ hp hf =>
    ⟨fun {_} _ _ _ hw => claim (SignedOps.exact_ops hp hf hw).1 overflow_errors,
     fun l h => claim (RationalOps.exact_ops hp hf h l).1 overflow_errors,
     fun l => claim (DyadicOps.exact_ops hp hf l).1 overflow_errors,
     fun _ _ hm h => claim (Residue.exact_ops h hf hm).1 no_errors⟩

def Specializations : Prop := All @Ten.Exact

theorem specializations : Specializations :=
  specialize @Ten.Exact (fun {_ _} _ {_ fuel _ _ _} => exact_tensors fuel)

end AtgCheck.Zig.Dense.Ten
