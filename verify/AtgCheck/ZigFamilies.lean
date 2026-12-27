import AtgCheck.ZigSignedOps
import AtgCheck.ZigFractionOps
import AtgCheck.ZigDyadicOps
import AtgCheck.ZigResidueOps

/-! Uniform exact-scalar interface at the four concrete factory
specializations used by the matrix and tensor algorithms. -/
namespace AtgCheck.Zig.Family

def Specializations : Prop :=
  ∀ p fuel : ℕ, 1 < p → p ≤ fuel →
    (∀ {R : Type} [Field R] [CharZero R] w, 2 ≤ w →
      ExactOps p Overflow (SignedOps.rep (R := R) w) (SignedOps.api p fuel w) ∧
      ExactDivision (DivisionError Overflow) (SignedOps.rep (R := R) w) (SignedOps.api p fuel w)) ∧
    (∀ l : Scalar.Links, 512 ≤ fuel →
      ExactOps p Overflow RationalOps.rep (RationalOps.api p fuel l) ∧
      ExactDivision Overflow RationalOps.rep (RationalOps.api p fuel l)) ∧
    (∀ l : Scalar.Links,
      ExactOps p Overflow DyadicOps.rep (DyadicOps.api p fuel l) ∧
      ExactDivision (DivisionError Overflow) DyadicOps.rep (DyadicOps.api p fuel l)) ∧
    (∀ m, Fits 32 m → 32 ≤ p → 32767 ≤ fuel →
      (Trial.isPrime.run p fuel (Residue.base m) (m,()) = .ok true ↔
        Residue.Accepted p fuel m)) ∧
    (∀ m [Fact (Nat.Prime m)], Fits 32 m → 32 ≤ p →
      ExactOps p Never (Residue.rep m) (Residue.api p fuel m) ∧
      ExactDivision Never (Residue.rep m) (Residue.api p fuel m))

theorem specializations : Specializations :=
  fun _ _ hp hf =>
    ⟨fun {_} _ _ _ hw => SignedOps.exact_ops hp hf hw,
     fun l h => RationalOps.exact_ops hp hf h l,
     fun l => DyadicOps.exact_ops hp hf l,
     fun _ hm h t => Residue.accepted_iff h hf t hm,
     fun _ _ hm h => Residue.exact_ops h hf hm⟩

end AtgCheck.Zig.Family
