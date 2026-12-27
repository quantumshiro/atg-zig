import AtgCheck.ZigMatrixTheorems
import AtgCheck.ZigFamilies

/-! Complete matrix specializations. No primitive methods are
left as user assumptions in these four instantiations. -/
namespace AtgCheck.Zig.Dense.Mtx
open Family

def source {K : Type} (api : API K) : Links K := { ops := api }

def Specializations : Prop :=
  ∀ p fuel : ℕ, 1 < p → p ≤ fuel →
    (∀ {R : Type} [Field R] [CharZero R] w, 2 ≤ w →
      Exact p fuel (source (SignedOps.api p fuel w)) Overflow (SignedOps.rep (R := R) w)) ∧
    (∀ l : Scalar.Links, 512 ≤ fuel →
      Exact p fuel (source (RationalOps.api p fuel l)) Overflow RationalOps.rep) ∧
    (∀ l : Scalar.Links,
      Exact p fuel (source (DyadicOps.api p fuel l)) Overflow DyadicOps.rep) ∧
    (∀ m [Fact (Nat.Prime m)], Fits 32 m → 32 ≤ p →
      Exact p fuel (source (Residue.api p fuel m)) Never (Residue.rep m))

theorem specializations : Specializations :=
  fun _ fuel hp hf =>
    ⟨fun {_} _ _ _ hw => exact_matrices fuel (SignedOps.exact_ops hp hf hw).1 overflow_errors,
     fun l h => exact_matrices fuel (RationalOps.exact_ops hp hf h l).1 overflow_errors,
     fun l => exact_matrices fuel (DyadicOps.exact_ops hp hf l).1 overflow_errors,
     fun _ _ hm h => exact_matrices fuel (Residue.exact_ops h hf hm).1 no_errors⟩

end AtgCheck.Zig.Dense.Mtx
