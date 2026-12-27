import AtgCheck.ZigRationalMultiple

/-! Composition of the two conversion methods. Each direction
assumes representability in the source record and precisely the
mathematical condition needed in the destination. -/
namespace AtgCheck.Zig.Scalar

def RoundTrips (toDyadic : Method Fraction.A D) (toRational : Method Dyad.A Q) : Prop :=
  ∀ p fuel f,
    (∀ q : ℚ, Fraction.Representable q → Dyad.Exact q →
      ∃ z : Pair, toDyadic.run p fuel (Fraction.initLinks p fuel f) (Fraction.pair q,()) = .ok z ∧
        toRational.run p fuel (Fraction.foundations p fuel f) (z,()) = .ok (Fraction.pair q)) ∧
    (∀ z : Pair, Dyad.Valid z → Fraction.Representable (Dyad.value z) →
      ∃ q : Pair, toRational.run p fuel (Fraction.foundations p fuel f) (z,()) = .ok q ∧
        toDyadic.run p fuel (Fraction.initLinks p fuel f) (q,()) = .ok z)

theorem round_trips : RoundTrips Fraction.toDyadic Dyad.toRational := by
  intro p fuel f
  refine ⟨fun _ => Fraction.round_trip p fuel f,fun z hz hq => ?_⟩
  exact ⟨Fraction.pair (Dyad.value z),
    (Dyad.toRational_correct p fuel f z hz).trans ((Fraction.success _ _).mpr ⟨hq,rfl⟩),
    (Fraction.toDyadic_run p fuel f hq).trans (Fraction.dyadic_success.mpr ⟨hz,rfl⟩)⟩

end AtgCheck.Zig.Scalar
