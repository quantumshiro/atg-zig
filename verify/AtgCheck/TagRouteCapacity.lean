import AtgCheck.TagRouteStock

/-! Uniform structural format bounds for the binary demand, every single-edge supply and both correction alphabets. Numerical accuracy only changes the large power threshold. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

namespace Picture
variable [Fintype D] {T : Picture D E} {p : Price ℚ X}

variable [Fintype E]
open scoped Pointwise

open Templates Paper
variable [Fintype X] {s r m H L : ℕ}

structure Room (T : Picture D E) (q s : ℕ) : Prop where
  large : ∀ i, T.cap i ≤ q
  rows : Fintype.card D ≤ s
  cost : T.mass ≤ s

def bits (q s : ℕ) := 2*(q*s)
def margin (q s : ℕ) := Templates.margin (bits q s) (bits q s)

abbrev Target (T : Picture D E) (q m : ℕ) := Fin m → Stamp.Pins (T.release q)

def ports (T : Picture D E) (B : Ball X D E) (q m : ℕ) :=
  (Stamp.rim (edge B) (T.release q)).pow m

def task (T : Picture D E) (q m : ℕ) : T.Target q m → ℚ :=
  tpow Stamp.ask m

omit [Fintype X] [Fintype E] [Fintype D] in
lemma coeff (y : T.Target q m) : Coeff 0 (T.task q m y) := by
  simpa [task] using power_coeff (fun x : Stamp.Pins (T.release q) => Stamp.rs_coeff x) m y

omit [Fintype X] [Fintype E] in
lemma Room.target (u : T.Room q s) :
    Fintype.card (Stamp.Pins (T.release q)) ≤ 2^(bits q s) := by
  rw [Stamp.pins_card,bits]
  refine Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_)
  have a := sum_le_card_nsmul univ (T.release q) q (fun i _ => T.release_le q i)
  rw [card_univ,smul_eq_mul,mul_comm] at a
  exact a.trans (Nat.mul_le_mul_left _ u.rows)

omit [Fintype X] [Fintype E] in
lemma Room.stock (u : T.Room q s) (e : D ⊕ E) :
    Fintype.card (Stamp.Pins (T.stock q e)) ≤ 2^(bits q s) := by
  have a (U : Type) [Fintype U] (v : U → ℕ) [iv : Fintype (Stamp.Pins v)] :
      Fintype.card (Stamp.Pins v) = 2^(2*Stamp.qty v) :=
    by convert Stamp.pins_card v using 2
  rw [a Unit (T.stock q e),bits,Stamp.qty,Fintype.sum_unique]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans u.cost))))

omit [Fintype X] [Fintype E] in
lemma Room.offered (u : T.Room q s) (B : Ball X D E) :
    Offered (T.options B q) (bits q s) := by
  rintro _ ⟨e,rfl⟩
  exact ⟨Stamp.Pins (T.stock q e),inferInstance,Stamp.rim (supply B e) (T.stock q e),
    Stamp.ask,Stamp.kit_obj _ _,u.stock e,Stamp.rs_coeff⟩

def Expands (T : Picture D E) (B : Ball X D E) (q s m L H : ℕ) (ρ : ℝ) :=
  ∃ z G l, Valid (T.ports B q m) (T.task q m) (T.options B q) (bits q s) m
    (margin q s*m) (L*m) (H*m) (ρ*m) z G l

theorem template [Nontrivial X] (f : T.Failed B h) (u : T.Room q s)
    (pos : 0 < ρ) (small : ρ ≤ 1) (L H : ℕ) :
    ∀ᶠ m : ℕ in atTop, T.Expands B q s m L H ρ := by
  refine Templates.wire (g:=@Stamp.ask D (T.release q)) u.target Stamp.rs_coeff ?_
    (Set.finite_range _) (u.offered B) ?_ pos small L H
  · change (Stamp.kit (edge B) (T.release q)).obj ≠ 0
    rw [Stamp.kit_obj]
    exact Stamp.bundle_ne _ _
  intro φ a
  obtain ⟨i,b⟩ := spectral f u.large φ a
  refine ⟨_,⟨i,rfl⟩,?_⟩
  change φ (Stamp.kit (edge B) (T.release q)).obj ≤ _
  rwa [Stamp.kit_obj]

end Picture
end Motif

end AtgCheck.TagRoute
