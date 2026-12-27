import AtgCheck.TagRouteBook

/-! Lengths for every row of all three alphabets. Correction terms supply zero wires, with the same reduction as an ordinary digit or better. -/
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

variable {G : T.Book q m}

namespace Book

abbrev Token (G : T.Book q m) := Σ f : Bool × Bool, (G.pick f.1 f.2).Sym
def wires (G : T.Book q m) (i : G.Token) := (G.pick i.1.1 i.1.2).widths i.2
def shift (G : T.Book q m) (i : G.Token) := (G.pick i.1.1 i.1.2).power i.2
def chargeLo (G : T.Book q m) (i : G.Token) := if i.1.1 then q*m else 0
def chargeHi (G : T.Book q m) (i : G.Token) := if i.1.2 then q*m else 0
def data (G : T.Book q m) (i : G.Token) := (G.pick i.1.1 i.1.2).row i.2

omit [Fintype D] [Fintype E] in
lemma signed_integer {Y Z : Type} [Fintype Z] {A : Tensor.Layout X Z}
    {C : Tensor.Layout X Y} {w : Z → ℚ} {a : Maps A C} (g : a.Signed)
    (h : ∀ z, Coeff 0 (w z)) (y : Y) : ∃ k : ℤ, a.run w y = k :=
  (Maps.signed_value g h Nat.lt_two_pow_self.le y).whole

variable (ok : G.Sound B s L H ρ)
include ok

lemma Sound.wires (i : G.Token) : T.Packed q m (G.wires i) ∨ G.wires i = 0 := by
  rcases i with ⟨⟨_|_,_|_⟩,j⟩
  · exact .inl (ok.main_uses j).1
  · exact .inr (ok.high_simple j).1
  · exact .inr (ok.low_simple j).1
  exact Empty.elim (show Empty from j)

lemma Sound.size (i : G.Token) (e : D ⊕ E) : G.wires i e ≤ q*T.mass*m := by
  rcases ok.wires i with w | z
  · exact w.bits _
  rw [z]
  exact Nat.zero_le _

lemma Sound.int (i : G.Token) (y : T.Target q m) : ∃ a : ℤ, G.data i y = a := by
  have c {g : T.Target q m → ℚ} (v : Simple (T.ports B q m) g) : ∃ a : ℤ, g y = a := by
    obtain ⟨f,_,b,h⟩ := v
    rw [h]
    exact (Coeff.prod_zero (fun j => b j y)).whole
  rcases i with ⟨⟨_|_,_|_⟩,j⟩
  · obtain ⟨u,w,r⟩ := (ok.main_uses j).2
    change ∃ a : ℤ, G.main.row j y = a
    rw [← r]
    exact signed_integer w Stamp.rs_coeff y
  · exact c (ok.high_simple j).2
  · exact c (ok.low_simple j).2
  exact Empty.elim (show Empty from j)

lemma Sound.cost (i : G.Token) (f : T.Failed B h)
    (u : T.Fits h B x) (large : ∀ e, T.cap e ≤ q) :
    travel B x (G.wires i) + (q:ℝ)*m/h ≤ m*T.value q x := by
  rcases ok.wires i with w | z
  · exact w.travel f u large
  rw [z,travel]
  simp only [Pi.zero_apply,Nat.cast_zero,zero_mul,sum_const_zero,zero_add]
  rw [value_eq,div_le_iff₀ (by exact_mod_cast f.pos)]
  have g : 1 ≤ h*T.bill x :=
    le_trans (show 1 ≤ (T.mass:ℝ) by exact_mod_cast (show 1 ≤ T.mass by linarith [f.mass]))
      (floor_mass u)
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ (m:ℝ)*q by positivity)]

end Book
end Picture
end Motif

end AtgCheck.TagRoute
