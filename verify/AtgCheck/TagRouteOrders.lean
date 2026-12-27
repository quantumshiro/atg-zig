import AtgCheck.TagRouteHistogram

/-! Repetition of the motif with arbitrary ordered words. All terms in a histogram have the same supply widths, corrected widths and scalar, while the inner tensor retains their multiplicity. -/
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

open Histogram

abbrev Orders (G : T.Book q m) (n : ℕ) := Fin n → G.Token
def widths (G : T.Book q m) (c : G.Token → ℕ) (e : D ⊕ E) :=
  collect c (fun i => G.wires i e)
def lowWidth (G : T.Book q m) (c : G.Token → ℕ) := collect c G.chargeLo
def highWidth (G : T.Book q m) (c : G.Token → ℕ) := collect c G.chargeHi
def exponent (G : T.Book q m) (c : G.Token → ℕ) := collect c G.shift
def tensor (G : T.Book q m) (u : Fin n → T.Target q m) (c : G.Token → ℕ) :=
  inside (fun j i => G.data i (u j)) c

omit [Fintype X] [Fintype D] [Fintype E] in
lemma orders (w : G.Orders n) :
    G.widths (counts w) = (fun e => ∑ i, G.wires (w i) e) ∧
    G.lowWidth (counts w) = (∑ i, G.chargeLo (w i)) ∧
    G.highWidth (counts w) = (∑ i, G.chargeHi (w i)) ∧
    G.exponent (counts w) = (∑ i, G.shift (w i)) :=
  ⟨funext fun _ => total w _,total w _,total w _,total w _⟩

variable (ok : G.Sound B s L H ρ)
include ok

lemma Sound.eq (u : T.Target q m) :
    T.task q m u = ∑ i, (2:ℚ)^G.shift i * G.data i u := by
  rw [(ok.digits u).identity]
  simp only [Token,Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_bool]
  change _ = ((Alphabet.empty _ _).eval u + G.low.eval u) + (G.high.eval u + G.main.eval u)
  rw [Alphabet.eval_empty]
  ring

theorem Sound.repeat (u : Fin n → T.Target q m) :
    (∏ j, T.task q m (u j)) = ∑ c ∈ domain (Fin n) G.Token, (2:ℚ)^G.exponent c * G.tensor u c := by
  simp_rw [ok.eq]
  exact expand G.shift (fun j i => G.data i (u j))

theorem Sound.integral (u : Fin n → T.Target q m) (c : G.Token → ℕ) :
    ∃ a : ℤ, G.tensor u c = a := by
  choose b hb using fun j i => ok.int i (u j)
  refine ⟨∑ w ∈ (univ : Finset (G.Orders n)).filter (counts · = c), ∏ j, b j (w j),?_⟩
  simp only [tensor,inside,hb,Int.cast_sum,Int.cast_prod]
  refine sum_congr (Finset.ext fun _ => ?_) (fun _ _ => rfl)
  simp

theorem Sound.exponent (w : G.Orders n) :
    |G.exponent (counts w)| ≤ ((L+H+margin q s)*m*n : ℕ) := by
  rw [(orders w).2.2.2]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have a (i : G.Token) : |G.shift i| ≤ ((L+H+margin q s)*m : ℕ) := ok.exponents _ _ _
  simpa [mul_comm] using sum_le_card_nsmul univ (fun i => |G.shift (w i)|) _
    (fun i _ => a (w i))

end Book
end Picture
end Motif

end AtgCheck.TagRoute
