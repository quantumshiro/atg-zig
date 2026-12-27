import AtgCheck.TagRouteShelf

/-! Choosing q and the structural supply capacity s uniformly from bounds on the labels and constraints of every ball. -/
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

omit [Fintype X] [Fintype D] [Fintype E] in
lemma large (u : T.Fits h B x) (a : h*b + 3 ≤ q)
    (cap : ∀ i, length B x i ≤ b) (i : D ⊕ E) :
    T.cap i ≤ q := by
  have d := (u i).1.trans (mul_le_mul_of_nonneg_left (cap i) (Nat.cast_nonneg h))
  have e : (T.ticks i:ℝ)+3 ≤ q := by linarith
  exact_mod_cast e

omit [Fintype X] [Fintype E] in
lemma enough (rows : Fintype.card D ≤ s)
    (area : Fintype.card D*q ≤ s) (u : ∀ i, T.cap i ≤ q) :
    T.Room q s := by
  refine ⟨u,rows,?_⟩
  have f (i : D) : T.target i ≤ q := by
    have e : T.target i + 3 ≤ q := u (.inl i)
    omega
  simpa [mass] using (sum_le_card_nsmul univ T.target q (fun i _ => f i)).trans
    (by simpa using area : (univ : Finset D).card • q ≤ s)

end Picture

open Picture
variable [Fintype X] [Fintype D] [Fintype E]
  {s m H L : ℕ} {C : ℝ}

structure Small (B : Ball X D E) (h q s : ℕ) (b : ℝ) : Prop where
  sites : Fintype.card X ≤ s
  pairs : Fintype.card D ≤ s
  links : Fintype.card E ≤ s
  area : Fintype.card D*q ≤ s
  lengths : ∀ i, B.length i ≤ b
  rise : h*b + 3 ≤ q

abbrev drawing (B : Ball X D E) (h : ℕ) (x : D → ℝ) :=
  take (Chart.view B) h (Chart.decode x)

lemma Small.room (a : Small B h q s b) (p : 0 < h)
    (y0 : 0 ≤ y) (cap : ∀ i, y i ≤ b) : (drawing B h y).Room q s := by
  have d : (drawing B h y).Fits h (Chart.view B) (Chart.decode y) :=
    Chart.fit y0 y0 p (fun _ => by rw [sub_self,abs_zero]; positivity)
  refine enough (by simpa [Chart.Id] using a.pairs) (by simpa [Chart.Id] using a.area)
    (large d a.rise ?_)
  rintro (_|_)
  · exact cap _
  exact a.lengths _

end Motif

end AtgCheck.TagRoute
