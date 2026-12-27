import AtgCheck.TagRouteCodes

/-! Injective flag and payload code for every symbol, plus the structural upper bound on correction transmission for the weighted cutoff. -/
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

open Codes
def width (ρ : ℝ) (q s m : ℕ) (f : Bool × Bool) :=
  if f.1 || f.2 then margin q s*m else ⌈ρ*m⌉₊

abbrev Signal (ρ : ℝ) (q s m : ℕ) := Σ f : Bool × Bool, Word (width ρ q s m f)

theorem Sound.encode (g : G.Sound B s L H ρ) :
    ∃ e : G.Token ↪ Signal ρ q s m, ∀ i, (e i).1 = i.1 := by
  have all (f : Bool × Bool) :
      Nonempty ((G.pick f.1 f.2).Sym ↪ Word (width ρ q s m f)) := by
    rcases f with ⟨_|_,_|_⟩
    · exact Codes.ordinary g.count
    · exact Codes.encode g.high_count
    · exact Codes.encode g.low_count
    exact ⟨⟨Empty.elim,fun i => Empty.elim i⟩⟩
  let e f := Classical.choice (all f)
  refine ⟨⟨fun i => ⟨i.1,e i.1 i.2⟩,?_⟩,fun _ => rfl⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have c : i = j := congrArg Sigma.fst h
  subst j
  exact congrArg (Sigma.mk i) ((e i).injective (eq_of_heq (Sigma.mk.inj h).2))

omit [Fintype X] [Fintype D] [Fintype E] in
lemma charge (G : T.Book q m) (i : G.Token) (hq : 0 < q) :
    2 + width ρ q s m i.1 ≤ base m ρ + margin q s*(G.chargeLo i+G.chargeHi i) := by
  have u := Nat.mul_le_mul_left (margin q s)
    (show m ≤ q*m from Nat.le_mul_of_pos_left _ hq)
  rcases i with ⟨⟨_|_,_|_⟩,j⟩ <;> simp [chargeLo,chargeHi,width,base,Nat.mul_add] <;> omega

lemma Sound.paid {C : ℝ} (g : G.Sound B s L H ρ) (f : T.Failed B h)
    (u : T.Fits h B x) (room : T.Room q s) (hq : 0 < q)
    (fee : C*base m ρ ≤ m/(2*(h:ℝ))) (i : G.Token) :
    travel B x (G.wires i) + C*base m ρ + (q:ℝ)*m/(2*h) ≤ m*T.value q x := by
  have a := Codes.bill hq fee
  have d := g.cost i f u room.large
  rw [show (q:ℝ)*m/(2*h) = (q:ℝ)*m/h/2 by ring] at a ⊢
  linarith only [d,a]

end Book
end Picture
end Motif

end AtgCheck.TagRoute
