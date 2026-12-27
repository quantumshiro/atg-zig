import AtgCheck.TagRouteCapacity
import AtgCheck.SubstitutionDigits

/-! The three signed code alphabets of a binary motif. Each channel records its exact local table, scalar exponent and supply widths. The simultaneous low and high flag has an empty alphabet. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Alphabet (Y I : Type) where
  Sym : Type
  [letters : Fintype Sym]
  row : Sym → Y → ℚ
  power : Sym → ℤ
  widths : Sym → I → ℕ

attribute [instance] Alphabet.letters

namespace Alphabet

def eval (A : Alphabet Y I) (x : Y) := ∑ j, (2:ℚ)^A.power j * A.row j x

def empty (Y I : Type) : Alphabet Y I :=
  ⟨Empty,Empty.elim,Empty.elim,Empty.elim⟩

lemma eval_empty (x : Y) : (empty Y I).eval x = 0 := by
  exact sum_eq_zero fun j _ => Empty.elim (show Empty from j)

end Alphabet

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

namespace Picture
variable [Fintype D] {T : Picture D E} {p : Price ℚ X}

variable [Fintype E]
open scoped Pointwise

open Templates Paper
variable [Fintype X] {s r m H L : ℕ}

abbrev AlphabetAt (T : Picture D E) (q m : ℕ) := Alphabet (T.Target q m) (D ⊕ E)

structure Book (T : Picture D E) (q m : ℕ) where
  main : T.AlphabetAt q m
  high : T.AlphabetAt q m
  low : T.AlphabetAt q m

variable {G : T.Book q m}

def Book.pick (G : T.Book q m) (lo hi : Bool) : T.AlphabetAt q m :=
  if lo then (if hi then Alphabet.empty _ _ else G.low) else (if hi then G.high else G.main)

structure Book.Sound (G : T.Book q m) (B : Ball X D E) (s L H : ℕ) (ρ : ℝ) : Prop where
  digits (y : T.Target q m) : Entry L H (margin q s) m (T.task q m y)
    (G.main.eval y) (G.high.eval y) (G.low.eval y)
  count : (Fintype.card G.main.Sym:ℝ) ≤ 2^(ρ*m)
  high_count : Fintype.card G.high.Sym ≤ 2^(margin q s*m)
  low_count : Fintype.card G.low.Sym ≤ 2^(margin q s*m)
  main_uses (j) : T.Uses B q m (T.ports B q m) (G.main.row j) (G.main.widths j)
  high_simple (j) : G.high.widths j = 0 ∧ Simple (T.ports B q m) (G.high.row j)
  low_simple (j) : G.low.widths j = 0 ∧ Simple (T.ports B q m) (G.low.row j)
  exponents (lo hi : Bool) (j : (G.pick lo hi).Sym) :
    |(G.pick lo hi).power j| ≤ ((L+H+margin q s)*m : ℕ)

theorem compile (a : T.Expands B q s m L H ρ) : ∃ G : T.Book q m, G.Sound B s L H ρ := by
  obtain ⟨z,g,l,b⟩ := a
  obtain ⟨Z,iZ,fZ,pZ,cZ,sZ,bZ,z'⟩ := b.ordinary
  obtain ⟨U,iU,fU,pU,cU,sU,bU,g'⟩ := b.high_digits
  obtain ⟨V,iV,fV,pV,cV,sV,bV,l'⟩ := b.low_digits
  choose v hv using fun j => route (sZ j)
  let A : T.AlphabetAt q m := ⟨Z,fZ,pZ,v⟩
  let G : T.AlphabetAt q m := ⟨U,fU,pU,fun _ => 0⟩
  let K : T.AlphabetAt q m := ⟨V,fV,pV,fun _ => 0⟩
  refine ⟨⟨A,G,K⟩,fun y => ?_,cZ,cU,cV,hv,fun j => ⟨rfl,sU j⟩,fun j => ⟨rfl,sV j⟩,?_⟩
  · have e := b.entry y (coeff _)
    rw [z',g',l'] at e
    exact e
  intro lo hi j
  have e : (L+H+margin q s)*m = L*m+margin q s*m+H*m := by ring
  rw [e]
  cases lo <;> cases hi
  · change |pZ j| ≤ _
    have d := bZ j
    rw [abs_le]; omega
  · change |pU j| ≤ _
    have d := bU j
    rw [abs_le]; omega
  · change |pV j| ≤ _
    have d := bV j
    rw [abs_le]; omega
  · exact Empty.elim (show Empty from j)

end Picture
end Motif

end AtgCheck.TagRoute
