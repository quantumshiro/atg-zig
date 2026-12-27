import AtgCheck.TagRouteRuns

/-! A scan computes a position within the digit run and a multiple of b preceding it. The resulting slots increase strictly and no packet contains distinct aligned digits. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Radix
open Packing
variable {L q d b m g a r : ℕ}

namespace Runs
variable (f : Fin q → Fin d)

def offset (b : ℕ) (j : Fin q) := before f b (f j)*b + (rank f j).val

lemma inside (p : 0 < b) (j : Fin q) :
    offset f b j < (before f b (f j)+packs f b (f j))*b := by
  rw [offset,add_mul]
  exact Nat.add_lt_add_left ((rank f j).isLt.trans_le (cover _ p)) _

lemma align (p : 0 < b) (j : Fin q) :
    before f b (f j) ≤ offset f b j / b ∧
      offset f b j / b < before f b (f j) + packs f b (f j) :=
  ⟨(Nat.le_div_iff_mul_le p).mpr (Nat.le_add_right ..),
    (Nat.div_lt_iff_lt_mul p).mpr (inside f p j)⟩

lemma bound (p : 0 < b) (j : Fin q) : offset f b j < (slots q b+d)*b :=
  (inside f p j).trans_le (Nat.mul_le_mul_right _ ((endAt f b _).trans (limit f p)))

lemma separated (p : 0 < b) {i j : Fin q} (e : f i < f j) :
    offset f b i / b < offset f b j / b :=
  ((align f p i).2.trans_le (previous f e)).trans_le (align f p j).1

lemma homogeneous (p : 0 < b) {i j : Fin q}
    (e : offset f b i / b = offset f b j / b) : f i = f j := by
  rcases lt_trichotomy (f i) (f j) with a|a|a
  · exact False.elim ((separated f p a).ne e)
  · exact a
  exact False.elim ((separated f p a).ne e.symm)

lemma tie (b : ℕ) {i j : Fin q} (a : f i = f j) (e : i < j) :
    offset f b i < offset f b j := by
  simp only [offset]
  rw [congrArg (before f b) a]
  exact Nat.add_lt_add_left (comparison f i j a e) _

lemma monotone (p : 0 < b) (s : Monotone f) : StrictMono (offset f b) := by
  intro i j e
  rcases (s e.le).lt_or_eq with a|a
  · by_contra! t
    exact (separated f p a).not_ge (Nat.div_le_div_right t)
  exact tie f b a e

def place (p : 0 < b) (s : Monotone f) : Fin q ↪ Fin ((slots q b+d)*b) :=
  ⟨fun i => ⟨_,bound f p i⟩,fun _ _ e => (monotone f p s).injective (congrArg Fin.val e)⟩

end Runs
end Radix

end AtgCheck.TagRoute
