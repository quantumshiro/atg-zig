import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
import OAI.NumberTheory.HeckeWeil.T.Exact.Laws
import AtgCheck.Universal
import Mathlib.LinearAlgebra.Matrix.Rank

namespace AtgCheck.Certified
open OAI.NumberTheory.HeckeWeil.Flats

/-- A checked split gives the actual upstream two-error relation after
subtracting the separately certified correction. -/
theorem split (z : ℕ) (r b c g l : ℚ) (d : ℤ)
    (eq : r - b = c + g + l) (hi : g = 2^z * d)
    (lo : |l| ≤ (2:ℚ)^(-(z:ℤ))) : Near z (r-c) b := by
  apply near_of_components z _ _ g l
  · linarith
  · exact ⟨d,hi⟩
  · exact lo

theorem correction_rank {I J : Type} [Fintype J] (r : ℕ)
    (C : Matrix I J ℚ) (U : Matrix I (Fin r) ℚ) (V : Matrix (Fin r) J ℚ)
    (fac : C = U * V) : C.rank ≤ r := by
  rw [fac]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)

/-- Upper bound for a common-label distribution along a spanning tree.
The caller supplies the spectral comparison with the wire product. -/
theorem star_bound (k bits : ℕ) (value : ℝ) (cost : Fin (2*k-1) → ℝ)
    (le : value ≤ ∑ i, cost i) (edges : ∀ i, cost i ≤ 2 * (bits:ℝ)) :
    value ≤ ↑(2*(2*k-1)*bits : ℕ) := by
  calc
    _ ≤ ∑ _i : Fin (2*k-1), 2 * (bits:ℝ) :=
      le.trans (Finset.sum_le_sum fun i _ => edges i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                           nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring

theorem controller {I : Type} [Fintype I] (id : ℚ) (term : I → ℚ)
    (z f : ℚ) (hz : z = id + ∑ i, term i) (hf : f = ∑ i, term i) :
    z - f = id := by rw [hz,hf]; ring

/-- Replay signed trivalent tables directly, without the Zig eliminator. -/
structure Gate where
  axes : List ℕ
  values : List ℤ

def row (x : ℕ) (axes : List ℕ) : ℕ :=
  axes.foldl (fun n bit => 2*n + (x.testBit bit).toNat) 0

def contract (bits : ℕ) (pins : List ℕ) (gates : List Gate) (out : ℕ) : ℤ :=
  ((List.range (2^bits)).map fun x =>
    if row x pins = out then
      (gates.map fun g => g.values.getD (row x g.axes) 0).prod
    else 0).sum

/-- Public RAM encoding for the finite copy loop followed by a
bounds-checked indirect advice read. Opcodes 21 and 22 are indirect. -/
def codeImage : List ℕ :=
  [21,0,22,1,5,0,7,3,6,0,5,1,7,3,6,1,5,0,14,2,15,13,4,0,15,0,
   5,4,14,5,15,22,5,4,7,7,6,0,21,0,6,6,0,0,1,0]

def select (image advice : List ℕ) (selector : ℕ) : Option ℕ :=
  if image = codeImage then advice[selector]? else none

theorem selector_once (advice : List ℕ) (i : Fin advice.length) :
    select codeImage advice i = some advice[i] := by
  simp [select]

end AtgCheck.Certified

namespace AtgCheck.Certified
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open scoped Classical

/-- Every masked bit must be read at a site where it is local.
Unmasked coordinates require no test. -/
theorem rectangle_pure {K S X I : Type} [Field K] (L : Layout S X)
    (site : I → S) (bit : I → X → Bool) (locality : ∀ i, L.At (site i) (bit i))
    (mask : Finset I) (value : I → Bool) (c : K) :
    L.Pure (fun x => c * ∏ i ∈ mask, if bit i x = value i then (1:K) else 0) := by
  apply (L.pure_const c).mul
  induction mask using Finset.induction_on with
  | empty => simpa using L.pure_const (1:K)
  | @insert i mask hi ih =>
    simp only [Finset.prod_insert hi]
    have test : L.At (site i) (fun x => if bit i x = value i then (1:K) else 0) := by
      intro x y h
      simp only [locality i x y h]
    exact test.pure.mul ih

/-- Cost of a sum of site-local products under every OpenAI price
on a 2k-point frame of diameter at most two. -/
theorem correction_price {S X J K : Type} [Field K] [Finite X] [Fintype J] [Nonempty J]
    (p : Price K S) (L : Layout S X) (t : J → X → K) (k b : ℕ)
    (g : Fin (2*k) → S) (root : Fin (2*k))
    (support : L.supp ⊆ Set.range g)
    (self : p.d (g root) (g root) = 0)
    (diam : ∀ i, p.d (g root) (g i) ≤ 2)
    (locality : ∀ j, L.Pure (t j)) (count : Fintype.card J ≤ 2^b) :
    p (Raw.of L (∑ j, t j)).obj ≤ ↑(2*(2*k-1)*b : ℕ) := by
  let := Laws.hwAssembled
  obtain ⟨j,h⟩ := Laws.summation p L t g support
  rw [p.pure_cost (Raw.of L (t j)) (locality j),zero_add] at h
  have width : p.width g ≤ ↑(2*k-1 : ℕ) * (2:ℝ) := by
    apply (p.width_star g (g root)).trans
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ root), self, add_zero]
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase root, (2:ℝ) :=
        Finset.sum_le_sum (fun i _ => diam i)
      _ = _ := by simp
  have hb : bits J ≤ b := by
    rw [bits_le_iff,Real.rpow_natCast]
    exact_mod_cast count
  apply h.trans
  apply (mul_le_mul width hb (bits_nonneg _) (by positivity)).trans
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end AtgCheck.Certified
