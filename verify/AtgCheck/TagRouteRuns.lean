import AtgCheck.TagRouteRouting
import AtgCheck.TagMemory

/-! Stable run ranks and cumulative packet offsets inside each block, including the dummy digit. Rounding the runs costs at most one packet per digit. -/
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

def bucket (i : Fin d) := univ.filter (f · = i)
def count (i : Fin d) := (bucket f i).card
def packs (b : ℕ) (i : Fin d) := slots (count f i) b
def before (b : ℕ) (i : Fin d) := ∑ j ∈ Iio i, packs f b j
def total (b : ℕ) := ∑ i, packs f b i

lemma member (j : Fin q) : j ∈ bucket f (f j) :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

lemma amount : ∑ i, count f i = q := by
  have e : count f = Histogram.counts f := by
    funext i
    apply congrArg Finset.card
    ext; simp [bucket]
  rw [e,Histogram.size,Fintype.card_fin]

lemma surplus (b : ℕ) : total f b*b ≤ q + d*b := by
  rw [total,sum_mul]
  have e := sum_le_sum (s:=univ) fun i _ => Packing.surplus (count f i) b
  simpa [sum_add_distrib,amount,packs] using e

lemma limit (p : 0 < b) : total f b ≤ slots q b + d := by
  apply Nat.le_of_mul_le_mul_right _ p
  rw [add_mul]
  exact (surplus f b).trans (Nat.add_le_add_right (cover q p) _)

lemma stop (a : Fin d) :
    before f b a + packs f b a = ∑ i ∈ Iic a, packs f b i := by
  have t : Iic a = insert a (Iio a) := by
    ext i
    simp [le_iff_eq_or_lt]
  rw [t,sum_insert (by simp),add_comm,before]

lemma previous {a c : Fin d} (e : a < c) :
    before f b a + packs f b a ≤ before f b c := by
  rw [stop]
  exact sum_le_sum_of_subset (fun _ hj => mem_Iio.mpr ((mem_Iic.mp hj).trans_lt e))

lemma endAt (b : ℕ) (a : Fin d) : before f b a + packs f b a ≤ total f b := by
  rw [stop]
  exact sum_le_sum_of_subset (subset_univ _)

def rank (j : Fin q) : Fin (count f (f j)) :=
  ((bucket f (f j)).orderIsoOfFin rfl).symm ⟨j,member f j⟩

lemma comparison (i j : Fin q) (a : f i = f j) (e : i < j) :
    (rank f i).val < (rank f j).val := by
  have r (x : Fin q) (v : Fin d) (hx : f x = v) : (rank f x).val =
      (((bucket f v).orderIsoOfFin rfl).symm ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩).val := by
    subst v
    rfl
  rw [r i _ a,r j _ rfl]
  exact ((bucket f (f j)).orderIsoOfFin rfl).symm.strictMono
    (show (⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩:bucket f (f j)) < ⟨j,member f j⟩ from e)

end Runs
end Radix

end AtgCheck.TagRoute
