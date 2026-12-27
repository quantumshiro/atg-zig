import AtgCheck.IslandRamContiguous

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A concrete disjoint placement for the finite instruction image.
One memory is enough for all alternatives. The open words come first,
then 1, masks and a rectangular table region. Column zero stores the
adjusted lookup base. -/

namespace Region
variable {I : Type} [Fintype I] (g : I → Graph) (k b : ℕ)
abbrev Point := Σ i, (g i).P
abbrev Mark := Σ i, Fin (g i).bits

def rows (p : Point g) := 2^Tasks.inputs ((g p.1).ports.nodes p.2)

def width := univ.sup (rows g)
def columns := width g + 1

def size := Contiguous.count b k + (1 + (Fintype.card (Mark g) + Fintype.card (Point g)*columns g))

abbrev Cell := Fin (Contiguous.count b k) ⊕ Unit ⊕ Mark g ⊕ Point g × Fin (columns g)

def locate : Cell g k b ≃ Fin (size g k b) :=
  let listing := Equiv.prodCongr (Fintype.equivFin (Point g)) (Equiv.refl (Fin (columns g)))
  let table := listing.trans finProdFinEquiv
  let rest := (Equiv.sumCongr (Fintype.equivFin (Mark g)) table).trans finSumFinEquiv
  let tail := (Equiv.sumCongr (Fintype.equivFin Unit) rest).trans finSumFinEquiv
  (Equiv.sumCongr (Equiv.refl _) tail).trans finSumFinEquiv

def input (i : Fin (Contiguous.count b k)) := (locate g k b (.inl i)).val
def one := (locate g k b (.inr (.inl ()))).val
def mask (i : I) (j : Fin (Contiguous.count b (g i).bits)) :=
  (locate g k b (.inr (.inr (.inl ⟨i,j.castLE (Contiguous.small ..)⟩)))).val

def index (p : Point g) (j : Fin (columns g)) :=
  (locate g k b (.inr (.inr (.inr (p,j))))).val

def plus (p : Point g) := index g k b p ⟨0,Nat.succ_pos _⟩
def start (p : Point g) := plus g k b p + 1

def access (p : Point g) (j : Fin (rows g p)) : Fin (columns g) :=
  ⟨j.val+1,Nat.succ_lt_succ (j.isLt.trans_le (Finset.le_sup (f:=rows g) (mem_univ _)))⟩

lemma first (i : Fin (Contiguous.count b k)) : input g k b i = i.val := by
  rfl

lemma address (p : Point g) (j : Fin (rows g p)) :
    start g k b p + j.val = index g k b p (access g p j) := by
  let f := Contiguous.count b k
  let a := Fintype.card (Mark g)
  let v := columns g * (Fintype.equivFin (Point g) p).val
  change (f + (1 + (a + (0+v)))) + 1 + j.val = f + (1 + (a + (j.val+1+v)))
  omega

lemma allocated (p : Point g) :
    start g k b p + rows g p ≤ size g k b := by
  have hp : 0 < rows g p := Nat.two_pow_pos _
  let last : Fin (rows g p) := ⟨rows g p-1,by omega⟩
  have h : index g k b p (access g p last) < size g k b :=
    (locate g k b _).isLt
  rw [←address] at h
  change start g k b p + (rows g p - 1) < _ at h
  omega

def stride := univ.sup (fun i => (g i).bits) + 1
def scratch (i : I) := size g k b + stride g * (Fintype.equivFin I i).val
def capacity := size g k b + stride g * Fintype.card I

theorem lower (i : I) : size g k b ≤ scratch g k b i := Nat.le_add_right ..

theorem workspace (i : I) :
    scratch g k b i + 1 + Contiguous.count b (g i).bits ≤ capacity g k b := by
  have h := Nat.mul_le_mul_left (stride g) (Fintype.equivFin I i).isLt
  have u : (g i).bits ≤ univ.sup (fun i => (g i).bits) := Finset.le_sup (f:=fun i => (g i).bits) (mem_univ _)
  have t : Contiguous.count b (g i).bits < stride g :=
    Nat.lt_succ_of_le ((Contiguous.small ..).trans u)
  rw [Nat.mul_succ] at h
  unfold scratch capacity
  omega

end Region
end AtgCheck.IslandRam
