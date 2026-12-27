import AtgCheck.ZigTensorInner
import AtgCheck.ZigTensorLayout

/-! A finite tensor is a function on the OpenAI coordinate product.
The access relation uses only physical indices in its domain.
Consequently the padding chosen by coeff never changes a theorem. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable [Ring R]
open Coord

abbrev Table (ds : List ℕ) (R : Type) := Coord ds → R

def coeff (F : Table ds R) (i : ℕ) :=
  if hi : i < ds.prod then F (coordinate ⟨i,hi⟩) else 0

theorem coeff_eq (F : Table ds R) (hi : i < ds.prod) :
    coeff F i = F (coordinate ⟨i,hi⟩) := by rw [coeff,dif_pos hi]

@[simp] theorem coeff_index (F : Table ds R) (x : Coord ds) :
    coeff F (index x).val = F x := by
  rw [coeff_eq _ (index x).isLt]
  exact congrArg F (coordinate_index x)

theorem ext {F G : Table ds R} :
    (∀ i < ds.prod, coeff F i = coeff G i) ↔ F = G := by
  constructor
  · intro e
    funext x
    rw [← coeff_index F x,← coeff_index G x]
    exact e _ (index x).isLt
  intro e
  subst G
  exact fun _ _ => rfl

abbrev Represents (p : ℕ) (rep : K → R → Prop) (h : Heap K) (d : Tensor) (F : Table ds R) :=
  Tensor.Model p rep h d ds (coeff F)

abbrev Computes (p : ℕ) (h : Heap K) (owner : ℕ) (allow : Stop → Prop)
    (rep : K → R → Prop) (F : Table ds R) :=
  Produces p h owner ds allow (Elements rep (coeff F))

variable {F : Table ds R}

theorem cell (a : Represents p rep h d F) (u : Coord ds) : Cell rep h d.data (index u) (F u) := by
  rw [← coeff_index F u]
  exact a.flat (index u).isLt

theorem represents (a : d.Valid p h ds) (cells : ∀ u : Coord ds, Cell rep h d.data (index u) (F u)) :
    Represents p rep h d F := by
  refine ⟨a,?_⟩
  intro i hi
  have bound := hi.trans_eq a.len
  rw [coeff_eq _ bound]
  have t := cells (coordinate ⟨i,bound⟩)
  rw [index_coordinate] at t
  exact t

variable {result : Outcome K Tensor}

theorem computed (a : Computes p h owner allow rep F result) (ho : result.2 = .ok d) :
    Represents p rep result.1 d F ∧ Ready p h result.1 owner ds d := by
  obtain ⟨ready,cells⟩ := Produces.success a ho
  exact ⟨⟨ready.valid,cells⟩,ready⟩

theorem total (a : Computes p h owner Family.Never rep F result)
    (grant : permitted h owner ds = true) :
    ∃ d, result.2 = .ok d ∧ Represents p rep result.1 d F ∧ Ready p h result.1 owner ds d := by
  obtain ⟨d,e,_⟩ := Produces.complete a grant
  exact ⟨d,e,computed a e⟩

theorem lift (a : Produces p h owner ds allow (Elements rep X) result)
    (eq : ∀ x : Coord ds, F x = X (index x)) : Computes p h owner allow rep F result := by
  apply a.map
  intro g out ready cells
  apply Tensor.Entries.congr cells
  intro i hi
  have bound := hi.trans_eq ready.valid.len
  rw [coeff_eq _ bound,eq,index_coordinate]

end Ten
end AtgCheck.Zig.Dense
