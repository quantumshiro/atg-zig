import AtgCheck.ProbeGreedy

/-! Encoding all candidate chains in a linear number of records. At fixed radius L and degree D there are at most |tiles|D^(L−1) records, including invalid candidates. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {l D : ℕ} {edge : X → X → Prop}

structure Ports (edge : X → X → Prop) (D : ℕ) where
  dest : X → Fin D → X
  cover : ∀ {x y}, edge x y → ∃ i, dest x i = y

namespace Ports
variable (P : Ports edge D)

def walk (z : X × (Fin l → Fin D)) : Fin (l+1) → X :=
  Fin.induction z.1 (fun i x => P.dest x (z.2 i))

def decode (z : X × (Fin l → Fin D)) : Option (Chain X (l+1)) :=
  if h : Function.Injective (P.walk z) then some ⟨_,h⟩ else none

theorem codes {w : Chain X (l+1)} (h : Linked edge w) :
    ∃ z, P.decode z = some w := by
  choose d good using fun i : Fin l => P.cover (h i.castSucc i.succ rfl)
  let z := (w 0,d)
  have e : P.walk z = w := by
    funext i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      unfold walk at ih ⊢
      rw [Fin.induction_succ,ih]
      exact good i
  refine ⟨z,?_⟩
  unfold decode
  rw [dif_pos (show Function.Injective (P.walk z) by rw [e];exact w.injective)]
  exact congrArg some (Function.Embedding.ext fun i => congrFun e i)

variable [Fintype X]

def candidates : (l : ℕ) → List (Chain X l)
  | 0 => []
  | l+1 => (@univ (X × (Fin l → Fin D)) _).toList.filterMap P.decode

theorem work (l : ℕ) : (P.candidates (l+1)).length ≤ Fintype.card X * D^l := by
  rw [candidates]
  refine (List.length_filterMap_le _ _).trans ?_
  simp

lemma full [NeZero l] {w : Chain X l} (h : Linked edge w) : w ∈ P.candidates l := by
  cases l with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ l =>
    rw [candidates]
    obtain ⟨z,e⟩ := P.codes h
    exact List.mem_filterMap.mpr ⟨z,by simp,e⟩

end Ports

structure Packing (good : Chain X l → Prop) (S : Finset (Chain X l)) : Prop where
  valid : ∀ w ∈ S, good w
  disjoint : Greedy.Separate S
  maximal : ∀ w, good w → ∃ i, w i ∈ Greedy.used S

lemma packing [Fintype X] [NeZero l] (P : Ports edge D) (good : Chain X l → Prop)
    (link : ∀ w, good w → Linked edge w) :
    Packing good (Greedy.scan good (P.candidates l)) := by
  have out := Greedy.output good (P.candidates l)
  exact ⟨out.valid,out.disjoint,fun w h => out.maximal w (P.full (link _ h)) h⟩

end AtgCheck.Probe
