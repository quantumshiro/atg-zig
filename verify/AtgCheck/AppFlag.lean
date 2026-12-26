import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
/-! A common triangular basis over an algebraically closed field.
Intersect joint eigenspaces and then work on successive quotients.
The argument does not assume semisimplicity in positive characteristic. -/
noncomputable section
namespace AtgCheck.Abelian
open Finset Module Submodule
open scoped Classical
variable {I V K : Type} [Field K] [AddCommGroup V] [Module K V]
variable (T : I → Module.End K V)

def Commutes (T : I → Module.End K V) := ∀ i j x, T i (T j x) = T j (T i x)
def Stable (T : I → Module.End K V) (U : Submodule K V) :=
  ∀ i, ∀ x ∈ U, T i x ∈ U

variable [IsAlgClosed K] [FiniteDimensional K V]

lemma common_space [Nontrivial V] (comm : Commutes T) (s : Finset I) :
    ∃ U : Submodule K V, U ≠ ⊥ ∧ Stable T U ∧
      ∀ i ∈ s, ∃ a : K, ∀ x ∈ U, T i x = a • x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤,top_ne_bot,fun _ _ _ => mem_top,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,ne,st,values⟩ := ih
    let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr ne
    obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue ((T i).restrict (st i))
    obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
    let W := U ⊓ (T i).eigenspace a
    have mem : x.val ∈ W := ⟨x.prop,Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val hx.apply_eq_smul)⟩
    refine ⟨W,?_,?_,?_⟩
    · intro e
      rw [e,Submodule.mem_bot] at mem
      exact hx.2 (Subtype.ext mem)
    · intro k y h
      refine ⟨st k _ h.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm i k,Module.End.mem_eigenspace_iff.mp h.2,map_smul]
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · exact ⟨a,fun _ h => Module.End.mem_eigenspace_iff.mp h.2⟩
    obtain ⟨b,hb⟩ := values _ old
    exact ⟨b,fun y hy => hb _ hy.1⟩

variable [Fintype I]

lemma common_vector [Nontrivial V] (comm : Commutes T) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, ∃ a : K, T i x = a • x := by
  obtain ⟨U,ne,_,ev⟩ := common_space T comm univ
  let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨x,hx⟩ := exists_ne (0:U)
  refine ⟨x.val,fun e => hx (Subtype.ext e),?_⟩
  intro i
  obtain ⟨a,h⟩ := ev i (mem_univ i)
  exact ⟨a,h _ x.prop⟩

lemma next_vector (comm : Commutes T) (U : Submodule K V) (h : Stable T U) (lt : U ≠ ⊤) :
    ∃ x : V, x ∉ U ∧ ∀ i, ∃ a : K, T i x - a • x ∈ U := by
  let : Nontrivial (V ⧸ U) := by
    by_contra! sub
    apply lt
    exact eq_top_iff.mpr fun x _ => (Submodule.Quotient.mk_eq_zero U).mp (Subsingleton.elim ..)
  let S (i : I) := U.mapQ U (T i) (show U ≤ U.comap (T i) from fun _ e => h i _ e)
  have cs : Commutes S := by
    intro i j y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    simp only [S,Submodule.mkQ_apply,Submodule.mapQ_apply,comm i j]
  obtain ⟨v,hv,e⟩ := common_vector S cs
  obtain ⟨x,rfl⟩ := U.mkQ_surjective v
  refine ⟨x,fun m => hv ((Submodule.Quotient.mk_eq_zero _).mpr m),?_⟩
  intro i
  obtain ⟨a,ha⟩ := e i
  refine ⟨a,(Submodule.Quotient.eq U).mp ?_⟩
  rw [← Submodule.mkQ_apply,← Submodule.mkQ_apply,map_smul]
  exact ha

def Flag {n : ℕ} (v : Fin n → V) := LinearIndependent K v ∧
  ∀ i j, T i (v j) ∈ span K (v '' Set.Iic j)

lemma flag (comm : Commutes T) (n : ℕ) (hn : n ≤ finrank K V) :
    ∃ v : Fin n → V, Flag T v := by
  induction n with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type, fun _ i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v,ind,good⟩ := ih (by omega)
    let U := span K (Set.range v)
    have st : Stable T U := by
      intro i
      change U ≤ U.comap (T i)
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (span_mono (Set.image_subset_range v _) (good i j) : T i (v j) ∈ U)
    have lt : U ≠ ⊤ := by
      intro e
      have z := Module.finrank_eq_card_basis (Basis.mk ind (le_of_eq e.symm))
      rw [Fintype.card_fin] at z
      omega
    obtain ⟨x,hx,w⟩ := next_vector T comm U st lt
    let r : Fin (n+1) → V := Fin.snoc v x
    refine ⟨r,ind.finSnoc hx,?_⟩
    intro i j
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨a,h⟩ := w i
      have sub : U ≤ span K (r '' Set.Iic (Fin.last n)) := by
        apply span_mono
        rintro _ ⟨k,rfl⟩
        exact ⟨k.castSucc, (Fin.castSucc_lt_last _).le,Fin.snoc_castSucc ..⟩
      have here : x ∈ span K (r '' Set.Iic (Fin.last n)) :=
        subset_span ⟨Fin.last n,Set.mem_Iic.mpr le_rfl,Fin.snoc_last ..⟩
      rw [show r (Fin.last n) = x from Fin.snoc_last .., ← sub_add_cancel (T i x) (a • x)]
      exact add_mem (sub h) (Submodule.smul_mem _ _ here)
    | cast j =>
      rw [show r j.castSucc = v j from Fin.snoc_castSucc ..]
      apply span_mono _ (good i j)
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨k.castSucc, Fin.castSucc_le_castSucc_iff.mpr hk, Fin.snoc_castSucc ..⟩

theorem simultaneous (comm : Commutes T) (m : ℕ) (hm : 0<m) (e : m = finrank K V) :
    ∃ b : Basis (Fin m) K V, ∀ a i j, j < i → LinearMap.toMatrix b b (T a) i j = 0 := by
  obtain ⟨v,ind,h⟩ := flag T comm m e.le
  let : NeZero m := ⟨hm.ne'⟩
  have eq := ind.span_eq_top_of_card_eq_finrank ((Fintype.card_fin m).trans e)
  let b := Basis.mk ind (le_of_eq eq.symm)
  have val : ⇑b = v := funext fun i => Basis.mk_apply ..
  refine ⟨b,?_⟩
  intro a i j lt
  have mem : T a (b j) ∈ span K (b '' Set.Iic j) := by rw [val]; exact h a j
  rw [LinearMap.toMatrix_apply]
  by_contra ne
  exact lt.not_ge ((b.mem_span_image.mp mem) (Finsupp.mem_support_iff.mpr ne))

end AtgCheck.Abelian
