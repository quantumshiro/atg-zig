import AtgCheck.FeedbackPaths

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Router
open Equiv

/-! Route one chosen half of the intervals. Each selected input
has a unique output. The setting of the switch network within each
bundle can depend on the selector. Its switch locations cannot. -/

namespace Selection
variable {N U R : ℕ} (s : Selection N U R)

def move (x : s.Item) : Σ j, s.column j :=
  ⟨(s.rankPair x).2, ⟨x.1,(s.marked ..).mpr ⟨x.2,s.active ..⟩⟩⟩

def byColumn : s.Item ≃ Σ j, s.column j := by
  apply ofBijective s.move
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y eq
    exact s.determined (congrArg (fun u => u.2.val) eq) (congrArg Sigma.fst eq)
  rw [Fintype.card_congr s.rankPair,Fintype.card_sigma]
  simp [s.balanced,mul_comm]

def binary (u : ℕ) : Fin (2^u) ≃ Binary.Address u :=
  Fintype.equivOfCardEq (by simp [Binary.Address])

theorem switches {u : ℕ} (t : Selection N (2^u) R) (i : Fin N) :
    Binary.Routes (Binary.bits u)
      ((binary u).symm.trans ((t.shift i).trans (binary u))) := Binary.rearrangeable _

end Selection

open Concentrator

def rowSplit (b : ℕ) : Port (b+1) ≃ Bool × Port b :=
  Fintype.equivOfCardEq (by simp [Port,pow_succ'])

def destination (b : ℕ) (flag : Bool) : Concentrator.Selection (b+1) :=
  univ.image (fun i => (rowSplit b).symm (flag,i))

lemma dst_inj (b : ℕ) (flag : Bool) :
    Function.Injective (fun i => (rowSplit b).symm (flag,i)) :=
  fun _ _ h => congrArg Prod.snd ((rowSplit b).symm.injective h)

lemma destination_card (b : ℕ) (flag : Bool) : (destination b flag).card = 2^b := by
  rw [destination,card_image_of_injective _ (dst_inj ..),card_univ,Fintype.card_fin]

theorem destination_disjoint (b : ℕ) : Disjoint (destination b false) (destination b true) := by
  apply disjoint_left.mpr
  intro i a c
  obtain ⟨j,_,rfl⟩ := mem_image.mp a
  obtain ⟨k,_,e⟩ := mem_image.mp c
  cases (rowSplit b).symm.injective e

def toPort (b : ℕ) (flag : Bool) : Port b ≃ destination b flag := by
  let f : Port b → destination b flag :=
    fun i => ⟨(rowSplit b).symm (flag,i),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  apply ofBijective f
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => dst_inj b flag (congrArg Subtype.val h),
      by rw [Fintype.card_coe,destination_card,Fintype.card_fin]⟩

variable {b U : ℕ} (s : Router.Selection (2^(b+1)) U (2^b)) (flag : Bool)

def wires (j : Fin U) : s.column j ≃ destination b flag :=
  Classical.choose (realize (route hardware _ (s.column j) (destination b flag)
    ((s.balanced j).trans (destination_card b flag).symm)))

theorem disjoint_paths (j : Fin U) :
    Paths hardware (b+1) (s.column j) (destination b flag) (wires s flag j) :=
  Classical.choose_spec (realize (route hardware _ (s.column j) (destination b flag)
    ((s.balanced j).trans (destination_card b flag).symm)))

def half : s.Item ≃ Port b × Fin U :=
  s.byColumn.trans ((Equiv.sigmaCongrRight fun j =>
    (wires s flag j).trans (toPort b flag).symm).trans
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm ..)))

end Router
end AtgCheck.Feedback
