import AtgCheck.RouteBaseline
import AtgCheck.RouteComplexity
import AtgCheck.S16Certified
import AtgCheck.S16Framework

/-! Direct interfaces to the envelope and obstruction theorems of
§16. The unstructured and the sharper certificate refer to the same
original entries, layout, whole-plane price and output alphabets. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank
namespace Space
variable (S : Space J K) {r t : ℕ} {T : Labels (Letters r t)} {single : Bool}
open AtgCheck.Laurent
variable {S} {H : ℝ}

lemma Sizes.order (ok : S.Sizes A T s c) (hs : 3 ≤ s) :
    (chronological r t).reverse.Pairwise fun i j => T.pos j ≤ T.pos i := by
  rw [List.pairwise_reverse,chronological,List.pairwise_append,
    List.pairwise_ofFn,List.pairwise_ofFn]
  obtain ⟨a,b,d,_,f⟩ := hierarchy hs
  have nn : 0 ≤ margin s := by linarith
  constructor
  · intro i j h
    exact (le_add_of_nonneg_right nn).trans (ok.first.gaps i j h)
  constructor
  · intro i j h
    exact (le_add_of_nonneg_right nn).trans (ok.second.gaps i j h)
  intro u hu v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact (ok.first.interval hs i).2.trans (le_trans (by linarith) (ok.second.interval hs j).1)

theorem Sizes.framework (ok : S.Sizes A T s c) (hs : 3 ≤ s) :
    AtgCheck.Transfer.Framework (Bound (S.target A T s).layout)
      ((S.target A T s).Y ℂ) (S.price A T s) := by
  have eq : S.price A T s = (S.target A T s).charge W :=
    T.price.trans T.charge.symm
  rw [eq]
  exact AtgCheck.Transfer.Framework.plane _ (T.on _) (ok.width hs).2

namespace Presentation
variable (D : Presentation S A T) [Fintype J] [Fintype K] [Fintype A]

def plain : Plain (S.Store A) T :=
  ⟨D.input,D.out,D.step,fun i x => D.project i x.2.2.2⟩

lemma unchanged :
    D.plain.tensor (chronological r t).reverse = D.tensor := rfl

theorem transfer (cert : D.Certified s H) :
    AtgCheck.Transfer.Certified (Bound (S.target A T s).layout)
      (2*(r+t)+2) (mass (Fintype.card (S.Store A)) (r+t)) H D.tensor (S.price A T s-gain s) := by
  obtain ⟨z,fits⟩ := cert
  exact ⟨⟨_,_,_,z,fits⟩,rfl,le_rfl⟩

variable [Nonempty K] [Nonempty A]

theorem baseline (hs : 3 ≤ s) (sizes : S.Sizes A T s c) (norm : D.plain.Bounds H) :
    AtgCheck.Transfer.Certified (Bound (S.target A T s).layout)
      ((r+t)+2) (Fintype.card (S.Store A)^(r+t+1)) H D.tensor (S.price A T s+1) := by
  have : Nonempty S.Followers := ⟨fun i => ⟨0,S.pos i⟩⟩
  obtain ⟨z,fits⟩ := D.plain.certificate (chronological r t).reverse hs sizes.memory sizes.low
    (sizes.order hs) (fun i _ => sizes.range hs i) norm
  have eq : (chronological r t).reverse.length = r+t := by simp [chronological,Nat.add_comm]
  rw [eq] at fits
  exact ⟨⟨_,_,_,z,fits⟩,D.unchanged,le_rfl⟩

end Presentation
end Space
end AtgCheck.Route
