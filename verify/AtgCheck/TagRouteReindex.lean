import AtgCheck.TagRouteChart

/-! A replacement made with a canonical finite alphabet pushes back to exactly the costs, widths and necessity tests on the original ball. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

namespace Chart
variable [Fintype X] [Fintype D] [Fintype E] {s : ℕ} {C : ℝ}
    {M : Move (Id D) (Id E)}

def unroll (M : Move (Id D) (Id E)) : Move D E :=
  ⟨M.consume ∘ label D,M.supply ∘ port,M.code,M.low,M.high⟩

omit [Fintype X] in
lemma need_eq (M : Move (Id D) (Id E)) (x : D → ℝ) :
    need x (unroll M).consume = need (decode x) M.consume := by
  refine Eq.trans ?_ ((label D).sum_comp (fun i => (M.consume i:ℝ)*decode x i))
  simp [unroll,decode,need]

lemma travel_eq (M : Move (Id D) (Id E)) (B : Ball X D E) (x : D → ℝ) :
    Picture.travel B x (unroll M).supply =
      Picture.travel (view B) (decode x) M.supply := by
  refine Eq.trans ?_ (port.sum_comp
    (fun i => (M.supply i:ℝ)*length (view B) (decode x) i))
  refine sum_congr rfl (fun i _ => ?_)
  cases i <;> simp [unroll,port,length,decode,view]

lemma saves (a : Saves M (view B) (decode x) h s k C) :
    Saves (unroll M) B x h s k C := by
  refine ⟨fun _ => a.width _,fun _ => a.supply _,fun i g => ?_,?_,a.low,a.high⟩
  · simpa [decode] using a.needed (label D i) g
  rw [travel_eq,need_eq]
  exact a.drop

lemma fit (a : 0 ≤ x) (b : 0 ≤ y) (hh : 0 < h) (e : ∀ i, |x i-y i| ≤ 1/(h:ℝ)) :
    (take (view B) h (decode y)).Fits h (view B) (decode x) :=
  fits (fun _ => a _) (fun _ => b _) hh (fun _ => e _)

lemma bad (a : 0 ≤ y) (hh : 0 < h)
    (d : Picture.toll D/h < B.discrepancy y) :
    (take (view B) h (decode y)).Failed (view B) h := by
  refine ⟨hh,_,fit a a hh (by intro i; rw [sub_self,abs_zero]; positivity),?_⟩
  rw [discrepancy]
  simpa [Picture.toll,Id] using d

end Chart
end Motif

end AtgCheck.TagRoute
