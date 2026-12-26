import AtgCheck.Gates

/-! Local price estimates for a contraction of signed transfer maps. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace

namespace Gate
variable {P E K : Type} [Field K] [PseudoMetricSpace E] {π : Price K E}
    {f g : Gate P} {a b x y z : E} {t r c : ℝ}

def Route (f : Gate P) (k : f.Alt) (π : Price K E) (a b src dst : E) (c : ℝ) : Prop :=
  ∀ (X : Type) [Finite X] (L : Layout E X) (i j : X → P) (u v : X → f.Reg),
    L.At dst i → L.At src j → L.At a u → L.At b v →
      Fits π (tensorObj L (fun x => (f.row k (i x) (j x) (u x) (v x) : K)))
        (dist a b * (bits f.Reg + c))

structure Segment (π : Price K E) (a b z : E) (t : ℝ) : Prop where
  low : 0 ≤ t
  high : t ≤ 1
  whole : π.d a b ≤ dist a b
  left : π.d a z ≤ dist a b * t
  right : π.d b z ≤ dist a b * (1-t)

lemma Segment.start (s : Segment π a b z t) (zero : π.d a a ≤ 0) :
    Segment π a b a 0 :=
  ⟨le_rfl,zero_le_one,s.whole,by simpa,by simpa [π.d_symm b a] using s.whole⟩

lemma Segment.finish (s : Segment π a b z t) (zero : π.d b b ≤ 0) :
    Segment π a b b 1 :=
  ⟨zero_le_one,le_rfl,s.whole,by simpa using s.whole,by simpa⟩

variable {k : f.Alt} {l : g.Alt}

lemma Route.relax (h : f.Route k π a b x y r) (le : r ≤ c) :
    f.Route k π a b x y c := by
  intro X _ L i j u v hi hj hu hv
  exact (h _ L i j u v hi hj hu hv).mono (by gcongr)

lemma stay (f : Gate P) (k : f.Alt) (s : Segment π a b z t) :
    f.Route k π a b z z 0 := by
  intro X _ L i j u v hi hj hu hv
  have hb := bits_nonneg f.Reg
  refine Fits.mono (hub π a b z L u (fun x w => if v x = w then 1 else 0)
    (fun x => f.row k (i x) (j x)) hu ?_ ?_ ?_) ?_
  · intro x y e
    simp only [hv _ _ e]
  · intro x y e
    simp only [hi _ _ e,hj _ _ e]
  · intro w
    simp [ite_mul]
  linarith [mul_le_mul_of_nonneg_right s.left hb,mul_le_mul_of_nonneg_right s.right hb]

variable [Fintype P]

lemma Route.then_do (h : f.Route k π a b x y r) (h' : g.Route l π a b y z c) :
    (f.chain g).Route (k,l) π a b x z (r+c) := by
  intro X _ L i j u v hi hj hu hv
  let M := L.prod (Layout.atom y P)
  have hu' : M.At a (fun p => u p.1) := fun _ _ e => hu _ _ e.1
  have hv' : M.At b (fun p => v p.1) := fun _ _ e => hv _ _ e.1
  have idy : M.At y Prod.snd := fun _ _ e => e.2 rfl
  have A := h _ M Prod.snd (j ∘ Prod.fst) (fun p => (u p.1).1) (fun p => (v p.1).1)
    idy (fun _ _ e => hj _ _ e.1) (fun _ _ e => congrArg Prod.fst (hu' _ _ e))
      (fun _ _ e => congrArg Prod.fst (hv' _ _ e))
  have B := h' _ M (i ∘ Prod.fst) Prod.snd (fun p => (u p.1).2) (fun p => (v p.1).2)
    (fun _ _ e => hi _ _ e.1) idy (fun _ _ e => congrArg Prod.snd (hu' _ _ e))
      (fun _ _ e => congrArg Prod.snd (hv' _ _ e))
  change Fits _ _ (dist a b * (bits (f.Reg × g.Reg) + _))
  rw [bits_prod]
  refine ((A.mul B).res ?_).mono (by linarith)
  rw [← tensorObj_prod]
  refine res_sum (N := Layout.atom y P) (f := fun w => (w,w)) (fun _ _ _ e => ⟨e,e⟩) ?_
  intro w
  simp [chain,tmul]

lemma Route.relay [Nonempty P] (h : f.Route k π a b y z r) (hd : π.d x y ≤ dist a b) :
    f.Route k π a b x z (r + bits P) := by
  intro X _ L i j u v hi hj hu hv
  let M := L.prod (Layout.atom y P)
  have A := h _ M (i ∘ Prod.fst) Prod.snd (u ∘ Prod.fst) (v ∘ Prod.fst)
    (fun _ _ e => hi _ _ e.1) (fun _ _ e => e.2 rfl)
      (fun _ _ e => hu _ _ e.1) (fun _ _ e => hv _ _ e.1)
  have B := fits_self π (Raw.edge K x y P).obj
  rw [π.edge] at B
  refine ((A.mul B).res ?_).mono (by linarith [mul_le_mul_of_nonneg_right hd (bits_nonneg P)])
  rw [← tensorObj_prod]
  refine res_sum (N := Layout.atom y P) (f := fun w => (w,(j w.1,w.2))) ?_ ?_
  · intro s u v e
    exact ⟨e,⟨by rintro rfl; exact hj _ _ e.1,e.2⟩⟩
  intro w
  change _ = ∑ l : P, _ * (if j w = l then (1:K) else 0)
  simp [mul_ite]

end Gate
end AtgCheck.Motion
