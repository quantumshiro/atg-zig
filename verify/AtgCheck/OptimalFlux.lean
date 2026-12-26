import AtgCheck.FluxBound

/-! The maximum flux is a single width. Enumerating determining sets
gives a computable polytope and avoids enumerating its chambers.
The maximum is attained by a locally constant incident-set rule
outside a finite union of proper hyperplanes. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
open DiagonalPrice
variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def vector (D : I → Type) (x : I → E) (J : Finset I) :=
  ∑ i ∈ J, bits (D i) • x i

lemma inner_vector (D : I → Type) (x : I → E) (J : Finset I) (g : E) :
    ⟪g,vector D x J⟫ = score D x J g := by
  simp only [vector,inner_sum,real_inner_smul_right,score,real_inner_comm g]

def wallsOf (V : Finset E) := (V - V).erase 0

theorem maximize (V : Finset E) (ne : V.Nonempty) :
    ∃ pick : E → V, (∀ g, support V ne g = ⟪g,(pick g).val⟫) ∧
      ∀ g ∈ directions E (wallsOf V), ∀ᶠ w in 𝓝 g, pick w = pick g := by
  choose p mem top using fun g : E => Finset.exists_mem_eq_sup' ne (fun v => ⟪g,v⟫)
  let pick (g : E) : V := ⟨p g,mem g⟩
  have peak (g : E) : support V ne g = ⟪g,(pick g).val⟫ := top g
  have best (g : E) (x : V) : ⟪g,x.val⟫ ≤ ⟪g,(pick g).val⟫ :=
    (Finset.le_sup' (fun v => ⟪g,v⟫) x.prop).trans_eq (peak g)
  refine ⟨pick,peak,?_⟩
  intro g hg
  have gap : ∀ᶠ w in 𝓝 g, ∀ v : V, v ≠ pick g → ⟪w,v.val⟫ < ⟪w,(pick g).val⟫ := by
    refine eventually_all.mpr fun v => ?_
    by_cases e : v = pick g
    · exact .of_forall fun _ h => (h e).elim
    have h : v.val - (pick g).val ∈ wallsOf V :=
      Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (fun k => e (Subtype.ext k)),
        Finset.sub_mem_sub v.prop (pick g).prop⟩
    have ng := hg.2 _ h
    rw [real_inner_comm,inner_sub_right] at ng
    have lt := (best g v).lt_of_ne (fun k => ng (sub_eq_zero.mpr k))
    have cont (x : E) : Continuous (fun y => ⟪y,x⟫) := by fun_prop
    filter_upwards [(isOpen_lt (cont v.val) (cont (pick g).val)).mem_nhds lt] with w hw
    exact fun _ => hw
  filter_upwards [gap] with w hw
  exact by_contra fun e => (hw (pick w) e).not_ge (best w _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem optimum (ang : Angular E μ) (D : I → Type) (x : I → E)
    (A : Finset (Finset I)) (ne : A.Nonempty) :
    ∃ (walls : Finset E) (inc : E → Finset I), 0 ∉ walls ∧ (∀ g, inc g ∈ A) ∧
      (∀ g ∈ directions E walls, ∀ᶠ v in 𝓝[directions E walls] g, inc v = inc g) ∧
      (∀ g, ∀ J ∈ A, score D x J g ≤ score D x (inc g) g) ∧
      (∫ g, score D x (inc g) g ∂μ) = W (A.image (vector D x)) := by
  let V := A.image (vector D x)
  have hv : V.Nonempty := ne.image _
  obtain ⟨p,peak,stable⟩ := maximize V hv
  choose J mem eq using fun v : V => Finset.mem_image.mp v.prop
  let inc := J ∘ p
  have value (g) : score D x (inc g) g = support V hv g := by
    rw [← inner_vector,peak,show inc g = J (p g) from rfl,eq]
  refine ⟨wallsOf V,inc,Finset.notMem_erase _ _,fun _ => mem _,?_,?_,?_⟩
  · intro g hg
    filter_upwards [(stable g hg).filter_mono nhdsWithin_le_nhds] with v h using congrArg J h
  · intro g L hL
    rw [value,← inner_vector]
    exact Finset.le_sup' (fun x => ⟪g,x⟫) (Finset.mem_image_of_mem _ hL)
  simp_rw [value]
  rw [(Pole.angular ang).eqn V hv,one_mul]

end AtgCheck.Flux
