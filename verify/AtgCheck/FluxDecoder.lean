import AtgCheck.MaskPack

/-! Parallel decoding of a support word at every pole. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [Fintype S] [Fintype U] [Nonempty U] [Fintype I] [∀ i, Fintype (D i)]
    [∀ i, Nonempty (D i)] [RCLike K]

namespace Plot
variable (p : Plot S U E)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype S] [Nonempty U] in
lemma has_source (s : S) (w : p.cloud s) : ∃ u, p.z (u,s) = w.val := by
  have h : w.val ∈ Finset.univ.image (fun u => p.z (u,s)) :=
    (congrArg (fun t : Finset E => w.val ∈ t) (p.cloud_eq s)).mp w.prop
  obtain ⟨u,_,e⟩ := Finset.mem_image.mp h
  exact ⟨u,e⟩

def source (s : S) (w : p.cloud s) := (p.has_source s w).choose

end Plot

structure Decoder (p : Plot S U E) (o : I → S) (P : U → Finset I)
    (b : Word D → K) (cap err : ℝ) where
  r : Bundle E
  guard : ∀ j : U × S, Guard K (Part o P D j) p.terminals (p.cloud j.2) (p.outer j.1) cap err

namespace Decoder
variable {p : Plot S U E} {o : I → S} {P : U → Finset I}
    {b : Word D → K} [Nonempty (Codes b)] {cap err : ℝ}
    (d : Decoder p o P b cap err)

def tags (j : U × S) := (d.guard j).tags
def bank := Bundle.batch d.tags
def out := (Bundle.single p.outer (Codes b)).append (d.r.append d.bank)
abbrev State := d.out.Index × Rep U o D
def board : Layout E d.State := d.out.layout.prod (legs (Packet o D) p.z)

def code (v : d.out.Index) : U → Codes b := v (.inl ())
def idle (v : d.out.Index) : d.r.Index := fun j => v (.inr (.inl j))
def tag (v : d.out.Index) (j : U × S) : (d.guard j).tags.Index :=
  fun k => v (.inr (.inr ⟨j,k⟩))

def check (j : U × S) (v : d.State) :=
  (d.guard j).test (((fun w => reader o P j (p.source j.2 w) v.2),
    part o P j (d.code v.1 j.1).val),d.tag v.1 j)
def pass (v : d.State) : Prop := ∀ j, d.check j v = true

section
omit [BorelSpace E] [∀ i, Nonempty (D i)]

lemma at_code (u : U) :
    d.board.At (p.outer u) (fun v => d.code v.1 u) :=
  fun _ _ e => e.1 (.inl ()) u rfl

lemma local_input :
    d.board.Local ((legs (Packet o D) p.z).prod d.r.layout) (fun v => (v.2,d.idle v.1)) :=
  fun _ _ _ e => ⟨e.2,fun i => e.1 (.inr (.inl i))⟩

lemma at_reader (j : U × S) (w : p.cloud j.2) :
    d.board.At w (fun v => reader o P j (p.source j.2 w) v.2) := by
  intro x y h
  have e : w.val = p.z (p.source j.2 w,j.2) := (p.has_source j.2 w).choose_spec.symm
  exact funext fun i => congrFun (h.2 (_,_) e) ⟨i.val,i.prop.1⟩

end

lemma check_price (j : U × S) :
    Cost W p.terminals
      (tensorObj d.board (fun v => if d.check j v then (1:K) else 0))
      (p.gain j * bits (Part o P D j) + err + (d.tags j).charge W) := by
  refine (d.guard j).price (p.cloud_sub j.2) (p.outer_mem j.1)
    (L := d.board) (g := fun w v => reader o P j (p.source j.2 w) v.2)
    (d := fun v => part o P j (d.code v.1 j.1).val)
    (k := fun v => d.tag v.1 j) (d.at_reader j) ?_ ?_
  · exact fun _ _ h => congrArg (fun x : Codes b => part o P j x.val) (d.at_code _ _ _ h)
  exact fun _ _ _ e k => e.1 (.inr (.inr ⟨j,k⟩))

end Decoder
end AtgCheck.Flux
