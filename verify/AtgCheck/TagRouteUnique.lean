import AtgCheck.TagRouteComplement

/-! Bijectivity plus increasing addresses on inactive slots forces the canonical completion, even when every data word is the same dummy. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Complete
variable {m : ℕ} (src dst : I ↪ Fin m)

def Valid (p : Fin m → Fin m) := Function.Bijective p ∧
  (∀ i, p (dst i) = src i) ∧ StrictMonoOn p (idle dst)

lemma valid : Valid src dst (address src dst) := by
  refine ⟨(address src dst).bijective,active src dst,?_⟩
  intro i hi j hj e
  have a := inactive src dst ⟨i,hi⟩
  have b := inactive src dst ⟨j,hj⟩
  exact a.symm ▸ b.symm ▸ (increasing src dst).strictMono (show
    (⟨i,hi⟩:idle dst) < ⟨j,hj⟩ from e)

lemma canonical_iff (p : Fin m → Fin m) :
    Valid src dst p ↔ p = address src dst := by
  refine ⟨?_,fun e => e.symm ▸ valid src dst⟩
  rintro ⟨h,a,s⟩
  let e := Equiv.ofBijective p h
  have acts (x : used dst) : e x = matchUsed src dst x := by
    obtain ⟨x,i,rfl⟩ := x
    exact (a i).trans (congrArg Subtype.val (matched src dst i)).symm
  let t : Extension src dst := ⟨e,acts⟩
  let u := remaining src dst t
  have mono : StrictMono u := fun i j e => s i.property j.property e
  let v : idle dst ≃o idle src := ⟨u,mono.le_iff_le⟩
  have eq : v = increasing src dst := Subsingleton.elim _ _
  have z : t = canonical src dst := by
    apply (remaining src dst).injective
    rw [canonical,Equiv.apply_symm_apply]
    exact congrArg (fun d : idle dst ≃o idle src => d.toEquiv) eq
  exact congrArg (fun d : Extension src dst => ⇑d.val) z

end Complete

end AtgCheck.TagRoute
