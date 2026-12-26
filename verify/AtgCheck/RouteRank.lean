import AtgCheck.RouteAction

/-! The §17.2 correction construction as a tensor restriction.
All memory factors go to two common sites, joined by a single wire
of cardinality exactly the matrix rank. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}

namespace Ports
variable [Fintype M] {A K : Matrix M M ℂ}

lemma live_rank (h : K ≠ 0) : 0 < K.rank := by
  by_contra! bad
  obtain ⟨U,V,_,_,uv,_,_⟩ := AtgCheck.Cut.factor K
  have : IsEmpty (Fin K.rank) := ⟨fun i => Nat.not_lt_zero _ (i.isLt.trans_le bad)⟩
  apply h
  rw [← uv]
  ext i j
  simp [Matrix.mul_apply]

variable [Fintype I] [Nonempty M] (D : Ports I M) {p q r : I → Plane}

/-- Factoring costs one rank wire between the common sites. -/
theorem rank_path (p q : I → Plane) (a b : Plane) (h : K ≠ 0) :
    Cost (D.layout q) (D.layout p) K
      (D.charge p (fun _ => a) + dist a b * bits (Fin K.rank) +
       D.charge (fun _ => b) q) := by
  obtain ⟨U,V,_,_,uv,_,_⟩ := AtgCheck.Cut.factor K
  have : Nonempty (Fin K.rank) := ⟨⟨0,live_rank h⟩⟩
  let : DecidableEq (Fin K.rank) := fun x y => Classical.propDecidable (x = y)
  have u : Cost (D.layout (fun _ => b)) (Layout.atom b (Fin K.rank)) U 0 :=
    meeting (Q:=Layout.atom b (Fin K.rank)) b (D.meet b) (fun _ _ h => h rfl) U
  have v : Cost (Layout.atom a (Fin K.rank)) (D.layout (fun _ => a)) V 0 :=
    meeting (P:=Layout.atom a (Fin K.rank)) a (fun _ _ h => h rfl) (D.meet a) V
  have r₀ := (D.wires (fun _ => b) q).mul u
  have r₁ := (Cost.unwire b a (Fin K.rank)).mul (v.mul (D.wires p (fun _ => a)))
  have full := r₀.mul r₁
  rw [Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,uv,dist_comm] at full
  apply full.mono
  linarith

def AtCut (p : I → Plane) (s n x : ℝ) : Prop :=
  ∀ i, p i ∈ interval x (height s n)

theorem rank_payment (hs : 3 ≤ s) (hn : 1 ≤ bits M)
    (left : AtCut p s (bits M) x)
    (right : AtCut q s (bits M) (x+slab s))
    (small : (K.rank : ℝ) ≤ Fintype.card M * (s^2000)⁻¹) :
    Cost (D.layout q) (D.layout p) K
      (bits M * slab s - 600 * slab s * Real.logb 2 s) := by
  by_cases h : K = 0
  · rw [h]
    exact Cost.zero (D.layout q) (D.layout p) _
  let η := height s (bits M)
  let τ := slab s
  let a := pt η (x+τ/3) 0
  let b := pt η (x+2*τ/3) 0
  have ht : 0 < τ := positive_slab hs
  have e : dist a b = τ/3 := by
    rw [along_chord (by linarith)]
    ring
  have l : D.charge p (fun _ => a) ≤ side τ η * bits M := by
    apply D.charge_bound
    intro i
    obtain ⟨y,⟨lo,hi⟩,eq⟩ := left i
    rw [← eq]
    exact side_cost ht lo hi
  have r : D.charge (fun _ => b) q ≤ side τ η * bits M := by
    apply D.charge_bound
    intro i
    obtain ⟨y,⟨lo,hi⟩,eq⟩ := right i
    rw [← eq]
    exact second_side ht lo hi
  apply (D.rank_path p q a b h).mono
  rw [e]
  exact (add_le_add (add_le_add l le_rfl) r).trans
    (correction hs hn (rank_bits (live_rank h) hs small))

variable {D}

lemma full_width (left : AtCut p s n x) (right : AtCut q s n (x+slab s))
    (r : I → Plane) :
    bits M * slab s ≤ D.charge p r + D.charge r q := by
  refine (D.paid (p:=p) (q:=q) ?_).trans (D.triangle ..)
  intro i
  obtain ⟨y,_,eq⟩ := left i
  obtain ⟨z,_,eq'⟩ := right i
  rw [← eq,← eq']
  simpa using horizontal (η:=height s n) (a:=x) (x:=x+slab s) (b:=y) (y:=z)

/-- One step, before output projection. Only the local gate and the
relative bound on its total correction enter. -/
theorem step_cost [Nonempty I] {z : Plane}
    (hs : 3 ≤ s) (hn : 1 ≤ bits M) (left : AtCut p s (bits M) x)
    (right : AtCut q s (bits M) (x+slab s))
    (gate : D.Acts r z A)
    (small : (K.rank : ℝ) ≤ Fintype.card M * (s^2000)⁻¹) :
    Cost (D.layout q) (D.layout p) (A+K)
      (D.charge p r + D.charge r q + tax s) := by
  let f : I ⊕ I → Plane := Sum.elim p q
  have supp : ((D.layout q).prod (D.layout p)).supp ⊆ Set.range f := by
    intro t ht
    rcases Layout.supp_prod _ _ ht with a|b
    · obtain ⟨i,hi⟩ := D.supp q a
      exact ⟨.inr i,hi⟩
    obtain ⟨i,hi⟩ := D.supp p b
    exact ⟨.inl i,hi⟩
  have inside : ∀ i, f i ∈ interval x (height s (bits M)) ∪
      interval (x+slab s) (height s (bits M)) := by
    rintro (i|i)
    · exact Or.inl (left i)
    exact Or.inr (right i)
  exact slab_sum hs hn f supp inside (local_cost gate)
    (full_width left right r) (D.rank_payment hs hn left right small)

end Ports
end AtgCheck.Route
