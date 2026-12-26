import AtgCheck.AppCone

/-! Lists of available (column, placement) pairs, with duplicates
removed. The cost is independent of the chosen enumeration. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

abbrev Offer (K R E : Type) := (R → K) × Pos E
abbrev Family (K R E : Type) := Finset (Offer K R E)

@[instance_reducible] def enumerate (I : Type) [Fintype I] : LinearOrder I :=
  LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective

def vec (A : Family K R E) (i : A) := i.val.1
def pos (A : Family K R E) (i : A) := i.val.2
def full (A : Family K R E) := spans (vec A)
def available (A : Family K R E) (b : Pos E) := fiber (vec A) (pos A) b
def offers [Fintype I] [Fintype R] (v : Columns K I R) (b : I → Pos E) : Family K R E :=
  univ.image fun i => (v i,b i)

variable {A B C D : Family K R E}

lemma avail {z : R → K} {b : Pos E} (h : (z,b) ∈ A) : z ∈ available A b :=
  fiber_mem _ _ (⟨(z,b),h⟩ : A)

lemma avail_mono (h : A ⊆ B) (b : Pos E) : available A b ≤ available B b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨z,c⟩,hz⟩,hc,rfl⟩
  change c = b at hc
  subst c
  exact avail (h hz)

lemma full.cover (h : full A) (g : ∀ q ∈ A, q.1 ∈ available B q.2) : full B :=
  spans.fibers (b := pos B) (a := pos A) h fun i => g _ i.prop

lemma full.mono (h : full A) (g : A ⊆ B) : full B :=
  h.cover (fun _ hq => avail (g hq))

omit [Field K] in
lemma offered [Fintype I] [Fintype R] (v : Columns K I R) (b : I → Pos E) (i : I) :
    (v i,b i) ∈ offers v b := mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma spans.full [Fintype I] [Fintype R] {v : Columns K I R} (h : spans v) (b : I → Pos E) :
    full (offers v b) :=
  spans.fibers (a := b) (b := pos (offers v b)) h fun i => avail (offered v b i)

variable [Fintype R] [LinearOrder R] (p : Price K E)

def cost (A : Family K R E) : ℝ :=
  let := enumerate A
  Φ (vec A) p (pos A)

theorem cost_le (h : full A) (g : ∀ q ∈ A, q.1 ∈ available B q.2) : cost p A ≤ cost p B := by
  let := enumerate A
  let := enumerate B
  exact fiber_le _ p (pos A) (pos B) h (vec B) fun i => g _ i.prop

theorem cost_mono (h : full A) (g : A ⊆ B) : cost p A ≤ cost p B :=
  cost_le p h fun _ hq => avail (g hq)

theorem present [Fintype I] [LinearOrder I] (v : Columns K I R) (b : I → Pos E)
    (h : spans v) : cost p (offers v b) = Φ v p b := by
  let := enumerate (offers v b)
  refine (fiber_eq v p b (pos (offers v b)) h (vec (offers v b))
    (fun i => avail (offered v b i)) ?_).symm
  rintro ⟨q,hq⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact fiber_mem _ _ i

omit [LinearOrder R] [Field K] in
lemma present_self (A : Family K R E) : offers (vec A) (pos A) = A := by
  ext q
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact i.prop
  exact fun h => offered (vec A) (pos A) ⟨q,h⟩

end AtgCheck.Scored
