import AtgCheck.RouteTarget

/-! Combine the strict route gap with the two ordered limits. A
realization specifies the finite alphabets and the coordinates of
every recorded letter. The price in the conclusion is the actual
OpenAI whole-plane supremum of the target, on its own layout. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}
open AtgCheck.Circuit
variable {V : Type}
open TensorRate.Copy
namespace Plan

abbrev Letters (F : Plan) := Fin F.left ⊕ Fin F.right

structure Realized (F : Plan) (T : Labels F.Letters) : Prop where
  shared : bits T.shared = F.shared
  posA : ∀ i, T.pos (.inl i) = F.A.pos i
  posB : ∀ i, T.pos (.inr i) = F.B.pos i
  sizeA : ∀ i, bits (T.alphabet (.inl i)) = F.A.bits i
  sizeB : ∀ i, bits (T.alphabet (.inr i)) = F.B.bits i

variable {F : Plan} {T : Labels F.Letters}

def external (T : Labels F.Letters) (s : ℝ) := T.bundle (height s F.m.total)
def ideal (T : Labels F.Letters) (s : ℝ) :=
  P (tensorObj (external T s).layout ((external T s).Y ℂ))

lemma Realized.weight (r : F.Realized T) :
    bits T.Endpoint = F.shared + F.A.weight + F.B.weight := by
  rw [T.weight,r.shared]
  unfold Cluster.weight
  rw [Fintype.sum_sum_type,add_assoc]
  simp only [Labels.cluster,r.sizeA,r.sizeB]

theorem Realized.price (r : F.Realized T) (s : ℝ) : ideal T s = F.target s := by
  unfold ideal external
  rw [T.price,r.shared]
  unfold target Cluster.target Cluster.charge
  rw [Fintype.sum_sum_type,add_assoc]
  simp only [Labels.cluster,r.posA,r.posB,r.sizeA,r.sizeB]

variable [Fintype I] {D : Ports I M} {cost : ℝ}
    {U : Scheme M V T.Entry} {es : Event.Schedule I M V T.Entry}

/-- Finite data linking a prescribed Euclidean route to a scheme.
The local-step and ordered-limit obligations are checked separately
for every variable assignment. -/
structure Implements (T : Labels F.Letters) (s cost : ℝ) (D : Ports I M)
    (U : Scheme M V T.Entry) (es : Event.Schedule I M V T.Entry) : Prop where
  formats : F.Realized T
  bits : Tensor.bits M = F.m.total
  stages : es.filterMap Event.spec = U.stages
  number : U.stages.length = F.count
  resets : es.length ≤ F.count+2
  entry : ∀ x y, T.endpoint false x = T.endpoint false y → ∀ i, U.start i x = U.start i y
  exit : ∀ x y, T.endpoint true x = T.endpoint true y → ∀ i, U.finish x i = U.finish y i
  locations : ∀ e ∈ es, Event.Located e D (external T s).layout s
  length : Event.wires es D ≤ cost

lemma Implements.ends (h : Implements T s cost D U es) :
    Event.Endpoints U (external T s).layout := by
  constructor
  · intro x y xy
    exact h.entry x y (T.endpoint_local (η:=height s F.m.total) false x y xy)
  intro x y xy
  exact h.exit x y (T.endpoint_local (η:=height s F.m.total) true x y xy)

lemma Implements.price (h : Implements T s cost D U es) (hs : 3 ≤ s)
    (paid : F.Paid s cost) :
    Event.wires es D + es.length * tax s ≤ ideal T s - gain s := by
  rw [h.formats.price]
  apply le_trans _ paid
  have sp : 0 < s := by linarith
  exact add_le_add h.length (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h.resets) (by unfold tax slab;positivity))

variable [Fintype M] [Nonempty I] [Nonempty M] {B R c : ℝ}

/-- Definition 16.1 with polynomial degree and height bounds. The
hypothesis about routed steps is purely local and does not involve any
global bound on the spectral value of a product. -/
theorem Implements.certificate (h : Implements T s cost D U es) (hs : 3 ≤ s)
    (hn : 1 ≤ F.m.total) (paid : F.Paid s cost)
    (routed : ∀ v : V → ℂ, Event.Ordered D s es (Event.present v))
    (rank : ∀ g ∈ U.stages, g.rank ≤ Fintype.card M)
    (w : V → ℂ) (norm : ∀ i, ‖w i‖ ≤ B) :
    ∃ z : AtgCheck.Transfer.Certificate (Bound (external T s).layout)
        (U.output w) (ideal T s - gain s) V,
      z.Fits (2*F.count+2) (Fintype.card M * Scheme.Volume U.stages) B := by
  let _ : Fintype T.Entry := Fintype.ofEquiv _ T.index
  rw [← h.number]
  exact Event.certificate w hs (hn.trans_eq h.bits.symm) h.ends h.stages h.locations
    routed (h.price hs paid) rank norm

theorem two_phase (h : Implements T s (F.length R s) D U es)
    (hR : 1 ≤ R) (hs : 3 ≤ s) (big : 1 ≤ fraction R * s)
    (ok : F.TwoPhase R s) (half : F.splitError ≤ fraction R * F.m.D)
    (routed : ∀ v : V → ℂ, Event.Ordered D s es (Event.present v))
    (rank : ∀ g ∈ U.stages, g.rank ≤ Fintype.card M)
    (w : V → ℂ) (norm : ∀ i, ‖w i‖ ≤ B) :
    ∃ z : AtgCheck.Transfer.Certificate (Bound (external T s).layout)
        (U.output w) (ideal T s - gain s) V,
      z.Fits (2*F.count+2) (Fintype.card M * Scheme.Volume U.stages) B :=
  h.certificate hs ok.memory (F.finite_gap hR hs big ok half) routed rank w norm

theorem one_phase (h : Implements T s (F.lengthB s) D U es)
    (hs : 3 ≤ s) (big : 1 ≤ fractionB c * s)
    (ok : F.OnlyB c s) (half : F.splitErrorB ≤ fractionB c * F.m.D)
    (routed : ∀ v : V → ℂ, Event.Ordered D s es (Event.present v))
    (rank : ∀ g ∈ U.stages, g.rank ≤ Fintype.card M)
    (w : V → ℂ) (norm : ∀ i, ‖w i‖ ≤ B) :
    ∃ z : AtgCheck.Transfer.Certificate (Bound (external T s).layout)
        (U.output w) (ideal T s - gain s) V,
      z.Fits (2*F.count+2) (Fintype.card M * Scheme.Volume U.stages) B :=
  h.certificate hs ok.memory (F.finite_gap_B hs big ok half) routed rank w norm

end Plan
end AtgCheck.Route
