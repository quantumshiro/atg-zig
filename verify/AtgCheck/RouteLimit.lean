import AtgCheck.RouteDecode

/-! Section 17.3. Transfer ordered limits of each decoded transition
to the entire product, remove inserted reset identities, and certify
the resulting polynomial family at every assignment. -/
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

namespace Event
variable [Fintype M]
variable {e : Event I M V X} {a : Matrix M X ℂ} {b : Matrix X M ℂ}
variable {es : Schedule I M V X} {m : Rules I M V X}
variable {D : Ports I M} {L : Layout Plane X}

variable {T : Type} {l : Filter T} {f : T → Rules I M V X}

def Approaches (es : Schedule I M V X) (l : Filter T)
    (f : T → Rules I M V X) (m : Rules I M V X) : Prop :=
  ∀ e ∈ es, ∀ i j, Tendsto (fun t => f t e i j) l (𝓝 (m e i j))

omit [Fintype M] in
lemma Approaches.previous (h : Approaches (e::es) l f m) : Approaches es l f m :=
  fun e' he => h e' (List.mem_cons_of_mem _ he)

lemma Approaches.layers (h : Approaches es l f m) (a : Matrix M X ℂ) (i : M) (x : X) :
    Tendsto (fun t => states a (f t) es i x) l (𝓝 (states a m es i x)) := by
  induction es generalizing i with
  | nil => exact tendsto_const_nhds
  | cons e rest ih =>
    simp only [states,project,Matrix.of_apply,Matrix.mul_apply]
    by_cases seen : e.seen x i = true
    · simp only [if_pos seen]
      exact tendsto_finsetSum _ fun j _ =>
        (h e List.mem_cons_self i j).mul (ih h.previous j)
    simp only [if_neg seen]
    exact tendsto_const_nhds

theorem Approaches.product (h : Approaches es l f m) (a : Matrix M X ℂ) (b : Matrix X M ℂ) :
    Tendsto (fun t => run es a b (f t)) l (𝓝 (run es a b m)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (h.layers a i x)

def present (w : V → ℂ) : Rules I M V X := fun e =>
  match e.spec with
  | none => 1
  | some g => Matrix.of (g.block w) + g.extra w

def first (P : Scheme M V X) (w : V → ℂ) := Matrix.of fun i x => w (P.start i x)
def finalMap (P : Scheme M V X) (w : V → ℂ) := Matrix.of fun x i => w (P.finish x i)

variable {P : Scheme M V X} (w : V → ℂ)

theorem strip (es : Schedule I M V X) (P : Scheme M V X) (i : M) (x : X) :
    states (first P w) (present w) es i x =
      P.layers w x (es.filterMap spec) i := by
  induction es generalizing i with
  | nil => rfl
  | cons e rest ih =>
    rw [states,List.filterMap_cons]
    cases eq : e.spec with
    | none =>
      simpa only [project,Matrix.of_apply,seen,present,eq,Matrix.one_mul,if_true] using ih i
    | some g =>
      simp only [project,Matrix.of_apply,seen,present,eq,Matrix.mul_apply,Matrix.add_apply,
        Scheme.layers,Gate.step,ih]
      split <;> simp

theorem readout (shape : es.filterMap spec = P.stages) :
    run es (first P w) (finalMap P w) (present w) = P.output w := by
  funext x
  unfold run Scheme.output
  exact sum_congr rfl fun i _ => by
    rw [strip,shape]
    rfl

/-- The first parameter is the follower parameter. For every fixed
nonzero follower parameter the inner limit is in the controller
parameter. No joint regularity is assumed. -/
def Ordered (D : Ports I M) (s : ℝ) (es : Schedule I M V X) (m : Rules I M V X) : Prop :=
  ∃ (u : ℂ → ℂ → Rules I M V X) (v : ℂ → Rules I M V X),
    (∀ t z, t ≠ 0 → z ≠ 0 → Routed D s es (u t z)) ∧
    (∀ t, t ≠ 0 → Approaches es (𝓝[≠] 0) (u t) (v t)) ∧
    Approaches es (𝓝[≠] 0) v m

structure Endpoints (P : Scheme M V X) (L : Layout Plane X) : Prop where
  start : ∀ x y, L.rel origin x y → ∀ i, P.start i x = P.start i y
  finish : ∀ x y, L.rel goal x y → ∀ i, P.finish x i = P.finish y i

variable [Fintype I] [Fintype X] [Nonempty M] [Nonempty I]

theorem ordered_price (hs : 3 ≤ s) (hn : 1 ≤ bits M)
    (lin : Starts a L) (out : Ends b L) (loc : ∀ e ∈ es, Located e D L s)
    (op : Ordered D s es m) :
    Bound L (run es a b m) (wires es D + es.length * tax s) := by
  obtain ⟨u,v,h,inner,outer⟩ := op
  exact ordered (w:=fun t z => run es a b (u t z))
    (g:=fun t => run es a b (v t)) (fun t z ht hz =>
      routed_price hs hn lin out loc (h t z ht hz))
    (fun t ht => (inner t ht).product a b) (outer.product a b)

theorem uniform (hs : 3 ≤ s) (hn : 1 ≤ bits M) (ep : Endpoints P L)
    (shape : es.filterMap spec = P.stages) (loc : ∀ e ∈ es, Located e D L s)
    (op : Ordered D s es (present w)) :
    Bound L (P.output w) (wires es D + es.length * tax s) := by
  rw [← readout w shape]
  exact ordered_price hs hn (fun x y h i => congrArg w (ep.start x y h i))
    (fun x y h i => congrArg w (ep.finish x y h i)) loc op

theorem certificate {u B : ℝ} (hs : 3 ≤ s) (hn : 1 ≤ bits M) (ep : Endpoints P L)
    (shape : es.filterMap spec = P.stages) (loc : ∀ e ∈ es, Located e D L s)
    (op : ∀ v : V → ℂ, Ordered D s es (present v))
    (price : wires es D + es.length * tax s ≤ u)
    (rank : ∀ g ∈ P.stages, g.rank ≤ Fintype.card M) (norm : ∀ v, ‖w v‖ ≤ B) :
    ∃ c : AtgCheck.Transfer.Certificate (Bound L) (P.output w) u V,
      c.Fits (2*P.stages.length+2) (Fintype.card M * Scheme.Volume P.stages) B :=
  P.certificate w rank norm (fun v p hp ne =>
    (uniform v hs hn ep shape loc (op v) p hp ne).trans price)

end Event
end AtgCheck.Route
