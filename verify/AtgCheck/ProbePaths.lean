import AtgCheck.ProbeCables

/-! Turning a routing table into the core graph, the test at every root and the centers of the actual paths. The same wires and sampler ports are shared by all permutations. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G : Type} {m : G → ℕ} {a : G → ℕ} {D E n N l : ℕ}
variable [NeZero N]

structure Express (T : Harness n m) (p : Positions (Tile n N) G m)
    (τ : Equiv.Perm (Fin n)) : Prop where
  first (i : Fin n) : T.wire (.inl i) (.inr (p.src (i,0)))
  middle (i : Fin n) (u v : Fin N) : u.val + 1 = v.val →
    T.wire (.inr (p.dst (i,u))) (.inr (p.src (i,v)))
  last (i : Fin n) (u : Fin N) : u.val + 1 = N → T.wire (.inr (p.dst (i,u))) (.inl (τ i))

namespace Express
variable {T : Harness n m} {p : Positions (Tile n N) G m}
  {τ : Equiv.Perm (Fin n)} (h : Express T p τ) (A : Samplers m a D E)

def node (p : Positions (Tile n N) G m) (τ : Equiv.Perm (Fin n)) (i : Fin n) (r : Fin (N+1)) :=
  if r.val=0 then enter m i
  else if t : r.val<N then inColumn n (p.src (i,⟨r.val,t⟩)) else exit m (τ i)

omit [NeZero N] in
@[simp] lemma first_node (i : Fin n) : node p τ i 0 = enter m i := by simp [node]
@[simp] lemma last_node (i : Fin n) : node p τ i (Fin.last N) = exit m (τ i) := by
  simp [node,NeZero.ne N]

include h in
lemma start (i : Fin n) (j : Fin N) :
    T.ties A (node p τ i j.castSucc) (inColumn n (p.src (i,j))) ∨
      node p τ i j.castSucc = inColumn n (p.src (i,j)) := by
  by_cases u : j.val=0
  · have e : j=0 := Fin.ext u
    subst j
    exact Or.inl (Or.inl ⟨rfl,rfl,h.first i⟩)
  · exact Or.inr (by simp [node,u])

include h in
lemma finish (i : Fin n) (j : Fin N) :
    T.ties A (outColumn n (p.dst (i,j))) (node p τ i j.succ) := by
  apply Or.inl
  unfold node
  rw [if_neg (by simp)]
  split
  next b => exact ⟨rfl,rfl,h.middle i j ⟨j.succ.val,b⟩ rfl⟩
  next b => exact ⟨rfl,rfl,h.last i j (by simp at b;omega)⟩

variable [Fintype G]

def grid (h : Express T p τ) (A : Samplers m a D E) (pos : ∀ g, 0 < a g) :
    Grid (Column n m) n N where
  board := p.board A pos
  src x := inColumn n (p.src x)
  dst x := outColumn n (p.dst x)
  nodes := node p τ
  inputs := fun _ _ e => p.src_inj (Sum.inr.inj (congrArg Prod.snd e))
  outputs := fun _ _ e => p.dst_inj (Sum.inr.inj (congrArg Prod.snd e))
  first := by
    intro i j eq
    simp only [first_node] at eq
    exact Sum.inl.inj (congrArg Prod.snd eq)
  last := by
    intro i j eq
    simp only [last_node] at eq
    exact τ.injective (Sum.inl.inj (congrArg Prod.snd eq))
  ties := T.ties A
  start := h.start A
  finish i j := Or.inl (h.finish A i j)
  join _ _ e := Or.inr ⟨_,_,rfl,rfl,e⟩

def degree (k D E : ℕ) := 1+2*k+((1+D)+(1+E)+(1+1))

lemma bounded (pos : ∀ g, 0 < a g) (k : ℕ) :
    ((h.grid A pos).network k).bounded (degree k D E) :=
  Grid.bounded _ (T.outgoing_ties A) (T.incoming_ties A)

lemma columns : Fintype.card (Column n m) = 2*(n+∑ g, m g) := by
  simp [Column,Port,Slot]

lemma roots (k : ℕ) :
    Fintype.card (Grid.Site (Column n m) k) = 2*(n+∑ g, m g)*(2*k+1) := by
  rw [Fintype.card_prod,columns]
  simp [Layer,Axis]


theorem changes [NeZero n] [Laws]
    (pos : ∀ g, 0 < a g) (len : (∑ g, (m g:ℝ)) ≤ c*n*N)
    (mm : 0 ≤ M) (x y : Distances n N k)
    (extra : Grid.Site (Column n m) k → Grid.Site (Column n m) k → Prop)
    (r : ℕ) :
    let U := fun i => ((h.grid A pos).network k).scope i r extra M mm
    |Survey.total U x/n-Survey.total U y/n| ≤
      √((2*(1+c*N)*(2*k+1))*((degree k D E+1 : ℕ):ℝ)^r) *
        √((∑ i, (x i-y i)^2)/n) := by
  intro U
  have hn := NeZero.pos n
  refine Survey.lipschitz U (by positivity) (by positivity) _ _ ?_ ?_
  · intro i
    exact_mod_cast Network.overlap (m:=mm) (extra:=extra) (r:=r) (h.bounded A pos k) i
  · rw [roots]
    push_cast
    linarith [mul_le_mul_of_nonneg_right len (show 0 ≤ 2*(k:ℝ)+1 by positivity)]

end Express

end AtgCheck.Probe
