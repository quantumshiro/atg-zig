import AtgCheck.RoutePlain

/-! Moving the entire memory from the left endpoint across the
ordered output points costs at most N(1+η²). -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open AtgCheck.Laurent
variable {M : Type} {T : Labels I} {H : ℝ}

namespace Plain
variable [Fintype M] (D : Plain M T)

def path (η x : ℝ) := x + η^2*((x+1)/2)

lemma arrival (h : 1/3 ≤ x) : dist (line η x) origin ≤ path η x := by
  rw [dist_comm,path]
  exact (dist_triangle origin (line η (1/3)) (line η x)).trans
    (by linarith only [from_origin (η:=η),line_step (η:=η) h])

lemma continue_length (h : x ≤ y) :
    dist (line η y) (line η x) + path η x ≤ path η y := by
  rw [dist_comm,path,path]
  linarith only [line_step (η:=η) h]

variable [Fintype I]
variable (z : Variables M T → ℂ) (base : List I)

def states (l : List I) : Matrix M T.Entry ℂ :=
  Matrix.of (fun u x => (D.product base).layers z x (l.map D.gate) u)

def block (i : I) : Matrix M M ℂ := Matrix.of fun u v => z (.inr (.inr (i,u,v)))
def sees (i : I) (p : M × T.Entry) : ℂ :=
  if T.recorded p.2 i = D.project i p.1 then 1 else 0

omit [Fintype I] in
lemma update (i : I) (l : List I) :
    D.states z base (i :: l) =
      Matrix.of (fun u x => (block z i * D.states z base l) u x * D.sees i (u,x)) := by
  ext u x
  simp only [states,List.map_cons,Matrix.of_apply,Scheme.layers,D.entry,
    Matrix.mul_apply,sees,block]
  split <;> simp_all

local instance entries (T : Labels I) : Fintype T.Entry := Fintype.ofEquiv _ T.index

omit [Fintype M] in
lemma local_output (i : I) :
    ((Layout.atom (line η (T.pos i)) M).prod (T.bundle η).layout).Pure (D.sees i) := by
  apply Layout.At.pure (s:=line η (T.pos i))
  intro x y h
  have a : x.1 = y.1 := h.1 rfl
  have b := T.output_local (η:=η) i x.2 y.2 h.2
  simp only [sees,a,b]

lemma start :
    Cost (Layout.atom origin M) (T.bundle η).layout (D.states z base []) 0 := by
  apply free
  apply Layout.At.pure (s:=origin)
  intro x y h
  have a : x.1 = y.1 := h.1 rfl
  have b := T.endpoint_local (η:=η) false x.2 y.2 h.2
  change z (.inl (x.1,T.endpoint false x.2)) = z (.inl (y.1,T.endpoint false y.2))
  rw [a,b]

variable [Nonempty M]

lemma charge (l : List I) (ordered : l.Pairwise fun i j => T.pos j ≤ T.pos i)
    (lo : 1/3 ≤ y) (range : ∀ i ∈ l, 1/3 ≤ T.pos i ∧ T.pos i ≤ y) :
    Cost (Layout.atom (line η y) M) (T.bundle η).layout
      (D.states z base l) (path η y * bits M) := by
  induction l generalizing y with
  | nil =>
    have pay := (Cost.unwire (line η y) origin M).mul (D.start z base (η:=η))
    erw [Matrix.one_mul,add_zero] at pay
    exact pay.mono (mul_le_mul_of_nonneg_right (arrival lo) (bits_nonneg _))
  | cons i l ih =>
    obtain ⟨bound,tail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨a,b⟩ := range i List.mem_cons_self
    have earlier := ih tail a (fun j hj => ⟨(range _ (List.mem_cons_of_mem _ hj)).1,bound _ hj⟩)
    have gate : Cost (Layout.atom (line η (T.pos i)) M)
        (Layout.atom (line η (T.pos i)) M) (block z i) 0 :=
      meeting (P:=Layout.atom (line η (T.pos i)) M) (Q:=Layout.atom (line η (T.pos i)) M)
        (line η (T.pos i)) (fun _ _ h => h rfl) (fun _ _ h => h rfl) _
    have next := (gate.mul earlier).mask (D.sees i) (D.local_output (η:=η) i)
    erw [← D.update,zero_add] at next
    have total := (Cost.unwire (line η y) (line η (T.pos i)) M).mul next
    erw [Matrix.one_mul,← add_mul] at total
    exact total.mono (mul_le_mul_of_nonneg_right (continue_length b) (bits_nonneg _))

theorem price (l : List I) (ordered : l.Pairwise fun i j => T.pos j ≤ T.pos i)
    (range : ∀ i ∈ l, 1/3 ≤ T.pos i ∧ T.pos i ≤ 1) :
    Bound (T.bundle η).layout ((D.product l).output z) ((1+η^2)*bits M) := by
  have h := D.charge z l (η:=η) l ordered (by norm_num) range
  rw [show line η 1 = goal by simp [line,right],show path η 1 = 1+η^2 by unfold path;ring] at h
  let g : M × T.Entry → ℂ := fun p => z (.inr (.inl (T.endpoint true p.2,p.1)))
  have out : ((Layout.atom goal M).prod (T.bundle η).layout).At goal g := by
    intro x y eq
    have a : x.1 = y.1 := eq.1 rfl
    have b := T.endpoint_local (η:=η) true x.2 y.2 eq.2
    simp only [g,a,b]
  exact h.finish g out.pure

end Plain
end AtgCheck.Route
