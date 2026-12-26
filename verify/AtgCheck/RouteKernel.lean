import AtgCheck.RouteSlab
import AtgCheck.Flatten

/-! Circuit composition in the whole-plane model. Matrices are kernels
on a pair of layouts. Contracting the middle layout gives the matrix
product, including arbitrary rectangular endpoints. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}

section Composition
variable [Fintype M] [Fintype N] [Fintype X] [Fintype Y]
variable {P : Layout Plane M} {Q : Layout Plane N} {S : Layout Plane X}
variable {A : Matrix M N ℂ} {B : Matrix N X ℂ}

def kernel (A : Matrix M N ℂ) : M × N → ℂ := fun p => A p.1 p.2
def Cost (P : Layout Plane M) (Q : Layout Plane N) (A : Matrix M N ℂ) (w : ℝ) :=
  Bound (P.prod Q) (kernel A) w

lemma obtain_bound {u : M → ℂ} {v : N → ℂ}
    (h : Bound P u w) (res : P.Res u Q v) : Bound Q v w := by
  intro p hp ne
  have e : (Raw.of P u).obj.Res (Raw.of Q v).obj := Obj.res_obj.mpr res
  exact (restriction p e).trans (h p hp (Raw.obj_ne.mp (e.ne (Raw.obj_ne.mpr ne))))

lemma pure_bound {u : M → ℂ} (h : P.Pure u) : Bound P u 0 := by
  intro p _ _
  obtain ⟨_,_,σ,_,_,q,e⟩ := p.big
  rw [← e,base_tensor]
  exact (q.pure_cost _ (h.hom σ)).le

lemma product_bound {u : M → ℂ} {v : N → ℂ}
    (hu : Bound P u w) (hv : Bound Q v t) :
    Bound (P.prod Q) (tmul u v) (w+t) := by
  intro p hp ne
  change p ((Raw.of P u).prod (Raw.of Q v)).obj ≤ _
  rw [Raw.prod_obj]
  have un : u ≠ 0 := by
    intro h
    exact ne (funext fun r => by simp [h])
  have vn : v ≠ 0 := by
    intro h
    exact ne (funext fun r => by simp [h])
  exact (prices_mul p _ _).trans (add_le_add (hu p hp un) (hv p hp vn))

lemma Cost.mono (ha : Cost P Q A w) (h : w ≤ t) : Cost P Q A t :=
  fun p hp n => (ha p hp n).trans h

lemma Cost.zero (P : Layout Plane M) (Q : Layout Plane N) (w : ℝ) :
    Cost P Q 0 w := by
  intro _ _ ne
  exact (ne rfl).elim

lemma free (pure : (P.prod Q).Pure (kernel A)) : Cost P Q A 0 := pure_bound pure

/-- One arbitrary gate at a point holding both boundary indices. -/
lemma meeting (a : Plane) (m : ∀ i j, P.rel a i j → i = j)
    (n : ∀ i j, Q.rel a i j → i = j) (A : Matrix M N ℂ) : Cost P Q A 0 :=
  free (Layout.At.pure (s:=a) (fun _ _ h => congrArg₂ A (m _ _ h.1) (n _ _ h.2)))

theorem Cost.mul (ha : Cost P Q A w) (hb : Cost Q S B t) :
    Cost P S (A*B) (w+t) := by
  let W := (P.prod S).prod Q
  let e (p : (M × X) × N) : (M × N) × (N × X) := ((p.1.1,p.2),(p.2,p.1.2))
  have l : W.Local ((P.prod Q).prod (Q.prod S)) e :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩
  have k := Layout.res_pull_contract (tmul (kernel A) (kernel B)) l (W.pure_const 1)
  apply obtain_bound (product_bound ha hb)
  have e' : kernel (A*B) = (fun y : M × X => ∑ z, A y.1 z * B z y.2) :=
    funext fun _ => Matrix.mul_apply ..
  rw [e']
  simpa only [tmul_apply,kernel,e,mul_one] using k

lemma Cost.mask (ha : Cost P Q A w) (g : M × N → ℂ) (h : (P.prod Q).Pure g) :
    Cost P Q (Matrix.of fun i j => A i j * g (i,j)) w :=
  obtain_bound ha (Layout.res_mul _ h)

theorem Cost.finish {B' : Matrix M X ℂ} (ha : Cost P S B' w) (g : M × X → ℂ)
    (h : (P.prod S).Pure g) :
    Bound S (fun x => ∑ i, g (i,x) * B' i x) w := by
  let e (x : X × M) := (x.2,x.1)
  have l : (S.prod P).Local (P.prod S) e := fun _ _ _ h => ⟨h.2,h.1⟩
  have k := Layout.res_pull_contract (kernel B') l (h.pull l)
  apply obtain_bound ha
  simpa only [kernel,e,mul_comm] using k

lemma Cost.unwire (a b : Plane) (M : Type) [Fintype M] [Nonempty M] :
    Cost (Layout.atom a M) (Layout.atom b M) 1 (dist a b * bits M) := by
  intro p hp _
  have h := (rates_rules p).wire a b M
  rw [hp] at h
  have e : kernel (1 : Matrix M M ℂ) = wire M ℂ := by
    funext x
    simp [kernel,wire,Matrix.one_apply]
  rw [e]
  exact h.le

end Composition
end AtgCheck.Route
