import AtgCheck.RouteKernel

/-! Section 17.2. Move an arbitrary product basis along the individual
segments of a route. The only charge for a local operation is the wire
length to and from the operation. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}

structure Ports (I M : Type) where
  alphabet : I → Type
  [finite : ∀ i, Fintype (alphabet i)]
  coords : M ≃ ((i : I) → alphabet i)

attribute [instance] Ports.finite

namespace Ports
variable (D : Ports I M) {p q r : I → Plane}

def layout (p : I → Plane) :=
  (Layout.pi fun i => Layout.atom (p i) (D.alphabet i)).comap D.coords

lemma supp (p : I → Plane) : (D.layout p).supp ⊆ Set.range p := by
  rw [layout,Layout.supp_comap]
  intro x h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
  exact ⟨i,(Layout.supp_atom _ _ hi : x = p i).symm⟩

lemma meet (a : Plane) (u v : M) (h : (D.layout (fun _ => a)).rel a u v) :
    u = v := D.coords.injective (funext fun i => h i rfl)

variable [Fintype I]
def charge (p q : I → Plane) := ∑ i, dist (p i) (q i) * bits (D.alphabet i)

lemma reverse (p q : I → Plane) : D.charge p q = D.charge q p :=
  sum_congr rfl fun _ _ => by rw [dist_comm]

lemma nonneg (p q : I → Plane) : 0 ≤ D.charge p q :=
  sum_nonneg fun _ _ => mul_nonneg dist_nonneg (bits_nonneg _)

lemma triangle (p q r : I → Plane) : D.charge p r ≤ D.charge p q + D.charge q r := by
  rw [charge,charge,charge,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (dist_triangle ..) (bits_nonneg _)

variable [Fintype M] [Nonempty M]

instance symbol (i : I) : Nonempty (D.alphabet i) := ⟨D.coords (Classical.ofNonempty : M) i⟩

lemma size : ∑ i, bits (D.alphabet i) = bits M := by
  simp only [bits_eq,Fintype.card_congr D.coords,Fintype.card_pi,Nat.cast_prod]
  rw [Real.logb_prod]
  intro i _
  positivity

lemma charge_bound (h : ∀ i, dist (p i) (q i) ≤ t) : D.charge p q ≤ t * bits M := by
  rw [← D.size,Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (bits_nonneg _)

lemma paid (h : ∀ i, t ≤ dist (p i) (q i)) : bits M * t ≤ D.charge p q := by
  rw [← D.size,Finset.sum_mul]
  exact sum_le_sum fun i _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h i) (bits_nonneg _)

/-- A separate elementary wire for every coordinate. -/
theorem wires (p q : I → Plane) :
    Cost (D.layout q) (D.layout p) 1 (D.charge p q) := by
  let E (i : I) := Raw.edge ℂ (p i) (q i) (D.alphabet i)
  let L := (D.layout q).prod (D.layout p)
  let f (x : M × M) : (Raw.pi E).X := fun i => (D.coords x.2 i,D.coords x.1 i)
  have l : L.Local (Raw.pi E).lay f := fun _ _ _ h i => ⟨h.2 i,h.1 i⟩
  have e : (fun x => (Raw.pi E).val (f x)) = kernel (1 : Matrix M M ℂ) := by
    funext x
    change (∏ i, wire (D.alphabet i) ℂ (D.coords x.2 i,D.coords x.1 i)) = _
    simp [wire,Finset.prod_boole,← funext_iff,kernel,Matrix.one_apply,eq_comm]
  have h := Layout.res_pull (Raw.pi E).val l
  rw [e] at h
  intro m hm _
  have a : (Raw.pi E).obj.Res (Raw.of L (kernel (1 : Matrix M M ℂ))).obj :=
    Obj.res_obj.mpr h
  apply (restriction m a).trans
  rw [Raw.pi_obj]
  obtain ⟨_,_,_,_,_,v,hv⟩ := m.big
  rw [← hv,map_prod]
  refine (v.prod_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [hv]
  exact ((rates_rules m).wire _ _ _).trans_le (by rw [hm])

end Ports
end AtgCheck.Route
