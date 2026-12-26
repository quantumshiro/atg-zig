import AtgCheck.ProbePayment

/-! The selected links form a matching on the actual positions whenever tile inputs and outputs are distinct. The rounding loss is controlled by the minimum list length. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N l : ℕ} {P : Params} {x : Distances n N k}

namespace Board
variable [Fintype X] (B : Board X) (S : Finset (Chain X l))

def Proper := Greedy.Separate S ∧ ∀ w ∈ S,
  Linked B.edge w ∧ ∃ g, ∀ i, B.group (w i) = g

lemma selected [NeZero l] (mark : X → Option (Axis k)) : B.Proper (B.select mark l) :=
  ⟨(B.packed mark).disjoint,fun w hw =>
    ⟨((B.packed mark).valid w hw).1,((B.packed mark).valid w hw).2.1⟩⟩

omit [Fintype X] in
lemma matching (h : Greedy.Separate S) (f : X → I) (inj : Function.Injective f)
    (i : Fin l) : Set.InjOn (fun w : Chain X l => f (w i)) S := by
  intro w hw v hv eq
  exact h _ hw _ hv i i (inj eq)

end Board

/-- Pull a sampler back along the occupied output and input slots. -/
theorem occupied {G : Finset X} {A : Finset I} {a : ℕ} {join : I → I → Prop}
    (mix : Covers join A a) (src dst : X → I)
    (s : Set.MapsTo src G A) (d : Set.MapsTo dst G A)
    (is : Set.InjOn src G) (id : Set.InjOn dst G) :
    Covers (fun x y => join (dst x) (src y)) G a := by
  intro u hu a₁ v hv a₂
  have left : u.image dst ⊆ A := by
    intro i hi
    obtain ⟨x,h,rfl⟩ := mem_image.mp hi
    exact d (hu h)
  have right : v.image src ⊆ A := by
    intro i hi
    obtain ⟨x,h,rfl⟩ := mem_image.mp hi
    exact s (hv h)
  obtain ⟨i,hi,j,hj,m⟩ := mix _ left (by rw [card_image_of_injOn (id.mono hu)]; exact a₁)
    _ right (by rw [card_image_of_injOn (is.mono hv)];exact a₂)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact ⟨x,hx,y,hy,m⟩

namespace Params

def fraction (P : Params) (k l : ℕ) (C : ℝ) := P.T^2/(64*k*k*l*C)

variable {L : ℝ} [NeZero k] [NeZero l]

lemma fraction_pos (m : 0 < L) : 0 < P.fraction k l L := by
  have t := P.T_pos
  have a : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have b : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  unfold fraction
  positivity

lemma sampler_fraction (m : 0 < L) :
    4*k*l*P.fraction k l L*L < P.T^2/(8*k) := by
  have t := P.T_pos
  have a : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have b : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  unfold fraction
  field_simp
  norm_num

theorem spare {B : Board (Tile n N)} (m : 0 < L)
    (bound : (∑ g, (B.size g:ℝ)) ≤ L*n*N)
    (threshold : ∀ g, B.a g = ⌈P.fraction k l L * B.size g⌉₊)
    (large : ∀ g, 1 ≤ P.fraction k l L * B.size g) :
    P.Spare l B k := by
  have a : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have b : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have f := P.fraction_pos (k:=k) (l:=l) m
  have ct (g : B.G) : (B.a g:ℝ) ≤ 2 * P.fraction k l L * B.size g := by
    rw [threshold]
    linarith [large g,Nat.ceil_lt_add_one
      (show 0 ≤ P.fraction k l L*B.size g by positivity)]
  have len := sum_le_sum (s:=univ) fun g _ => ct g
  rw [← mul_sum] at len
  refine (mul_le_mul_of_nonneg_left
    (len.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (show 0 ≤ 4*(k:ℝ)*l by positivity)).trans ?_
  unfold fraction
  exact le_of_eq (by field_simp;ring)

end Params

end AtgCheck.Probe
