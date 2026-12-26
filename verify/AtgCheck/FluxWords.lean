import AtgCheck.Moves

/-! A common alphabet at each location, independent of the number of
original legs or the choice of a determining set at each pole. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}

abbrev Word (D : I → Type) := ∀ i, D i
abbrev Fiber (o : I → S) (s : S) := {i // o i = s}
abbrev Packet (o : I → S) (D : I → Type) (j : U × S) := ∀ i : Fiber o j.2, D i.val
abbrev Rep (U : Type) (o : I → S) (D : I → Type) := ∀ j : U × S, Packet o D j

variable (o : I → S)

def spread (U : Type) (x : Word D) : Rep U o D := fun _ i => x i.val

def read (u : U) (w : Rep U o D) (i : I) : D i := w (u,o i) ⟨i,rfl⟩

lemma read_repeat (u : U) (x : Word D) : read o u (spread o U x) = x := rfl

lemma repeat_eq (w : Rep U o D) (x : Word D) :
    w = spread o U x ↔ ∀ u, read o u w = x := by
  refine ⟨by rintro rfl u; rfl,fun h => ?_⟩
  funext ⟨u,s⟩ ⟨i,e⟩
  change o i = s at e
  subst s
  exact congrFun (h u) i

def duplicate [Zero K] (u : U) (b : Word D → K) (w : Rep U o D) : K :=
  if w = spread o U (read o u w) then b (read o u w) else 0

lemma dup_apply [Zero K] (u : U) (b : Word D → K) (x : Word D) :
    duplicate o u b (spread o U x) = b x := if_pos rfl

lemma dup_near [RCLike K] (u : U) {m : Mode} {q h : ℕ} {b b' : Word D → K}
    (near : Near m q h b b') : Near m q h (duplicate o u b) (duplicate o u b') := by
  intro w
  unfold duplicate
  split
  · exact near _
  rw [sub_zero]
  exact Noise.zero

abbrev Group (o : I → S) (P : U → Finset I) (j : U × S) :=
  {i // o i = j.2 ∧ i ∈ P j.1}

abbrev Part (o : I → S) (P : U → Finset I) (D : I → Type) (j : U × S) :=
  ∀ i : Group o P j, D i.val

variable (P : U → Finset I)

def part (j : U × S) (x : Word D) : Part o P D j := fun i => x i.val

def reader (j : U × S) (u : U) (w : Rep U o D) : Part o P D j :=
  fun i => w (u,j.2) ⟨i.val,i.prop.1⟩

lemma reader_repeat (j : U × S) (u : U) (x : Word D) :
    reader o P j u (spread o U x) = part o P j x := rfl

abbrev Codes [Zero K] (b : Word D → K) := ↥(Function.support b)

def project [Zero K] {b : Word D → K} (u : U) (x : Codes b) (i : P u) : D i.val :=
  x.val i.val

def Decodes [Zero K] (b : Word D → K) : Prop :=
  ∀ u, Function.Bijective (project P (b := b) u)

lemma identify [Zero K] {b : Word D → K} (hp : Decodes P b) (u : U) {x y : Codes b}
    (same : ∀ s, part o P (u,s) x.val = part o P (u,s) y.val) : x = y := by
  apply (hp u).1
  funext i
  exact congrFun (same (o i.val)) ⟨i.val,rfl,i.prop⟩

variable [Fintype I] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

lemma packet_bits [Fintype S] (u : U) :
    ∑ s, bits (Packet o D (u,s)) = ∑ i, bits (D i) := by
  simp only [Packet,bits_pi,Fiber]
  exact Fintype.sum_fiberwise o (fun i => bits (D i))

lemma total_bits [Fintype S] [Fintype U] :
    ∑ j : U × S, bits (Packet o D j) = Fintype.card U * ∑ i, bits (D i) := by
  rw [Fintype.sum_prod_type]
  simp [packet_bits]

lemma repeat_bits [Fintype S] [Fintype U] :
    bits (Rep U o D) = Fintype.card U * ∑ i, bits (D i) := by
  rw [Rep,bits_pi,total_bits]

lemma parts_bits [Fintype S] (u : U) :
    ∑ s, bits (Part o P D (u,s)) = ∑ i ∈ P u, bits (D i) := by
  simp only [Part,bits_pi]
  rw [← Finset.sum_attach (P u) (fun i => bits (D i))]
  change _ = ∑ i : P u, bits (D i.val)
  let f := fun i : ↥(P u) => o i.val
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun s _ => ?_
  let e : Group o P (u,s) ≃ {i : P u // f i = s} :=
    ⟨fun i => ⟨⟨i.val,i.prop.2⟩,i.prop.1⟩,fun i => ⟨i.val.val,i.prop,i.val.prop⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ fun _ => rfl

omit [Fintype I] in
lemma code_bits [Zero K] {b : Word D → K} (hp : Decodes P b) (u : U) :
    bits (Codes b) = ∑ i ∈ P u, bits (D i) := by
  rw [bits_congr (Equiv.ofBijective _ (hp u)),bits_pi]
  exact Finset.sum_attach (P u) (fun i => bits (D i))

lemma codes_le [Zero K] (b : Word D → K) :
    bits (Codes b) ≤ ∑ i, bits (D i) := by
  by_cases h : Nonempty (Codes b)
  · rw [bits_le_iff]
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective)).trans
      ((bits_le_iff (Word D) _).mp Motion.leg_bits)
  have : IsEmpty (Codes b) := not_nonempty_iff.mp h
  rw [bits_subsingleton]
  exact Finset.sum_nonneg fun _ _ => bits_nonneg _

end AtgCheck.Flux
