import AtgCheck.AppZonotope
import AtgCheck.AppChambers

/-! Sending a different digit for every chamber and symbol. The
recipient offsets may be singletons or the entire suffix of an order. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]


variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  [∀ i, Fintype (A i)] (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : Price K E) (hp : p.d = dist) (v : E)
open DiagonalPrice Pole
open scoped RealInnerProductSpace

def spoke (t : ℝ) (v : Chamber x) : E := t • tip (normals x) v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma spoke_set (t : ℝ) :
    univ.image (spoke x t) = (tips (normals x)).image (t • ·) := by
  rw [tips,image_image]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sources (t : ℝ) (u : E) :
    univ.image (fun v => u + spoke x t v) =
      (tips (normals x)).image (fun z => u + t • z) := by
  rw [tips,image_image]
  rfl

include hp in
lemma spoke_fee (t : ℝ) (u : E) (v : Chamber x) (q : Finset E) :
    p.width (Sum.elim (fun z => u + spoke x t z) (fun k : q => spoke x (t+1) v + k.val)) -
      p.width (fun z => u + spoke x t z) = widthStep x t v u q := by
  rw [width p hp,width p hp,image_elim,sources,
    image_finset q (fun y => spoke x (t+1) v + y)]
  rfl

variable [Fintype C]

include hp in
lemma spokes_price {t : ℝ} (ht : 0 ≤ t) :
    p (((symbols f sep x).copies (spoke x t)).obj K) =
      p ((symbols f sep x).obj K) + t * W (tips (normals x)) * bits C := by
  have prof (g : E) :
      support (univ.image (spoke x t)) (univ_nonempty.image _) g =
      ∑ i : normals x, max ⟪g,t • i.val⟫ ⟪g,-(t • i.val)⟫ := by
    generalize_proofs he
    revert he
    rw [spoke_set]
    intro he
    rw [support_smul _ (tips_ne _) _ ht,support_tips,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_neg_right,← abs_eq_max_neg,real_inner_smul_right,abs_mul,abs_of_nonneg ht]
  rw [zonotope f sep x p hp (spoke x t) (fun i : normals x => t • i.val)
    (fun i => -(t • i.val)) univ prof,spoke_set,W_image_smul _ ht]

include hp in
lemma spokes_label {t : ℝ} (ht : 0 ≤ t) :
    p ((Ket.label C (spoke x t)).obj K) = t * W (tips (normals x)) * bits C := by
  rw [label_price p hp,spoke_set,W_image_smul _ ht]

include hp in
lemma mail [Infinite K] (P Q : Ket E C) (t : ℝ) (u : I → E) (q : Chamber x → I → Finset E)
    (read : ∀ v i z c d, P.sees (u i + spoke x t z) c d →
      encode f (reading x v) c i = encode f (reading x v) d i)
    (finish : ∀ s c d, (∀ v i y, y ∈ q v i → s = spoke x (t+1) v + y →
      encode f (reading x v) c i = encode f (reading x v) d i) → Q.sees s c d) :
    p (Q.obj K) ≤ p (P.obj K) +
      ∑ v, ∑ i, weight f (reading x v) i * widthStep x t v (u i) (q v i) := by
  let L := Chamber x × I
  let D (r : L) : Type := Digit f (reading x r.1) r.2
  let (r : L) := Fintype.ofFinite (D r)
  let a (r : L) z := u r.2 + spoke x t z
  let b (r : L) (k : q r.1 r.2) := spoke x (t+1) r.1 + k.val
  let j (r : L) (c : C) : D r := encode f (reading x r.1) c r.2
  have h₁ : ∀ r ∈ univ, ∀ z c d, P.sees (a r z) c d → j r c = j r d :=
    fun r _ z c d => read r.1 r.2 z c d
  have h₂ : ∀ s c d, P.sees s c d →
      (∀ r ∈ univ, ∀ k, s = b r k → j r c = j r d) → Q.sees s c d :=
    fun s c d _ h => finish s c d fun v i y hy e => h (v,i) (mem_univ _) ⟨y,hy⟩ e
  refine le_trans (Ket.batch (I := L) (A := fun _ => Chamber x) (B := fun r => ↥(q r.1 r.2)) (D := D) P Q p a b j univ h₁ h₂) ?_
  change p _ + (∑ r : Chamber x × I, _) ≤ _
  rw [Fintype.sum_prod_type]
  exact le_of_eq (congrArg (p (P.obj K) + ·) (sum_congr rfl fun v _ => sum_congr rfl fun i _ => by
    rw [mul_comm]; exact congrArg (bits _ * ·) (spoke_fee x p hp _ _ _ _)))

end AtgCheck.Abelian
