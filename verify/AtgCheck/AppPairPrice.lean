import AtgCheck.AppPairSign

/-! Both tensor restrictions between the signed sector and a wire.
This also covers coincident sites and characteristic two. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def decode (a : Level n) (x : Col n) : Slice a :=
  if h : hammingWeight x = a.val then ⟨x,h⟩ else Classical.choice (slice_ne a)

lemma decode_val (a : Level n) {x : Col n} (h : hammingWeight x = a.val) :
    (decode a x).val = x := by rw [decode,dif_pos h]

lemma pair_live (a : Level n) : Live (determinant (ones K Bool)) n (pair_key a) := by
  obtain ⟨i⟩ := slice_ne a
  refine Function.ne_iff.mpr ⟨two (1-i.val) i.val,?_⟩
  simp [pair_entry,wire,orient]

lemma pair_levels {k : Degree Bool} (h : Live (determinant (ones K Bool)) n k) :
    ∃ a : Level n, pair_key a = k := by
  have sum := degree_total _ h
  rw [Fintype.sum_bool,Fintype.card_unit,mul_one] at sum
  refine ⟨⟨k true,by omega⟩,?_⟩
  funext i
  cases i
  · change n - k true = k false
    omega
  rfl

variable (K : Type) [Field K] (x y : E) (a : Level n)

lemma pair_wire :
    (object (determinant (ones K Bool)) (two x y) n (pair_key a)).Res
      (Raw.edge K x y (Slice a)).obj := by
  let L := Layout.wire x y (Slice a)
  have h : L.At y (fun q => orient K q.2.val) := by
    intro s t g
    simp only [g.2 rfl]
  have g : L.Local (slots (two x y) n) (fun q => two (1-q.1.val) q.2.val) := by
    intro z s t e i k
    cases i
    · simp only [two_left,e.1 k]
    simp only [two_right,e.2 k]
  refine res_mask g h.pure ?_
  rintro ⟨i,j⟩
  rw [pair_entry]
  simp [orient,mul_assoc]

lemma wire_pair :
    (Raw.edge K x y (Slice a)).obj.Res
      (object (determinant (ones K Bool)) (two x y) n (pair_key a)) := by
  let L := slots (two x y) n
  have h : L.At y (fun s => orient K (s true)) := by
    intro s t e
    simp only [e true rfl]
  let f (s : Sheet Bool n) := (decode a (1 - s false),decode a (s true))
  have g : L.Local (Layout.wire x y (Slice a)) f := by
    intro z s t e
    exact ⟨fun hz => by simp only [f,e false hz],fun hz => by simp only [f,e true hz]⟩
  refine res_mask g ((pure_degree _ (pair_key a)).mul h.pure) ?_
  intro s
  by_cases e : degree s = pair_key a
  · have t : hammingWeight (1 - s false) = a.val := by
      have q : hammingWeight (s false) = n - a.val := congrFun e false
      have l := complement_size (s false)
      omega
    have u : hammingWeight (s true) = a.val := congrFun e true
    have eq : decode a (1 - s false) = decode a (s true) ↔ 1 - s false = s true := by
      rw [← Subtype.val_inj,decode_val a t,decode_val a u]
    change sector _ _ s = wire _ K (f s) * _
    simp [sector,e,pair_signed,wire,f,eq,ite_mul]
  simp [sector,e]

variable {K} (p : Price K E)

theorem pair_price :
    Real.log 2 * p (object (determinant (ones K Bool)) (two x y) n (pair_key a)) =
      p.d x y * Real.log (n.choose a.val) := by
  let := slice_ne a
  rw [le_antisymm (p.res (wire_pair K x y a)) (p.res (pair_wire K x y a)),p.edge,
    bits,Nat.card_eq_fintype_card,slice_card,Real.logb]
  field_simp [log_pos.ne']

end AtgCheck.Scored
