import AtgCheck.Calculus

/-! Collect the information in labels with identical endpoint sets.
A coordinate pullback realizes a power of a fixed binary bundle.
Repeated ports and empty classes of labels are allowed. -/
noncomputable section
namespace AtgCheck.High
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter
open scoped Classical Pointwise

variable {E K : Type} {s : Finset E} {n : ℕ}

abbrev Parts (s : Finset E) := ↥s.powerset

instance partNe (s : Finset E) : Nonempty (Parts s) := s.powerset_nonempty.to_subtype

abbrev Ports (i : Parts s) := ↥i.val

def place (i : Parts s) (x : Ports i) : s :=
  ⟨x.val, Finset.mem_powerset.mp i.prop x.prop⟩

abbrev Alphabet (a : Parts s → ℕ) (i : Parts s) := Fin (2^a i)
abbrev Letters (a : Parts s → ℕ) := ∀ i : Parts s, Ports i → Alphabet a i

def layout (a : Parts s → ℕ) : Layout s (Letters a) :=
  Layout.pi fun i => Layout.shared (place i) (Alphabet a i)

def target (a : Parts s → ℕ) (K : Type) [CommSemiring K] : Letters a → K :=
  tpi fun i => shared (Ports i) (Alphabet a i) K

lemma letter_bits (n : ℕ) : bits (Fin (2^n)) = (n:ℝ) := by
  simp [bits,Real.logb_pow,Real.logb_self_eq_one]

lemma target_apply {a : Parts s → ℕ} [CommSemiring K] (x : Letters a) :
    target a K x = if ∀ i y z, x i y = x i z then 1 else 0 := by
  split
  · rename_i h
    exact Finset.prod_eq_one fun i _ => if_pos (h i)
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma target_ne (a : Parts s → ℕ) : target a ℤ ≠ 0 := by
  intro e
  have z := congrFun e (fun _ _ => 0)
  simp [target_apply] at z

lemma target_cast {a : Parts s → ℕ} [Field K] :
    (fun i => (target a ℤ i : K)) = target a K := by
  funext x
  simp [target_apply]

lemma target_price (p : Price ℚ s) (a : Parts s → ℕ) :
    p (tensorObj (layout a) (fun i => (target a ℤ i : ℚ))) =
      ∑ i, p.width (place i) * a i := by
  rw [target_cast]
  let R (i : Parts s) := Raw.label ℚ (place i) (Alphabet a i)
  change p (Raw.pi R).obj = _
  rw [Raw.pi_obj,Price.prod _ _ _ (fun i _ => Raw.label_ne _ _ _)]
  exact Finset.sum_congr rfl fun i _ => by rw [Price.label,letter_bits]

variable {b : Bundle E} (hb : b.On s)

def kind (hb : b.On s) (j : b.J) : Parts s := ⟨b.ends j,Finset.mem_powerset.mpr (hb.ends j)⟩

abbrev Fiber (hb : b.On s) (i : Parts s) := {j // kind hb j = i}
abbrev Joint (hb : b.On s) (i : Parts s) := ∀ j : Fiber hb i, b.A j.val

def payload (hb : b.On s) (i : Parts s) : ℝ := bits (Joint hb i)

lemma sum_kind (w : Finset E → ℝ) :
    ∑ i, w i.val * payload hb i = b.charge w := by
  unfold payload Joint
  simp_rw [bits_pi,Finset.mul_sum]
  unfold Bundle.charge
  rw [← Fintype.sum_fiberwise (kind hb)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : b.ends j.val = i.val := congrArg Subtype.val j.prop
  rw [e]

lemma payload_le (i : Parts s) : payload hb i ≤ b.load := by
  have z := sum_kind hb (fun _ => 1)
  simp only [one_mul,Bundle.charge] at z
  rw [Bundle.load,← z]
  exact Finset.single_le_sum (f := payload hb) (fun j _ => bits_nonneg _) (Finset.mem_univ i)

variable {a : Parts s → ℕ}

lemma encode (bound : ∀ i, (n:ℝ)*a i ≤ payload hb i) (i : Parts s) :
    Nonempty ((Fin n → Alphabet a i) ↪ Joint hb i) := by
  apply Function.Embedding.nonempty_of_card_le
  have le : bits (Fin n → Alphabet a i) ≤ bits (Joint hb i) := by
    rw [bits_fun,Nat.card_fin,letter_bits]
    exact bound i
  have card := (bits_le_iff _ _).mp le
  rw [show 2^bits (Joint hb i) = (Fintype.card (Joint hb i):ℝ) by
    unfold bits
    rw [Nat.card_eq_fintype_card, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]] at card
  exact_mod_cast card


variable (code : ∀ i, (Fin n → Alphabet a i) ↪ Joint hb i)

def restrictCoord (x : Fin n → Letters a) (j : b.J) (p : b.P j) : b.A j :=
  code (kind hb j) (fun k => x k (kind hb j) ⟨_,b.mem_ends j p⟩) ⟨j,rfl⟩

lemma restrict_local :
    (((layout a).pow n).map Subtype.val).Local b.layout (restrictCoord hb code) := by
  intro z x y h j p e
  let u : Ports (kind hb j) := ⟨_,b.mem_ends j p⟩
  have eq : (fun k => x k (kind hb j) u) = (fun k => y k (kind hb j) u) :=
    funext fun k => h (place (kind hb j) u) e.symm k (kind hb j) u rfl
  exact congrArg (fun f => code (kind hb j) f ⟨j,rfl⟩) eq

lemma at_port (x : Fin n → Letters a) (i : Parts s) (j : Fiber hb i) (y : Ports i) :
    ∃ p : b.P j.val, restrictCoord hb code x j.val p =
      code i (fun k => x k i y) j := by
  obtain ⟨j,e⟩ := j
  subst i
  obtain ⟨y,hy⟩ := y
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (show y ∈ b.ends j from hy)
  exact ⟨p,rfl⟩

lemma agrees (x : Fin n → Letters a) :
    b.Agree (restrictCoord hb code x) ↔ ∀ k i y z, x k i y = x k i z := by
  constructor
  · intro h k i y z
    have eq : (fun k => x k i y) = (fun k => x k i z) := by
      apply (code i).injective
      funext j
      obtain ⟨p,ep⟩ := at_port hb code x i j y
      obtain ⟨r,er⟩ := at_port hb code x i j z
      exact ep.symm.trans ((h _ p r).trans er)
    exact congrFun eq k
  intro h j p r
  exact congrArg (fun f => code (kind hb j) f ⟨j,rfl⟩)
    (funext fun k => h k _ ⟨_,b.mem_ends j p⟩ ⟨_,b.mem_ends j r⟩)

lemma restrict_target [Field K] (x : Fin n → Letters a) :
    tpow (fun i => (target a ℤ i : K)) n x = b.Y K (restrictCoord hb code x) := by
  rw [target_cast,b.Y_apply,agrees hb code,tpow_apply]
  split
  · rename_i h
    exact Finset.prod_eq_one fun i _ => by rw [target_apply,if_pos (h i)]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [target_apply,if_neg hi])

lemma select_target [Field K] (bound : ∀ i, (n:ℝ)*a i ≤ payload hb i) :
    ∃ f : (Fin n → Letters a) → b.Index,
      (((layout a).pow n).map Subtype.val).Local b.layout f ∧
      ∀ x, tpow (fun i => (target a ℤ i : K)) n x = b.Y K (f x) := by
  let code := fun i => Classical.choice (encode hb bound i)
  exact ⟨restrictCoord hb code,restrict_local hb code,restrict_target hb code⟩

end AtgCheck.High
