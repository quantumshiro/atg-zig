import AtgCheck.AppCoefficient
import AtgCheck.AppBlockLimit
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

/-! Extend an input list by zero degrees. A permutation of the labels
has one sign per degree table, including a change of input order. -/

def pad [Zero X] (f : I → J) (a : I → X) : J → X := Function.extend f a 0

lemma keep [Zero X] {f : I → J} (hf : Function.Injective f) (a : I → X) (i : I) :
    pad f a (f i) = a i := hf.extend_apply a 0 i

lemma drop [Zero X] {f : I → J} (a : I → X) {j : J} (hj : j ∉ Set.range f) :
    pad f a j = 0 := Function.extend_apply' (f := f) a (0 : J → X) _ hj

lemma unpad [Zero X] {f : I → J} (hf : Function.Injective f) {a : J → X}
    (ha : ∀ j ∉ Set.range f, a j = 0) : pad f (a ∘ f) = a := by
  funext j
  by_cases h : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    exact keep hf _ i
  rw [drop _ h,ha j h]

lemma pad_injective [Zero X] {f : I → J} (hf : Function.Injective f) :
    Function.Injective (pad (X := X) f) :=
  fun a b h => funext fun i => by simpa only [keep hf] using congrFun h (f i)

lemma degree_pad {f : I → J} (hf : Function.Injective f) (s : Sheet I n) :
    degree (pad f s) = pad f (degree s) := by
  funext j
  by_cases h : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    simp only [degree,keep hf]
  simp [degree,drop _ h,hammingWeight]

def raise (f : I → J) (p : I ×ₗ X) : J ×ₗ X := toLex (f (ofLex p).1,(ofLex p).2)

lemma pad_relabel {f : I → J} (hf : Function.Injective f) (s : Sheet I n) :
    Relabel (raise f) (collect s) (collect (pad f s)) := by
  refine ⟨fun a b h => ?_,fun i => ?_,fun j bad => ?_⟩
  · apply ofLex.injective
    exact Prod.ext (hf (congrArg (fun i => (ofLex i).1) h))
      (congrArg (fun i => (ofLex i).2) h)
  · exact congrFun (keep hf s _) _
  have b : (ofLex j).1 ∉ Set.range f := by
    rintro ⟨i,hi⟩
    exact bad ⟨toLex (i,(ofLex j).2),congrArg toLex (Prod.ext hi rfl)⟩
  exact congrFun (drop s b) _

variable [Fintype I] [LinearOrder I] [LinearOrder J]

def pad_sign (f : I → J) (k : Degree I) := inversions f (fun i => (k i : Bit))

lemma raise_sign {f : I → J} (hf : Function.Injective f) (s : Sheet I n) :
    inversions (raise f) (collect s) = pad_sign f (degree s) := by
  rw [inversions,upper_lex]
  have same (i : I) :
      upper (fun a b : Fin n => revBit (raise f) (toLex (i,a)) (toLex (i,b)) *
        (s i a * s i b)) = 0 := by
    apply Eq.trans (ExteriorCost.upper_congr (g := fun _ _ => 0) ?_)
    · simp [upper]
    intro a b l
    simp [revBit,raise,Prod.Lex.toLex_lt_toLex,l.not_gt]
  simp only [collect,ofLex_toLex,same,sum_const_zero,zero_add]
  refine ExteriorCost.upper_congr fun i j h => ?_
  simp [revBit,raise,Prod.Lex.toLex_lt_toLex,hf.ne h.ne',degree,parity,mul_sum,sum_mul]
  split
  · exact sum_comm
  rfl

variable [Fintype J] [Fintype R] [LinearOrder R] (v : Columns K J R)

lemma signed_pad {f : I → J} (hf : Function.Injective f) (s : Sheet I n) :
    signed (determinant (v ∘ f)) s =
      phase K (pad_sign f (degree s)) * signed (determinant v) (pad f s) := by
  rw [← coefficient,← coefficient,← raise_sign hf]
  exact relabel_det (tensorColumns v n) (pad_relabel hf s)

lemma sector_pad {f : I → J} (hf : Function.Injective f) (k : Degree I) (s : Sheet I n) :
    sector (determinant (v ∘ f)) k s =
      sector (determinant v) (pad f k) (pad f s) * phase K (pad_sign f k) := by
  unfold sector
  simp only [degree_pad hf,(pad_injective hf).eq_iff,signed_pad v hf]
  split
  · next h => rw [h,mul_comm]
  exact (zero_mul _).symm

lemma res_pad {f : I → J} (hf : Function.Injective f) (x : J → E) (k : Degree I) :
    (object (determinant v) x n (pad f k)).Res
      (object (determinant (v ∘ f)) (x ∘ f) n k) := by
  refine res_mask (f := pad f) ?_ ((slots (x ∘ f) n).pure_const (phase K (pad_sign f k)))
    (sector_pad v hf k)
  intro a s t h j e
  by_cases c : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := c
    rw [keep hf,keep hf]
    exact h i e
  rw [drop _ c,drop _ c]

omit [LinearOrder I] [LinearOrder J] in
lemma score_pad {f : I → J} (hf : Function.Injective f) (t : J → ℝ) (k : Degree I) :
    score (t ∘ f) k = score t (pad f k) := by
  exact Fintype.sum_of_injective f hf _ _ (fun j h => by simp [drop _ h])
    (fun i => by rw [keep hf]; rfl)

abbrev Pos (E : Type) := E × ℝ
def amount (p : Price K E) (b : J → Pos E) :=
  maximum (determinant v) p (fun i => (b i).1) (fun i => (b i).2)
def Φ (p : Price K E) (b : J → Pos E) :=
  phi (determinant v) p (fun i => (b i).1) (fun i => (b i).2)

omit [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J] [LinearOrder R] [Fintype R] in
lemma spans.of_comp {v : Columns K J R} (f : I → J) (h : spans (v ∘ f)) : spans v :=
  top_unique (h.ge.trans (Submodule.span_mono (Set.range_comp_subset_range f v)))

variable (p : Price K E) (b : J → Pos E)

lemma amount_limit (hv : spans v) :
    Tendsto (fun n : ℕ => amount v p b n / n) atTop (𝓝 (Φ v p b)) :=
  converges _ _ _ _ ((spanning v).mpr hv)

lemma amount_sub {f : I → J} (hf : Function.Injective f) (h : spans (v ∘ f)) (n : ℕ) :
    amount (v ∘ f) p (b ∘ f) n ≤ amount v p b n := by
  let x j := (b j).1
  let t j := (b j).2
  obtain ⟨k,hk,eq⟩ := best _ p (x ∘ f) (t ∘ f) ((spanning _).mpr h) n
  have q := res_pad (n := n) v hf x k
  have g := (live_object ..).mp (q.ne ((live_object ..).mpr hk))
  refine eq.le.trans (le_trans ?_ (le_maximum _ p x t g))
  exact add_le_add (mul_le_mul_of_nonneg_left (p.res q) log_pos.le) (score_pad hf t k).le

theorem sublist {f : I → J} (hf : Function.Injective f) (h : spans (v ∘ f)) :
    Φ (v ∘ f) p (b ∘ f) ≤ Φ v p b := by
  apply le_of_tendsto_of_tendsto (amount_limit _ _ _ h) (amount_limit _ _ _ (spans.of_comp f h))
  filter_upwards with n using div_le_div_of_nonneg_right (amount_sub _ _ _ hf h n) (by positivity)

theorem reindex (f : I ≃ J) (h : spans v) : Φ (v ∘ f) p (b ∘ f) = Φ v p b := by
  have sp : spans (v ∘ f) := spans.of_comp f.symm (by simpa [Function.comp_def] using h)
  refine le_antisymm (sublist _ _ _ f.injective sp) ?_
  have t := sublist (v ∘ f) p (b ∘ f) f.symm.injective
    (by simpa [Function.comp_def] using h)
  simpa [Function.comp_def] using t

end AtgCheck.Scored
