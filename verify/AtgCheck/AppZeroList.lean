import AtgCheck.AppRelabel

/-! Zero columns can be erased even at finite length. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

lemma col_zero {d : Col n} (h : hammingWeight d = 0) : d = 0 := by
  funext i
  have h0 : (d i).val = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f := fun i => (d i).val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le)
  rcases ExteriorCost.cases_bit (d i) with e|e
  · exact e
  simp [e] at h0

variable [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  [Fintype R] [LinearOrder R] (v : Columns K J R) (p : Price K E) (b : J → Pos E)

lemma undo_pad {f : I → J} (hf : Function.Injective f) (x : J → E) (k : Degree I) :
    (object (determinant (v ∘ f)) (x ∘ f) n k).Res
      (object (determinant v) x n (pad f k)) := by
  let A := slots x n
  have loc : A.Local (slots (x ∘ f) n) (fun s => s ∘ f) := fun _ _ _ h i => h (f i)
  refine res_mask loc (((pure_degree x (pad f k))).mul
    (A.pure_const (phase K (pad_sign f k)))) ?_
  intro y
  by_cases h : degree y = pad f k
  · have e : pad f (y ∘ f) = y := by
      apply unpad hf
      intro j hj
      apply col_zero
      exact (congrFun h j).trans (drop _ hj)
    simp only [sector_pad v hf,e,h,ite_true,one_mul,mul_assoc,phase_sq,mul_one]
  simp [sector,h]

omit [Fintype I] [LinearOrder I] in
lemma forced_zero {k : Degree J} (h : Live (determinant v) n k) {j : J} (hj : v j = 0) :
    k j = 0 := by
  obtain ⟨s,rfl,hs⟩ := (nonzero_sector ..).mp h
  have z : s j = 0 := by
    funext a
    rcases ExteriorCost.cases_bit (s j a) with e|e
    · exact e
    exact (chosen_ne v (hs a) e hj).elim
  simp [degree,z]

theorem remove_zeros {f : I → J} (hf : Function.Injective f) (h : spans (v ∘ f))
    (hz : ∀ j ∉ Set.range f, v j = 0) : Φ (v ∘ f) p (b ∘ f) = Φ v p b := by
  refine le_antisymm (sublist v p b hf h) ?_
  have hv := spans.of_comp f h
  apply le_of_tendsto_of_tendsto (amount_limit _ _ _ hv) (amount_limit _ _ _ h)
  filter_upwards with n
  apply div_le_div_of_nonneg_right _ (by positivity)
  let x j := (b j).1
  let t j := (b j).2
  obtain ⟨k,hk,eq⟩ := best _ p x t ((spanning v).mpr hv) n
  have e := unpad hf (a := k) fun j hj => forced_zero v hk (hz j hj)
  have q := undo_pad (n := n) v hf x (k ∘ f)
  rw [e] at q
  have g := (live_object ..).mp (q.ne ((live_object ..).mpr hk))
  refine eq.le.trans (le_trans ?_ (le_maximum _ p (x ∘ f) (t ∘ f) g))
  exact add_le_add (mul_le_mul_of_nonneg_left (p.res q) log_pos.le)
    (by rw [score_pad hf,e])

end AtgCheck.Scored
