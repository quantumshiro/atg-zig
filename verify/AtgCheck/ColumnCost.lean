import OAI.NumberTheory.HeckeWeil.Flats.Sort

/-! The exact recursion used by the short-sorter device. All work
counts refer to positions, with no logarithmic charge for comparing
two full records. -/
namespace AtgCheck.Column

structure Work where
  calls : ℕ
  layers : ℕ
  permuted : ℕ
  depth : ℕ

def leaf : Work := ⟨1,1,0,0⟩
def node (r s : ℕ) (p : Work) : Work :=
  ⟨(4*s-1)*p.calls, 4*p.layers, (4*s-1)*p.permuted + 2*(r*s), p.depth+1⟩

inductive Plan (b : ℕ) : ℕ → Work → Prop
  | base : Plan b b leaf
  | lift {h a : ℕ} {w : Work} (sub : Plan b h w) (ha : 0 < a)
      (large : 2*a + 1 ≤ h) (ratio : h = b ∨ 6*h ≤ 5*(h+a)) :
      Plan b (h+a) (node (2^h) (2^a) w)

variable {h b a : ℕ} {w : Work}

/-- One recursive level, including stopping exactly at the device height. -/
lemma step (hb : 4 ≤ b) (lt : b < h) :
    let j := min (h-b) ((h-1)/3)
    0 < j ∧ j ≤ h ∧ b ≤ h-j ∧ 2*j+1 ≤ h-j ∧ (h-j=b ∨ 6*(h-j) ≤ 5*h) := by
  dsimp
  omega

theorem make (hb : 4 ≤ b) (le : b ≤ h) : ∃ w, Plan b h w := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    rcases le.eq_or_lt with rfl|lt
    · exact ⟨leaf,.base⟩
    let a := min (h-b) ((h-1)/3)
    obtain ⟨p,l,d,e,f⟩ := step hb lt
    obtain ⟨v,hv⟩ := ih (h-a) (by unfold a; omega) d
    have r : h-a+a = h := Nat.sub_add_cancel l
    refine ⟨_,r ▸ Plan.lift hv (a:=a) p e ?_⟩
    rwa [r]

lemma power (h : ℕ) {k : ℕ} (le : 6*h ≤ 5*k) : 4*h^8 ≤ k^8 := by
  have e := Nat.pow_le_pow_left le 8
  rw [mul_pow,mul_pow] at e
  norm_num at e
  omega

lemma Plan.leaf_only (p : Plan b h w) : b ≤ h ∧ (h=b → w=leaf) := by
  induction p with
  | base => exact ⟨le_rfl,fun _ => rfl⟩
  | lift _ _ _ _ ih => exact ⟨by omega,fun e => by omega⟩

lemma Plan.polynomial (p : Plan b h w) :
    w.layers*b^8 ≤ 4*h^8 := by
  induction p with
  | base => simp only [leaf,one_mul]; omega
  | @lift h a w sub ha _ ratio ih =>
    simp only [node,mul_assoc]
    rcases ratio with e|e
    · rw [sub.leaf_only.2 e, e]
      simp only [leaf,one_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    · exact Nat.mul_le_mul_left 4 (ih.trans (power _ e))

lemma Plan.work (p : Plan b h w) :
    w.calls*2^b ≤ 2^h*w.layers ∧ w.permuted+2^h ≤ 2^h*w.layers ∧ w.layers = 4^w.depth := by
  induction p with
  | base => simp [leaf]
  | @lift h a w _ _ _ _ ih =>
    simp only [node,pow_add,pow_one]
    refine ⟨?_,?_,by rw [ih.2.2,mul_comm]⟩
    · rw [mul_assoc]
      apply (Nat.mul_le_mul (Nat.sub_le _ _) ih.1).trans
      exact le_of_eq (by ring)
    · have e := Nat.mul_le_mul_left (4*2^a) ih.2.1
      have d := Nat.mul_le_mul_right w.permuted (Nat.sub_le (4*2^a) 1)
      nlinarith only [e,d,Nat.zero_le (2^h*2^a)]

theorem Plan.positions (p : Plan b h w) :
    (w.calls*2^b + w.permuted)*b^8 ≤ 8 * 2^h * h^8 := by
  have le : w.calls*2^b + w.permuted ≤ 2*2^h*w.layers := by
    rw [mul_assoc,two_mul]
    exact Nat.add_le_add p.work.1 (le_trans (Nat.le_add_right ..) p.work.2.1)
  apply (Nat.mul_le_mul_right _ le).trans
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ p.polynomial).trans_eq (by ring)

theorem Plan.dimensions (large : 2*a + 1 ≤ h) :
    2^a ∣ (2:ℕ)^h ∧ 2*(2^a*2^a) ≤ (2:ℕ)^h := by
  refine ⟨pow_dvd_pow 2 (by omega),?_⟩
  rw [← pow_add,mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end AtgCheck.Column
