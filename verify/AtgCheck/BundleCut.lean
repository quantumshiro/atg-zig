import AtgCheck.Blocks
import AtgCheck.Flatten
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bundle

/-! Section 2. Construct every identity block directly in the flattening
of an OpenAI bundle, with repeated ports and arbitrary cut placements. -/
noncomputable section
namespace AtgCheck.BundleCut
open OAI.NumberTheory.Transcendence Tensor TensorRate Tensor.Robust AtgCheck.Cut
open scoped Classical Matrix Matrix.Norms.Frobenius

variable {S : Type} (b : Bundle S) (f : S → Bool)

def Hits (c : Bool) (j : b.J) := ∃ i, f (b.loc j i) = c
def Inside (c : Bool) (j : b.J) := Hits b f c j ∧ ¬Hits b f (!c) j
def Across (j : b.J) := ∀ c, Hits b f c j

abbrev Private (c : Bool) := ∀ j : {j // Inside b f c j}, b.A j
abbrev Shared := ∀ j : {j // Across b f j}, b.A j
abbrev Half (c : Bool) := Axis (b.layout.map f) c
abbrev Pair (c : Bool) := Private b f c × Shared b f

def symbols (c : Bool) (x : Pair b f c) : ∀ j, b.A j := fun j =>
  if h : Inside b f c j then x.1 ⟨j,h⟩
  else if h : Across b f j then x.2 ⟨j,h⟩ else Classical.ofNonempty

lemma cross_symbol (c : Bool) (x : Pair b f c) (j : {j // Across b f j}) :
    symbols b f c x j = x.2 j := by
  have no : ¬Inside b f c j := fun h => h.2 (j.property (!c))
  simp only [symbols,dif_neg no,dif_pos j.property]

def project (c : Bool) (z : b.Index) : Half b f c :=
  Quotient.mk (site (b.layout.map f) c) z

lemma proj_eq (c : Bool) (x y : b.Index) :
    project b f c x = project b f c y ↔
      ∀ j i, f (b.loc j i) = c → x j i = y j i := by
  constructor
  · intro e j i hi
    have rel : (b.layout.map f).rel c x y := Quotient.exact e
    exact rel (b.loc j i) hi j i rfl
  intro h
  apply Quotient.sound
  intro s hs j i hi
  exact h j i (hi ▸ hs)

def embed (c : Bool) : Pair b f c ↪ Half b f c where
  toFun x := project b f c (fun j _ => symbols b f c x j)
  inj' := by
    intro x y h
    have eq := (proj_eq b f c _ _).mp h
    apply Prod.ext
    · funext j
      obtain ⟨i,hi⟩ := j.property.1
      simpa only [symbols,dif_pos j.property] using eq j i hi
    funext j
    obtain ⟨i,hi⟩ := j.property c
    rw [← cross_symbol b f c x, ← cross_symbol b f c y]
    exact eq j i hi

lemma classify (c : Bool) (j : b.J) (h : Hits b f c j) :
    Inside b f c j ∨ Across b f j := by
  by_cases u : Hits b f (!c) j
  · exact .inr (by intro d; cases c <;> cases d <;> assumption)
  exact .inl ⟨h,u⟩

lemma induced (c : Bool) (v : ∀ j, b.A j) :
    embed b f c (fun j => v j, fun j => v j) =
    project b f c (fun j _ => v j) := by
  apply (proj_eq b f c _ _).mpr
  intro j i hi
  rcases classify b f c j ⟨i,hi⟩ with h | h
  · simp only [symbols,dif_pos h]
  exact cross_symbol b f c _ ⟨j,h⟩

abbrev Target := flatten (b.layout.map f) (b.Y ℂ)

lemma tensor_one (x : Half b f false) (y : Half b f true) :
    Target b f x y ≠ 0 →
    ∃ a c d, embed b f false (a,d) = x ∧ embed b f true (c,d) = y := by
  let z := (chart (b.layout.map f)).symm (x,y)
  intro h
  change b.Y ℂ z ≠ 0 at h
  have agree : b.Agree z := by simpa only [Bundle.Y_apply, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not] using h
  let v (j : b.J) := z j Classical.ofNonempty
  have e : (fun j (_ : b.P j) => v j) = z := funext fun j => funext fun i => agree j _ i
  have p : chart (b.layout.map f) z = (x,y) := Equiv.apply_symm_apply _ _
  refine ⟨fun j => v j, fun j => v j, fun j => v j, ?_,?_⟩
  · exact (induced b f false v).trans ((congrArg (project b f false) e).trans (congrArg Prod.fst p))
  exact (induced b f true v).trans ((congrArg (project b f true) e).trans (congrArg Prod.snd p))

lemma assembled (x : Private b f false) (y : Private b f true) (d : Shared b f) :
    Target b f (embed b f false (x,d)) (embed b f true (y,d)) = 1 := by
  let v (j : b.J) := if Hits b f false j then symbols b f false (x,d) j
    else symbols b f true (y,d) j
  let z : b.Index := fun j _ => v j
  have e : chart (b.layout.map f) z = (embed b f false (x,d),embed b f true (y,d)) := by
    apply Prod.ext
    · apply (proj_eq b f false _ _).mpr
      exact fun j i hi => if_pos (show Hits b f false j from ⟨i,hi⟩)
    apply (proj_eq b f true _ _).mpr
    intro j i hi
    by_cases h : Hits b f false j
    · have both : Across b f j := by rintro (_|_); exact h; exact ⟨i,hi⟩
      exact (if_pos h).trans ((cross_symbol b f false (x,d) ⟨j,both⟩).trans
        (cross_symbol b f true (y,d) ⟨j,both⟩).symm)
    exact if_neg h
  unfold Target flatten
  rw [← e,Equiv.symm_apply_apply,Bundle.Y_apply,if_pos]
  exact fun _ _ _ => rfl

def blocks : BlockLayout (Private b f false) (Private b f true) (Shared b f) (Target b f) where
  row := embed b f false
  col := embed b f true
  value := by
    intro a i c j
    split
    · rename_i h
      exact h ▸ assembled b f a c i
    rename_i h
    by_contra bad
    obtain ⟨_,_,_,l,r⟩ := tensor_one b f _ _ bad
    exact h ((congrArg Prod.snd ((embed b f false).injective l)).symm.trans
       (congrArg Prod.snd ((embed b f true).injective r)))
  zero_row := by
    intro x hx y
    by_contra bad
    obtain ⟨_,_,_,h,_⟩ := tensor_one b f _ _ bad
    exact hx ⟨_,h⟩
  zero_col := by
    intro y hy x
    by_contra bad
    obtain ⟨_,_,_,_,h⟩ := tensor_one b f _ _ bad
    exact hy ⟨_,h⟩

theorem rank : (Target b f).rank = ∏ j : {j // Across b f j}, Fintype.card (b.A j) := by
  rw [(blocks b f).exact_rank,Fintype.card_pi]

theorem norm_sq (v : b.Index → ℂ) :
    ‖flatten (b.layout.map f) v‖^2 = ∑ z, ‖v z‖^2 := by
  rw [frobenius_entries]
  exact Fintype.sum_equiv (chart (b.layout.map f)).symm _ _ fun _ => rfl


lemma nonzero (Z G E : b.Index → ℂ) (hY : b.Y ℂ = Z + G + E)
    (q : ℕ) (hq : 0 < q) (hg : ∀ x, DivBy (G x) q) (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1)
    (herr : (∑ x, ‖E x‖^2) ≤ ε^2 * ∑ x, ‖b.Y ℂ x‖^2) :
    Z ≠ 0 := by
  rintro rfl
  have lower : (∑ x, ‖b.Y ℂ x‖^2) ≤ ∑ x, ‖E x‖^2 := by
    apply Finset.sum_le_sum
    intro x _
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_cases hx : b.Agree x
    · rw [Bundle.Y_apply,if_pos hx,norm_one]
      have eq : (1 : ℂ) = G x + E x := by
        simpa only [Bundle.Y_apply,if_pos hx,Pi.add_apply,Pi.zero_apply,zero_add] using congrFun hY x
      by_cases g : G x = 0
      · rw [g,zero_add] at eq
        rw [← eq,norm_one]
      have lo : 2 ≤ ‖G x‖ := (show (2:ℝ) ≤ 2^((q:ℕ):ℤ) by
        rw [zpow_natCast]
        exact le_self_pow₀ (by norm_num) (by omega)).trans (norm_lower _ _ (hg x) g)
      have seen := norm_sub_le (1:ℂ) (E x)
      rw [show 1-E x = G x from sub_eq_iff_eq_add.mpr eq,norm_one] at seen
      linarith only [lo,seen]
    rw [Bundle.Y_apply,if_neg hx,norm_zero]
    exact norm_nonneg _
  obtain ⟨x,hx⟩ := b.unit ℂ
  have pos : 0 < ∑ x, ‖b.Y ℂ x‖^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x,Finset.mem_univ _,by simp [hx]⟩
  exact (mul_lt_of_lt_one_left pos (by nlinarith only [he,hlt] : ε^2 < 1)).not_ge (lower.trans herr)

/-- Theorem 2.1 in tensor coordinates. The matrix presentation, internal
assignments and crossing assignments are all derived from the cut.
Even when the logarithmic expression is negative, rank is at least one. -/
theorem robust (Z G E : b.Index → ℂ) (hY : b.Y ℂ = Z + G + E)
    (q d : ℕ) (hq : 0 < q)
    (hz : ∀ x, DivBy (Z x) (-(d:ℤ))) (hg : ∀ x, DivBy (G x) q)
    (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1)
    (herr : (∑ x, ‖E x‖^2) ≤ ε^2 * ∑ x, ‖b.Y ℂ x‖^2) :
    max (1:ℝ) ((1 - ε^2) * (∏ j : {j // Across b f j}, (Fintype.card (b.A j):ℝ)) *
      (q - Real.logb 2 (1 + ε / √(1 - ε^2))) / (q + (d:ℝ))) ≤
      (flatten (b.layout.map f) Z).rank := by
  let M := flatten (b.layout.map f) Z
  have pos : 0 < M.rank := by
    by_contra! bad
    have zero : M.rank = 0 := Nat.eq_zero_of_le_zero bad
    obtain ⟨u,v,_,_,e,_,_⟩ := Cut.factor M
    have eq : M = 0 := by
      rw [← e]
      ext i j
      have : IsEmpty (Fin M.rank) := zero ▸ Fin.isEmpty
      simp [Matrix.mul_apply]
    apply nonzero b Z G E hY q hq hg ε he hlt herr
    funext x
    let w := chart (b.layout.map f) x
    have hg' := congrFun (congrFun eq w.1) w.2
    simpa only [M,flatten,w,Prod.mk.eta,Equiv.symm_apply_apply,Matrix.zero_apply,Pi.zero_apply] using hg'
  refine max_le (by exact_mod_cast pos) ?_
  have norm : ‖flatten (b.layout.map f) E‖ ≤ ε * ‖Target b f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,norm_sq,norm_sq]
    exact herr
  have hflat : Target b f = M + flatten (b.layout.map f) G + flatten (b.layout.map f) E := by
    unfold Target
    rw [hY]
    rfl
  have estimate := two_error_bound _ _ _ _ (blocks b f) hflat q d hq
    (fun _ _ => hz _) (fun _ _ => hg _) ε he hlt norm
  rw [rank,Nat.cast_prod] at estimate
  exact estimate

end AtgCheck.BundleCut
