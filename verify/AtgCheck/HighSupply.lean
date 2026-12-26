import AtgCheck.HighTarget

/-! A direct sum with integer entries and a unit coordinate.
We use a common layout, keeping unused coordinates fixed at zero. -/
noncomputable section
namespace AtgCheck.High
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter
open scoped Classical Pointwise

variable {E K : Type} {s : Finset E} (d : Parts s → ℕ)

abbrev Stock (d : Parts s → ℕ) := (s → Parts s) × Letters d

def tagged : Layout s (Stock d) :=
  (Layout.shared id (Parts s)).prod (layout d)

def arm (i : Parts s) (x : Ports i → Alphabet d i) : Stock d :=
  (fun _ => i,Function.update 0 i x)

def read (i : Parts s) (z : Stock d) := z.2 i

lemma read_arm (i : Parts s) (x : Ports i → Alphabet d i) :
    read d i (arm d i x) = x := Function.update_self ..

lemma arm_local (i : Parts s) :
    (Layout.shared (place i) (Alphabet d i)).Local (tagged d) (arm d i) := by
  intro j x y h
  refine ⟨fun _ _ => rfl, fun l => ?_⟩
  by_cases e : l = i
  · subst l
    simp only [arm,Function.update_self]
    exact h
  simp only [arm,Function.update_of_ne e]
  exact (Layout.shared (place l) (Alphabet d l)).refl _ _

lemma read_local (i : Parts s) :
    (tagged d).Local (Layout.shared (place i) (Alphabet d i)) (read d i) :=
  fun _ _ _ h => h.2 i

def slice (K : Type) [CommSemiring K] (i : Parts s) (z : Stock d) : K :=
  if z = arm d i (read d i z) then shared _ _ K (read d i z) else 0

def stock : Stock d → ℤ := ∑ i, slice d ℤ i

lemma stock_cast [Field K] : (fun z => (stock d z : K)) = ∑ i, slice d K i := by
  funext z
  simp [stock,slice,shared,Finset.sum_apply]

variable [Nonempty s]

lemma arm_value (i : Parts s) (x : Ports i → Alphabet d i) :
    stock d (arm d i x) = shared _ _ ℤ x := by
  rw [stock,Finset.sum_apply,Fintype.sum_eq_single i]
  · simp [slice,read_arm]
  intro j ne
  exact if_neg (fun e => ne (congrFun
    (congrArg Prod.fst e) (Classical.arbitrary s)).symm)

lemma stock_unit : ∃ x, |stock d x| = 1 := by
  let i : Parts s := Classical.arbitrary _
  refine ⟨arm d i 0,?_⟩
  rw [arm_value]
  simp [shared]

lemma stock_lower [Field K] (i : Parts s) :
    (tensorObj (tagged d) (fun z => (stock d z : K))).Res
      (Raw.label K (place i) (Alphabet d i)).obj := by
  refine res_pull (x := fun z => (stock d z : K)) (y := shared _ _ K)
    (arm_local d i) fun y => ?_
  rw [arm_value]
  simp [shared]

omit [Nonempty s] in
lemma slice_res [Field K] (i : Parts s) :
    (Raw.label K (place i) (Alphabet d i)).obj.Res
       (tensorObj (tagged d) (slice d K i)) := by
  refine res_mask (x := shared _ _ K) (read_local d i)
    (Layout.pure_eq (tagged d).local_id ((arm_local d i).comp (read_local d i))) ?_
  intro z
  simp [slice]

lemma stock_nonzero [Field K] [CharZero K] :
    tensorObj (tagged d) (fun z => (stock d z : K)) ≠ 0 := by
  obtain ⟨x,hx⟩ := stock_unit d
  apply Raw.obj_ne.mpr
  intro e
  have z : stock d x = 0 := by exact_mod_cast (show (stock d x : K) = 0 from congrFun e x)
  simp [z] at hx

lemma stock_upper (p : Price ℚ s) {c : ℝ}
    (h : ∀ i, p.width (place i) * d i ≤ c) :
    p (tensorObj (tagged d) (fun z => (stock d z : ℚ))) ≤
      c + p.width id * bits (Parts s) := by
  have nonzero := stock_nonzero (K := ℚ) d
  rw [stock_cast] at nonzero ⊢
  rw [width_value p (s := Finset.univ) (g := id) (by simp)]
  refine Fits.sum (L := tagged d) (t := slice d ℚ) (fun i => ?_) ?_ nonzero
  · apply Fits.res _ (slice_res d i)
    intro _
    rw [Price.label,letter_bits]
    exact h i
  simp

end AtgCheck.High
