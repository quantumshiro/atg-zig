import AtgCheck.LiftKernel

/-! A bounded number of arbitrary groups and a small number of
exceptional coordinates. The product rows live on the full layout,
so composition needs only a diagonal pullback. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {S X F B : Type} [Field F] [CharZero F] [Fintype X] [Fintype B]
  {L : Layout S X} {u : X → F} {v : Obj ℚ S} {q C a p d k : ℕ}

abbrev allLayout (L : Layout S X) (B : Type) := Layout.pi fun _ : B => L

def select (s : Finset B) (x : B → X) (i : Fin s.card) := x (s.equivFin.symm i).val

omit [Fintype B] [Fintype X] in
lemma select_local (L : Layout S X) (s : Finset B) :
    (allLayout L B).Local (L.pow s.card) (select s) :=
  fun _ _ _ h _ => h _

omit [Fintype B] [Fintype X] [CharZero F] in
lemma prod_select (s : Finset B) (u : X → F) (x : B → X) :
    tpow u s.card (select s x) = ∏ i ∈ s, u (x i) := by
  rw [← Finset.prod_coe_sort]
  exact s.equivFin.symm.prod_comp (fun i => u (x i.val))

def pin (s : Finset B) (y : Fin s.card → X) (x : B → X) : ℚ :=
  if select s x = y then 1 else 0

def Buys (L : Layout S X) (v : Obj ℚ S) (q n : ℕ) (w : (B → X) → ℚ) : Prop :=
  (v^n).Res (Raw.of (allLayout L B) w).obj ∧ ∀ x, Coeff (q*n) (w x)

lemma Buys.pin (hv : v ≠ 0) (s : Finset B) (y : Fin s.card → X) :
    Buys L v q s.card (pin s y) := by
  refine ⟨Obj.Res.pure (pow_ne_zero _ hv) ?_,fun x => ?_⟩
  · exact Layout.pure_eq (select_local L s) (g := fun _ => y)
      (fun _ _ _ _ => (L.pow s.card).refl _ _)
  unfold Lift.pin
  split
  · exact Coeff.one.mono (Nat.zero_le _)
  · exact Coeff.zero

lemma Buys.mul {r z : (B → X) → ℚ} {m n : ℕ}
    (hr : Buys L v q m r) (hz : Buys L v q n z) : Buys L v q (m+n) (r*z) := by
  constructor
  · rw [pow_add]
    refine (hr.1.mul hz.1).trans ?_
    rw [← Raw.prod_obj, Obj.res_obj]
    exact Layout.res_pull (L := (allLayout L B).prod (allLayout L B))
      (M := allLayout L B) (tmul r z) (f := fun x => (x,x)) (fun _ _ _ h => ⟨h,h⟩)
  intro x
  rw [Nat.mul_add]
  exact (hr.2 x).mul (hz.2 x)

namespace Family

variable (A : Family L u v q C a)

def group (s : Finset B) : Finset ((B → X) → ℚ) :=
  if s = ∅ then {1} else (A.rows s.card).image fun w x => w (select s x)

lemma group_buys {s : Finset B} {r : (B → X) → ℚ} (hr : r ∈ A.group s) :
    Buys L v q s.card r := by
  unfold group at hr
  split at hr
  · rename_i e
    subst s
    rw [Finset.mem_singleton] at hr
    subst r
    rw [Finset.card_empty]
    exact ⟨Obj.Res.pure (by simp) ((allLayout L B).pure_const 1),fun _ =>
      Coeff.one.mono (Nat.zero_le _)⟩
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hr
  refine ⟨(A.restrict _ _ hw).trans ?_,fun x => A.bound _ _ hw _⟩
  rw [Obj.res_obj]
  exact Layout.res_pull w (select_local L s)

lemma group_span (s : Finset B) (f : (B → X) → F)
    (kill : ∀ w ∈ A.group s, ∑ x, f x * (w x : F) = 0) :
    ∑ x, f x * ∏ i ∈ s, u (x i) = 0 := by
  by_cases e : s = ∅
  · subst s
    simpa using kill 1 (by simp [group])
  simp_rw [← prod_select]
  exact A.span _ _ (select s) f fun w hw => kill _ (by
    rw [group,if_neg e]
    exact Finset.mem_image_of_mem _ hw)

def bank (d : ℕ) (s : Finset B) : ℕ → Finset ((B → X) → ℚ)
  | 0 => if s.card ≤ d then Finset.univ.image (pin s) else ∅
  | k+1 => s.powerset.biUnion fun t => A.group t * bank d (s \ t) k

lemma bank_buys (hv : v ≠ 0) (s : Finset B) (k : ℕ) {w : (B → X) → ℚ}
    (hw : w ∈ A.bank d s k) : Buys L v q s.card w := by
  induction k generalizing s w with
  | zero =>
    rw [bank] at hw
    split at hw
    · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hw
      exact Buys.pin hv s y
    · simp at hw
  | succ k ih =>
    rw [bank] at hw
    obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨r,hr,z,hz,rfl⟩ := Finset.mem_mul.mp h
    have g := (A.group_buys hr).mul (ih _ hz)
    rwa [Nat.add_comm,Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)] at g

lemma includes (s : Finset B) (h : s.card ≤ d) (y : Fin s.card → X) (k : ℕ) :
    pin s y ∈ A.bank d s k := by
  induction k with
  | zero =>
    rw [bank,if_pos h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  | succ k ih =>
    rw [bank]
    exact Finset.mem_biUnion.mpr ⟨∅,by simp,Finset.mem_mul.mpr
      ⟨1,by simp [group],pin s y,by simpa using ih,one_mul _⟩⟩


lemma step {s t : Finset B} (ht : t ⊆ s) {r w : (B → X) → ℚ}
    (hr : r ∈ A.group t) (hw : w ∈ A.bank d (s \ t) k) : r*w ∈ A.bank d s (k+1) := by
  rw [bank]
  exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_powerset.mpr ht,Finset.mem_mul.mpr ⟨r,hr,w,hw,rfl⟩⟩

abbrev factor (C a b : ℕ) := (C+1) * (b+1)^a

lemma group_count (s : Finset B) :
    (A.group s).card ≤ factor C a (Fintype.card B) * 2^s.card := by
  unfold group factor
  split
  · rw [Finset.card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Finset.card_image_le.trans
  apply (A.count _).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right s.card_le_univ _) _))

/-- The factor 2k+1 pays for membership in k groups with two choices
per processed position, or one exceptional position. -/
theorem count_bank (hx : Fintype.card X ≤ 2^p) (s : Finset B) (d k : ℕ) :
    (A.bank d s k).card ≤ factor C a (Fintype.card B)^k * 2^(p*d) * (2*k+1)^s.card := by
  induction k generalizing s with
  | zero =>
    simp only [bank,pow_zero,mul_zero,zero_add,one_pow,one_mul,mul_one]
    split
    · rename_i e
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ]
      exact (power_card hx _).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e))
    exact Nat.zero_le _
  | succ k ih =>
    rw [bank]
    apply Finset.card_biUnion_le.trans
    have eq : (2*(k+1)+1)^s.card =
        ∑ t ∈ s.powerset, 2^t.card * (2*k+1)^(s \ t).card := by
      simpa only [Finset.prod_const,show 2 + (2*k+1) = 2*(k+1)+1 by omega]
        using Finset.prod_add (fun _ : B => 2) (fun _ => 2*k+1) s
    rw [eq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    refine Finset.card_mul_le.trans ((Nat.mul_le_mul (A.group_count t) (ih (s \ t))).trans ?_)
    exact le_of_eq (by ring)

end Family

def Kills (f : (B → X) → ℚ) (T : Finset ((B → X) → ℚ)) : Prop :=
  ∀ w ∈ T, ∑ x, f x * w x = 0

variable {A : Family L u v q C a} {f : (B → X) → ℚ} {s t : Finset B}

lemma Kills.step (h : Kills f (A.bank d s (k+1))) (ht : t ⊆ s) {r : (B → X) → ℚ}
    (hr : r ∈ A.group t) : Kills (f*r) (A.bank d (s \ t) k) := by
  intro w hw
  simpa only [Pi.mul_apply,mul_assoc] using h _ (A.step ht hr hw)

lemma Kills.short (h : Kills f (A.bank d s k)) (hs : s.card ≤ d)
    (g : (B → X) → F) (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) :
    ∑ x, (f x : F) * g x = 0 := by
  have fun_eq (x y : B → X) (e : select s x = select s y) : g x = g y := by
    refine hg x y fun i hi => ?_
    have hi' := congrFun e (s.equivFin ⟨i,hi⟩)
    simpa [select] using hi'
  let c (z : Fin s.card → X) := if e : ∃ x, select s x = z then g e.choose else 0
  have split (x : B → X) : g x = ∑ z, c z * (pin s z x : F) := by
    rw [Fintype.sum_eq_single (select s x)]
    · have e : ∃ y, select s y = select s x := ⟨x,rfl⟩
      simp [c,e,pin]
      exact fun_eq _ _ e.choose_spec.symm
    intro z hz
    simp [pin,Ne.symm hz]
  simp only [split, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  simp_rw [mul_left_comm (f _ : F) (c z)]
  simp_rw [← Rat.cast_mul]
  rw [← Finset.mul_sum, ← Rat.cast_sum,h _ (A.includes s hs z k), Rat.cast_zero,mul_zero]


lemma Kills.short_rat (h : Kills f (A.bank d s k)) (hs : s.card ≤ d)
    (g : (B → X) → ℚ) (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) :
    ∑ x, f x * g x = 0 := by
  have e := h.short hs (fun x => (g x : F)) (fun x y hxy => congrArg _ (hg x y hxy))
  simp only [← Rat.cast_mul, ← Rat.cast_sum,Rat.cast_eq_zero] at e
  exact e

lemma Family.span_rat {U : X → ℚ} (A : Family L (fun x => (U x : F)) v q C a)
    (s : Finset B) (g : (B → X) → ℚ)
    (h : ∀ w ∈ A.group s, ∑ x, g x * w x = 0) :
    ∑ x, g x * ∏ i ∈ s, U (x i) = 0 := by
  have e := A.group_span s (fun x => (g x : F)) (fun w hw => by
    simp only [← Rat.cast_mul, ← Rat.cast_sum, h w hw,Rat.cast_zero])
  simp only [← Rat.cast_prod, ← Rat.cast_mul, ← Rat.cast_sum,Rat.cast_eq_zero] at e
  exact e

end AtgCheck.Lift
