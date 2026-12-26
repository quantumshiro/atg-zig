import AtgCheck.DirectCopies
import AtgCheck.Spectral

/-! Ordinary spectral domination gives a dictionary of integral restrictions.
Batching gives a fixed alphabet of local coefficients. Splitting into
indicator maps incurs polynomial loss, even for transcendental entries. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {S X Y F : Type} [Field F] {L : Layout S X} {M : Layout S Y}

structure Kernel (M : Layout S Y) (L : Layout S X) (F : Type) where
  entry : S → Y → X → F
  site : ∀ s y y' x x', M.rel s y y' → L.rel s x x' → entry s y x = entry s y' x'

def Kernel.filter (a : Kernel M L F) {P : Set F} (j : S → P) : Maps M L where
  entry s y x := if (j s).val = a.entry s y x then 1 else 0
  site s _ _ _ _ hy hx := by rw [a.site s _ _ _ _ hy hx]

omit [Field F] in
lemma Kernel.signed (a : Kernel M L F) {P : Set F} (j : S → P) :
    (a.filter j).Signed := by
  intro s y x
  simp only [Kernel.filter]
  split
  · exact Coeff.one
  · exact Coeff.zero

variable [Fintype S] [Fintype Y]

def Kernel.run (a : Kernel M L F) (v : Y → F) (x : X) : F :=
  ∑ y, v y * ∏ s, a.entry s y x

lemma Kernel.colors [CharZero F] (a : Kernel M L F) {P : Set F} [Fintype P]
    (ha : ∀ s y x, a.entry s y x ∈ P) (v : Y → ℚ) (x : X) :
    a.run (fun i => (v i : F)) x =
      ∑ j : S → P, (∏ s, (j s).val) * ((a.filter j).run v x : F) := by
  unfold Kernel.run Maps.run
  simp_rw [Rat.cast_sum, Rat.cast_mul, Rat.cast_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  let j₀ (s : S) : P := ⟨_, ha s y x⟩
  rw [Fintype.sum_eq_single j₀]
  · simp [filter, j₀, mul_comm]
  intro j hj
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hj
  have ne : (j s).val ≠ a.entry s y x := fun e => hs (Subtype.ext e)
  have z : (∏ t, ((a.filter j).entry t y x : F)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp [Kernel.filter, ne]
  rw [z, mul_zero, mul_zero]

lemma Kernel.of_res [Finite X] [Nonempty S] {v : Y → F} {u : X → F}
    (h : (Raw.of M v).obj.Res (Raw.of L u).obj) :
    ∃ a : Kernel M L F, a.run v = u := by
  rw [Obj.res_obj] at h
  change M.Res v L u at h
  rw [Layout.res_iff] at h
  obtain ⟨g, ⟨t,c,f,hf,ef⟩, he⟩ := h
  let s₀ := Classical.arbitrary S
  let a : Kernel M L F := {
    entry := fun s y x => (if s = s₀ then c else 1) * (if s ∈ t then f s (y,x) else 1)
    site := by
      intro s y y' x x' hy hx
      congr 1
      split
      · exact hf s _ _ ⟨hy,hx⟩
      · rfl }
  refine ⟨a, funext fun x => ?_⟩
  rw [he, run]
  apply Finset.sum_congr rfl
  intro y _
  simp only [a, Finset.prod_mul_distrib,ef,Finset.prod_ite_mem,Finset.univ_inter]
  simp

variable {m n : ℕ}

def Kernel.join (a : Kernel (M.pow m) (L.pow m) F) (b : Kernel (M.pow n) (L.pow n) F) :
    Kernel (M.pow (m+n)) (L.pow (m+n)) F where
  entry s y x := a.entry s (fun i => y (Fin.castAdd n i)) (fun i => x (Fin.castAdd n i)) *
    b.entry s (fun i => y (Fin.natAdd m i)) (fun i => x (Fin.natAdd m i))
  site s _ _ _ _ hy hx := congrArg₂ (· * ·)
    (a.site s _ _ _ _ (fun _ => hy _) (fun _ => hx _))
    (b.site s _ _ _ _ (fun _ => hy _) (fun _ => hx _))

lemma Kernel.join_run (a : Kernel (M.pow m) (L.pow m) F) (b : Kernel (M.pow n) (L.pow n) F)
    (v : Y → F) (x : Fin (m+n) → X) :
    (a.join b).run (tpow v (m+n)) x =
      a.run (tpow v m) (fun i => x (Fin.castAdd n i)) *
      b.run (tpow v n) (fun i => x (Fin.natAdd m i)) := by
  unfold run
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m n).symm _ _ ?_
  intro y
  simp only [join, Fin.appendEquiv_symm_apply, Finset.prod_mul_distrib]
  unfold tpow tpi
  rw [Fin.prod_univ_add]
  exact mul_mul_mul_comm _ _ _ _

def Realize (M : Layout S Y) (v : Y → F) (L : Layout S X) (u : X → F)
    (n c : ℕ) (P : Set F) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ c ∧
    ∃ a : I → Kernel (M.pow n) (L.pow n) F,
      (∀ i s y x, (a i).entry s y x ∈ P) ∧
      ∀ x, tpow u n x = ∑ i, (a i).run (tpow v n) x

variable {v : Y → F} {u : X → F} {c d : ℕ} {P Q : Set F}

lemma Realize.join (a : Realize M v L u m c P) (b : Realize M v L u n d Q) :
    Realize M v L u (m+n) (c*d) (P*Q) := by
  obtain ⟨I,_,hi,f,hf,ef⟩ := a
  obtain ⟨J,_,hj,g,hg,eg⟩ := b
  refine ⟨I × J,inferInstance,by rw [Fintype.card_prod]; exact Nat.mul_le_mul hi hj,
    fun i => (f i.1).join (g i.2),fun i s y x => Set.mul_mem_mul (hf ..) (hg ..),fun x => ?_⟩
  have eq : tpow u (m+n) x = tpow u m (fun i => x (Fin.castAdd n i)) *
      tpow u n (fun i => x (Fin.natAdd m i)) := Fin.prod_univ_add (fun i => u (x i))
  rw [eq,ef,eg,Finset.sum_mul_sum,Fintype.sum_prod_type]
  simp only [Kernel.join_run]

lemma Realize.mono (a : Realize M v L u n c P) (hc : c ≤ d) (hp : P ⊆ Q) :
    Realize M v L u n d Q := by
  obtain ⟨I,_,hi,f,hf,ef⟩ := a
  exact ⟨I,inferInstance,hi.trans hc,f,fun i s y x => hp (hf ..),ef⟩


lemma Realize.zero (M : Layout S Y) (v : Y → F) (L : Layout S X) (u : X → F) :
    Realize M v L u 0 1 1 := by
  refine ⟨Unit,inferInstance,by simp,fun _ => ⟨fun _ _ _ => 1,fun _ _ _ _ _ _ _ => rfl⟩,
    fun _ _ _ _ => rfl,fun x => ?_⟩
  simp [Kernel.run,tpow,tpi]

lemma Realize.batch (hc : 0 < c) (hd : 0 < d)
    (b : ∀ i : Fin (c+1), ∃ P : Set F, P.Finite ∧
      Realize M v L u i.val (if i.val = c then 2^c else d) P) :
    ∃ P : Set F, P.Finite ∧ ∀ n, Realize M v L u n (2^n*d) (P^n) := by
  choose t fin good using b
  let P := insert 1 (⋃ i : Fin (c+1), t i)
  have seed (i : ℕ) (h : 0 < i) (h' : i ≤ c) :
      Realize M v L u i (if i = c then 2^c else d) (P^i) := by
    have hp := Set.pow_subset_pow_right (show 1 ∈ P from Set.mem_insert ..) h
    rw [pow_one] at hp
    let j : Fin (c+1) := ⟨i,by omega⟩
    exact (good j).mono le_rfl (((Set.subset_iUnion t j).trans (Set.subset_insert ..)).trans hp)
  refine ⟨P,(Set.finite_iUnion fin).insert _, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i = 0
    · subst i
      rw [pow_zero,pow_zero,one_mul]
      exact (Realize.zero ..).mono hd Set.Subset.rfl
    by_cases h : i < c
    · have a := seed i (by omega) h.le
      rw [if_neg h.ne] at a
      exact a.mono (Nat.le_mul_of_pos_left _ (by positivity)) Set.Subset.rfl
    have a := (seed c hc le_rfl).join (ih (i-c) (by omega))
    rwa [if_pos rfl,← mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le (by omega : c ≤ i)] at a

variable [Fintype X]

lemma Realize.of_copies [Nonempty S]
    (h : ((Raw.label F id (Fin c)).obj * (Raw.of M v).obj^n).Res ((Raw.of L u).obj^n)) :
    ∃ P : Set F, P.Finite ∧ Realize M v L u n c P := by
  rw [← Raw.power_obj,← Raw.power_obj] at h
  let R := (Layout.shared (id : S → S) (Fin c)).prod (M.pow n)
  obtain ⟨a,ha⟩ := Kernel.of_res (M := R) (v := tmul (shared S (Fin c) F) (tpow v n))
    (L := L.pow n) (u := tpow u n) h
  let g (i : Fin c) : Kernel (M.pow n) (L.pow n) F :=
    ⟨fun s y x => a.entry s (fun _ => i,y) x,
      fun s _ _ _ _ hy hx => a.site s _ _ _ _ ⟨fun _ _ => rfl,hy⟩ hx⟩
  let f (i : Fin c × S × (Fin n → Y) × (Fin n → X)) := (g i.1).entry i.2.1 i.2.2.1 i.2.2.2
  refine ⟨Set.range f, Set.finite_range _, Fin c,inferInstance,(Fintype.card_fin _).le,
    g,fun i s y x => ⟨(i,s,y,x),rfl⟩,fun x => ?_⟩
  rw [← ha]
  unfold Kernel.run
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [tmul_apply,mul_assoc]
  simp_rw [Layout.sum_shared_mul]
  rw [Finset.sum_comm]

open TensorClass

omit [Fintype X] [Fintype Y] in
lemma one_batch [Nontrivial S] {x y : Obj F S} (hy : y ≠ 0)
    (le : ∀ φ : Point F S, φ x ≤ φ y) :
    ∃ n : ℕ, 0 < n ∧ (tensorClass x)^n ≤ (↑(2^n : ℕ)) * (tensorClass y)^n := by
  by_cases e : x = 0
  · refine ⟨1,one_pos,?_⟩
    rw [e,tensorClass_zero,pow_one]
    exact TensorClass.nonneg _
  obtain ⟨E,_,σ,nf,_⟩ := exists_big F
  have tx := Full.exchange (base_ne σ e) (base_ne σ hy)
    (fun p hp => le (Point.base σ ⟨_,Full.isPoint p hp⟩))
  obtain ⟨n,hn,w,b,good⟩ := ((eventually_gt_atTop 0).and
    (PowerComparison.powers σ nf hy tx 1 one_pos)).exists
  rw [Real.rpow_one] at b
  have hw : w ≤ 2^n := by exact_mod_cast b
  exact ⟨n,hn,good.trans (Ordinary.products (tensorClass_le_card _ _ hw le_rfl) le_rfl)⟩

lemma Realize.domination [Nontrivial S] (hv : (Raw.of M v).obj ≠ 0)
    (le : ∀ φ : Point F S, φ (Raw.of L u).obj ≤ φ (Raw.of M v).obj) :
    ∃ (c : ℕ) (P : Set F), P.Finite ∧ ∀ n, Realize M v L u n (2^n*c) (P^n) := by
  obtain ⟨m,hm,good⟩ := one_batch hv le
  obtain ⟨r,hr⟩ := exists_nat_bound (tensorClass (Raw.of L u).obj)
  refine ⟨(r+1)^m,Realize.batch hm (by positivity) fun i => Realize.of_copies ?_⟩
  apply tensorClass_le.mp
  rw [tensorClass_mul,diag_fin,tensorClass_pow,tensorClass_pow]
  split
  · rename_i e
    rw [e]
    exact good
  have e : tensorClass (Raw.of L u).obj ^ i.val ≤ ↑((r+1)^i.val : ℕ) := by
    rw [Nat.cast_pow]
    exact Ordinary.powers _ (tensorClass_le_card _ _ (Nat.le_succ _) hr)
  have eq : 1 ≤ tensorClass (Raw.of M v).obj ^ i.val := by
    simpa using Ordinary.powers i.val (TensorClass.one_le hv)
  refine (tensorClass_le_card _ _ (Nat.pow_le_pow_right (Nat.succ_pos r)
    (show i.val ≤ m by omega)) e).trans ?_
  simpa only [mul_one] using Ordinary.products
    (le_refl (↑((r+1)^m:ℕ) : TensorClass F S)) eq

/-- Each dictionary row costs one copy of v with no information about
the norm or arithmetic complexity of the original restriction maps.
The universal span property allows an arbitrary change of variables. -/
structure Family (L : Layout S X) (u : X → F) (v : Obj ℚ S) (q C a : ℕ)
    [CharZero F] where
  rows : (n : ℕ) → Finset ((Fin n → X) → ℚ)
  count : ∀ n, (rows n).card ≤ C * (n+1)^a * 2^n
  restrict : ∀ n w, w ∈ rows n → (v^n).Res (Raw.of (L.pow n) w).obj
  bound : ∀ n w, w ∈ rows n → ∀ x, Coeff (q*n) (w x)
  span : ∀ n (Z : Type) [Fintype Z] (e : Z → Fin n → X) (f : Z → F),
    (∀ w ∈ rows n, ∑ z, f z * (w (e z) : F) = 0) →
    ∑ z, f z * tpow u n (e z) = 0

variable [CharZero F] {p r : ℕ} {b : Y → ℚ}

theorem family [Nontrivial S] (hy : Fintype.card Y ≤ 2^p) (hb : ∀ y, Coeff r (b y))
    (hv : (Raw.of M (fun y => (b y : F))).obj ≠ 0)
    (gap : ∀ φ : Point F S, φ (Raw.of L u).obj ≤ φ (Raw.of M (fun y => (b y : F))).obj) :
    ∃ C a : ℕ, Nonempty (Family L u (Raw.of M b).obj (p+r) C a) := by
  obtain ⟨C,P,hP,realize⟩ := Realize.domination hv gap
  let : ∀ n : ℕ, Fintype ↥(P^n) := fun n => (Menu.finite_pow hP n).fintype
  choose I hI hi A colors run using realize
  let J (n : ℕ) := I n × (S → ↥(P^n))
  let maps (n : ℕ) (i : J n) := (A n i.1).filter i.2
  let w (n : ℕ) (i : J n) := (maps n i).run (tpow b n)
  refine ⟨C,Nat.card P * Nat.card S,⟨⟨fun n => Finset.univ.image (w n),?_,?_,?_,?_⟩⟩⟩
  · intro n
    apply Finset.card_image_le.trans
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun,
      Nat.card_eq_fintype_card (α := I n)]
    rw [mul_right_comm,mul_comm C,pow_mul]
    exact Nat.mul_le_mul (hi n) (Nat.pow_le_pow_left (MenuPoint.menu_card P hP n) _)
  · intro n t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [← Raw.power_obj]
    exact Maps.res (maps n i) _
  · intro n t ht x
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [Nat.add_mul]
    exact Maps.signed_value ((A n i.1).signed i.2) (power_coeff hb _) (power_card hy _) x
  intro n Z _ e f kill
  have eq : tpow (fun y => (b y : F)) n = fun z => (↑(tpow b n z : ℚ) : F) := by
    funext z
    simp [tpow,tpi]
  simp only [run n, eq, Kernel.colors _ (colors n _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [mul_left_comm (f _) (∏ s, (j s).val)]
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (kill (w n (i,j)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

end AtgCheck.Lift
