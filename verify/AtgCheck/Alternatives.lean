import AtgCheck.ModularLaws

/-! A menu version of the local map argument. Each alternative can have
its own layout. A row uses a product of exactly n alternatives and signed
local maps, with the represented source format kept explicit. -/
noncomputable section
namespace AtgCheck.Templates
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open TensorRate Filter Paper
open scoped Classical Pointwise
variable {S X Y Z T : Type} [Fintype S]
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z} {O : Layout S T}
  {u : X → ℚ} {v : Y → ℚ} {w : Z → ℚ}
  {A : Set (Obj ℚ S)} {P R : Set ℚ} {q m n : ℕ}

theorem menu [Nontrivial S] {x : Obj ℚ S} (hx : x ≠ 0) (hf : A.Finite)
    (h : ∀ φ : Point ℚ S, φ.Modular → ∃ y ∈ A, φ x ≤ φ y) :
    AsymptoticSpan x A := by
  obtain ⟨φ,hφ⟩ := MenuPoint.exists_modular ℚ S
  obtain ⟨z,hz,e⟩ := h φ hφ
  have nz : z ≠ 0 := fun g => (φ.pos hx).not_ge (e.trans (g ▸ φ.property.zero.le))
  refine (AsymptoticOrder.of_prices {x} A (Set.finite_singleton _) (Live.singleton hx)
    hf ⟨z,hz,nz⟩ ?_).buy (Set.mem_singleton x)
  intro p target ht
  rw [show target = x from ht]
  rcases finite_modular p with zero | ⟨ψ,g,a,ha,t⟩
  · exact ⟨z,hz,(zero _).le.trans (zero _).ge⟩
  obtain ⟨y,hy,b⟩ := h ψ g
  exact ⟨y,hy,(t x).le.trans ((mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (ψ.pos hx) b) ha.le).trans (t y).ge)⟩

def Stock (A : Set (Obj ℚ S)) (q n : ℕ) {Y : Type} [Fintype Y]
    (M : Layout S Y) (v : Y → ℚ) : Prop :=
  (Raw.of M v).obj ∈ A^n ∧ Fintype.card Y ≤ 2^(q*n) ∧ ∀ y, Coeff 0 (v y)

def Offered (A : Set (Obj ℚ S)) (q : ℕ) : Prop :=
  ∀ z ∈ A, ∃ (Y : Type) (_ : Fintype Y) (M : Layout S Y) (v : Y → ℚ),
    (Raw.of M v).obj = z ∧ Fintype.card Y ≤ 2^q ∧ ∀ y, Coeff 0 (v y)

variable [Fintype Y] [Fintype Z]
omit [Fintype S] in
lemma Stock.prod (h : Stock A q m M v) (g : Stock A q n N w) :
    Stock A q (m+n) (M.prod N) (tmul v w) := by
  refine ⟨?_,?_,fun i => (h.2.2 i.1).mul (g.2.2 i.2)⟩
  · rw [pow_add]
    exact Set.mul_mem_mul h.1 g.1
  · rw [Fintype.card_prod,Nat.mul_add,pow_add]
    exact Nat.mul_le_mul h.2.1 g.2.1

omit [Fintype S] in
lemma Stock.one (A : Set (Obj ℚ S)) (q : ℕ) :
    Stock A q 0 (Raw.one ℚ S).lay (Raw.one ℚ S).val := by
  rw [Stock,pow_zero]
  exact ⟨rfl,by change Fintype.card Unit ≤ _; simp,fun _ => Coeff.one⟩

omit [Fintype S] in
lemma Offered.power (h : Offered A q) {z : Obj ℚ S} (hz : z ∈ A^n) :
    ∃ (Y : Type) (_ : Fintype Y) (M : Layout S Y) (v : Y → ℚ),
      (Raw.of M v).obj = z ∧ Stock A q n M v := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero] at hz
    exact ⟨Unit,inferInstance,_,_,(show z = 1 from hz).symm,Stock.one A q⟩
  | succ n ih =>
    rw [pow_succ] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    obtain ⟨X,_,B,b,rfl,hb⟩ := ih hx
    obtain ⟨Y,_,C,c,rfl,cost,k⟩ := h _ hy
    have hc : Stock A q 1 C c := ⟨by simpa,by simpa,k⟩
    exact ⟨X × Y,inferInstance,_,_,rfl,hb.prod hc⟩

def product (a : Maps M L) (b : Maps N O) : Maps (M.prod N) (L.prod O) where
  entry s y x := a.entry s y.1 x.1 * b.entry s y.2 x.2
  site s _ _ _ _ hy hx := congrArg₂ (· * ·)
    (a.site s _ _ _ _ hy.1 hx.1) (b.site s _ _ _ _ hy.2 hx.2)

lemma product_run (a : Maps M L) (b : Maps N O) (x : X × T) :
    (product a b).run (tmul v w) x = a.run v x.1 * b.run w x.2 := by
  simp only [Maps.run, product, tmul, Fintype.sum_prod_type, Finset.prod_mul_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

def Colored (A : Set (Obj ℚ S)) (q n : ℕ) (P : Set ℚ) (z : Obj ℚ S) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : Layout S Y) (v : Y → ℚ)
    (t : Raw ℚ S) (a : Maps M t.lay),
    Stock A q n M v ∧ t.obj = z ∧ a.Colors P ∧ a.run v = t.val

def Row (A : Set (Obj ℚ S)) (q n : ℕ) (L : Layout S X) (u : X → ℚ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : Layout S Y) (v : Y → ℚ) (a : Maps M L),
    Stock A q n M v ∧ a.Signed ∧ a.run v = u

lemma Row.bound (g : Row A q n L u) (x : X) : Coeff (q*n) (u x) := by
  obtain ⟨Y,_,M,v,a,s,d,rfl⟩ := g
  simpa using Maps.signed_value d s.2.2 s.2.1 x

variable {x z : Obj ℚ S}
lemma Colored.product (g : Colored A q m P x) (h : Colored A q n R z) :
    Colored A q (m+n) (P*R) (x*z) := by
  obtain ⟨Y,_,M,v,t,a,s,rfl,c,run⟩ := g
  obtain ⟨Z,_,N,w,u,b,r,rfl,d,exec⟩ := h
  refine ⟨Y × Z,inferInstance,_,_,t.prod u,Templates.product a b,s.prod r,rfl,
    fun _ _ _ => Set.mul_mem_mul (c ..) (d ..),?_⟩
  funext j
  rw [product_run,run,exec]
  rfl

lemma Colored.one (A : Set (Obj ℚ S)) (q : ℕ) : Colored A q 0 1 1 := by
  refine ⟨Unit,inferInstance,_,_,Raw.one ℚ S,⟨fun _ _ _ => 1,fun _ _ _ _ _ _ _ => rfl⟩,
    Stock.one A q,rfl,fun _ _ _ => rfl,?_⟩
  funext x
  change (∑ _ : Unit, 1 * ∏ _ : S, (1:ℚ)) = 1
  simp

variable [Nonempty S]

lemma seed (a : Offered A q) (h : (n,x) ∈ Packets A) :
    ∃ P : Set ℚ, P.Finite ∧ Colored A q n P x := by
  obtain ⟨y,hy,d⟩ := h
  obtain ⟨Y,_,M,v,rfl,s⟩ := a.power (n := n) hy
  obtain ⟨t,rfl⟩ := x.exists_rep
  obtain ⟨f,hf⟩ := Maps.of_res (M := M) (L := t.lay) (u := t.val) (v := v) d
  exact ⟨Set.range (fun i : S × Y × t.X => f.entry i.1 i.2.1 i.2.2),
    Set.finite_range _, Y,inferInstance,M,v,t,f,s,rfl,fun s y x => ⟨(s,y,x),rfl⟩,hf⟩

theorem palette {B : Alpha ℚ S} (a : Offered A q) (hf : B.Finite) (ha : B ⊆ Packets A) :
    ∃ P : Set ℚ, P.Finite ∧ ∀ n, ∀ x ∈ Words B n, Colored A q n (P^n) x := by
  choose f fin good using fun i : B => seed a (n := i.val.1) (x := i.val.2) (ha i.prop)
  let P := insert 1 (⋃ i, f i)
  let : Finite B := hf
  refine ⟨P, (Set.finite_iUnion fin).insert _, fun n x h => ?_⟩
  apply word_induction (p := fun m u => Colored A q m (P^m) u) h
  · rw [pow_zero]; exact Colored.one A q
  · intro k t hk ht
    let i : B := ⟨(k,t),ht⟩
    have sub : f i ⊆ P := (Set.subset_iUnion _ i).trans (Set.subset_insert ..)
    have g := Set.pow_subset_pow_right (show 1 ∈ P from Set.mem_insert ..) hk
    rw [pow_one] at g
    obtain ⟨Y,_,M,v,u,b,s,r,c,m⟩ := good i
    exact ⟨Y,inferInstance,M,v,u,b,s,r,fun _ _ _ => g (sub (c ..)),m⟩
  · intro m x n z hg hh
    rw [pow_add]
    exact hg.product hh


variable [Fintype X]
omit [Nonempty S] in
lemma Colored.spans [Fintype P] (h : Colored A q n P (Raw.of L u).obj) :
    ∃ f : (S → P) → X → ℚ, (∀ j, Row A q n L (f j)) ∧
      ∀ g : X → ℚ, (∀ j, g ⬝ᵥ f j = 0) → g ⬝ᵥ u = 0 := by
  obtain ⟨Y,_,M,v,t,b,s,e,c,r⟩ := h
  rcases Raw.obj_eq.mp e.symm with ⟨i,hi,hv⟩ | h0
  · let a := b.pull (N := L) i hi
    have hc : a.Colors P := fun s y x => c s y _
    refine ⟨fun j => (a.filter j).run v,fun j =>
      ⟨Y,inferInstance,M,v,_,s,a.signed_filter j,rfl⟩,fun g hg => ?_⟩
    have he (x : X) : u x = a.run v x := by
      rw [show u x = t.val (i x) from hv x, ← r]
      rfl
    simp only [dotProduct, he, Maps.color_expansion hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [mul_left_comm (g _) (∏ s, (j s).val)]
    rw [← Finset.mul_sum, show (∑ x, g x * (a.filter j).run v x) = 0 from hg j, mul_zero]
  let z : Maps M L := ⟨fun _ _ _ => 0, fun _ _ _ _ _ _ _ => rfl⟩
  exact ⟨fun _ => z.run v,fun _ => ⟨Y,inferInstance,M,v,z,s,fun _ _ _ => Coeff.zero,rfl⟩,
    fun g _ => by rw [show u = 0 from h0.1,dotProduct_zero]⟩

def Test (L : Layout S X) (u : X → ℚ) (A : Set (Obj ℚ S)) (q n h : ℕ) (b : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : J → X → ℚ), (Fintype.card J : ℝ) ≤ 2^b ∧
    (∀ j, Row A q n L (f j)) ∧ Stamp.Test h f u

omit [Nonempty S] in
lemma extract {B : Set (Obj ℚ S)} {h : ℕ} {b : ℝ}
    (hc : ∀ t ∈ B, Colored A q n P t)
    (hp : P.Finite) (cost : (Nat.card (S → P) : ℝ) ≤ 2^b)
    (ht : Tests B h b L u) : Test L u A q n h (b+b) := by
  let := hp.fintype
  obtain ⟨W,wc,mem,test⟩ := (Comparison.tests_iff _ _ _).mp ht
  choose a signed kill using fun i : W => (hc _ (mem _ i.2)).spans
  refine ⟨W × (S → P),inferInstance,fun j => a j.1 j.2,?_,fun j => signed _ _,?_⟩
  · rw [Nat.card_eq_fintype_card] at cost
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    gcongr
  exact fun g hg hh => test g hg fun i => kill i g fun j => hh (i,j)

theorem tests (stock : Offered A q) (h : AsymptoticSpan (Raw.of L u).obj A)
    (k : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Test (L.pow n) (tpow u n) A q n (k*n) (δ*n) := by
  obtain ⟨B,hf,ha,t⟩ := h k (δ/2) (by positivity)
  obtain ⟨P,hp,hc⟩ := palette stock hf ha
  filter_upwards [t,palette_cost hp (half_pos pos) S] with n ht cost
  rw [show δ * n = δ/2*n + δ/2*n by ring]
  apply extract (hc n) (Stamp.count_palette hp n).1 cost
  rw [Nat.cast_mul]
  apply ht
  exact Raw.power_obj (Raw.of L u) n

end AtgCheck.Templates
