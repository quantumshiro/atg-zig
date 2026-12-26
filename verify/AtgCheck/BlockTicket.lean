import AtgCheck.DigitLayers

/-! Packaging the repeated sparse dictionary as a finite alphabet of
positive-length packets in the upstream definition of AsymptoticSpan. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Sparse
open scoped Classical Pointwise
variable {S X I : Type} [Fintype X] [Fintype I]
  {u : X → ℚ} {w : I → X → ℚ} {L : Layout S X}
  {n a q k h t : ℕ} {v x : Obj ℚ S}

def packets (n : ℕ) (L : Layout S X) (w : I → X → ℚ) : Alpha ℚ S :=
  Set.range fun i : I ⊕ X => (n, (Raw.of L (atom w i)).obj)

omit [Fintype I] in
lemma packets_sub (hv : v ≠ 0) (hr : ∀ i, (v^n).Res (Raw.of L (w i)).obj) :
    packets n L w ⊆ Packets {v} := by
  rintro _ ⟨i,rfl⟩
  refine ⟨v^n, Set.pow_mem_pow (Set.mem_singleton _), ?_⟩
  cases i with
  | inl i => exact hr i
  | inr x =>
    have eq : atom w (.inr x) = fun y => if y = x then 1 else 0 := by
      funext y
      simp only [atom, eq_comm]
    change (v^n).Res (Raw.of L (atom w (.inr x))).obj
    rw [eq]
    exact Obj.Res.pure (pow_ne_zero _ hv)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))

omit [Fintype I] in
lemma in_words (L : Layout S X) (w : I → X → ℚ) (hn : 0 < n)
    {b : ℕ} (r : Word t (Fin b) I X) :
    (Raw.of (L.pow b) (vector w r)).obj ∈ Words (packets n L w) (n*b) := by
  refine ⟨Fin b,inferInstance,fun _ => n,fun i => (Raw.of L (atom w (r.val i))).obj,
    fun _ => hn,fun i => ⟨r.val i,rfl⟩,?_,?_⟩
  · simp [mul_comm]
  · exact (Raw.pi_obj (fun i => Raw.of L (atom w (r.val i)))).symm

lemma ticket (hn : 0 < n) (hi : Fintype.card I ≤ 2^a) (ha : a ≤ q)
    (hx : Fintype.card X ≤ 2^q) (ht : Fintype.card X ≤ 2^(a*t))
    (hu : ∀ x, Coeff q (u x)) (hw : ∀ i x, Coeff q (w i x)) (z : I → ℤ)
    (hnr : ∀ x, Near k (u x) (∑ i, 2^z i * w i x))
    (hh : q+q+2 ≤ h) (hk : 20*h*t ≤ k)
    {scale : ℚ} (hs : scale ≠ 0) (g : X → ℚ) (hg : ∀ x, u x = scale * g x)
    (L : Layout S X) (b : ℕ) (hb : 0 < b) :
    DualBound (Words (packets n L w) (n*b)) (↑(h*b)) (↑((2*a+1)*b))
      ((Raw.of L g).obj ^ b) := by
  let : NeZero b := ⟨hb.ne'⟩
  rw [← Raw.power_obj]
  change DualBound _ _ _ (Raw.of (L.pow b) (tpow g b)).obj
  apply Tests.ticket
  apply Tests.of_family Finset.univ (vector (t := t) (B := Fin b) w) _
    (fun i _ => in_words L w hn i)
  · intro f hf kill
    have test : Stamp.Test (h * Fintype.card (Fin b)) (vector (t := t) (B := Fin b) w)
        (tpow u b) := by
      convert! Digit.repeat_test (hi.trans (Nat.pow_le_pow_right (by decide) ha))
        hx hu hw z hnr hh hk (Fin b) using 1
    rw [Fintype.card_fin] at test
    have e := test f (fun x => Comparison.short_iff.mp (hf x))
      (fun i => kill i (Finset.mem_univ i))
    change (∑ x, f x * tpow u b x) = 0 at e
    rw [show u = fun x => scale * g x from funext hg] at e
    simp only [power_scale, mul_left_comm (f _) (scale^b), ← Finset.mul_sum] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hs)
  · have c : Fintype.card (Word t (Fin b) I X) ≤ 2^((2*a+1)*Fintype.card (Fin b)) := by
      convert! Sparse.count hi ht (Fin b) using 2
    rw [Fintype.card_fin] at c
    rw [Finset.card_univ, Real.rpow_natCast]
    exact_mod_cast c

/-- A single block that can be repeated. Its exponent list may have
unbounded range. All costs here refer to its unscaled integral atoms. -/
def Block (L : Layout S X) (u : X → ℚ) (v : Obj ℚ S) (n a q k : ℕ) : Prop :=
  Fintype.card X ≤ 2^q ∧ (∀ x, Coeff q (u x)) ∧
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 2^a ∧
    ∃ (w : I → X → ℚ) (z : I → ℤ), (∀ i x, Coeff q (w i x)) ∧
      (∀ i, (v^n).Res (Raw.of L (w i)).obj) ∧ ∀ x, Near k (u x) (∑ i, 2^z i * w i x)

theorem span_of_blocks (hv : v ≠ 0)
    (blocks : ∀ c ε : ℝ, 0 < c → 0 < ε →
      ∃ (n a q k h t : ℕ) (scale : ℚ), 0 < n ∧ scale ≠ 0 ∧ a ≤ q ∧ q ≤ a*t ∧
        q+q+2 ≤ h ∧ 20*h*t ≤ k ∧ c*n ≤ h ∧ (↑(2*a+1 : ℕ) : ℝ) ≤ ε*n ∧
        Block (L.pow n) (fun x => scale * tpow u n x) v n a q k) :
    AsymptoticSpan (Raw.of L u).obj {v} := by
  apply buy_iff.mpr
  apply rate_multiples (Live.complete (Live.singleton hv)) one_pos
  intro c hc ε he
  obtain ⟨n,a,q,k,h,t,scale,hn,hs,ha,ht,hh,hk,hc',he',hx,hu,I,_,hi,w,z,hw,hr,hnr⟩ :=
    blocks c ε hc he
  refine ⟨n,hn,packets n (L.pow n) w,Set.finite_range _,packets_sub hv hr,?_⟩
  filter_upwards [eventually_ge_atTop 1] with b hb
  have result := ticket hn hi ha hx (hx.trans (Nat.pow_le_pow_right (by decide) ht))
    hu hw z hnr hh hk hs (tpow u n) (fun _ => rfl) (L.pow n) b hb
  rw [one_mul,pow_mul,← Raw.power_obj]
  apply result.mono Set.Subset.rfl
  · rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  · rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he' (by positivity)

/-- Uniform linear bounds on integral vectors. The number of vectors
is subexponential. No bound on their scalar exponents is required. -/
def Sequence (L : Layout S X) (u : X → ℚ) (v : Obj ℚ S) : Prop :=
  ∃ Q : ℕ, 0 < Q ∧ ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ scale : ℚ, scale ≠ 0 ∧ Fintype.card (Fin n → X) ≤ 2^(Q*n) ∧
    (∀ x, Coeff (Q*n) (scale * tpow u n x)) ∧
    ∃ (I : Type) (_ : Fintype I), (Fintype.card I : ℝ) ≤ 2^(ε*n) ∧
      ∃ (w : I → (Fin n → X) → ℚ) (z : I → ℤ), (∀ i x, Coeff (Q*n) (w i x)) ∧
        (∀ i, (v^n).Res (Raw.of (L.pow n) (w i)).obj) ∧
        ∀ x, Near (k*n) (scale * tpow u n x) (∑ i, 2^z i * w i x)

theorem Sequence.span (hv : v ≠ 0) (seq : Sequence L u v) :
    AsymptoticSpan (Raw.of L u).obj {v} := by
  obtain ⟨Q,hQ,seq⟩ := seq
  apply span_of_blocks hv
  intro c ε hc he
  obtain ⟨l,hl⟩ := exists_nat_gt (3/ε)
  rw [div_lt_iff₀ he, mul_comm] at hl
  have hl0 : 0 < l := by
    by_contra! e
    norm_num [Nat.eq_zero_of_le_zero e] at hl
  obtain ⟨C,hC⟩ := exists_nat_gt c
  let H := Q+Q+2+C
  let t := Q*l
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (seq (1/l) (by positivity) (20*H*t))
  let a := n₀+1
  let n := l*a
  have ha : 0 < a := Nat.succ_pos _
  have han : a ≤ n := Nat.le_mul_of_pos_left a hl0
  have hn : 0 < n := ha.trans_le han
  obtain ⟨scale,hs,hx,hu,I,_,hi,w,z,hw,hr,hnr⟩ := hn₀ n (le_trans (Nat.le_succ n₀) han)
  have count : Fintype.card I ≤ 2^a := by
    rw [show (1/(l:ℝ))*n = a by
          unfold n
          rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul],
      Real.rpow_natCast] at hi
    exact_mod_cast hi
  refine ⟨n,a,Q*n,20*H*t*n,H*n,t,scale,hn,hs,han.trans (Nat.le_mul_of_pos_left _ hQ),
    ?_,?_,?_,?_,?_,hx,hu,I,inferInstance,count,w,z,hw,hr,hnr⟩
  · unfold t n
    exact le_of_eq (by ring)
  · unfold H
    simp only [add_mul, two_mul]; omega
  · exact le_of_eq (by ring)
  · rw [Nat.cast_mul H n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hC.le.trans (by exact_mod_cast (show C ≤ H by unfold H; omega))
  · unfold n
    push_cast
    rw [← mul_assoc]
    have : 1 ≤ (a:ℝ) := by exact_mod_cast ha
    nlinarith

end AtgCheck.Paper
