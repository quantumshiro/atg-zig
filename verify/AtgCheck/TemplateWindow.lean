import AtgCheck.Alternatives

/-! Independent precision windows for Lemma 5.10. Scale by 2^d and
transfer on the lattice at h = d + H. Moving the highest ordinary digit
to the high correction leaves a strict upper endpoint. Its magnitude
after division by 2^h no longer depends on either precision. -/
noncomputable section
namespace AtgCheck.Templates
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Stamp Paper
open scoped Classical
variable {I X S : Type} {p q d h M : ℕ}

lemma digits {a : ℚ} (ha : Coeff h a) :
    ∃ (f : Fin h → ℚ) (e : ℚ), (∀ i, Coeff 0 (f i)) ∧ Coeff 0 e ∧
      (∑ i, (2:ℚ)^i.val * f i) = a - 2^h*e := by
  obtain ⟨b,hb⟩ := exists_digits ha
  rw [Fin.sum_univ_castSucc] at hb
  exact ⟨fun i => b i.castSucc,b (Fin.last h),fun _ => Coeff.sign _,Coeff.sign _,
    eq_sub_of_add_eq hb⟩

variable [Fintype I] [Fintype X] {g : X → ℚ} {w : I → X → ℚ}

omit [Fintype X] in
private lemma scaled_bound {a e : I → ℚ} {l b : ℚ} {x : X}
    (hi : Fintype.card I ≤ 2^p) (hg : Coeff 0 (g x)) (hw : ∀ i, Coeff q (w i x))
    (ha : ∀ i, Coeff h (a i)) (he : ∀ i, Coeff 0 (e i))
    (hl : Coeff (3*p+q+1) l) (bits : 3*p+q+1 ≤ d) (upper : d ≤ h)
    (hm : p+q+3 ≤ M) (hb : ∃ i : ℤ, b = i)
    (eq : l + 2^h * b + ∑ i, (a i - 2^h*e i) * w i x = 2^d * g x) :
    Coeff M b := by
  have c : Nat.clog 2 (Nat.card I) ≤ p := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hi
  have term (i : I) : Coeff (h+1+q) ((a i-2^h*e i)*w i x) :=
    (Lattice.sub_coeff (ha i) (by simpa using (Lattice.pow_coeff h).mul (he i))).mul (hw i)
  have sum := Coeff.sum (n := h+1+q+p) term (by omega)
  have z := ((Lattice.pow_coeff d).mul hg).mono (show d+0 ≤ h+1+q+p by omega)
  have low := hl.mono (show 3*p+q+1 ≤ h+1+q+p+1 by omega)
  have t : Coeff (h+M) (2^h*b) := by
    rw [show 2^h*b = (2^d*g x - ∑ i, (a i-2^h*e i)*w i x) - l by linarith]
    exact (Lattice.sub_coeff (Lattice.sub_coeff z sum) low).mono (by omega)
  refine ⟨hb,?_⟩
  have ht := t.bound
  rw [abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^h),pow_add] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

lemma window (hx : Fintype.card X ≤ 2^p) (hi : Fintype.card I ≤ 2^p)
    (hg : ∀ x, Coeff 0 (g x)) (hw : ∀ i x, Coeff q (w i x))
    (ht : Stamp.Test h w g) (bits : 3*p+q+3 ≤ M) (hd : M ≤ d) (upper : d ≤ h) :
    ∃ (l b : X → ℚ) (f : I → Fin h → ℚ), (∀ x, Coeff M (l x)) ∧
      (∀ x, Coeff M (b x)) ∧ (∀ i j, Coeff 0 (f i j)) ∧
      ∀ x, l x + 2^h*b x + ∑ i, ∑ j, (2:ℚ)^j.val * (f i j * w i x) = 2^d*g x := by
  obtain ⟨l,b,a,hl,hb,ha,eq⟩ := Lattice.transfer (d := d) hx hi hg hw ht (by omega)
  choose f e hf he fe using fun i => digits (ha i)
  let B (x : X) := b x + ∑ i, e i * w i x
  have same (x : X) :
      l x + 2^h * B x + ∑ i, (a i-2^h*e i)*w i x = 2^d*g x := by
    simp only [B,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
    rw [mul_add]
    linear_combination eq x
  refine ⟨l,B,f,fun x => (hl x).mono (by omega),fun x => ?_,hf,fun x => ?_⟩
  · refine scaled_bound hi (hg x) (fun i => hw i x) ha he (hl x) (by omega) upper
      (by omega) ?_ (same x)
    obtain ⟨z,hz⟩ := (hb x).whole
    choose v hv using fun i => ((he i).mul (hw i x)).whole
    exact ⟨z + ∑ i, v i,by simp [B,hz,hv]⟩
  · simp_rw [← mul_assoc,← Finset.sum_mul, fe]
    exact same x

variable [Fintype S] [Nonempty S] {L : Layout S X} {A : Set (Obj ℚ S)} {n : ℕ}

omit [Fintype X] in
lemma Row.sign {u : X → ℚ} {s : ℚ} (g : Row A q n L u) (hs : Coeff 0 s) :
    Row A q n L (fun x => s*u x) := by
  obtain ⟨Y,_,N,v,a,b,c,rfl⟩ := g
  let t := Classical.arbitrary S
  refine ⟨Y,inferInstance,N,v,a.scale t s,b,?_,funext fun x => Maps.scale_run ..⟩
  intro j y x
  have ht : Coeff 0 (if t = j then s else 1) := by split <;> [exact hs;exact Coeff.one]
  exact ht.mul (c j y x)

def Simple (L : Layout S X) (u : X → ℚ) : Prop :=
  ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Coeff 0 (f s x)) ∧
    ∀ x, u x = ∏ s, f s x

omit [Fintype X] in
lemma spike (L : Layout S X) (z : X) {a : ℚ} (ha : Coeff 0 a) :
    Simple L (fun x => if x = z then a else 0) := by
  let t := Classical.arbitrary S
  let v (s : S) (x : X) : ℚ := if L.rel s x z then 1 else 0
  refine ⟨fun s x => (if t = s then a else 1) * v s x,?_,?_,?_⟩
  · intro s x y h
    have p : L.rel s x z ↔ L.rel s y z :=
      ⟨L.trans (L.symm h),L.trans h⟩
    simp [v,p]
  · intro s x
    have k : Coeff 0 (if t = s then a else 1) := by split <;> [exact ha;exact Coeff.one]
    have g : Coeff 0 (v s x) := by unfold v; split <;> [exact Coeff.one;exact Coeff.zero]
    exact k.mul g
  · intro x
    rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq]
    by_cases e : x = z
    · simp [v,e]
    obtain ⟨s,h⟩ := not_forall.mp (mt L.separate e)
    have z0 : v s x = 0 := by simp [v,h]
    dsimp only
    rw [if_neg e,Finset.prod_eq_zero (Finset.mem_univ s) z0,mul_zero]

def Series (L : Layout S X) (lo hi : ℤ) (limit : ℕ) (g : X → ℚ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J → X → ℚ) (z : J → ℤ),
    Fintype.card J ≤ 2^limit ∧ (∀ j, Simple L (w j)) ∧
    (∀ j, lo ≤ z j ∧ z j ≤ hi) ∧ ∀ x, g x = ∑ j, 2^z j*w j x

lemma series (L : Layout S X) (e : ℤ) (cap : Fintype.card X * (M+1) ≤ 2^M)
    (hg : ∀ x, Coeff M (g x)) :
    Series L e (e+M) M (fun x => 2^e * g x) := by
  choose f hf using fun x => exists_digits (hg x)
  refine ⟨X × Fin (M+1),inferInstance,fun j x => if x = j.1 then f j.1 j.2 else 0,
    fun j => e+j.2.val,by simpa,fun _ => spike _ _ (Coeff.sign _),fun j => ?_,fun x => ?_⟩
  · have h := j.2.isLt
    dsimp only
    omega
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp only [if_true,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_natCast,
      mul_assoc,← Finset.mul_sum,hf]
  · intro y _ h
    simp [Ne.symm h]
  · simp

end AtgCheck.Templates
